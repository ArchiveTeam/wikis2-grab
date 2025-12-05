local urlparse = require("socket.url")
local http = require("socket.http")
local https = require("ssl.https")
local cjson = require("cjson")
local utf8 = require("utf8")
local html_entities = require("htmlEntities")
local digest = require("openssl.digest")
local lfs = require("lfs")
local zlib = require("zlib")
local bit32 = require("bit32")
local basex = require("basex")

local item_dir = os.getenv("item_dir")
local warc_file_base = os.getenv("warc_file_base")
local concurrency = tonumber(os.getenv("concurrency"))
local item_type = nil
local item_name = nil
local item_value = nil
local item_user = nil

local url_count = 0
local tries = 0
local downloaded = {}
local seen_200 = {}
local addedtolist = {}
local replayed = {}
local abortgrab = false
local killgrab = false
local logged_response = false

local discovered_outlinks = {}
local discovered_items = {}
local downloaded_files = {}
local bad_items = {}
local ids = {}

local retry_url = false
local is_initial_url = true
local item_data = cjson.decode(os.getenv("item_data"))
local normalized = {}

local cache_dir = os.getenv("cache_dir")

local item_patterns = {}

add_item_pattern = function(d, item_patterns)
  local pattern = string.match(d["api_url"], "^(https?://[^/]+)") .. d["path"]
  pattern = string.gsub(pattern, "([^0-9a-zA-Z])", "%%%1")
  pattern = "^" .. string.gsub(pattern, "^https?", "https%?")
  pattern = string.gsub(pattern, "%%%$[0-9]+", "%(%[%^%%%?&%]%+%)")
  d["pattern"] = pattern
  item_patterns[pattern] = {
    ["type"] = "page",
    ["api_url"] = d["api_url"],
    ["path"] = d["path"],
    --["page"] = d["page"],
    ["pattern"] = pattern,
    ["protocol"] = d["protocol"]
  }
end

for _, d in pairs(item_data) do
  if d["page"] then
    add_item_pattern(d, item_patterns)
  end
end

abort_item = function(item)
  abortgrab = true
  --killgrab = true
  if not item then
    item = item_name
  end
  if not bad_items[item] then
    io.stdout:write("Aborting item " .. item .. ".\n")
    io.stdout:flush()
    bad_items[item] = true
  end
end

kill_grab = function(item)
  io.stdout:write("Aborting crawling.\n")
  killgrab = true
end

read_file = function(file)
  if file then
    local f = assert(io.open(file))
    local data = f:read("*all")
    f:close()
    return data
  else
    return ""
  end
end

processed = function(url)
  if downloaded[url] or addedtolist[url] or replayed[url] then
    return true
  end
  return false
end

discover_item = function(target, item)
  if not target[item] then
print("discovered", item)
    target[item] = true
    return true
  end
  return false
end

find_item = function(url)
  if ids[url] then
    return nil
  end
  for k, d in pairs(item_data) do
    if urlparse.unescape(k) == urlparse.unescape(url) then
      return {
        ["type"]=d['item_type'],
        ["value"]=d
      }
    end
  end
  --[[local value = nil
  local type_ = nil
  for pattern, name in pairs(item_patterns) do
    value = string.match(url, pattern)
    type_ = name
    if value then
      break
    end
  end
  if value and type_ then
    return {
      ["value"]=value,
      ["type"]=type_
    }
  end]]
end

normalize_wiki_string = function(s)
  if string.len(s) == 0 then
    return s
  end
  if normalized[s] then
    return normalized[s]
  end
  local initial_s = s
  s = string.match(s, "^([^#]+)")
  while true do
    local new_s = urlparse.unescape(s)
    if new_s ~= s then
      s = new_s
    else
      break
    end
  end
  s = string.gsub(s, "_", " ")
  local temp_user = string.match(s, "^User:(.+)")
  if temp_user then
    s = temp_user
  end
  normalized[initial_s] = s
  return s
end

set_item = function(url)
  found = find_item(url)
  if found then
    local newcontext = {
      ["special_pages"]={},
      ["to_check_urls"]={},
      ["to_add_file_patterns"]={},
      ["load_php_extra"]={}
    }
    if type(found["value"]) == "string" then
      new_item_type = found["type"]
      new_item_value = found["value"]
    elseif type(found["value"]) == "table" then
      for k, v in pairs(found["value"]) do
        newcontext[k] = v
      end
      new_item_type = found["type"]
      new_item_value = found["value"]["item_value"]
    else
      error("Bad data.")
    end
    new_item_name = new_item_type .. ":" .. new_item_value
    if new_item_name ~= item_name then
      if item_name then
        check_finish()
      end
      ids = {}
      context = newcontext
      item_value = new_item_value
      item_type = new_item_type
      context["cache_dirs"] = {}
      if item_type == "page" then
        ids[normalize_wiki_string(context["page"])] = true
      elseif item_type == "wiki" then
        ids[url] = true
        ids[context["api_url"]] = true
        context["main_site"] = {}
      end
      abortgrab = false
      tries = 0
      retry_url = false
      is_initial_url = true
      item_name = new_item_name
      print("Archiving item " .. item_name)
    end
  end
end

url_escape = function(url)
  return string.gsub(url, "([^A-Za-z0-9_])", function(c)
    return string.format("%%%02X", string.byte(c))
  end)
end

allowed = function(url, parenturl)
  local noscheme = string.match(url, "^https?://(.*)$")
  local noscheme_parent = not parenturl or string.match(parenturl, "^https?://(.*)$")

  if ids[url]
    or (noscheme and ids[string.lower(noscheme)]) then
    return true
  end

  if string.match(url, "/%?C=[NMSD][&;]O=[DA]$")
    or string.match(url, "'?%s*[%+,]%s*'?")
    or string.match(url, "/extensions/[a-zA-Z]+/?$") then
    return false
  end

  if context["special_pages"][url]
    or url == context["api_url"] .. "?action=query&meta=filerepoinfo&format=json"
    or url == context["api_url"] .. "?action=query&meta=siteinfo&format=json"
    or (
      string.match(url, "/load%.php%?")
      and (not parenturl or item_type == "page" or not context["main_site"][noscheme_parent])
    )
    or string.match(url, "/resources/")
    or string.match(url, "/skins/")
    or string.match(url, "/extensions/")
    or string.match(url, "/static/")
    or context["load_php_extra"][url] then
    return true
  end

  if string.match(url, "[%?&;]action=edit")
    or string.match(url, "[%?&;]action=purge")
    or string.match(url, "[%?&;]feed=")
    or string.match(url, "[%?&;]oldid=[0-9]")
    or string.match(url, "[%?&;]curid=[0-9]")
    or string.match(url, "[%?&;]days=[0-9]")
    or string.match(url, "[%?&;]dir=prev")
    or string.match(url, "[%?&;]printable=")
    or string.match(url, "[%?&;]mobileaction=toggle_view_mobile")
    or string.match(url, "[%?&;]redirect=no")
    or string.match(url, "/api%.php%?action=rsd$")
    or (
      string.match(url, "[%?&;]offset=0")
      and string.match(url, "[%?&;]limit=")
      and parenturl
      and not string.match(parenturl, "[%?&;]limit=([0-9]+)")
    )
    or (
      string.match(url, "[%?&;]offset=")
      and string.match(url, "[%?&;]limit=")
      and parenturl
      and string.match(parenturl, "[%?&;]limit=")
      and string.match(parenturl, "[%?&;]limit=([0-9]+)") ~= string.match(url, "[%?&;]limit=([0-9]+)")
    )
    --[[or (
      string.match(url, "[%?&;]offset=")
      and string.match(url, "[%?&;]limit=[^0]")
      and parenturl
      and string.match(parenturl, "[%?&;]limit=([0-9]+)") == string.match(url, "[%?&;]limit=([0-9]+)")
    )]]
    or string.match(url, "[%?&;]diff=[0-9]")
    or string.match(url, "[%?&;]from=[0-9]")
    or string.match(url, "[%?&;]hide[a-z]+=")
    or string.match(url, "[=/][sS]pecial:[rR]ecent[cC]hanges[%?&].*from=.*from[fF]ormatted=") then
    return false
  end

  if context["file_patterns"]
    and not string.match(url, " [0-9%.]+x$") then
    for pattern, pattern_value in pairs(context["file_patterns"]) do
      if string.match(url, pattern) then
        discover_item(discovered_items, "file:" .. url_escape(url) .. ":")
        local match = string.match(url, string.match(pattern, "^(.-)/?%.?$") .. "/[0-9a-f]/[0-9a-f][0-9a-f]/([^/%?&;]+)")
        if not match then
          for _, pattern in pairs({
            "/images/[0-9a-f]/[0-9a-f][0-9a-f]/([^/%?&;]+)",
            "/images/thumb/[0-9a-f]/[0-9a-f][0-9a-f]/([^/%?&;]+)"
          }) do
            match = string.match(url, pattern)
            if match then
              break
            end
          end
        end
        if match then
          if type(pattern_value) == "string" then
            allowed(pattern_value .. match)
          else
            discover_item(discovered_items, "page:" .. url_escape(context["api_url"]) .. ":" .. url_escape(context["path"]) .. ":" .. url_escape("File:" .. match))
          end
        end
        return false
      end
    end
  end

  --[[if context["file_servers"] then
    local is_equal = false
    local to_queue = false
    for _, repo_url in pairs(context["file_servers"]) do
      if url == repo_url then
        is_equal = true
      end
      if string.sub(url, 1, #repo_url) == repo_url then
        if string.match(url, " [0-9%.]+x$") then
          return false
        end
        to_queue = true
      end
    end
    if to_queue and not is_equal then
      discover_item(discovered_items, "file:" .. url_escape(url) .. ":")
    end
  end]]

  if item_type == "page"
    and string.match(url, "^(https?)") == context["protocol"] then
    local match = string.match(url, context["pattern"])
    if match then
      for _, pattern in pairs({"(.+)", "([^%?]+)"}) do
        if ids[normalize_wiki_string(string.match(match, pattern))] then
          return true
        end
      end
    end
    for _, pattern in pairs({
    --  "([^&%?=]+)"
      "[%?&;]titles?=([^%?&;]+)",
      "[%?&;]targets?=([^%?&;]+)",
      "[%?&;]users?=([^%?&;]+)",
      "[/=][^:]+:[^/]+/([^%?&;]+)"
    }) do
      for s in string.gmatch(url, pattern) do
        if ids[normalize_wiki_string(s)] then
          return true
        end
      end
    end
  end

  local skip = false
  for pattern, item_data in pairs(item_patterns) do
    match = string.match(url, pattern)
    if match
      and match ~= "$1"
      and not string.match(match, "%?action=")
      and not string.match(match, "^w/")
      and match ~= "w"
      and match ~= "*"
      and not string.match(match, "^%);")
      and not string.match(match, "^wiki/")
      and not string.match(match, "^\\")
      and not string.match(match, "^%%.+=$")
      and not string.match(match, "^cdn%-cgi/") then
      type_ = item_data["type"]
      local new_item = type_ .. ":" .. url_escape(item_data["api_url"]) .. ":" .. url_escape(item_data["path"]) .. ":" .. url_escape(match)
      local special = string.match(match, "^[^:]+:[^/]+/(.-)/?$")
      local special_match = item_type == "page"
        and special
        and normalize_wiki_string(special) == normalize_wiki_string(context["page"])
      if special_match then
        context["special_pages"][url] = true
      end
      if item_type ~= "page"
        or normalize_wiki_string(new_item) ~= normalize_wiki_string(item_name)
        and not special_match
        --[[and not special]] then
        discover_item(discovered_items, new_item)
        skip = true
      end
    end
  end
  if skip then
    return false
  end

  if context["site_servers"] and context["file_servers"] then
    local domain = string.match(url, "^https?://([^:/]+)")
    local is_inner = false
    for _, key in pairs({"site_servers", "file_servers"}) do
      for server, _ in pairs(context[key]) do
        if server == domain then
          is_inner = true
          break
        end
      end
      if is_inner then
        break
      end
    end
    if not is_inner then
      discover_item(discovered_outlinks, url)
      return false
    end
  end

  if item_type == "wiki"
    and (
      context["main_site"][noscheme]
      or (parenturl and context["main_site"][noscheme_parent] and status_code >= 300 and status_code < 400)
    ) then
    context["main_site"][noscheme] = true
    return true
  end

  if not context["file_servers"] or not context["site_servers"] then
    context["to_check_urls"][url] = true
  end

  return false
end

wget.callbacks.download_child_p = function(urlpos, parent, depth, start_url_parsed, iri, verdict, reason)
  local url = urlpos["url"]["url"]
  local html = urlpos["link_expect_html"]

  --[[if allowed(url, parent["url"])
    and not processed(url)
    and string.match(url, "^https://")
    and not addedtolist[url] then
    addedtolist[url] = true
    return true
  end]]

  return false
end

decode_codepoint = function(newurl)
  newurl = string.gsub(
    newurl, "\\[uU]([0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F])",
    function (s)
      return utf8.char(tonumber(s, 16))
    end
  )
  return newurl
end

percent_encode_url = function(newurl)
  result = string.gsub(
    newurl, "(.)",
    function (s)
      local b = string.byte(s)
      if b < 32 or b > 126 then
        return string.format("%%%02X", b)
      end
      return s
    end
  )
  return result
end

get_count = function(data)
  local count = 0
  for _ in pairs(data) do
    count = count + 1
  end 
  return count
end

wget.callbacks.get_urls = function(file, url, is_css, iri)
  local urls = {}
  local html = nil
  local json = nil

  downloaded[url] = true

  if abortgrab then
    return {}
  end

  local function fix_case(newurl)
    if not newurl then
      newurl = ""
    end
    if not string.match(newurl, "^https?://[^/]") then
      return newurl
    end
    if string.match(newurl, "^https?://[^/]+$") then
      newurl = newurl .. "/"
    end
    local a, b = string.match(newurl, "^(https?://[^/]+/)(.*)$")
    return string.lower(a) .. b
  end

  local function maybe_replay(newurl, parenturl, data)
    if replayed[newurl] then
      return false
    end
    local do_replay = false
    for _, pattern in pairs({
      "/load%.php%?",
      "[%?&;]meta=filerepoinfo",
      "[%?&;]meta=siteinfo",
      "/resources/",
      "/skins/",
      "/extensions/",
      "/static/"
    }) do
      if string.match(newurl, pattern) then
        do_replay = true
        break
      end
    end
    if not do_replay
      and context["load_php_extra"][newurl] then
      do_replay = true
    end
    if not do_replay then
      return false
    end
    local hex = string.gsub(
      digest.new("sha256"):final(newurl),
      "(.)",
      function(c) return string.format("%02x", string.byte(c)) end
    )
    local cache_dir_name = string.match(newurl, "^https?://([^/]+)")
    if not context["cache_dirs"][cache_dir_name] then
      local new_cache_dir = cache_dir .. "/" .. string.gsub(cache_dir_name, "([^0-9a-zA-Z%-_%.])", "_")
      if lfs.attributes(new_cache_dir, "mode") ~= "directory" then
        lfs.mkdir(new_cache_dir)
      end
      context["cache_dirs"][cache_dir_name] = new_cache_dir
    end
    local filepath = context["cache_dirs"][cache_dir_name] .. "/" .. hex .. ".dat.gz"
    local f_mode = lfs.attributes(filepath, "mode")
    if data ~= nil and f_mode ~= "file" then
      replayed[newurl] = true
      --print("Caching " .. newurl .. ".")
      local f = io.open(filepath, "w")
      data = zlib.deflate()(data, "finish")
      f:write(data)
      f:close()
    elseif data == nil and f_mode == "file" then
      replayed[newurl] = true
      --print("Replaying " .. newurl .. ".")
      local decompressed_filepath = item_dir .. "/" .. hex .. ".dat"
      if lfs.attributes(decompressed_filepath, "mode") ~= "file" then
        f = io.open(decompressed_filepath, "w")
        fgz = io.open(filepath)
        data = zlib.inflate()(fgz:read("*all"))
        fgz:close()
        f:write(data)
        f:close()
      end
      for _, url_data in pairs(wget.callbacks.get_urls(decompressed_filepath, newurl)) do
        table.insert(urls, url_data)
      end
    else
      return false
    end
    return true
  end

  local function check(newurl)
    if not string.match(newurl, "^https?://") then
      return nil
    end
    local post_body = nil
    local post_url = nil
    if not newurl then
      newurl = ""
    end
    newurl = decode_codepoint(newurl)
    newurl = fix_case(newurl)
    local origurl = url
    if string.len(url) == 0
      or string.len(newurl) == 0 then
      return nil
    end
    local url = string.match(newurl, "^([^#]+)")
    local url_ = string.match(url, "^(.-)[%.\\]*$")
    url_ = string.gsub(url_, "\\x26", "&")
    while string.find(url_, "&amp;") do
      url_ = string.gsub(url_, "&amp;", "&")
    end
    if string.match(url_, "%s[0-9]+%.?[0-9]*x") then
      for s in string.gmatch(url_, "([^%s]+)") do
        if not string.match(s, "^[0-9]+%.?[0-9]*x,?$")
          and not string.match(s, ",$") then
          check(urlparse.absolute(url_, s))
        end
      end
      return nil
    end
    if not processed(url_)
      and not processed(url_ .. "/")
      and allowed(url_, origurl) then
      if maybe_replay(url_, origurl) then
        return nil
      end
      local headers = {}
print('queuing', url_)
      table.insert(urls, {
        url=url_,
        headers=headers
      })
      addedtolist[url_] = true
      addedtolist[url] = true
    end
  end

  local function force_check(newurl)
    ids[newurl] = true
    return check(newurl)
  end

  local function checknewurl(newurl)
    if not newurl then
      newurl = ""
    end
    newurl = decode_codepoint(newurl)
    if string.match(newurl, "['\"><]") then
      return nil
    end
    if string.match(newurl, "^https?:////") then
      check(string.gsub(newurl, ":////", "://"))
    elseif string.match(newurl, "^https?://") then
      check(newurl)
    elseif string.match(newurl, "^https?:\\/\\?/") then
      check(string.gsub(newurl, "\\", ""))
    elseif string.match(newurl, "^\\/\\/") then
      checknewurl(string.gsub(newurl, "\\", ""))
    elseif string.match(newurl, "^//") then
      check(urlparse.absolute(url, newurl))
    elseif string.match(newurl, "^\\/") then
      checknewurl(string.gsub(newurl, "\\", ""))
    elseif string.match(newurl, "^/") then
      check(urlparse.absolute(url, newurl))
    elseif string.match(newurl, "^%.%./") then
      if string.match(url, "^https?://[^/]+/[^/]+/") then
        check(urlparse.absolute(url, newurl))
      else
        checknewurl(string.match(newurl, "^%.%.(/.+)$"))
      end
    elseif string.match(newurl, "^%./") then
      check(urlparse.absolute(url, newurl))
    end
  end

  local function checknewshorturl(newurl)
    if not newurl then
      newurl = ""
    end
    newurl = decode_codepoint(newurl)
    if string.match(newurl, "^%?") then
      check(urlparse.absolute(url, newurl))
    elseif not (
      string.match(newurl, "^https?:\\?/\\?//?/?")
      or string.match(newurl, "^[/\\]")
      or string.match(newurl, "^%./")
      or string.match(newurl, "^[jJ]ava[sS]cript:")
      or string.match(newurl, "^[mM]ail[tT]o:")
      or string.match(newurl, "^vine:")
      or string.match(newurl, "^android%-app:")
      or string.match(newurl, "^ios%-app:")
      or string.match(newurl, "^data:")
      or string.match(newurl, "^irc:")
      or string.match(newurl, "^%${")
    ) then
      check(urlparse.absolute(url, newurl))
    end
  end

  local function set_new_params(newurl, data)
    for param, value in pairs(data) do
      if value == nil then
        value = ""
      elseif type(value) == "string" then
        value = "=" .. value
      end
      if string.match(newurl, "[%?&]" .. param .. "[=&]") then
        newurl = string.gsub(newurl, "([%?&]" .. param .. ")=?[^%?&;]*", "%1" .. string.gsub(value, "%%", "%%%%"))
      else
        if string.match(newurl, "%?") then
          newurl = newurl .. "&"
        else
          newurl = newurl .. "?"
        end
        newurl = newurl .. param .. value
      end
    end
    return newurl
  end

  local function increment_param(newurl, param, default, step)
    local value = string.match(newurl, "[%?&]" .. param .. "=([0-9]+)")
    if value then
      value = tonumber(value)
      value = value + step
      return set_new_params(newurl, {[param]=tostring(value)})
    else
      if default ~= nil then
        default = tostring(default)
      end
      return set_new_params(newurl, {[param]=default})
    end
  end

  local function add_file_pattern(newurl, v, nodot)
    local no_protocol = string.match(newurl, "^https?://(.+)$")
    if string.match(no_protocol, "^www%..") then
      no_protocol = string.match(newurl, "^[^%.]+%.(.+)$")
    end
    no_protocol = string.gsub(no_protocol, "([^0-9a-zA-Z])", "%%%1")
    if not nodot then
      no_protocol = no_protocol .. "."
    end
    context["file_patterns"]["^https?://" .. no_protocol] = v
    context["file_patterns"]["^https?://www%." .. no_protocol] = v
    value = string.match(newurl, "^https?://([^/:]+)")
    context["file_servers"][newurl] = true
  end

  local function process_filerepoinfo(s)
    local json = cjson.decode(s)
    if not context["file_servers"] then
      context["file_servers"] = {}
      context["file_patterns"] = {}
    end
    for _, repo in pairs(json["query"]["repos"]) do
      local pattern_value = repo["descBaseUrl"] or true
      for _, key in pairs({"rootUrl", "url", "thumbUrl"}) do
        local value = repo[key]
        if value and string.len(value) > 0 then
          value = urlparse.absolute(url, value)
          add_file_pattern(value, pattern_value)
          value = value .. "x"
          while true do
            value = string.match(value, "^(https?://.+)/")
            if not value then
              break
            end
            for _, dir in pairs({
              --[["resources",
              "skins",
              "extensions",
              "static",]]
              "sc"
            }) do
              add_file_pattern(value .. "/" .. dir .. "/", pattern_val)
            end
          end
        end
      end
    end
  end

  local function extract_one(s, pattern)
    local result = nil
    for find in string.gmatch(s, pattern) do
      if result then
        error("Already found results.")
      end
      result = find
    end
    return result
  end

  local function sorted_pairs(t)
    local keys = {}
    for k, _ in pairs(t) do
      table.insert(keys, k)
    end
    table.sort(keys)
    local i = 0
    local sorted = function()
      i = i + 1
      if keys[i] == nil then
        return nil
      end
      return keys[i], t[keys[i]]
    end
    return sorted
  end

  local function make_param_string(params)
    local result = ""
    for k, v in sorted_pairs(params) do
      if string.len(result) > 0 then
        result = result .."&"
      end
      result = result .. url_escape(k) .. "=" .. url_escape(v)
    end
    return result
  end

  local function sort_modules(modules)
    local sorted = {}
    for module_name, module_data in pairs(modules) do
      local group = module_data["group"]
      local source = module_data["source"]
      if not sorted[source] then
        sorted[source] = {}
      end
      if not sorted[source][group] then
        sorted[source][group] = {["noskip"]={}}
      end
      local noskip_groups = {}
      for k, v in pairs(sorted[source][group]) do
        table.insert(noskip_groups, k)
      end
      for _, k in pairs(noskip_groups) do
        if false then --module_data["skip"] ~= -1 then
          local new = {}
          for k2, v2 in pairs(sorted[source][group][k]) do
            new[k2] = v2
          end
          sorted[source][group][k .. ",skip" .. module_name] = new
        end
        sorted[source][group][k][module_name] = module_data
      end
    end
    local result = {}
    for ksource, vsource in pairs(sorted) do
      result[ksource] = {}
      for kgroup, vgroup in pairs(vsource) do
        for kskip, vskip in pairs(vgroup) do
          result[ksource][tostring(kgroup) .. "," .. kskip] = vskip
        end
      end
    end
    return result
  end

  local function fnv132(s, length)
    local hash = 0x811C9DC5
    for c in string.gmatch(s, "(.)") do
      hash = bit32.bxor((
        hash
        + bit32.lshift(hash, 1)
        + bit32.lshift(hash, 4)
        + bit32.lshift(hash, 7)
        + bit32.lshift(hash, 8)
        + bit32.lshift(hash, 24)
      ), string.byte(c))
    end
    local result = ""
    while hash > 0 do
      result = result .. string.char(hash%256)
      hash = math.floor(hash/256)
    end
    result = basex("0123456789abcdefghijklmnopqrstuvwxyz"):encode(string.reverse(result))
    result = string.sub(result, 1, length)
    while #result < length do
      result = "0" .. result
    end
    return result
  end

  local function module_urls(modules)
    local urls = {}
    local sorted_modules = sort_modules(modules)
    local base_params_length = 
      string.len(make_param_string(context["req_base"]))
      + context["base_params_add"]
    local function add_url(modules, source_name)
      local params = {}
      for k, v in pairs(context["req_base"]) do
        params[k] = v
      end
      local joined_modules = {}
      local joined_modules_versions = {}
      local version_length = -1
      local version_is_timestamp = false
      local max_timestamp = 0
      local module_versions = {}
      local joined_versions_order1 = ""
      local joined_versions_order2 = ""
      for k, v in pairs(modules) do
        local current = k
        local current_version = ""
        table.sort(v)
        local i = 0
        for _, v2 in sorted_pairs(v) do
          local version = v2["module"]["version"]
          module_versions[v2["module"]["name"]] = version
          i = i + 1
          local separator = ""
          if i > 1 then
            separator = ","
          elseif string.len(k) > 0 then
            separator = "."
          end
          current = current .. separator .. v2["subname"]
          if string.match(tostring(version), "^1[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]$") then
            if string.len(current_version) > 0 then
              error("Found unexpected timestamp version.")
            end
            version_is_timestamp = true
            version = tonumber(version)
            if version > max_timestamp then
              max_timestamp = version
            end
          else
            if version_is_timestamp then
              error("Found unexpected non-timestamp version.")
            end
            local current_version_length = #version
            if version_length == -1 then
              version_length = current_version_length
            elseif version_length ~= current_version_length then
              error("Found different version string lengths.")
            end
            current_version = current_version .. version
          end
        end
        table.insert(joined_modules, current)
        joined_modules_versions[current] = current_version
      end
      table.sort(joined_modules)
      params["modules"] = ""
      for _, k in pairs(joined_modules) do
        if string.len(params["modules"]) > 0 then
          params["modules"] = params["modules"] .. "|"
        end
        params["modules"] = params["modules"] .. k
        joined_versions_order1 = joined_versions_order1 .. joined_modules_versions[k]
      end
      for k, v in sorted_pairs(module_versions) do
        joined_versions_order2 = joined_versions_order2 .. v
      end
      local source_path = urlparse.absolute(url, context["startup"]["all_sources"][source_name])
      local use_version_orders = nil
      if context["version_order"] == "url" then
        use_version_orders = {joined_versions_order1}
      elseif context["version_order"] == "alphabet" then
        use_version_orders = {joined_versions_order2}
      else
        use_version_orders = {joined_versions_order1, joined_versions_order2}
      end
      if version_is_timestamp then
        if max_timestamp == 0 then
          error("Max timestamp version not set.")
        end
        params["version"] = os.date("!%Y%m%dT%H%M%SZ", max_timestamp)
        urls[source_path  .. "?" .. make_param_string(params)] = true
      else
        for _, joined_versions in pairs(use_version_orders) do
          params["version"] = fnv132(joined_versions, version_length)
          urls[source_path  .. "?" .. make_param_string(params)] = true
        end
      end
    end
    for source_name, source_modules in pairs(sorted_modules) do
      for _, group_modules in pairs(source_modules) do
        local joined_modules = {}
        local current_length = 0
        for module_name, module_data in sorted_pairs(group_modules) do
          local a, b = string.match(module_name, "^(.-)%.?([^%.]+)$")
          local new_length = nil
          if joined_modules[a] then
            new_length = string.len(b) + 3
          else
            new_length = string.len(module_name) + 3
          end
          if context["startup"]["max_query_length"] > 0
            and current_length + base_params_length + new_length > context["startup"]["max_query_length"] then
            add_url(joined_modules, source_name)
            joined_modules = {}
            current_length = 0
          end
          if not joined_modules[a] then
            joined_modules[a] = {}
          end
          current_length = current_length + new_length
          joined_modules[a][b] = {
            ["subname"]=b,
            ["module"]=module_data
          }
        end
        add_url(joined_modules, source_name)
      end
    end
    return urls
  end

  local function get_modules(module_list, found_module_sets)
    for _, module_identifier in pairs(module_list) do
      local module_data = nil
      if type(module_identifier) == "string" then
        for _, module_data_temp in pairs(context["startup"]["all_modules"]) do
          if module_data_temp[1] == module_identifier then
            module_data = module_data_temp
            break
          end
        end
      elseif type(module_identifier) == "number" then
        module_data = context["startup"]["all_modules"][module_identifier+1]
      else
        error("Unknown type " .. type(module_identifier) .. " for " .. tostring(module_identifier) .. ".")
      end
      if not module_data then
        print("Warning module data for " .. module_identifier .. " not found.")
      else
        local new_sets = {}
        for _, found_modules in pairs(found_module_sets) do
          if not found_modules[module_data[1]] then
            for k, v in pairs(module_data) do
              if v == cjson.null then
                module_data[k] = nil
              end
            end
            if module_data[6] then
              local new = {}
              for k, v in pairs(found_modules) do
                new[k] = v
              end
              table.insert(new_sets, new)
            end
            found_modules[module_data[1]] = {
              ["name"] = module_data[1],
              ["version"] = module_data[2],
              ["dependencies"] = module_data[3] or {},
              ["group"] = module_data[4] or -1,
              ["source"] = module_data[5] or "local",
              ["skip"] = module_data[6] or -1
            }
            for _, new in pairs(get_modules(found_modules[module_data[1]]["dependencies"], {found_modules})) do
              table.insert(new_sets, new)
            end
          else
            table.insert(new_sets, found_modules)
          end
        end
        found_module_sets = new_sets
      end
    end
    return found_module_sets
  end

  local function get_module_sets_urls(loaded_module_sets)
    for _, loaded_modules in pairs(loaded_module_sets) do
      for newurl, _ in pairs(module_urls(loaded_modules)) do
        check(newurl)
      end
    end
  end

  if allowed(url)
    and status_code < 300 then
    html = read_file(file)
    html = string.gsub(html, "<!%-%-.-%-%->", "")
    if string.match(html, "<html>%s*<head>%s*<title>Index of [^<]+</title>%s*</head>%s*<body>%s*<h1>Index of ")
      and string.match(html, "<table>%s*<tr>%s*<th") then
      return urls
    end
    if string.match(url, "/api%.php%?")
      and cjson.decode(html)["error"] then
      return urls
    end
    maybe_replay(url, nil, html)
    if item_type == "page"
      and not string.match(url, "?") then
      local match = string.match(url, context["pattern"])
      if match and ids[normalize_wiki_string(match)] then
        local generator = string.match(html, "<meta name=\"generator\" content=\"([^\"]+)\"")
        if not generator then
          print("Could not find generator in HTML.")
        else
          local already_found = false
          if context["generator"] then
            already_found = true
            if context["generator"] ~= generator then
              error("Found conflicting generators.")
            end
          end
          context["generator"] = generator
          if not already_found then
            print("Found generator \"" .. generator .. "\".")
            if not string.match(generator, "[mM]edia[wW]iki") then
              error("Expected a mediawiki generator.")
            end
          end
        end
        if not string.match(html, "\"[^\"]*/load%.php[^\"]+modules=startup") then
          error("Could not find startup load.php script.")
        end
        check(context["api_url"] .. "?action=query&prop=info&titles=" .. context["page"] .. "&format=json")
        if string.match(context["page"], "_") then
          check(string.gsub(url, "_", " "))
        end
        local action_url = nil
        for newurl in string.gmatch(string.gsub(html, "&amp;", "&"), "\"([^\"]+[%?&]title=[^\"]+)\"") do
          if string.match(newurl, "\\") then
            newurl = cjson.decode("\"" .. newurl .. "\"")
          end
          newurl = urlparse.absolute(url, newurl)
print(newurl)
          local accept = true
          --[[for param in string.gmatch(newurl, "[%?&;]([0-9a-zA-Z]+)=") do
            if param ~= "action" and param ~= "title" and param ~= "feed" then
              accept = false
              break
            end
          end]]
          local title = string.match(newurl, "[%?&;]title=([^&;]+)")
print(newurl, title)
          if accept and title then
            newurl = set_new_params(string.match(newurl, "^([^%?]+)"), {["action"]="raw", ["title"]=title})
            if allowed(newurl) then
              if not action_url then
                action_url = newurl
              elseif newurl ~= action_url then
                error("Found different action URLs.")
              end
            end
          end
        end
        if not action_url then
          error("Could not find action URL.")
        end
        for _, action_value in pairs({"raw", "info", "history"}) do
          check(set_new_params(action_url, {["action"]=action_value}))
        end
        for srcset in string.gmatch(html, "srcset=\"([^\"]+)\"") do
          for part in string.gmatch(srcset, "([^%s]+)") do
            if not string.match(part, "^[0-9]+%.?[0-9]*x,")
              and not string.match(part, ",$") then
              check(urlparse.absolute(url, string.match(part, "^(.+) ")))
            end
          end
        end
      end
    end

    for _, pattern in pairs({
      "RLPAGEMODULES%s*=%s*(%[.-%]);",
      "mw%.loader%.load%((%[.-%])%)",
      "mw%.loader%.using%((%[.-%])"
    }) do
      for data in string.gmatch(html, pattern) do
        if not context["rlpagemodules"] then
          context["rlpagemodules"] = {}
        end
        data = string.gsub(data, "'", "\"")
        data = string.gsub(data, ",%]$", "%]")
        table.insert(context["rlpagemodules"], cjson.decode(data))
      end
    end

    for _, pattern in pairs({
      "mw%.loader%.load%(['\"](.-)['\"]%);",
      "mw%.loader%.using%(['\"](.-)['\"]"
    }) do
      for newurl in string.gmatch(html, pattern) do
        if string.match(newurl, "^/") then
          newurl = urlparse.absolute(url, newurl)
        end
        if string.match(newurl, "^https?://") then
          context["load_php_extra"][newurl] = true
          check(newurl)
        else
          if not context["rlpagemodules"] then
            context["rlpagemodules"] = {}
          end
          table.insert(context["rlpagemodules"], {newurl})
        end
      end
    end

    if string.match(url, "[%?&;]meta=filerepoinfo") then
      process_filerepoinfo(html)
    end

    local siteinfo_data = nil
    if string.match(url, "[%?&;]meta=siteinfo") then
      siteinfo_data = cjson.decode(html)["query"]["general"]
      if item_type == "wiki" then
        context["path"] = siteinfo_data["articlepath"]
        add_item_pattern(
          {
            ["api_url"] = context["api_url"],
            ["path"] = context["path"],
          },
          item_patterns
        )
        local server = siteinfo_data["server"]
        if not string.match(server, "/$") then
          server = server .. "/"
        end
        context["main_site"][string.match(server, "^https?://(.*)$")] = true
        check(server)
      end
    elseif context["startup"] and context["startup"]["config"] then
      siteinfo_data = context["startup"]["config"]
    end
    if siteinfo_data then
      local api_server = false
      local api_server_domain = string.match(context["api_url"], "^https?://([^/:]+)")
      context["site_servers"] = {}
      for _, k in pairs({
        "logo",
        "favicon"
      }) do
        if siteinfo_data[k] then
          local newurl = urlparse.absolute(url, siteinfo_data[k])
          context["to_add_file_patterns"][newurl] = {["pattern_value"]=true, ["nodot"]=true}
          context["to_check_urls"][newurl] = true
        end
      end
      for _, key in pairs({
        "wgServer",
        "wgMobileServer",
        "wgResourceBasePath",
        "wgStylePath",
        "wgLoadScript",
        "wgExtensionAssetsPath"
      }) do
        local value = siteinfo_data[key]
        if not value then
          value = siteinfo_data[string.lower(string.match(key, "^wg(.+)$"))]
        end
        if value then
          if key == "wgResourceBasePath" then
            value = value .. "/resources"
          end
          value = urlparse.absolute(url, value)
          if not string.match(key, "[sS]erver$") then
            context["to_add_file_patterns"][value] = {["pattern_value"]=true, ["nodot"]=false}
          end
          value = string.match(value, "^https?://([^/:]+)")
          if value == api_server_domain then
            api_server = true
          end
          context["site_servers"][value] = true
        end
      end
      if not api_server then
        error("Could not find API server domain.")
      end
      if item_type == "wiki" then
        for k1, k2 in pairs({
          ["wgServer"] = "wgArticlePath",
          ["server"] = "articlepath"
        }) do
          if siteinfo_data[k1] then
            context["path"] = string.match(urlparse.absolute(
              urlparse.absolute(url, siteinfo_data[k1]),
              siteinfo_data[k2]
            ), "^https?://[^/]+(/.*)$")
            break
          end
        end
      end
    end

    if string.match(url, "/load%.php.*[%?&]modules=startup") then
      local startup = {}
      if context["startup"] then
        error("Already initiated startup context before.")
      end
      startup["all_modules"] = cjson.decode(extract_one(html, "mw%.loader%.register%((%[.-%])%);"))
      local wiki_config = extract_one(html, "mw%.config%.set%(({.-})%);")
      if wiki_config then
        wiki_config = string.gsub(wiki_config, "(\":)(!1)([,%]}])", "%1\"false\"%3")
        wiki_config = string.gsub(wiki_config, "(\":)(!0)([,%]}])", "%1\"true\"%3")
        startup["config"] = cjson.decode(wiki_config)
      end
      local all_sources = extract_one(html, "mw%.loader%.addSource%(({.-})%);")
      if all_sources then
        context["base_params_add"] = tonumber(string.match(html, "makeQueryString%(currReqBase%)%.length%s*%+%s*([0-9]+)"))
        startup["all_sources"] = cjson.decode(all_sources)
      elseif startup["config"] and startup["config"]["wgLoadScript"] then
        startup["all_sources"] = {["local"]=startup["config"]["wgLoadScript"]}
      else
        error("Could not find sources information.")
      end
      local max_query_length = extract_one(html, "maxQueryLength%s*:%s*(%-?[0-9]+)")
      if max_query_length then
        max_query_length = tonumber(max_query_length)
      elseif startup["config"] and startup["config"]["wgResourceLoaderMaxQueryLength"] then
        max_query_length = tonumber(startup["config"]["wgResourceLoaderMaxQueryLength"])
      else
        error("Could not find max query length.")
      end
      if max_query_length == -1 then
        max_query_length = 1000000
      end
      startup["max_query_length"] = max_query_length
      local req_base = extract_one(html, "var reqBase%s*=%s*({.-});")
      if req_base then
        startup["req_base"] = cjson.decode(req_base)
        context["req_base"] = startup["req_base"]
      end
      local base_modules = extract_one(html, "baseModules%s*=%s*(%[.-%])")
      if base_modules then
        startup["base_modules"] = cjson.decode(base_modules)
      else
        startup["base_modules"] = {}
      end
      context["startup"] = startup
    end

    if string.match(url, "/load%.php") then
      for _, pattern in pairs({
        "\"([^\"%(]*/load%.php[^\"%(%)]*[%?&]modules=[^\"%)]+)\"",
        "%(([^\"%(]*/load%.php[^\"%(%)]*[%?&]modules=[^\"%)]+)%)"
      }) do
        for s in string.gmatch(html, pattern) do
          check(urlparse.absolute(url, s))
        end
      end
      local new_version_order = nil
      if string.match(html, "getCombinedVersion%(packed%.list%);") then
        new_version_order = "url"
      elseif string.match(html, "getCombinedVersion%(modules%);") then
        new_version_order = "alphabet"
      end
      if new_version_order then
        if context["version_order"] then
          error("Version order already set.")
        end
        context["version_order"] = new_version_order
      end
      if not context["req_base"] then
        local req_base = string.match(html, "reqBase%s*=%s*({.-})")
        if not req_base then
          req_base = string.match(html, "base%s*=%s*({.-})")
        end
        if req_base then
          local result = {}
          for k, v in string.gmatch(req_base, "'?([a-z]+)'?%s*:%s*([^%s,]+)") do
            v = string.match(v, "mw%.config%.get%(['\"]([^'\"]+)['\"]%)")
            if not v then
              error("Could not extract value for " .. req_base .. ".")
            end
            result[k] = context["startup"]["config"][v]
            if type(result[k]) == "boolean" then
              result[k] = tostring(result[k])
            end
          end
          context["req_base"] = result
          if context["base_params_add"] == nil then
            context["base_params_add"] = tonumber(string.match(html, "currReqBaseLength%s*%+%s*([0-9]+)"))
              or tonumber(string.match(html, "reqBaseLength%s*%+%s*([0-9]+)"))
          end
        end
      end
      for outer, inner in pairs({
        ["importArticle%(([^%)]+)%)"]="article:([\"'][^\"']+[\"'])",
        ["importArticles%(([^%)]+)%)"]="articles:(%[[^%]]+%])",
        ["^(.+)$"]="([\"'][a-z0-9:]+MediaWiki:[^\"']+[\"'])"
      }) do
        for data in string.gmatch(html, outer) do
          for articles in string.gmatch(data, inner) do
          --[[if not articles then
            error("No articles found in " .. data .. ".")
          end]]
          for article in string.gmatch(articles, "[\"']([^\"']+)[\"']") do
            if not string.match(article, "^[0-9a-z:]+:MediaWiki:") then
              error("Found unexpected dev dependency.")
            end
            for newurl, _ in pairs(module_urls({
              [article] = {
                ["name"] = article,
                ["version"] = "",
                ["dependencies"] = {},
                ["group"] = -1,
                ["source"] = "local",
                ["skip"] = -1
              }
            })) do
              check(newurl)
            end
          end
          end
        end
      end
    end

    if context["file_servers"] then
      for url, d in pairs(context["to_add_file_patterns"]) do
        add_file_pattern(url, d["pattern_value"], d["nodot"])
      end
      context["to_add_file_patterns"] = {}
    end

    if context["file_servers"] and context["site_servers"]
      and context["to_check_urls"] then
      for url, _ in pairs(context["to_check_urls"]) do
        check(url)
      end
      context["to_check_urls"] = {}
    end

    if item_type == "wiki" then
      if string.match(url, "api%.php")
        and string.match(url, "[%?&;]meta=siteinfo") then
        for _, list in pairs({
          "allcategories",
          "allimages",
          "allpages",
          "allredirects",
          "filearchive"
        }) do
          local base_url = string.match(url, "^([^%?]+)")
          if list == "filearchive" then
            force_check(base_url .. "?action=query&list=" .. list .. "&format=json")
          else
            force_check(base_url .. "?action=query&generator=" .. list .. "&prop=info&inprop=url&format=json")
          end
        end
        context["queued_pagination"] = true
      end
      for _, param_key in pairs({"list", "generator"}) do
        if string.match(url, "&" .. param_key .. "=") then
          local list_value = string.match(url, "&" .. param_key .. "=([a-z]+)")
          local json = cjson.decode(html)
          local query_key = "pages"
          if param_key == "list" then
            query_key = list_value
          end
          for _, data in pairs(json["query"][query_key]) do
            local title = data["title"] or data["missing"]
            if not title then
              error("Did not find a title in " .. cjson.encode(data) .. ".")
            end
            title = string.gsub(title, " ", "_")
            if list_value ~= "filearchive"
              and not data["fullurl"]
              and string.len(title) > 0 then
              discover_item(discovered_items, "page:" .. url_escape(context["api_url"]) .. ":" .. url_escape(context["path"]) .. ":" .. url_escape(title))
            end
          end
          local continue_data = json["continue"] or json["query-continue"]
          if continue_data then
            local continue_key = nil
            if string.match(list_value, "^all") then
              local a, b = string.match(list_value, "^(a)ll(.)")
              continue_key = "g" .. a .. b .. "continue"
            elseif list_value == "filearchive" then
              continue_key = "facontinue"
            end
            local newurl = nil
            if continue_data[continue_key] then
              newurl = set_new_params(url, {[continue_key]=url_escape(continue_data[continue_key])})
              force_check(newurl)
            elseif continue_data[list_value] then
              continue_key = string.gsub(continue_key, "continue$", "from")
              newurl = set_new_params(url, {[continue_key]=url_escape(continue_data[list_value][continue_key])})
            end
            if not newurl then
              error("Could not extract URL for item.")
            end
            force_check(newurl)
          end
        end
      end
    end

    if context["startup"]
      and context["rlpagemodules"]
      and context["req_base"]
      and context["base_params_add"]
      and context["api_url"]
      and context["path"] then
      for _, data in pairs(context["rlpagemodules"]) do
        local loaded_module_sets = {{}}
        for _, module_list in pairs({context["startup"]["base_modules"], data}) do
          loaded_module_sets = get_modules(module_list, loaded_module_sets)
        end
        get_module_sets_urls(loaded_module_sets)
      end
      context["rlpagemodules"] = nil
      if not context["requested_initial_base_modules"] 
        and get_count(context["startup"]["base_modules"]) > 0 then
        local all_initial = {cjson.decode(cjson.encode(context["startup"]["base_modules"]))}
        for _, module_name in pairs(context["startup"]["base_modules"]) do
          table.insert(all_initial, {module_name})
        end
        for _, module_list in pairs(all_initial) do
          local loaded_module_sets = {{}}
          loaded_module_sets = get_modules(module_list, loaded_module_sets)
          get_module_sets_urls(loaded_module_sets)
        end
        context["requested_initial_base_modules"] = true
      end
    end

    if not context["file_servers"] then
      check(context["api_url"] .. "?action=query&meta=filerepoinfo&format=json")
      check(context["api_url"] .. "?action=query&meta=siteinfo&format=json")
    end

    for newurl in string.gmatch(string.gsub(html, "&[qQ][uU][oO][tT];", '"'), '([^"]+)') do
      checknewurl(newurl)
    end
    for newurl in string.gmatch(string.gsub(html, "&#039;", "'"), "([^']+)") do
      checknewurl(newurl)
    end
    for newurl in string.gmatch(html, "[^%-]href='([^']+)'") do
      checknewshorturl(newurl)
    end
    for newurl in string.gmatch(html, '[^%-]href="([^"]+)"') do
      checknewshorturl(newurl)
    end
    for newurl in string.gmatch(html, "url%(([^%)]+)%)") do
      checknewurl(newurl)
    end
    html = string.gsub(html, "&gt;", ">")
    html = string.gsub(html, "&lt;", "<")
    for newurl in string.gmatch(html, ">%s*([^<%s]+)") do
      checknewurl(newurl)
    end
  end

  return urls
end

wget.callbacks.dedup_response = function(url, digest)
  if item_type == "file"
    and item_value == url then
    downloaded_files["file:" .. url .. ":" .. digest] = true
  end
end

wget.callbacks.write_to_warc = function(url, http_stat)
  status_code = http_stat["statcode"]
  set_item(url["url"])
  url_count = url_count + 1
  io.stdout:write(url_count .. "=" .. status_code .. " " .. url["url"] .. " \n")
  io.stdout:flush()
  logged_response = true
  if not item_name then
    error("No item name found.")
  end
  is_initial_url = false
  local newloc = nil
  if http_stat["newloc"] then
    newloc = urlparse.absolute(url["url"], http_stat["newloc"])
  end
  if http_stat["statcode"] == 302 then
    if string.match(newloc, "^(https?)") ~= context["protocol"] then
      newloc = context["protocol"] .. string.match(newloc, "^https?(://.+)$")
    end
    if not allowed(newloc, url["url"]) then
      retry_url = true
      return false
    end
  end
  local allowed_3xx = false
  if http_stat["statcode"] >= 300 and http_stat["statcode"] < 400 then
    if string.match(url["url"], "^https?(.-)/*$") == string.match(newloc, "^https?(.-)/*$")
      or (item_type == "wiki" and context["main_site"][string.match(url["url"], "^https?://(.*)$")])
      or string.match(url["url"], "/extensions/") then
      allowed_3xx = true
    end
    if item_type == "page" then
      local match = string.match(url["url"], context["pattern"])
      if match and ids[normalize_wiki_string(match)] then
        allowed_3xx = true
      end
    end
  end
  local allowed_403 = http_stat["statcode"]
    and string.match(url["url"], "/extensions.*/$")
  if http_stat["statcode"] ~= 200
    and http_stat["statcode"] ~= 302
    and (
      http_stat["statcode"] ~= 301
      or not allowed_3xx
    )
    and (
      http_stat["statcode"] ~= 403
      or not allowed_403
    )
    and http_stat["statcode"] ~= 404 then
    retry_url = true
    return false
  end
  if http_stat["len"] == 0
    and http_stat["statcode"] < 300 then
    retry_url = true
    return false
  end
  if abortgrab then
    print("Not writing to WARC.")
    return false
  end
  retry_url = false
  tries = 0
  return true
end

wget.callbacks.httploop_result = function(url, err, http_stat)
  status_code = http_stat["statcode"]

  if not logged_response then
    url_count = url_count + 1
    io.stdout:write(url_count .. "=" .. status_code .. " " .. url["url"] .. " \n")
    io.stdout:flush()
  end
  logged_response = false

  if killgrab then
    return wget.actions.ABORT
  end

  set_item(url["url"])
  if not item_name then
    error("No item name found.")
  end

  if abortgrab then
    abort_item()
    return wget.actions.EXIT
  end

  if status_code == 0 or retry_url then
    io.stdout:write("Server returned bad response. ")
    io.stdout:flush()
    tries = tries + 1
    local maxtries = 11
    if status_code == 401 or status_code == 403 then
      tries = maxtries + 1
    end
    if tries > maxtries then
      io.stdout:write(" Skipping.\n")
      io.stdout:flush()
      tries = 0
      abort_item()
      return wget.actions.EXIT
    end
    local sleep_time = math.random(
      math.floor(math.pow(2, tries-0.5)),
      math.floor(math.pow(2, tries))
    )
    io.stdout:write("Sleeping " .. sleep_time .. " seconds.\n")
    io.stdout:flush()
    os.execute("sleep " .. sleep_time)
    return wget.actions.CONTINUE
  else
    if status_code == 200 then
      if not seen_200[url["url"]] then
        seen_200[url["url"]] = 0
      end
      seen_200[url["url"]] = seen_200[url["url"]] + 1
    end
    downloaded[url["url"]] = true
  end

  if status_code >= 300 and status_code <= 399 then
    local newloc = urlparse.absolute(url["url"], http_stat["newloc"])
    if processed(newloc) or not allowed(newloc, url["url"]) then
      tries = 0
      return wget.actions.EXIT
    end
  end

  tries = 0

  return wget.actions.NOTHING
end

wget.callbacks.finish = function(start_time, end_time, wall_time, numurls, total_downloaded_bytes, total_download_time)
  local function submit_backfeed(items, key)
    local tries = 0
    local maxtries = 5
    while tries < maxtries do
      if killgrab then
        return false
      end
      local body, code, headers, status = http.request(
        "https://legacy-api.arpa.li/backfeed/legacy/" .. key,
        items .. "\0"
      )
      if code == 200 and body ~= nil and cjson.decode(body)["status_code"] == 200 then
        io.stdout:write(string.match(body, "^(.-)%s*$") .. "\n")
        io.stdout:flush()
        return nil
      end
      io.stdout:write("Failed to submit discovered URLs." .. tostring(code) .. tostring(body) .. "\n")
      io.stdout:flush()
      os.execute("sleep " .. math.floor(math.pow(2, tries)))
      tries = tries + 1
    end
    kill_grab()
    error()
  end

  local file = io.open(item_dir .. "/" .. warc_file_base .. "_bad-items.txt", "w")
  for url, _ in pairs(bad_items) do
    file:write(url .. "\n")
  end
  file:close()
  for key, data in pairs({
    --["wikis2-79zaeb7k5mje3t16"] = discovered_items,
    --["wikis2-files-anosh7h4d4vl1v6g"] = downloaded_files,
    --["urls-u0q7nycxw49u9dia"] = discovered_outlinks
  }) do
    print("queuing for", string.match(key, "^(.+)%-"))
    local items = nil
    local count = 0
    for item, _ in pairs(data) do
      --print("found item", item)
      if items == nil then
        items = item
      else
        items = items .. "\0" .. item
      end
      count = count + 1
      if count == 1000 then
        submit_backfeed(items, key)
        items = nil
        count = 0
      end
    end
    if items ~= nil then
      submit_backfeed(items, key)
    end
  end
end

check_finish = function()
  if not context["generator"]
    or get_count(context["to_check_urls"]) > 0
    or get_count(context["to_add_file_patterns"]) > 0
    or context["rlpagemodules"] then
    return false
  end
  if item_type == "wiki"
    and not context["queued_pagination"] then
    return false
  end
  return true
end

wget.callbacks.before_exit = function(exit_status, exit_status_string)
  check_finish()
  if killgrab then
    return wget.exits.IO_FAIL
  end
  if abortgrab then
    abort_item()
  end
  return exit_status
end


