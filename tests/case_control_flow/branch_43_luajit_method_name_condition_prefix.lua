-- LuaJIT 允许非 ASCII 标识符，但反编译结果写成 `obj["名"](obj)`，接收者要读两次，因此须先落地而不能并入短路条件。

local calls = 0
local object = {}
function object:取(value)
    return value
end
function make()
    calls = calls + 1
    return object
end

local function first(flag, value)
    if flag and make():取(value) then
        return "yes"
    end
    return "no"
end

assert(first(true, 1) == "yes" and calls == 1)
assert(first(true, false) == "no" and calls == 2)
assert(first(false, 1) == "no" and calls == 2)
print("luajit_method_name_condition_prefix", calls)
