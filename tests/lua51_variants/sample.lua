-- 覆盖 Lua 5.1 全部 38 个 opcode，以及 int32 边界内外的数字常量。
local limits = { 0, 7, -5, 2147483647, -2147483647, 4294967296, 0.5 }

local function scale(factor, offset)
    local calls = 0
    return function(value)
        calls = calls + 1
        if value == nil or value < -1000 then
            return nil, calls
        end
        return value * factor + offset, calls
    end
end

local function describe(...)
    local first, second
    local count = select("#", ...)
    if count >= 2 then
        first, second = ...
    end
    local label = first or "none"
    return tostring(label), second == nil, count
end

local function forward(...)
    return describe(...)
end

local step = scale(3, -40)
local total = 0
for index, value in ipairs(limits) do
    local scaled, calls = step(value)
    if scaled and index ~= 5 then
        total = total + scaled / 2 - calls % 4
    end
end
for index = 10, 1, -3 do
    total = total + index ^ 2
end

local getters = {}
for index = 1, 2 do
    do
        local captured = index * 10
        getters[index] = function()
            return captured
        end
    end
    total = -total
end

result = ("%d"):rep(2):format(getters[1](), getters[2]())
print(#limits, total, not total, "calls: " .. select(2, step(1)), result)
print(describe())
print(forward("a", 2147483648))
