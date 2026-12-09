-- 谓词调用、接收者构造器、setmetatable 实例、标准库返回角色及 ipairs 索引命名；
-- 同时守住字段读取原大小写、清晰名词标准库名（math.min）与普通减法中性名边界。
-- unluac: expect-contains [[local isOpen =]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local has_buff =]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local canTake =]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local player = Player.new(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local widget = setmetatable(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local tbl = setmetatable(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local MAX_HP = Config.MAX_HP]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local length = string.len(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local str, count = string.gsub(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local min = math.min(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local ok, result = pcall(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[local count = select("#", ...)]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-contains [[for i, v in ipairs(]] [[@naming-mode=heuristic]] [[@debug=stripped]]
-- unluac: expect-not-contains [[local delta =]] [[@naming-mode=heuristic]] [[@debug=stripped]]

Config = { MAX_HP = 100 }
Player = {
    new = function(hp)
        return { hp = hp }
    end,
}
Widget = { kind = "widget" }
Widget.__index = Widget

function test_predicates(gate, unit)
    local a = gate:IsOpen()
    local b = unit:has_buff()
    local c = unit.CanTake()
    print(a, b, c)
    return a and b and c
end

function test_constructors()
    local p = Player.new(50)
    local w = setmetatable({}, Widget)
    local raw = setmetatable({}, { __mode = "k" })
    local cap = Config.MAX_HP
    print(p.hp, w.kind, type(raw), cap)
    return p.hp, w.kind, type(raw), cap
end

function test_stdlib(text, left, right)
    local n = string.len(text)
    local replaced, hits = string.gsub(text, "a", "b")
    local lo = math.min(left, right)
    local remain = left - right
    local ok, res = pcall(tonumber, "42")
    print(n, replaced, hits, lo, remain, ok, res)
    return n, replaced, hits, lo, remain, ok, res
end

function test_select(...)
    local total = select("#", ...)
    print(total)
    return total
end

function test_ipairs(items)
    local sum = 0
    for idx, val in ipairs(items) do
        sum = sum + idx * val
    end
    print(sum)
    return sum
end

local gate = {
    IsOpen = function()
        return true
    end,
}
local unit = {
    has_buff = function()
        return true
    end,
    CanTake = function()
        return true
    end,
}
assert(test_predicates(gate, unit) == true)
local hp, kind, raw_type, cap = test_constructors()
assert(hp == 50 and kind == "widget" and raw_type == "table" and cap == 100)
local n, replaced, hits, lo, remain, ok, res = test_stdlib("ababa", 9, 4)
assert(n == 5 and replaced == "bbbbb" and hits == 3 and lo == 4 and remain == 5 and ok and res == 42)
assert(test_select(10, 20, 30) == 3)
assert(test_ipairs({ 2, 5, 7 }) == 33)
