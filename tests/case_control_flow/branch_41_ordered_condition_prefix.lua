-- 条件块的前缀若不能按原求值顺序内联，就必须保留嵌套 `if`；合并进 `and`/`or` 会丢掉前缀语句及其副作用。
-- unluac: expect-not-contains [[goto ]]

local log = {}
local function trace(name, ...)
    log[#log + 1] = name
    return ...
end
local function flush()
    local text = table.concat(log, ",")
    log = {}
    return text
end

function make(value) return trace("make", value) end
function check(value) return trace("check", value) end
function pick(_, value) return trace("pick", value) end
local object = {}
function object:get(value) return trace("get", value) end
local fields = setmetatable({}, {
    __index = function(_, key) return trace("index", key) end,
    __newindex = function(_, key) trace("set " .. key) end,
})

-- and：先求 make，再读全局 check
local function ordered_and(flag, value)
    if flag then
        local made = make(value)
        if check(made) then
            return "yes"
        end
    end
    return "no"
end

-- or：两层提前返回，每层各有一个前缀
local function ordered_or(flag, value)
    if not flag then
        local first = make(value)
        if not check(first) then
            local second = make("second")
            if not check(second) then
                return "no"
            end
        end
    end
    return "yes"
end

-- 前缀值作为中间实参
local function middle_argument(flag, value)
    if flag then
        local made = make(value)
        if pick("first", made) then
            return "yes"
        end
    end
    return "no"
end

-- 比较的左侧在前缀之后才求值
local function compared(flag, value)
    if flag then
        local made = object:get(value)
        if fields.key ~= made then
            return "differs"
        end
    end
    return "same"
end

local function in_elseif(first, second, value)
    if first then
        return "first"
    elseif second then
        local made = make(value)
        if check(made) then
            return "second"
        end
    end
    return "none"
end

local function in_loop(limit)
    local index = 0
    while index < limit do
        index = index + 1
        if index > 1 then
            local made = make(index)
            if check(made) == 3 then
                return index
            end
        end
    end
    return 0
end

local function writes_between(flag, value)
    if flag then
        fields.slot = value
        if check(value) then
            return "yes"
        end
    end
    return "no"
end

-- 自更新调用：两次写入同一局部，两次都必须保留
local function self_update(flag, value)
    if flag then
        local current = make(check)
        current = current(value)
        if current then
            return "yes"
        end
    end
    return "no"
end

local function self_update_method(flag, value)
    if flag then
        local current = make(object)
        current = current:get(value)
        if current then
            return "yes"
        end
    end
    return "no"
end

-- 有调试信息时具名局部必须落地，即使求值顺序本可内联
local function named_local(flag, value)
    if flag then
        local made = make(value)
        if made then
            return "yes"
        end
    end
    return "no"
end

-- 待消费的值仍引用 value 旧值时改写 value
local function overwritten(flag, value)
    if flag then
        local before = make(value)
        value = check(3)
        if before == value then
            return "same"
        end
    end
    return "differs"
end

-- 被闭包捕获的局部，其读取不能越过随后的调用
local function captured(flag)
    local current = "old"
    local function change(value)
        current = "new"
        return trace("change", value)
    end
    if flag then
        local before = current
        if pick(change(1), before) == "old" then
            return "old"
        end
    end
    return "new"
end

-- 被搬运的调用结果仍有副作用，不能当作可移动的值；谓词由参数传入，读取它本身不阻止合并
local function swapped(flag, accept)
    if flag then
        local first = make(1)
        local second = check(2)
        if accept(second, first) then
            return "yes"
        end
    end
    return "no"
end

-- 先调用再读被捕获的局部，读取不能移到调用之前
local function captured_after(flag, accept)
    local current = 1
    local function change(value)
        current = 2
        return trace("change", value)
    end
    if flag then
        local changed = change(1)
        local after = current
        if accept(after, changed) then
            return "yes"
        end
    end
    return "no"
end

-- 待消费的只是 value 旧值的副本时改写 value
local function overwritten_copy(flag, value)
    if flag then
        local before = value
        value = value % 2
        if before == value then
            return "same"
        end
    end
    return "differs"
end

-- 嵌套超过内联上限时中间值必须落地
local function id(value) return value end
local function deep(flag, value)
    if flag and id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(id(value)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) then
        return "yes"
    end
    return "no"
end

assert(ordered_and(true, 1) == "yes" and flush() == "make,check")
assert(ordered_and(true, false) == "no" and flush() == "make,check")
assert(ordered_and(false, 1) == "no" and flush() == "")
assert(ordered_or(false, 1) == "yes" and flush() == "make,check")
assert(ordered_or(false, false) == "yes" and flush() == "make,check,make,check")
assert(ordered_or(true, 1) == "yes" and flush() == "")
assert(middle_argument(true, 1) == "yes" and flush() == "make,pick")
assert(compared(true, "key") == "same" and flush() == "get,index")
assert(compared(true, "other") == "differs" and flush() == "get,index")
assert(in_elseif(false, true, 1) == "second" and flush() == "make,check")
assert(in_loop(4) == 3 and flush() == "make,check,make,check")
assert(writes_between(true, 1) == "yes" and flush() == "set slot,check")
assert(self_update(true, 1) == "yes" and flush() == "make,check")
assert(self_update(true, false) == "no" and flush() == "make,check")
assert(self_update_method(true, 1) == "yes" and flush() == "make,get")
assert(named_local(true, 1) == "yes" and flush() == "make")
assert(named_local(true, false) == "no" and flush() == "make")
assert(overwritten(true, 3) == "same" and flush() == "make,check")
assert(overwritten(true, 1) == "differs" and flush() == "make,check")
assert(captured(true) == "old" and flush() == "change,pick")
local function accept(left, right) return left == 2 and right == 1 end
assert(swapped(true, accept) == "yes" and flush() == "make,check")
assert(captured_after(true, accept) == "yes" and flush() == "change")
assert(overwritten_copy(true, 1) == "same" and overwritten_copy(true, 3) == "differs")
assert(deep(true, 1) == "yes" and deep(true, false) == "no" and deep(false, 1) == "no")
print("ordered_condition_prefix", "ok")
