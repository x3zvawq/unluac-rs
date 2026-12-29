-- Luau 在实参之后才搬运接收者并查找方法，FASTCALL 也在实参之后才取 callee；能整体内联的仍须合并。
-- unluac: expect-contains [[if a and b:get(...) then]]
-- unluac: expect-contains [[if a and c:get(make(b), make(2)) then]]
-- unluac: expect-contains [[if a and math.max(make(b), 3) == 4 then]]
-- unluac: expect-count [[if a and ]] [[4]]

hits = 0
calls = 0
function make(value)
    calls = calls + 1
    return value
end
object = {}
function object:get(first, second, third)
    self.last = third
    return first and second
end

function open_vararg(a, b, ...) if a and b:get(...) then hits = hits + 1 end end
function one_effect(a, b, c) if a and c:get(make(b), make(2)) then hits = hits + 1 end end
function fast_call(a, b) if a and math.max(make(b), 3) == 4 then hits = hits + 1 end end

local shared = object
function upvalue_vararg(a, ...) if a and shared:get(...) then hits = hits + 1 end end

-- 被捕获的接收者可能被实参求值改写，Lift 会先落地实参，因此只能保留嵌套
function rebound_receiver(b)
    local receiver = object
    local function rebind(value)
        receiver = object
        return value
    end
    if b and receiver:get(rebind(1), make(b)) then
        hits = hits + 1
    end
    return receiver
end

-- 开放末位实参之前有不止一个需要保序的实参时，只能保留嵌套
function two_effects(a, b, c) if a and c:get(1, make(b), make(3)) then hits = hits + 1 end end

open_vararg(true, object, 1, 2) open_vararg(true, object, 1) open_vararg(false, object, 1, 2)
assert(hits == 1 and calls == 0)
one_effect(true, 1, object) one_effect(true, false, object) one_effect(false, 1, object)
assert(hits == 2 and calls == 4)
fast_call(true, 4) fast_call(true, 5) fast_call(false, 4)
assert(hits == 3 and calls == 6)
two_effects(true, 2, object)
assert(hits == 4 and calls == 8 and object.last == 3)
upvalue_vararg(true, 1, 2) upvalue_vararg(true, 1) upvalue_vararg(false, 1, 2)
assert(hits == 5)
assert(rebound_receiver(1) == object and hits == 6 and calls == 9)
print("luau_method_condition_prefix", hits, calls)
