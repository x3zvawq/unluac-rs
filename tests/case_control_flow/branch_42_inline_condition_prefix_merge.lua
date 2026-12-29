-- 前缀能按原求值顺序整体内联时，条件仍须合并为一个短路表达式，不能因保守而退回嵌套 `if`。
-- unluac: expect-contains [[if a and check(b) then]]
-- unluac: expect-contains [[if a and check(make(b)) then]]
-- unluac: expect-contains [[if a or check(make(b)) then]]
-- unluac: expect-contains [[if a and object:get(b) then]]
-- unluac: expect-contains [[if a and make(b) ~= 2 and "x" .. b == "x5" then]]
-- unluac: expect-contains [[if a and c:get(make(b)) then]]
-- unluac: expect-contains [[if a and make(b) > check(3) then]]
-- unluac: expect-not-contains [[if a then]]

hits = 0
function make(value) return value end
function check(value) return value end
object = {}
function object:get(value) return value end

function plain(a, b) if a and check(b) then hits = hits + 1 end end
function nested(a, b) if a and check(make(b)) then hits = hits + 1 end end
function either(a, b) if a or check(make(b)) then hits = hits + 1 end end
function method(a, b) if a and object:get(b) then hits = hits + 1 end end
function compare(a, b) if a and make(b) ~= 2 and "x" .. b == "x5" then hits = hits + 1 end end
function open_call(a, b, c) if a and c:get(make(b)) then hits = hits + 1 end end
function open_vararg(a, b, ...) if a and b:get(...) then hits = hits + 1 end end
function greater(a, b) if a and make(b) > check(3) then hits = hits + 1 end end

plain(true, true) plain(true, false) plain(false, true)
assert(hits == 1)
nested(true, true) nested(true, false) nested(false, true)
assert(hits == 2)
either(true, false) either(false, true) either(false, false)
assert(hits == 4)
method(true, true) method(true, false) method(false, true)
assert(hits == 5)
compare(true, 5) compare(true, 4) compare(true, 2) compare(false, 5)
assert(hits == 6)
open_call(true, true, object) open_call(true, false, object) open_call(false, true, object)
assert(hits == 7)
open_vararg(true, object, true) open_vararg(true, object, false) open_vararg(false, object, true)
assert(hits == 8)
greater(true, 4) greater(true, 3) greater(false, 4)
assert(hits == 9)
print("inline_condition_prefix_merge", hits)
