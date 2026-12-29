-- 无调试信息时，只在条件里用到的赋值能内联，不应留下只包着另一个 `if` 的空 `if`。
-- unluac: expect-contains [[if a and b + 1 == 5 then]]
-- unluac: expect-contains [[if a and b(1, 2) then]]

hits = 0

function self_step(a, b)
    if a then
        b = b + 1
        if b == 5 then
            hits = hits + 1
        end
    end
end

function literal_locals(a, b)
    if a then
        local first = 1
        local second = 2
        if b(first, second) then
            hits = hits + 1
        end
    end
end

local function is_three(first, second)
    return first + second == 3
end

self_step(true, 4) self_step(true, 5) self_step(false, 4)
assert(hits == 1)
literal_locals(true, is_three) literal_locals(false, is_three)
assert(hits == 2)
print("stripped_condition_prefix_merge", hits)
