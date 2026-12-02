def is_tt : bool → Prop
| ff := false
| tt := true

/- Task 1 -/

theorem not_thm : ∀ x : bool, ¬ (is_tt x) ↔ is_tt (bnot x) :=
begin
  assume x,                    -- introduce x : bool
  cases x,                     -- split into x = ff and x = tt
  { -- Case x = ff
    dsimp [is_tt, bnot],       -- simplify goal to ¬ false ↔ true
    constructor,               -- split ↔ into two implications
    { assume h,                -- assume h : ¬ false; goal becomes true
      trivial },               -- prove true
    { assume h hf,             -- assume h : true, hf : false; goal is false
      cases hf } },            -- derive contradiction from hf : false
  { -- Case x = tt
    dsimp [is_tt, bnot],       -- simplify goal to ¬ true ↔ false
    constructor,               -- split ↔ into two implications
    { assume h,                -- assume h : ¬ true; goal becomes false
      apply h,                 -- reduce goal false to true using h : true → false
      trivial },               -- prove true
    { assume h,                -- assume h : false; goal becomes ¬ true
      cases h } },             -- derive contradiction from h : false
end

theorem or_thm : ∀ x y : bool, is_tt x ∨ is_tt y ↔ is_tt (x || y) :=
begin
  assume x y,                  -- introduce x, y : bool
  cases x,                     -- split into x = ff and x = tt
  { -- Case x = ff
    dsimp [is_tt, bor],        -- simplify goal to (false ∨ is_tt y) ↔ is_tt y
    constructor,               -- split ↔ into two implications
    { assume h,                -- assume h : false ∨ is_tt y; goal is is_tt y
      cases h,                 -- split disjunction h into two branches
      { cases h },             -- derive contradiction from h : false
      { exact h } },           -- close goal using h : is_tt y
    { assume h,                -- assume h : is_tt y; goal is false ∨ is_tt y
      right,                   -- choose right disjunct (is_tt y)
      exact h } },             -- close goal using h
  { -- Case x = tt
    dsimp [is_tt, bor],        -- simplify goal to (true ∨ is_tt y) ↔ true
    constructor,               -- split ↔ into two implications
    { assume h,                -- assume h : true ∨ is_tt y; goal is true
      trivial },               -- prove true
    { assume h,                -- assume h : true; goal is true ∨ is_tt y
      left,                    -- choose left disjunct (true)
      trivial } },             -- prove true
end