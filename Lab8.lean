/-
  COMP2067 Lab 8, Task 1

  Paste these two theorem declarations into the Lab 8 starter file, replacing
  the original declarations that contain `sorry`.

  These proofs use only the tactics permitted by the Lab 8 instructions.
  The starter environment must already define `bool`, `is_tt`, `bnot`,
  `bor`, and the `||` notation for `bor`.
-/

theorem not_thm : ∀ x : bool, ¬ (is_tt x) ↔ is_tt (bnot x) :=
begin
  assume x,
  cases x,
  { dsimp [is_tt, bnot],
    constructor,
    { assume h,
      exact h True.intro },
    { assume h,
      contradiction } },
  { dsimp [is_tt, bnot],
    constructor,
    { assume h,
      trivial },
    { assume h,
      assume hx,
      exact hx } }
end

theorem or_thm :
    ∀ x y : bool, is_tt x ∨ is_tt y ↔ is_tt (x || y) :=
begin
  assume x y,
  cases x,
  { cases y,
    { dsimp [is_tt, bor],
      constructor,
      { assume h,
        trivial },
      { assume h,
        left,
        trivial } },
    { dsimp [is_tt, bor],
      constructor,
      { assume h,
        trivial },
      { assume h,
        left,
        trivial } } },
  { cases y,
    { dsimp [is_tt, bor],
      constructor,
      { assume h,
        trivial },
      { assume h,
        right,
        trivial } },
    { dsimp [is_tt, bor],
      constructor,
      { assume h,
        cases h,
        { contradiction },
        { contradiction } },
      { assume h,
        contradiction } } }
end
