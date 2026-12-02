-- Map Lean 4 Bool (false / true) to Prop
def is_tt : Bool → Prop
  | false => False
  | true  => True

-- Automated Lean 4 proof for not_thm
theorem not_thm : ∀ x : Bool, ¬ (is_tt x) ↔ is_tt (!x) := by
  intro x                      -- introduce x : Bool
  cases x <;> simp [is_tt]     -- split x into false/true and simplify both goals

-- Automated Lean 4 proof for or_thm
theorem or_thm : ∀ x y : Bool, is_tt x ∨ is_tt y ↔ is_tt (x || y) := by
  intro x y                    -- introduce x, y : Bool
  cases x <;> simp [is_tt]     -- split x into false/true and discharge both goals automatically