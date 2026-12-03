-- Task 2B: Formal verification of an atomic ledger transfer

structure Ledger where            -- Two-account ledger state
  sender : Int                    -- Sender balance (integer)
  receiver : Int                  -- Receiver balance (integer)
  deriving Repr, DecidableEq      -- Enable printing and decidable equality

def isValid (s : Ledger) : Prop := -- Validity predicate for a ledger state
  s.sender ≥ 0 ∧ s.receiver ≥ 0   -- Both account balances are non-negative

def atomicTransfer (s : Ledger) (amount : Int) : Ledger := -- Atomic transfer / rollback
  if amount ≥ 0 ∧ s.sender ≥ amount then -- Guard: non-negative amount & enough funds
    { sender := s.sender - amount,       -- Commit: debit amount from sender
      receiver := s.receiver + amount }  -- Commit: credit same amount to receiver
  else                                   -- Guard fails: reject transfer
    s                                    -- Rollback: return state unchanged

-- Invariant 1: total balance is conserved on both commit and rollback
theorem conservation_of_funds (s : Ledger) (amount : Int) :
    (atomicTransfer s amount).sender + (atomicTransfer s amount).receiver =
      s.sender + s.receiver := by        -- Goal: post-transfer sum equals initial sum
  by_cases h_guard : amount ≥ 0 ∧ s.sender ≥ amount -- Split on transfer guard
  · -- Commit branch (h_guard holds)
    rw [atomicTransfer, ite_eq_left h_guard] -- Unfold def; take commit branch
    change s.sender - amount + (s.receiver + amount) = -- Project updated fields
      s.sender + s.receiver              -- Reduced arithmetic equality goal
    omega                                -- Close linear integer identity
  · -- Rollback branch (¬ h_guard holds)
    rw [atomicTransfer, ite_eq_right h_guard] -- Unfold to s; rfl closes goal

-- Invariant 2: non-negative balances are preserved (no underflow)
theorem no_underflow_invariant (s : Ledger) (amount : Int)
    (h_valid : isValid s) :              -- Hypothesis: initial ledger is valid
    isValid (atomicTransfer s amount) := by -- Goal: output ledger stays valid
  unfold isValid at h_valid ⊢            -- Expand isValid in hypothesis and goal
  by_cases h_guard : amount ≥ 0 ∧ s.sender ≥ amount -- Split on transfer guard
  · -- Commit branch (h_guard holds)
    rw [atomicTransfer, ite_eq_left h_guard] -- Unfold def; take commit branch
    change s.sender - amount ≥ 0 ∧ s.receiver + amount ≥ 0 -- Project fields
    constructor                          -- Split conjunction into two subgoals
    · omega                              -- Sender ≥ 0 (from s.sender ≥ amount)
    · omega                              -- Receiver ≥ 0 (from receiver, amount ≥ 0)
  · -- Rollback branch (¬ h_guard holds)
    rw [atomicTransfer, ite_eq_right h_guard] -- Unfold def; take rollback s
    exact h_valid                        -- Close goal with initial validity
