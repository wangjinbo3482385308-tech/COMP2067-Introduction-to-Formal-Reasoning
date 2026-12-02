-- Task 2B: Formal verification of an atomic ledger transfer

-- Define a two-account ledger state.
structure Ledger where
  sender : Int
  receiver : Int
  deriving Repr, DecidableEq

-- A ledger is valid exactly when neither account has a negative balance.
def isValid (s : Ledger) : Prop :=
  s.sender ≥ 0 ∧ s.receiver ≥ 0

-- Perform either an atomic transfer or a rollback.
def atomicTransfer (s : Ledger) (amount : Int) : Ledger :=
  if amount ≥ 0 ∧ s.sender ≥ amount then
    { sender := s.sender - amount, receiver := s.receiver + amount }
  else
    s

-- Conservation of funds: a transfer never changes the combined balance.
theorem conservation_of_funds (s : Ledger) (amount : Int) :
    (atomicTransfer s amount).sender + (atomicTransfer s amount).receiver =
      s.sender + s.receiver := by
  -- Split on whether the transfer guard succeeds.
  by_cases h_guard : amount ≥ 0 ∧ s.sender ≥ amount
  · -- Committed transfer: unfold the update and solve with linear arithmetic.
    rw [atomicTransfer, ite_eq_left h_guard]
    change s.sender - amount + (s.receiver + amount) =
      s.sender + s.receiver
    omega
  · -- Rejected transfer: the state is unchanged, so both sides are equal.
    rw [atomicTransfer, ite_eq_right h_guard]

-- No underflow: validity is preserved on both the commit and rollback paths.
theorem no_underflow_invariant (s : Ledger) (amount : Int)
    (h_valid : isValid s) :
    isValid (atomicTransfer s amount) := by
  -- Expand the validity predicate in the hypothesis and the goal.
  unfold isValid at h_valid ⊢
  -- Split on whether the transfer guard succeeds.
  by_cases h_guard : amount ≥ 0 ∧ s.sender ≥ amount
  · -- Committed transfer: prove non-negativity of both updated balances.
    rw [atomicTransfer, ite_eq_left h_guard]
    change s.sender - amount ≥ 0 ∧ s.receiver + amount ≥ 0
    constructor
    · -- The sender retains enough funds to pay the transfer amount.
      omega
    · -- The receiver's balance cannot decrease.
      omega
  · -- Rejected transfer: the original state, known valid, is returned.
    rw [atomicTransfer, ite_eq_right h_guard]
    exact h_valid
