import Lean

theorem swapLeading (a b c : Nat) :
    a + (b + c) = b + (a + c) := by
  have step : a + b = b + a := Nat.add_comm a b
  rw [← Nat.add_assoc, step, Nat.add_assoc]
