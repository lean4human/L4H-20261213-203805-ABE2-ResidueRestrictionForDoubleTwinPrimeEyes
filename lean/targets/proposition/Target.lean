import Mathlib.Data.Nat.Prime.Defs

def strictDoubleTwinPrimeEye (k n₁ n₂ : ℕ) : Prop :=
  k < n₁ ∧ (n₂ = n₁ + k + 1 ∨ n₂ + 1 = n₁ + k) ∧
    Nat.Prime (n₁ - 1) ∧ Nat.Prime (n₁ + 1) ∧ Nat.Prime (n₁ - k) ∧
    Nat.Prime (n₁ + k) ∧ Nat.Prime (n₂ - 1) ∧ Nat.Prime (n₂ + 1) ∧
    Nat.Prime (n₂ - k) ∧ Nat.Prime (n₂ + k)

def wishpool_target_prop : Prop :=
  ∀ k n₁ n₂ : ℕ, 5 ≤ k → k + 5 < n₁ →
    strictDoubleTwinPrimeEye k n₁ n₂ →
      k % 30 = 1 ∨ k % 30 = 5 ∨ k % 30 = 11 ∨ k % 30 = 19 ∨ k % 30 = 25 ∨ k % 30 = 29
