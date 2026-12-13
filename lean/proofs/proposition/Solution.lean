import Target
import Mathlib.Data.Nat.Prime.Basic

private theorem prime_mod_nonzero {q p : ℕ} (hq : q.Prime) (hp : 1 < p)
    (hpq : p < q) : q % p ≠ 0 := by
  intro hmod
  have hdiv : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
  have heq : q = p := (hq.dvd_iff_eq (by omega : p ≠ 1)).mp hdiv
  omega

private theorem width_mod_two (n k : ℕ) (hkn : k < n)
    (h₁ : (n - 1) % 2 ≠ 0) (h₂ : (n - k) % 2 ≠ 0) : k % 2 = 1 := by
  omega

private theorem width_mod_three (n k : ℕ) (hkn : k < n)
    (h₁ : (n - 1) % 3 ≠ 0) (h₂ : (n + 1) % 3 ≠ 0)
    (h₃ : (n - k) % 3 ≠ 0) : k % 3 = 1 ∨ k % 3 = 2 := by
  omega

private theorem width_mod_five (k n₁ n₂ : ℕ) (hk : 5 ≤ k) (hlarge : k + 5 < n₁)
    (hdiag : n₂ = n₁ + k + 1 ∨ n₂ + 1 = n₁ + k)
    (h₁ : (n₁ - 1) % 5 ≠ 0) (h₂ : (n₁ + 1) % 5 ≠ 0)
    (h₃ : (n₁ - k) % 5 ≠ 0) (h₄ : (n₂ - 1) % 5 ≠ 0)
    (h₅ : (n₂ + 1) % 5 ≠ 0) (h₆ : (n₂ + k) % 5 ≠ 0) :
    k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4 := by
  by_contra hbad
  have hkbad : k % 5 = 2 ∨ k % 5 = 3 := by omega
  have hn : n₁ % 5 = 0 ∨ n₁ % 5 = 1 ∨ n₁ % 5 = 2 ∨
      n₁ % 5 = 3 ∨ n₁ % 5 = 4 := by omega
  rcases hdiag with hdiag | hdiag
  · have h₄' : (n₁ + k) % 5 ≠ 0 := by
      have heq : n₂ - 1 = n₁ + k := by omega
      simpa only [heq] using h₄
    have h₅' : (n₁ + k + 2) % 5 ≠ 0 := by
      have heq : n₂ + 1 = n₁ + k + 2 := by omega
      simpa only [heq] using h₅
    have h₆' : (n₁ + 2 * k + 1) % 5 ≠ 0 := by
      have heq : n₂ + k = n₁ + 2 * k + 1 := by omega
      simpa only [heq] using h₆
    clear hdiag h₄ h₅ h₆ n₂
    rcases hkbad with hkbad | hkbad <;>
      rcases hn with hn | hn | hn | hn | hn <;> omega
  · have h₄' : (n₁ + k - 2) % 5 ≠ 0 := by
      have heq : n₂ - 1 = n₁ + k - 2 := by omega
      simpa only [heq] using h₄
    have h₅' : (n₁ + k) % 5 ≠ 0 := by
      have heq : n₂ + 1 = n₁ + k := by omega
      simpa only [heq] using h₅
    have h₆' : (n₁ + 2 * k - 1) % 5 ≠ 0 := by
      have heq : n₂ + k = n₁ + 2 * k - 1 := by omega
      simpa only [heq] using h₆
    clear hdiag h₄ h₅ h₆ n₂
    rcases hkbad with hkbad | hkbad <;>
      rcases hn with hn | hn | hn | hn | hn <;> omega

private theorem width_mod_thirty (k : ℕ) (h₂ : k % 2 = 1)
    (h₃ : k % 3 = 1 ∨ k % 3 = 2)
    (h₅ : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4) :
    k % 30 = 1 ∨ k % 30 = 5 ∨ k % 30 = 11 ∨
      k % 30 = 19 ∨ k % 30 = 25 ∨ k % 30 = 29 := by
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro k n₁ n₂ hk hlarge heye
  rcases heye with ⟨hkn, hdiag, hp₁, hp₂, hp₃, _, hp₅, hp₆, _, hp₈⟩
  have hn₂ : k + 5 < n₂ := by rcases hdiag with h | h <;> omega
  have h₂ : k % 2 = 1 := width_mod_two n₁ k hkn
    (prime_mod_nonzero (p := 2) hp₁ (by omega) (by omega))
    (prime_mod_nonzero (p := 2) hp₃ (by omega) (by omega))
  have h₃ : k % 3 = 1 ∨ k % 3 = 2 := width_mod_three n₁ k hkn
    (prime_mod_nonzero (p := 3) hp₁ (by omega) (by omega))
    (prime_mod_nonzero (p := 3) hp₂ (by omega) (by omega))
    (prime_mod_nonzero (p := 3) hp₃ (by omega) (by omega))
  have h₅ : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 4 :=
    width_mod_five k n₁ n₂ hk hlarge hdiag
      (prime_mod_nonzero (p := 5) hp₁ (by omega) (by omega))
      (prime_mod_nonzero (p := 5) hp₂ (by omega) (by omega))
      (prime_mod_nonzero (p := 5) hp₃ (by omega) (by omega))
      (prime_mod_nonzero (p := 5) hp₅ (by omega) (by omega))
      (prime_mod_nonzero (p := 5) hp₆ (by omega) (by omega))
      (prime_mod_nonzero (p := 5) hp₈ (by omega) (by omega))
  exact width_mod_thirty k h₂ h₃ h₅
