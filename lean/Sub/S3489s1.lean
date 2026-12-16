import Mathlib
import Audit.A3489
import Audit.A3489s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s1

theorem solution : Audit.A3489.claim_1 ↔ Audit.A3489s1.claim_1 := by
  have hCcorr : ∀ (N : ℕ) (sb : Fin N → Bool) (si : Fin N → ℤ) (k : ℕ) (hk : k < N),
      (∀ i : Fin N, Audit.A3489.spinVal (sb i) = si i) →
      Audit.A3489.corr sb k = Audit.A3489s1.C N si k hk := by
    intro N sb si k hk hb
    unfold Audit.A3489.corr Audit.A3489s1.C
    apply Finset.sum_congr rfl
    intro i _
    simp only [hb]
  constructor
  · intro hA N hN si hs k hk
    let sb : Fin N → Bool := fun i => decide (si i = 1)
    have hb : ∀ i : Fin N, Audit.A3489.spinVal (sb i) = si i := by
      intro i
      rcases hs i with h | h <;> simp [sb, Audit.A3489.spinVal, h]
    have h := hA N sb k hN hk
    rw [hCcorr N sb si k hk hb] at h
    unfold Audit.A3489.bk at h
    have h2 : (((N - k) % 2 : ℕ) : ℤ) ≤ ((Audit.A3489s1.C N si k hk).natAbs : ℤ) := by
      simpa using h
    exact_mod_cast h2
  · intro hs N sb k hN hk
    let si : Fin N → ℤ := fun i => Audit.A3489.spinVal (sb i)
    have hb : ∀ i : Fin N, Audit.A3489.spinVal (sb i) = si i := fun i => rfl
    have hsi : ∀ i : Fin N, si i = 1 ∨ si i = -1 := by
      intro i
      cases h : sb i <;> simp [si, Audit.A3489.spinVal, h]
    have h := hs N hN si hsi k hk
    rw [← hCcorr N sb si k hk hb] at h
    unfold Audit.A3489.bk
    have h2 : (((N - k) % 2 : ℕ) : ℤ) ≤ ((Audit.A3489.corr sb k).natAbs : ℤ) := by
      exact_mod_cast h
    simpa using h2

end Sub.S3489s1
