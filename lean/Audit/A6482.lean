import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6482

noncomputable def graphRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact sSup {x : ℝ | ∃ z : ℂ, (G.adjMatrix ℂ).charpoly.IsRoot z ∧ x = ‖z‖}

def splitGraph (n q : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < q ∨ j.val < q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def radiusSum {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  graphRadius G + graphRadius Gᶜ

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
    (radiusSum G ≤ radiusSum (splitGraph n (n / 3)) ∧
     radiusSum G ≤ radiusSum (splitGraph n (n / 3))ᶜ) ∧
    (n % 3 = 2 →
     radiusSum G ≤ radiusSum (splitGraph n ((n + 2) / 3)) ∧
     radiusSum G ≤ radiusSum (splitGraph n ((n + 2) / 3))ᶜ)

def claim_2 : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    StrictMonoOn (fun E : ℝ => Real.sqrt E + Real.sqrt (C - E)) (Set.Icc 0 (C / 2)) ∧
    IsGreatest ((fun E : ℝ => Real.sqrt E + Real.sqrt (C - E)) '' Set.Icc 0 (C / 2))
      (Real.sqrt (C / 2) + Real.sqrt (C - C / 2))

theorem prove_claim_2 : claim_2 := by
  intro C hC
  have hm : StrictMonoOn (fun E : ℝ => Real.sqrt E + Real.sqrt (C - E))
      (Set.Icc 0 (C / 2)) := by
    intro x hx y hy hxy
    have hx' := hx.1
    have hy' := hy.2
    have hprod : x * (C - x) < y * (C - y) := by
      nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < C - x - y by linarith)]
    have hs := Real.sqrt_lt_sqrt (mul_nonneg hx' (by linarith)) hprod
    rw [Real.sqrt_mul hx', Real.sqrt_mul hy.1] at hs
    have hsq := Real.sq_sqrt hx'
    have ht := Real.sq_sqrt hy.1
    have hu := Real.sq_sqrt (show 0 ≤ C - x by linarith)
    have hv := Real.sq_sqrt (show 0 ≤ C - y by linarith)
    by_contra! h
    have hh := mul_self_le_mul_self (add_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg _)) h
    nlinarith
  have hmid : C / 2 ∈ Set.Icc 0 (C / 2) := ⟨by linarith, le_rfl⟩
  exact ⟨hm, ⟨C / 2, hmid, rfl⟩, fun _ ⟨x, hx, he⟩ => he ▸ hm.monotoneOn hx hmid hx.2⟩

end Audit.A6482
