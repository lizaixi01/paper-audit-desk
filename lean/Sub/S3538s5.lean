import Mathlib
import Audit.A3538
import Audit.A3538s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s5

theorem solution : Audit.A3538.claim_5 ↔ Audit.A3538s5.claim_1 := by
  have hL : ∀ m : ℕ, 1 ≤ m → Audit.A3538s5.L m = (Audit.A3538.decLen m : ℤ) := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    simp [Audit.A3538s5.L, Audit.A3538.decLen, hm0]
  constructor
  · intro hA k f hf
    by_cases hk : k = 0
    · subst hk
      simp [Audit.A3538s5.L]
    · have hk1 : 1 ≤ k := by omega
      set g : ULift (Fin k) → ℕ := fun x => f x.down.val with hgdef
      have hNat := hA (ULift (Fin k)) Finset.univ g (by simp [hk1]) (by
        intro x _
        exact hf x.down.val x.down.isLt)
      have hcard : (Finset.univ : Finset (ULift (Fin k))).card = k := by simp
      rw [hcard] at hNat
      have hProd : (∏ i ∈ (Finset.univ : Finset (ULift (Fin k))), g i) =
          ∏ i ∈ Finset.range k, f i := by
        calc
          (∏ i ∈ (Finset.univ : Finset (ULift (Fin k))), g i) =
              ∏ i : Fin k, f i.val :=
            Fintype.prod_equiv Equiv.ulift (fun x => g x) (fun i => f i.val) (fun x => rfl)
          _ = ∏ i ∈ Finset.range k, f i := Fin.prod_univ_eq_prod_range f k
      have hSumDec : (∑ i ∈ (Finset.univ : Finset (ULift (Fin k))), Audit.A3538.decLen (g i)) =
          ∑ i ∈ Finset.range k, Audit.A3538.decLen (f i) := by
        calc
          (∑ i ∈ (Finset.univ : Finset (ULift (Fin k))), Audit.A3538.decLen (g i)) =
              ∑ i : Fin k, Audit.A3538.decLen (f i.val) :=
            Fintype.sum_equiv Equiv.ulift (fun x => Audit.A3538.decLen (g x))
              (fun i => Audit.A3538.decLen (f i.val)) (fun x => rfl)
          _ = ∑ i ∈ Finset.range k, Audit.A3538.decLen (f i) :=
            Fin.sum_univ_eq_sum_range (fun i => Audit.A3538.decLen (f i)) k
      rw [hProd, hSumDec] at hNat
      have hprod1 : 1 ≤ ∏ i ∈ Finset.range k, f i := by
        apply Finset.one_le_prod'
        intro i hi
        rw [Finset.mem_range] at hi
        exact hf i hi
      have hsum : (∑ i ∈ Finset.range k, Audit.A3538s5.L (f i)) =
          ((∑ i ∈ Finset.range k, Audit.A3538.decLen (f i) : ℕ) : ℤ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact hL (f i) (hf i hi)
      rw [hL _ hprod1, hsum]
      omega
  · intro hB ι s n hcard hnpos
    set f : ℕ → ℕ := fun j => if hj : j < s.card then n ((s.equivFin.symm ⟨j, hj⟩).1) else 1 with hfdef
    have hf : ∀ i, i < s.card → f i ≥ 1 := by
      intro i hi
      rw [hfdef]
      simp only [dif_pos hi]
      exact hnpos _ (s.equivFin.symm ⟨i, hi⟩).2
    have h := hB s.card f hf
    have huniv : (Finset.univ : Finset s) = s.attach := by
      ext x
      simp
    have hProd : (∏ i ∈ Finset.range s.card, f i) = ∏ i ∈ s, n i := by
      calc
        (∏ i ∈ Finset.range s.card, f i) = ∏ j : Fin s.card, f j.val :=
          (Fin.prod_univ_eq_prod_range f s.card).symm
        _ = ∏ x : s, n x.val := by
          apply Fintype.prod_equiv s.equivFin.symm
          intro j
          rw [hfdef]
          simp [dif_pos j.2]
        _ = ∏ i ∈ s, n i := by
          rw [huniv]
          exact Finset.prod_attach s n
    have hSumDec : (∑ i ∈ Finset.range s.card, Audit.A3538.decLen (f i)) =
        ∑ i ∈ s, Audit.A3538.decLen (n i) := by
      calc
        (∑ i ∈ Finset.range s.card, Audit.A3538.decLen (f i)) =
            ∑ j : Fin s.card, Audit.A3538.decLen (f j.val) :=
          (Fin.sum_univ_eq_sum_range (fun i => Audit.A3538.decLen (f i)) s.card).symm
        _ = ∑ x : s, Audit.A3538.decLen (n x.val) := by
          apply Fintype.sum_equiv s.equivFin.symm
          intro j
          rw [hfdef]
          simp [dif_pos j.2]
        _ = ∑ i ∈ s, Audit.A3538.decLen (n i) := by
          rw [huniv]
          exact Finset.sum_attach s (fun i => Audit.A3538.decLen (n i))
    have hprodPos : 1 ≤ ∏ i ∈ s, n i := by
      apply Finset.one_le_prod'
      exact hnpos
    have hLprod : Audit.A3538s5.L (∏ i ∈ Finset.range s.card, f i) =
        (Audit.A3538.decLen (∏ i ∈ s, n i) : ℤ) := by
      rw [hProd]
      exact hL _ hprodPos
    have hsum : (∑ i ∈ Finset.range s.card, Audit.A3538s5.L (f i)) =
        ((∑ i ∈ s, Audit.A3538.decLen (n i) : ℕ) : ℤ) := by
      have h1 : (∑ i ∈ Finset.range s.card, Audit.A3538s5.L (f i)) =
          ((∑ i ∈ Finset.range s.card, Audit.A3538.decLen (f i) : ℕ) : ℤ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact hL (f i) (hf i hi)
      rw [h1, hSumDec]
    rw [hLprod, hsum] at h
    omega

end Sub.S3538s5
