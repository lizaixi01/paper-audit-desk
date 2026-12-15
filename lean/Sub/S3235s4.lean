import Mathlib
import Audit.A3235
import Audit.A3235s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s4

theorem solution : Audit.A3235.claim_4 ↔ Audit.A3235s4.claim_1 := by
  constructor
  · intro hA m n hm hn x hx μ hμ ν hν τ hτ hsum1 hsum2
    haveI : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
    haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    have hpos : Audit.A3235.positiveGrid μ := hμ
    have h := hA m n μ hpos x hx
    unfold Audit.A3235.rowMass Audit.A3235.colMass Audit.A3235.allTerms Audit.A3235.bh at h
    show (∑ i : Fin m, 1 / (Real.exp (x / ν i) - 1)) + (∑ j : Fin n, 1 / (Real.exp (x / τ j) - 1)) > 2 * ∑ i : Fin m, ∑ j : Fin n, 1 / (Real.exp (x / μ i j) - 1)
    simp_rw [hν, hτ]
    exact h
  · intro hB m n hm hn L hL x hx
    have hmpos : 0 < m := NeZero.pos m
    have hnpos : 0 < n := NeZero.pos n
    set T : ℝ := ∑ i, ∑ j, L i j with hTdef
    have hT : 0 < T := by
      rw [hTdef]
      apply Finset.sum_pos
      · intro i _
        apply Finset.sum_pos (fun j _ => hL i j)
        exact ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
      · exact ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩
    have hrow : ∀ i : Fin m, 0 < ∑ j, L i j := fun i =>
      Finset.sum_pos (fun j _ => hL i j) ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    have hcol : ∀ j : Fin n, 0 < ∑ i, L i j := fun j =>
      Finset.sum_pos (fun i _ => hL i j) ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩
    have hsum1 : ∑ i : Fin m, (∑ j, L i j) / T = 1 := by
      rw [← Finset.sum_div, ← hTdef]
      exact div_self (ne_of_gt hT)
    have hsum2 : ∑ j : Fin n, (∑ i, L i j) / T = 1 := by
      rw [← Finset.sum_div, Finset.sum_comm, ← hTdef]
      exact div_self (ne_of_gt hT)
    have hres := hB m n hmpos hnpos (x / T) (div_pos hx hT) (fun i j => L i j / T)
      (fun i j => div_pos (hL i j) hT) (fun i => (∑ j, L i j) / T)
      (fun i => by rw [Finset.sum_div]) (fun j => (∑ i, L i j) / T)
      (fun j => by rw [Finset.sum_div]) hsum1 hsum2
    have erow : ∀ i : Fin m, (x / T) / ((∑ j, L i j) / T) = x / (∑ j, L i j) := by
      intro i
      field_simp [ne_of_gt hT, ne_of_gt (hrow i)]
    have ecol : ∀ j : Fin n, (x / T) / ((∑ i, L i j) / T) = x / (∑ i, L i j) := by
      intro j
      field_simp [ne_of_gt hT, ne_of_gt (hcol j)]
    have ecell : ∀ i : Fin m, ∀ j : Fin n, (x / T) / (L i j / T) = x / L i j := by
      intro i j
      field_simp [ne_of_gt hT, ne_of_gt (hL i j)]
    show (∑ i : Fin m, 1 / (Real.exp (x / (∑ j, L i j)) - 1)) + (∑ j : Fin n, 1 / (Real.exp (x / (∑ i, L i j)) - 1)) > 2 * ∑ i : Fin m, ∑ j : Fin n, 1 / (Real.exp (x / L i j) - 1)
    dsimp only at hres
    simp_rw [erow, ecol, ecell] at hres
    exact hres

end Sub.S3235s4
