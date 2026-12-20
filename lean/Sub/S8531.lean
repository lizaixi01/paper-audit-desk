import Mathlib
import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8531

open scoped Matrix.Norms.L2Operator

-- Two disjoint triangles on Fin 6: vertices 0,1,2 form one triangle, 3,4,5 the other.
def w46Tri : Audit.A7068.EgGraph (Fin 6) where
  adj i j := if i.val / 3 = j.val / 3 ∧ i ≠ j then 1 else 0
  symm := by
    intro i j
    show (if i.val / 3 = j.val / 3 ∧ i ≠ j then (1 : ℕ) else 0) =
      if j.val / 3 = i.val / 3 ∧ j ≠ i then (1 : ℕ) else 0
    by_cases h1 : i.val / 3 = j.val / 3
    · by_cases h2 : i = j
      · subst h2
        rfl
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1.symm, fun h => h2 h.symm⟩]
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1.symm)]

-- Distribution supported uniformly on the first triangle.
noncomputable def w46Mu : Fin 6 → ℝ := fun i => if i.val < 3 then 1 / 3 else 0

theorem w46Regular : Audit.A7068.egRegular w46Tri 2 := by
  intro i
  fin_cases i <;> decide

theorem w46NotBip : ¬ Audit.A7068.egBipartite w46Tri := by
  rintro ⟨c, hc⟩
  have h01 := hc 0 1 (by decide)
  have h12 := hc 1 2 (by decide)
  have h20 := hc 2 0 (by decide)
  have hp : c 0 = c 1 ∨ c 1 = c 2 ∨ c 2 = c 0 := by
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all
  rcases hp with h | h | h
  · exact h01 h
  · exact h12 h
  · exact h20 h

theorem w46Step : Audit.A7068.egStep w46Tri 2 w46Mu = w46Mu := by
  funext i
  fin_cases i <;> simp [Audit.A7068.egStep, w46Mu, w46Tri, Fin.sum_univ_six] <;> norm_num

theorem w46L2 : Audit.A7068.egL2 (w46Mu - Audit.A7068.egUniform (Fin 6)) = Real.sqrt (1 / 6) := by
  unfold Audit.A7068.egL2 Audit.A7068.egUniform
  simp [w46Mu, Fin.sum_univ_six]
  norm_num

-- The two cyclic shifts inside the triangles, as permutations of Fin 6.
noncomputable def w46Cyc : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 2, 0, 4, 5, 3] (by decide)

noncomputable def w46CycInv : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 0, 1, 5, 3, 4] (by decide)

-- The adjacency matrix is the sum of the two shift permutation matrices.
theorem w46Mat : Audit.A7068.egAdjR w46Tri =
    Equiv.Perm.permMatrix ℝ w46Cyc + Equiv.Perm.permMatrix ℝ w46CycInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Audit.A7068.egAdjR, w46Tri, w46Cyc, w46CycInv,
      Equiv.Perm.permMatrix, PEquiv.toMatrix] <;> norm_num

theorem w46Norm : ‖Audit.A7068.egAdjR w46Tri‖ ≤ 2 := by
  rw [w46Mat]
  calc ‖Equiv.Perm.permMatrix ℝ w46Cyc + Equiv.Perm.permMatrix ℝ w46CycInv‖
      ≤ ‖Equiv.Perm.permMatrix ℝ w46Cyc‖ + ‖Equiv.Perm.permMatrix ℝ w46CycInv‖ :=
        norm_add_le _ _
    _ = 1 + 1 := by rw [Matrix.permMatrix_l2_opNorm_eq, Matrix.permMatrix_l2_opNorm_eq]
    _ = 2 := by norm_num

-- Every eigenvalue of the two-triangle adjacency matrix has absolute value at most 2.
theorem w46EigLe (i : Fin (Fintype.card (Fin 6))) :
    |Audit.A7068.egEig w46Tri i| ≤ 2 := by
  have hkey : ∃ j : Fin 6, Audit.A7068.egEig w46Tri i =
      (Audit.A7068.egAdjR_herm w46Tri).eigenvalues j := by
    refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin 6)) i, ?_⟩
    simp only [Audit.A7068.egEig, Matrix.IsHermitian.eigenvalues]
    exact congrArg _ (Equiv.symm_apply_apply _ _).symm
  obtain ⟨j, hj⟩ := hkey
  rw [hj]
  have hmem := (Audit.A7068.egAdjR_herm w46Tri).eigenvalues_mem_spectrum_real j
  have hnorm := spectrum.norm_le_norm_of_mem hmem
  rw [Real.norm_eq_abs] at hnorm
  exact le_trans hnorm w46Norm

-- The set whose supremum is egLambda for the two-triangle graph.
def w46LamSet : Set ℝ := { r : ℝ | ∃ i : Fin (Fintype.card (Fin 6)),
    r = |Audit.A7068.egEig w46Tri i| ∧ |Audit.A7068.egEig w46Tri i| ≠ ((2 : ℕ) : ℝ) }

theorem w46LamEq : Audit.A7068.egLambda w46Tri 2 = sSup w46LamSet := rfl

theorem w46LamSetFinite : w46LamSet.Finite := by
  apply Set.Finite.subset (Set.finite_range (fun i => |Audit.A7068.egEig w46Tri i|))
  rintro r ⟨i, rfl, -⟩
  exact ⟨i, rfl⟩

theorem w46LamLt : Audit.A7068.egLambda w46Tri 2 < 2 := by
  rw [w46LamEq]
  by_cases hne : w46LamSet.Nonempty
  · refine (Set.Finite.csSup_lt_iff w46LamSetFinite hne).mpr ?_
    rintro r ⟨i, rfl, hne2⟩
    exact lt_of_le_of_ne (w46EigLe i) hne2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

theorem w46LamNonneg : 0 ≤ Audit.A7068.egLambda w46Tri 2 := by
  rw [w46LamEq]
  by_cases hne : w46LamSet.Nonempty
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨i, rfl, hne2⟩ := hr
    exact le_trans (abs_nonneg _)
      (le_csSup w46LamSetFinite.bddAbove ⟨i, rfl, hne2⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

-- Pick a time t large enough that the claimed bound drops below the true deviation.
theorem w46ExistsT : ∃ t : ℕ, 1 ≤ t ∧
    (Audit.A7068.egLambda w46Tri 2 / 2) ^ t < Real.sqrt (1 / 6) := by
  have h1 : (0 : ℝ) ≤ Audit.A7068.egLambda w46Tri 2 / 2 := by linarith [w46LamNonneg]
  have h2 : Audit.A7068.egLambda w46Tri 2 / 2 < 1 := by linarith [w46LamLt]
  have h3 : (0 : ℝ) < Real.sqrt (1 / 6) := Real.sqrt_pos.mpr (by norm_num)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2
  have hev := htend.eventually (Iio_mem_nhds h3)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N + 1, by omega, hN (N + 1) (by omega)⟩

theorem w46Iter (t : ℕ) : (Audit.A7068.egStep w46Tri 2)^[t] w46Mu = w46Mu := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, w46Step, ih]

theorem w46MuProps : (∀ i, 0 ≤ w46Mu i ∧ w46Mu i ≤ 1) ∧ ∑ i, w46Mu i = 1 := by
  constructor
  · intro i
    fin_cases i <;> simp [w46Mu] <;> norm_num
  · simp [w46Mu, Fin.sum_univ_six]
    norm_num

theorem refute_claim_4 : ¬ Audit.A7068.claim_4 := by
  intro h
  have h' : ∀ (V : Type) [Fintype V] [DecidableEq V] (X : Audit.A7068.EgGraph V) (k : ℕ),
      Audit.A7068.egRegular X k → ¬ Audit.A7068.egBipartite X → 0 < k →
      ∀ (mu : V → ℝ) (t : ℕ), 1 ≤ t → (∀ i, 0 ≤ mu i ∧ mu i ≤ 1) → (∑ i, mu i) = 1 →
      Audit.A7068.egL2 ((Audit.A7068.egStep X k)^[t] mu - Audit.A7068.egUniform V) ≤
        (Audit.A7068.egLambda X k / (k : ℝ)) ^ t := h
  obtain ⟨t, ht1, htt⟩ := w46ExistsT
  have hstep := h' (Fin 6) w46Tri 2 w46Regular w46NotBip (by norm_num) w46Mu t ht1
    w46MuProps.1 w46MuProps.2
  rw [w46Iter t, w46L2] at hstep
  simp only [Nat.cast_ofNat] at hstep
  linarith [htt, hstep]

end Sub.S8531
