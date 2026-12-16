import Mathlib
import Audit.A2370
import Audit.A2370s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4555

open scoped Matrix

lemma spectrum_submatrix_equiv {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (e : κ ≃ ι) (h : B = A.submatrix e e) :
    spectrum ℝ B = spectrum ℝ A := by
  have hchar : B.charpoly = A.charpoly := by
    rw [h]
    have hc := Matrix.charpoly_reindex e.symm A
    convert hc using 2
    ext i j
    rfl
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    hchar]

/-- Perron bound for a symmetric entrywise nonnegative real matrix: the largest
eigenvalue equals the supremum of the absolute values of the eigenvalues. -/
lemma iSup_eigenvalues_eq_iSup_abs {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hA0 : ∀ i j, 0 ≤ A i j) :
    (⨆ i, hA.eigenvalues i) = ⨆ i, |hA.eigenvalues i| := by
  classical
  have hbdd : BddAbove (Set.range hA.eigenvalues) := (Set.finite_range _).bddAbove
  have hbddAbs : BddAbove (Set.range fun i => |hA.eigenvalues i|) := (Set.finite_range _).bddAbove
  have hbound : ∀ i, |hA.eigenvalues i| ≤ ⨆ i, hA.eigenvalues i := by
    intro i
    set u : ι → ℝ := ⇑(hA.eigenvectorBasis i) with hu_def
    set w : ι → ℝ := fun j => |u j| with hw_def
    have hu1 : ∑ j, u j * u j = 1 := by
      have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at hnorm
      have hsum : ∑ j, ‖u j‖ ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) hnorm
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
        simpa using h
      calc ∑ j, u j * u j = ∑ j, ‖u j‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Real.norm_eq_abs, sq_abs, pow_two]
        _ = 1 := hsum
    have hw1 : ∑ j, w j * w j = 1 := by
      have hww : ∀ j, w j * w j = u j * u j := by
        intro j
        simp [hw_def, ← pow_two, sq_abs]
      simp_rw [hww]
      exact hu1
    have heig : hA.eigenvalues i = ∑ j, u j * (A *ᵥ u) j := by
      have h := hA.eigenvalues_eq i
      simpa [dotProduct, hu_def] using h
    have habs : |hA.eigenvalues i| ≤ ∑ j, w j * (A *ᵥ w) j := by
      rw [heig]
      calc |∑ j, u j * (A *ᵥ u) j| ≤ ∑ j, |u j * (A *ᵥ u) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, w j * (A *ᵥ w) j := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          have hj : |(A *ᵥ u) j| ≤ (A *ᵥ w) j := by
            have h1 : (A *ᵥ u) j = ∑ k, A j k * u k := by
              simp [Matrix.mulVec, dotProduct]
            have h2 : (A *ᵥ w) j = ∑ k, A j k * w k := by
              simp [Matrix.mulVec, dotProduct]
            rw [h1, h2]
            calc |∑ k, A j k * u k| ≤ ∑ k, |A j k * u k| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k, A j k * w k := by
                apply Finset.sum_congr rfl
                intro k _
                rw [abs_mul, abs_of_nonneg (hA0 j k)]
          exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    have hquad : ∑ j, w j * (A *ᵥ w) j ≤ ⨆ i, hA.eigenvalues i := by
      set U : Matrix ι ι ℝ := ↑hA.eigenvectorUnitary with hU_def
      have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
        have h := hA.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [hU_def] using h
      have hmem : U ∈ Matrix.unitaryGroup ι ℝ := hA.eigenvectorUnitary.prop
      have hstarU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hmem
      have hUstar : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hmem
      have hstar_eq : star U = Uᵀ := by
        ext a b
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.transpose_apply]
      set y : ι → ℝ := (star U) *ᵥ w with hy_def
      have hnormy : ∑ k, y k * y k = 1 := by
        have step1 : (∑ k, y k * y k) = (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← hstar_eq, hstarU, Matrix.vecMul_one]
          rfl
        have step2 : U *ᵥ y = w := by
          rw [hy_def, Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec]
        rw [step1, step2]
        simpa [dotProduct] using hw1
      have hquad_eq : ∑ j, w j * (A *ᵥ w) j =
          ∑ k, hA.eigenvalues k * (y k * y k) := by
        calc ∑ j, w j * (A *ᵥ w) j = w ⬝ᵥ (A *ᵥ w) := rfl
          _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
            conv_lhs => rw [hspec]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hstar_eq] <;> rfl
          _ = ∑ k, hA.eigenvalues k * (y k * y k) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            ring
      rw [hquad_eq]
      calc ∑ k, hA.eigenvalues k * (y k * y k)
          ≤ ∑ k, (⨆ i, hA.eigenvalues i) * (y k * y k) := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_right (le_ciSup hbdd k) (mul_self_nonneg _)
        _ = (⨆ i, hA.eigenvalues i) * (∑ k, y k * y k) := by rw [Finset.mul_sum]
        _ = ⨆ i, hA.eigenvalues i := by rw [hnormy, mul_one]
    exact le_trans habs hquad
  apply le_antisymm
  · exact ciSup_le fun i => le_trans (le_abs_self _) (le_ciSup hbddAbs i)
  · exact ciSup_le fun i => hbound i

lemma boolEq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (decide p : Bool) = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

lemma alphaMatrix_isHermitian {m : ℕ} (adj : Fin m → Fin m → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (α : ℝ) :
    (Audit.A2370.alphaMatrix adj α).IsHermitian := by
  ext i j
  simp only [Audit.A2370.alphaMatrix, Matrix.conjTranspose_apply, star_trivial]
  rw [hsymm j i]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

lemma alphaRadius_eq_sSup_spectrum {m : ℕ} (adj : Fin m → Fin m → Bool) (α : ℝ) :
    Audit.A2370.alphaRadius adj α =
      sSup (spectrum ℝ (Audit.A2370.alphaMatrix adj α)) := by
  unfold Audit.A2370.alphaRadius
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Audit.A2370.alphaChar,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp

lemma attachedAdj_symm {n p : ℕ} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj]
    (root : Fin n) (two : Bool) (i j : Fin (n + p)) :
    Audit.A2370.attachedAdj (p := p) g root two i j =
      Audit.A2370.attachedAdj (p := p) g root two j i := by
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · by_cases h : g.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp [Audit.A2370.attachedAdj, hi, hj, h, h.symm]
    · have h' : ¬g.Adj ⟨j.val, hj⟩ ⟨i.val, hi⟩ := fun hh => h hh.symm
      simp [Audit.A2370.attachedAdj, hi, hj, h, h']
  · simp [Audit.A2370.attachedAdj, hi, hj]
  · simp [Audit.A2370.attachedAdj, hi, hj]
  · simp [Audit.A2370.attachedAdj, hi, hj, or_comm]

lemma adjDegree_eq_card_filter {m : ℕ} (adj : Fin m → Fin m → Bool) (i : Fin m) :
    Audit.A2370.adjDegree adj i =
      (Finset.univ.filter (fun j => adj i j = true)).card := by
  have huniv : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := rfl
  have hfun : (fun b => decide (adj i b = true)) = adj i := by
    funext b
    cases adj i b <;> rfl
  unfold Audit.A2370.adjDegree
  rw [Finset.card, Finset.filter_val, huniv, Multiset.filter_coe, hfun]
  simp

lemma degree_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) :
    G.degree v = (Finset.univ.filter (fun u => G.Adj v u)).card := by
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

lemma alphaMatrix_eq_submatrix {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (adj : Fin m → Fin m → Bool) (G : SimpleGraph ι) [DecidableRel G.Adj]
    (e : ι ≃ Fin m) (hAdj : ∀ i j, adj i j = decide (G.Adj (e.symm i) (e.symm j)))
    (α : ℝ) :
    Audit.A2370.alphaMatrix adj α =
      (Audit.A2370s1.aAlphaMatrix G α).submatrix e.symm e.symm := by
  have hdeg : ∀ i, Audit.A2370.adjDegree adj i = G.degree (e.symm i) := by
    intro i
    rw [adjDegree_eq_card_filter, degree_eq_card_filter]
    apply Finset.card_bij' (fun j _ => e.symm j) (fun k _ => e k)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hAdj i j] at hj
      exact of_decide_eq_true hj
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hAdj i (e k)]
      simp [hk]
    · intro j _
      simp
    · intro k _
      simp
  ext i j
  by_cases hij : i = j
  · subst hij
    have hna : ¬G.Adj (e.symm i) (e.symm i) := G.irrefl
    have hdiag : adj i i = false := by
      rw [hAdj i i]
      exact decide_eq_false hna
    simp [Audit.A2370.alphaMatrix, Audit.A2370s1.aAlphaMatrix, hdeg i, hdiag, hna,
      SimpleGraph.adjMatrix_apply]
  · have hne : e.symm i ≠ e.symm j := fun hh => hij (e.symm.injective hh)
    by_cases h : G.Adj (e.symm i) (e.symm j)
    · have hbool : adj i j = true := by
        rw [hAdj i j]
        simp [h]
      simp [Audit.A2370.alphaMatrix, Audit.A2370s1.aAlphaMatrix, hij, hne, hbool, h,
        SimpleGraph.adjMatrix_apply]
    · have hbool : adj i j = false := by
        rw [hAdj i j]
        simp [h]
      simp [Audit.A2370.alphaMatrix, Audit.A2370s1.aAlphaMatrix, hij, hne, hbool, h,
        SimpleGraph.adjMatrix_apply]

lemma attachedAdj_false {n p : ℕ} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (root : Fin n)
    [∀ x y, Decidable ((Audit.A2370s1.attachPath g root p).Adj x y)] :
    ∀ i j : Fin (n + p),
      Audit.A2370.attachedAdj (p := p) g root false i j =
        decide ((Audit.A2370s1.attachPath g root p).Adj
          (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) := by
  intro i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  obtain (a | a) := x <;> obtain (b | b) := y
  · have ha : (Fin.castAdd p a).val < n := a.isLt
    have hb : (Fin.castAdd p b).val < n := b.isLt
    simp [Audit.A2370.attachedAdj, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      finSumFinEquiv_apply_left, ha, hb]
    congr
  · have ha : (Fin.castAdd p a).val < n := a.isLt
    have hb : ¬(Fin.natAdd n b).val < n := by
      show ¬(n + b.val < n)
      omega
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Audit.A2370.attachedAdj, dif_pos ha, dif_neg hb, Bool.false_eq_true, false_and, or_false]
    rw [show (Fin.castAdd p a).val = a.val from rfl,
      show (Fin.natAdd n b).val = n + b.val from rfl]
    apply boolEq_of_iff
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨Fin.ext h1, by omega⟩
    · exact ⟨by rw [h1], by omega⟩
  · have hva : (Fin.natAdd n a).val = n + a.val := rfl
    have hvb : (Fin.castAdd p b).val = b.val := rfl
    have hb2 := b.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Audit.A2370.attachedAdj, Bool.false_eq_true, false_and, or_false]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨Fin.ext h1, by omega⟩
      · exact ⟨by rw [h1], by omega⟩
    · exact (by omega : False).elim
  · have hva : (Fin.natAdd n a).val = n + a.val := rfl
    have hvb : (Fin.natAdd n b).val = n + b.val := rfl
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      simp only [eq_self_iff_true, true_or, and_true]
      constructor <;> intro h
      · rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

lemma attachedAdj_true {n q : ℕ} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (root : Fin n)
    [∀ x y, Decidable ((Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q).Adj x y)] :
    ∀ i j : Fin (n + (2 + q)),
      Audit.A2370.attachedAdj (p := 2 + q) g root true i j =
        decide ((Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q).Adj
          (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).symm i) (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).symm j)) := by
  intro i j
  obtain ⟨x, rfl⟩ := ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).surjective i
  obtain ⟨y, rfl⟩ := ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).surjective j
  obtain ((a | b) | c) := x <;> obtain ((d | e) | f) := y
  · simp [Audit.A2370.attachedAdj, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Equiv.sumCongr, finSumFinEquiv_apply_left, finCongr]
    congr
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inl a))).val = a.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr e))).val = n + e.val := rfl
    have ha2 := a.isLt
    have he2 := e.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      simp only [eq_self_iff_true, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨Fin.ext h1, ?_⟩
        rcases h2 with h2 | h2
        · omega
        · omega
      · exact ⟨by rw [h1], Or.inl (by omega)⟩
    · exact (by omega : False).elim
    · exact (by omega : False).elim
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inl a))).val = a.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr f)).val = (n + 2) + f.val := rfl
    have ha2 := a.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      simp only [eq_self_iff_true, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨Fin.ext h1, ?_⟩
        rcases h2 with h2 | h2
        · omega
        · omega
      · exact ⟨by rw [h1], Or.inr (by omega)⟩
    · exact (by omega : False).elim
    · exact (by omega : False).elim
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr b))).val = n + b.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inl d))).val = d.val := rfl
    have hb2 := b.isLt
    have hd2 := d.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      simp only [eq_self_iff_true, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨Fin.ext h1, ?_⟩
        rcases h2 with h2 | h2
        · omega
        · omega
      · exact ⟨by rw [h1], Or.inl (by omega)⟩
    · exact (by omega : False).elim
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr b))).val = n + b.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr e))).val = n + e.val := rfl
    have hb2 := b.isLt
    have he2 := e.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      constructor <;> intro h
      · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rcases h with h | h
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr b))).val = n + b.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr f)).val = (n + 2) + f.val := rfl
    have hb2 := b.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases h2 with h2 | h2
          · cases h2
          · exact absurd (by omega : (n + 2) + f.val = n + 2) h2
        · exact (by omega : False).elim
      · rintro ⟨h1, -⟩
        · cases h1
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr c)).val = (n + 2) + c.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inl d))).val = d.val := rfl
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      simp only [eq_self_iff_true, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨Fin.ext h1, ?_⟩
        rcases h2 with h2 | h2
        · omega
        · omega
      · exact ⟨by rw [h1], Or.inr (by omega)⟩
    · exact (by omega : False).elim
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr c)).val = (n + 2) + c.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inl (Sum.inr e))).val = n + e.val := rfl
    have he2 := e.isLt
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (by omega : False).elim
        · rcases h2 with h2 | h2
          · cases h2
          · exact absurd (by omega : (n + 2) + c.val = n + 2) h2
      · rintro ⟨h1, -⟩
        · simp at h1
  · have hva : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr c)).val = (n + 2) + c.val := rfl
    have hvb : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (Sum.inr f)).val = (n + 2) + f.val := rfl
    simp only [Equiv.symm_apply_apply, Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj,
      Sum.inl.injEq]
    simp only [Audit.A2370.attachedAdj]
    split_ifs with h1 h2
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · rw [hva, hvb]
      apply boolEq_of_iff
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rintro (h | h)
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

lemma alphaRadius_false_eq {n p : ℕ} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (root : Fin n)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Audit.A2370.alphaRadius (Audit.A2370.attachedAdj (p := p) g root false) α =
      Audit.A2370s1.rhoAlpha (Audit.A2370s1.attachPath g root p) α := by
  classical
  haveI : Nonempty (Fin n) := ⟨root⟩
  letI : ∀ x y, Decidable ((Audit.A2370s1.attachPath g root p).Adj x y) := Classical.decRel _
  letI : DecidableRel (Audit.A2370s1.attachPath g root p).Adj := Classical.decRel _
  have hmat : Audit.A2370.alphaMatrix (Audit.A2370.attachedAdj (p := p) g root false) α =
      (Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath g root p) α).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
    alphaMatrix_eq_submatrix _ _ finSumFinEquiv (attachedAdj_false g root) α
  calc Audit.A2370.alphaRadius (Audit.A2370.attachedAdj (p := p) g root false) α
      = sSup (spectrum ℝ (Audit.A2370.alphaMatrix (Audit.A2370.attachedAdj (p := p) g root false) α)) :=
        alphaRadius_eq_sSup_spectrum _ α
    _ = sSup (spectrum ℝ (Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath g root p) α)) := by
        rw [hmat]
        congr 1
        exact spectrum_submatrix_equiv finSumFinEquiv.symm rfl
    _ = sSup (Set.range (Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath g root p) α).eigenvalues) := by
        rw [(Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath g root p) α).spectrum_real_eq_range_eigenvalues]
    _ = ⨆ i, |(Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath g root p) α).eigenvalues i| := by
        have hnn : ∀ i j, 0 ≤ Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath g root p) α i j := by
          intro i j
          simp only [Audit.A2370s1.aAlphaMatrix, Matrix.add_apply, Matrix.smul_apply,
            Matrix.diagonal_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
          split_ifs with h1 h2
          · exact add_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hα1.le) (by norm_num))
          · exact add_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _)) (by simp)
          · exact add_nonneg (by simp) (mul_nonneg (sub_nonneg.mpr hα1.le) (by norm_num))
          · exact add_nonneg (by simp) (by simp)
        rw [← iSup_eigenvalues_eq_iSup_abs (Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath g root p) α) hnn]
        rfl
    _ = Audit.A2370s1.rhoAlpha (Audit.A2370s1.attachPath g root p) α := rfl

lemma alphaRadius_true_eq {n q : ℕ} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (root : Fin n)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Audit.A2370.alphaRadius (Audit.A2370.attachedAdj (p := 2 + q) g root true) α =
      Audit.A2370s1.rhoAlpha (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α := by
  classical
  haveI : Nonempty (Fin n) := ⟨root⟩
  letI : ∀ x y, Decidable ((Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q).Adj x y) := Classical.decRel _
  letI : DecidableRel (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q).Adj := Classical.decRel _
  have hmat : Audit.A2370.alphaMatrix (Audit.A2370.attachedAdj (p := 2 + q) g root true) α =
      (Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α).submatrix
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).symm ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).symm :=
    alphaMatrix_eq_submatrix _ _ ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))) (attachedAdj_true g root) α
  calc Audit.A2370.alphaRadius (Audit.A2370.attachedAdj (p := 2 + q) g root true) α
      = sSup (spectrum ℝ (Audit.A2370.alphaMatrix (Audit.A2370.attachedAdj (p := 2 + q) g root true) α)) :=
        alphaRadius_eq_sSup_spectrum _ α
    _ = sSup (spectrum ℝ (Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α)) := by
        rw [hmat]
        congr 1
        exact spectrum_submatrix_equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc n 2 q)))).symm rfl
    _ = sSup (Set.range (Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α).eigenvalues) := by
        rw [(Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α).spectrum_real_eq_range_eigenvalues]
    _ = ⨆ i, |(Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α).eigenvalues i| := by
        have hnn : ∀ i j, 0 ≤ Audit.A2370s1.aAlphaMatrix (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α i j := by
          intro i j
          simp only [Audit.A2370s1.aAlphaMatrix, Matrix.add_apply, Matrix.smul_apply,
            Matrix.diagonal_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
          split_ifs with h1 h2
          · exact add_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hα1.le) (by norm_num))
          · exact add_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _)) (by simp)
          · exact add_nonneg (by simp) (mul_nonneg (sub_nonneg.mpr hα1.le) (by norm_num))
          · exact add_nonneg (by simp) (by simp)
        rw [← iSup_eigenvalues_eq_iSup_abs (Audit.A2370s1.aAlphaMatrix_isHermitian (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α) hnn]
        rfl
    _ = Audit.A2370s1.rhoAlpha (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g root 2) (Sum.inl root) q) α := rfl

lemma two_mul_card_le_of_matching {ι : Type*} [DecidableEq ι] [Fintype ι] {G : SimpleGraph ι}
    {M : Finset (Sym2 ι)} (h : Audit.A2370s1.IsMatchingSet G M) (U : Finset ι)
    (hU : ∀ e ∈ M, ∀ x ∈ e, x ∈ U) :
    2 * M.card ≤ U.card := by
  classical
  have hcard : ∀ e ∈ M, (Sym2.toFinset e).card = 2 := by
    intro e he
    obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
    have hadj : G.Adj u w := h.1 _ he u w rfl
    have hne : u ≠ w := fun hh => by subst hh; exact G.irrefl hadj
    simp [Sym2.toFinset_mk_eq, hne]
  have hdisj : (↑M : Set (Sym2 ι)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact h.2 e (Finset.mem_coe.mp he) f (Finset.mem_coe.mp hf) hne x
      ((Sym2.mem_toFinset).mp hx1) ((Sym2.mem_toFinset).mp hx2)
  have hsub : M.biUnion Sym2.toFinset ⊆ U := by
    intro x hx
    simp only [Finset.mem_biUnion] at hx
    obtain ⟨e, he, hxe⟩ := hx
    exact hU e he x ((Sym2.mem_toFinset).mp hxe)
  calc 2 * M.card = ∑ _e ∈ M, 2 := by simp [Finset.sum_const, mul_comm]
    _ = ∑ e ∈ M, (Sym2.toFinset e).card :=
        Finset.sum_congr rfl (fun e he => (hcard e he).symm)
    _ = (M.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

lemma inlEdge_rep {ι : Type*} {G : SimpleGraph ι} {v : ι} {L : ℕ}
    {M : Finset (Sym2 (ι ⊕ Fin L))}
    (hM : ∀ e ∈ M, ∀ x ∈ e, ∃ a, x = Sum.inl a) {e : Sym2 (ι ⊕ Fin L)} (he : e ∈ M) :
    ∃ a b, e = s(Sum.inl a, Sum.inl b) := by
  obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨a, ha⟩ := hM _ he u (by simp)
  obtain ⟨b, hb⟩ := hM _ he w (by simp)
  subst ha
  subst hb
  exact ⟨a, b, rfl⟩

lemma exists_base_matching_of_inlOnly {ι : Type*} [DecidableEq ι] [Fintype ι]
    {G : SimpleGraph ι} {v : ι} {L : ℕ} {M : Finset (Sym2 (ι ⊕ Fin L))}
    (h : Audit.A2370s1.IsMatchingSet (Audit.A2370s1.attachPath G v L) M)
    (hM : ∀ e ∈ M, ∀ x ∈ e, ∃ a, x = Sum.inl a) :
    ∃ M0 : Finset (Sym2 ι), Audit.A2370s1.IsMatchingSet G M0 ∧ M0.card = M.card ∧
      ∀ a, (∃ e ∈ M, Sum.inl a ∈ e) ↔ (∃ e ∈ M0, a ∈ e) := by
  classical
  refine ⟨M.image (Sym2.map (Sum.elim id (fun _ => v))), ?_, ?_, ?_⟩
  · constructor
    · intro e0 he0 x y hxy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨a, b, rfl⟩ := inlEdge_rep (G := G) (v := v) hM he
      simp only [Sym2.map_mk, Sum.elim_inl] at hxy
      have hadj : G.Adj a b := h.1 _ he (Sum.inl a) (Sum.inl b) rfl
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro e0 he0 f0 hf0 hne x hx1 hx2
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf0
      obtain ⟨a, b, rfl⟩ := inlEdge_rep (G := G) (v := v) hM he
      obtain ⟨c, d, rfl⟩ := inlEdge_rep (G := G) (v := v) hM hf
      have hne' : (s(Sum.inl a, Sum.inl b) : Sym2 (ι ⊕ Fin L)) ≠ s(Sum.inl c, Sum.inl d) := by
        intro hh
        apply hne
        rw [hh]
      simp only [Sym2.map_mk, Sum.elim_inl, Sym2.mem_iff] at hx1 hx2
      have hx1' : (Sum.inl x : ι ⊕ Fin L) ∈ (s(Sum.inl a, Sum.inl b) : Sym2 (ι ⊕ Fin L)) := by
        rcases hx1 with rfl | rfl <;> simp
      have hx2' : (Sum.inl x : ι ⊕ Fin L) ∈ (s(Sum.inl c, Sum.inl d) : Sym2 (ι ⊕ Fin L)) := by
        rcases hx2 with rfl | rfl <;> simp
      exact h.2 _ he _ hf hne' _ hx1' hx2'
  · rw [Finset.card_image_of_injOn]
    intro e he f hf hEq
    obtain ⟨a, b, rfl⟩ := inlEdge_rep (G := G) (v := v) hM he
    obtain ⟨c, d, rfl⟩ := inlEdge_rep (G := G) (v := v) hM hf
    simp only [Sym2.map_mk, Sum.elim_inl] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  · intro a
    constructor
    · rintro ⟨e, he, hae⟩
      obtain ⟨u, w, rfl⟩ := inlEdge_rep (G := G) (v := v) hM he
      rw [Sym2.mem_iff] at hae
      refine ⟨Sym2.map _ s(Sum.inl u, Sum.inl w), Finset.mem_image.mpr ⟨_, he, rfl⟩, ?_⟩
      simp only [Sym2.map_mk, Sum.elim_inl, Sym2.mem_iff]
      rcases hae with hh | hh
      · exact Or.inl (Sum.inl.inj hh)
      · exact Or.inr (Sum.inl.inj hh)
    · rintro ⟨e0, he0, hae⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨u, w, rfl⟩ := inlEdge_rep (G := G) (v := v) hM he
      simp only [Sym2.map_mk, Sum.elim_inl, Sym2.mem_iff] at hae
      refine ⟨s(Sum.inl u, Sum.inl w), he, ?_⟩
      rcases hae with hh | hh
      · simp [hh]
      · simp [hh]

lemma isMatchingSet_attach_inl {ι : Type*} [DecidableEq ι] [Fintype ι] {G : SimpleGraph ι}
    {v : ι} {L : ℕ} {M0 : Finset (Sym2 ι)} (h : Audit.A2370s1.IsMatchingSet G M0) :
    Audit.A2370s1.IsMatchingSet (Audit.A2370s1.attachPath G v L)
        (M0.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin L))) ∧
    (M0.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin L))).card = M0.card ∧
    ∀ e ∈ M0.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin L)), ∀ x ∈ e, ∃ a, x = Sum.inl a := by
  classical
  have hcard : (M0.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin L))).card = M0.card := by
    rw [Finset.card_image_of_injOn]
    intro e he f hf hEq
    obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨⟨c, d⟩, rfl⟩ := Quot.exists_rep f
    simp only [Sym2.map_mk] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := Sum.inl.inj h1
      have e2 := Sum.inl.inj h2
      subst e1
      subst e2
      rfl
    · have e1 := Sum.inl.inj h1
      have e2 := Sum.inl.inj h2
      subst e1
      subst e2
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨?_, hcard, ?_⟩
  · constructor
    · intro e0 he0 x y hxy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
      simp only [Sym2.map_mk] at hxy
      have hadj : G.Adj a b := h.1 _ he a b rfl
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro e0 he0 f0 hf0 hne x hx1 hx2
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf0
      obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
      obtain ⟨⟨c, d⟩, rfl⟩ := Quot.exists_rep f
      have hne' : s(a, b) ≠ s(c, d) := fun hh => hne (by congr 1)
      simp only [Sym2.map_mk, Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl
      · have hx2' : a ∈ s(c, d) := by
          rcases hx2 with hh | hh
          · simp only [Sym2.mem_iff]; exact Or.inl (Sum.inl.inj hh)
          · simp only [Sym2.mem_iff]; exact Or.inr (Sum.inl.inj hh)
        exact h.2 _ he _ hf hne' a (by simp) hx2'
      · have hx2' : b ∈ s(c, d) := by
          rcases hx2 with hh | hh
          · simp only [Sym2.mem_iff]; exact Or.inl (Sum.inl.inj hh)
          · simp only [Sym2.mem_iff]; exact Or.inr (Sum.inl.inj hh)
        exact h.2 _ he _ hf hne' b (by simp) hx2'
  · intro e0 he0 x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he0
    obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩

lemma exists_segment_matching {ι : Type*} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) (v : ι)
    (L t s0 : ℕ) (h : s0 + 2 * t ≤ L) :
    ∃ M : Finset (Sym2 (ι ⊕ Fin L)), Audit.A2370s1.IsMatchingSet (Audit.A2370s1.attachPath G v L) M ∧
      M.card = t ∧ ∀ e ∈ M, ∀ x ∈ e, ∃ j : Fin L, x = Sum.inr j ∧ s0 ≤ j.val := by
  classical
  refine ⟨(Finset.range t).attach.image (fun i => s(Sum.inr ⟨s0 + 2 * i.1, by
    have hi := Finset.mem_range.mp i.2; omega⟩, Sum.inr ⟨s0 + 2 * i.1 + 1, by
    have hi := Finset.mem_range.mp i.2; omega⟩)), ?_, ?_, ?_⟩
  · constructor
    · intro e0 he0 x y hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he0
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Or.inl ?_
        dsimp only
      · refine Or.inr ?_
        dsimp only
    · intro e0 he0 f0 hf0 hne x hx1 hx2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he0
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf0
      simp only [Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with hh | hh
      all_goals
        have hvv := congrArg Fin.val (Sum.inr.inj hh)
        dsimp only at hvv
        have hij : i.1 = j.1 := by omega
        exact hne (by rw [Subtype.ext hij])
  · rw [Finset.card_image_of_injOn, Finset.card_attach, Finset.card_range]
    intro i hi j hj hEq
    simp only [Sym2.eq_iff, Sum.inr.injEq, Fin.mk.injEq] at hEq
    apply Subtype.ext
    rcases hEq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · omega
    · omega
  · intro e0 he0 x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he0
    have hi' := Finset.mem_range.mp i.2
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨s0 + 2 * i.1, by omega⟩, rfl, by dsimp only; omega⟩
    · exact ⟨⟨s0 + 2 * i.1 + 1, by omega⟩, rfl, by dsimp only; omega⟩

lemma exists_stem_segment_matching {ι : Type*} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) (v : ι)
    (L t : ℕ) (h : 1 + 2 * t ≤ L) :
    ∃ M : Finset (Sym2 (ι ⊕ Fin L)), Audit.A2370s1.IsMatchingSet (Audit.A2370s1.attachPath G v L) M ∧
      M.card = t + 1 ∧ ∀ e ∈ M, ∀ x ∈ e, x = Sum.inl v ∨ ∃ j : Fin L, x = Sum.inr j := by
  classical
  obtain ⟨M1, h1, hcard1, hseg⟩ := exists_segment_matching G v L t 1 (by omega)
  have hL : 0 < L := by omega
  refine ⟨insert s(Sum.inl v, Sum.inr ⟨0, hL⟩) M1, ?_, ?_, ?_⟩
  · constructor
    · intro e0 he0 x y hxy
      rw [Finset.mem_insert] at he0
      rcases he0 with rfl | he1
      · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact h1.1 e0 he1 x y hxy
    · intro e0 he0 f0 hf0 hne x hx1 hx2
      rw [Finset.mem_insert] at he0 hf0
      rcases he0 with rfl | he1 <;> rcases hf0 with rfl | hf1
      · exact hne rfl
      · obtain ⟨j, hjx, hj1⟩ := hseg f0 hf1 x hx2
        simp only [Sym2.mem_iff] at hx1
        rcases hx1 with rfl | rfl
        · cases hjx
        · have hvv := congrArg Fin.val (Sum.inr.inj hjx)
          dsimp only at hvv
          omega
      · obtain ⟨j, hjx, hj1⟩ := hseg e0 he1 x hx1
        simp only [Sym2.mem_iff] at hx2
        rcases hx2 with rfl | rfl
        · cases hjx
        · have hvv := congrArg Fin.val (Sum.inr.inj hjx)
          dsimp only at hvv
          omega
      · exact h1.2 e0 he1 f0 hf1 hne x hx1 hx2
  · rw [Finset.card_insert_of_notMem, hcard1]
    intro hmem
    obtain ⟨j, hjx, hj1⟩ := hseg _ hmem (Sum.inl v) (by simp)
    cases hjx
  · intro e0 he0 x hx
    rw [Finset.mem_insert] at he0
    rcases he0 with rfl | he1
    · simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, hL⟩, rfl⟩
    · obtain ⟨j, hjx, -⟩ := hseg e0 he1 x hx
      exact Or.inr ⟨j, hjx⟩

lemma isMatchingSet_union {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι} {M₁ M₂ : Finset (Sym2 ι)}
    (h1 : Audit.A2370s1.IsMatchingSet G M₁) (h2 : Audit.A2370s1.IsMatchingSet G M₂)
    (hdisj : ∀ e ∈ M₁, ∀ f ∈ M₂, ∀ x, x ∈ e → x ∉ f) :
    Audit.A2370s1.IsMatchingSet G (M₁ ∪ M₂) ∧ (M₁ ∪ M₂).card = M₁.card + M₂.card := by
  classical
  have hdisjFin : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
    exact hdisj _ he1 _ he2 u (by simp) (by simp)
  refine ⟨?_, Finset.card_union_of_disjoint hdisjFin⟩
  constructor
  · intro e he x y hxy
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact h1.1 e he x y hxy
    · exact h2.1 e he x y hxy
  · intro e he f hf hne x hx1 hx2
    rw [Finset.mem_union] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h1.2 e he f hf hne x hx1 hx2
    · exact hdisj e he f hf x hx1 hx2
    · exact hdisj f hf e he x hx2 hx1
    · exact h2.2 e he f hf hne x hx1 hx2

lemma isMatchingSet_filter {ι : Type*} {G : SimpleGraph ι} {M : Finset (Sym2 ι)}
    (h : Audit.A2370s1.IsMatchingSet G M) (P : Sym2 ι → Prop) [DecidablePred P] :
    Audit.A2370s1.IsMatchingSet G (M.filter P) ∧
      Audit.A2370s1.IsMatchingSet G (M.filter (fun e => ¬P e)) := by
  constructor <;> constructor
  · intro e he x y hxy; exact h.1 e (Finset.mem_filter.mp he).1 x y hxy
  · intro e he f hf hne x hx1 hx2
    exact h.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne x hx1 hx2
  · intro e he x y hxy; exact h.1 e (Finset.mem_filter.mp he).1 x y hxy
  · intro e he f hf hne x hx1 hx2
    exact h.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne x hx1 hx2

noncomputable def matchingNumberUncovered {ι : Type*} [DecidableEq ι] [Fintype ι]
    (g : SimpleGraph ι) (v : ι) : ℕ :=
  letI : DecidablePred (fun M : Finset (Sym2 ι) =>
    Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e) := Classical.decPred _
  (Finset.univ.filter (fun M : Finset (Sym2 ι) =>
    Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e)).sup Finset.card

lemma matchingNumber_attachPath_le {ι : Type*} [DecidableEq ι] [Fintype ι] (g : SimpleGraph ι) (v : ι)
    (p : ℕ) (hp : 2 ≤ p) :
    Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) ≤
      max (Audit.A2370s1.matchingNumber g + p / 2) (matchingNumberUncovered g v + (p - p / 2)) := by
  classical
  unfold Audit.A2370s1.matchingNumber
  apply Finset.sup_le
  intro M hMmem
  have hM : Audit.A2370s1.IsMatchingSet (Audit.A2370s1.attachPath g v p) M :=
    (Finset.mem_filter.mp hMmem).2
  set M1 := M.filter (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl a) with hM1def
  set M2 := M.filter (fun e => ¬∀ x ∈ e, ∃ a, x = Sum.inl a) with hM2def
  have hcard : M1.card + M2.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl a)
  obtain ⟨hM1, hM2⟩ := isMatchingSet_filter hM (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl a)
  have hM1end : ∀ e ∈ M1, ∀ x ∈ e, ∃ a, x = Sum.inl a := fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨M10, hM10, hcard10, hcov10⟩ := exists_base_matching_of_inlOnly hM1 hM1end
  have hdisjM : ∀ e ∈ M1, ∀ f ∈ M2, e ≠ f := by
    intro e he f hf hEq
    subst hEq
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp he).2
  have hclass : ∀ e ∈ M2, ∀ x ∈ e, (∃ j : Fin p, x = Sum.inr j) ∨ x = Sum.inl v := by
    intro e he x hx
    obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
    have hadj := hM.1 _ (Finset.mem_filter.mp he).1 u w rfl
    have hnot1 := (Finset.mem_filter.mp he).2
    rw [Sym2.mem_iff] at hx
    obtain (a | a) := u <;> obtain (b | b) := w
    · exfalso
      apply hnot1
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨rfl, -⟩ := hadj
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨b, rfl⟩
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨rfl, -⟩ := hadj
      rcases hx with rfl | rfl
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr rfl
    · rcases hx with rfl | rfl
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
  by_cases hcov : ∃ e ∈ M1, Sum.inl v ∈ e
  · have hle0 : M10.card ≤ Audit.A2370s1.matchingNumber g := by
      unfold Audit.A2370s1.matchingNumber
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM10⟩)
    have hM2bound : M2.card ≤ p / 2 := by
      have hUcard : ((Finset.univ : Finset (Fin p)).image (Sum.inr : Fin p → ι ⊕ Fin p)).card = p := by
        simp [Finset.card_image_of_injective _ Sum.inr_injective]
      have hcount := two_mul_card_le_of_matching hM2 (Finset.univ.image (Sum.inr : Fin p → ι ⊕ Fin p)) (by
        intro e he x hx
        rcases hclass e he x hx with ⟨j, hjx⟩ | hxv
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjx.symm⟩
        · exfalso
          obtain ⟨e1, he1, hv1⟩ := hcov
          subst hxv
          exact hM.2 e1 (Finset.mem_filter.mp he1).1 e (Finset.mem_filter.mp he).1
            (hdisjM e1 he1 e he) (Sum.inl v) hv1 hx)
      have hcount2 : 2 * M2.card ≤ p := le_trans hcount hUcard.le
      omega
    calc M.card = M1.card + M2.card := hcard.symm
      _ = M10.card + M2.card := by rw [hcard10]
      _ ≤ Audit.A2370s1.matchingNumber g + p / 2 := add_le_add hle0 hM2bound
      _ ≤ max (Audit.A2370s1.matchingNumber g + p / 2)
          (matchingNumberUncovered g v + (p - p / 2)) := le_max_left _ _
  · have hnotcov : ∀ e ∈ M1, Sum.inl v ∉ e := fun e he hv => hcov ⟨e, he, hv⟩
    have hle1 : M10.card ≤ matchingNumberUncovered g v := by
      unfold matchingNumberUncovered
      letI : DecidablePred (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e) := Classical.decPred _
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM10,
        fun e he hv => hcov ((hcov10 v).mpr ⟨e, he, hv⟩)⟩)
    have hM2bound : M2.card ≤ p - p / 2 := by
      have hUcard : (insert (Sum.inl v) ((Finset.univ : Finset (Fin p)).image (Sum.inr : Fin p → ι ⊕ Fin p))).card = p + 1 := by
        rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Sum.inr_injective]
        · simp
        · intro hmem
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
          cases hj
      have hcount := two_mul_card_le_of_matching hM2
        (insert (Sum.inl v) ((Finset.univ : Finset (Fin p)).image (Sum.inr : Fin p → ι ⊕ Fin p))) (by
        intro e he x hx
        rcases hclass e he x hx with ⟨j, hjx⟩ | hxv
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjx.symm⟩))
        · exact Finset.mem_insert.mpr (Or.inl hxv))
      have hcount2 : 2 * M2.card ≤ p + 1 := le_trans hcount hUcard.le
      omega
    calc M.card = M1.card + M2.card := hcard.symm
      _ = M10.card + M2.card := by rw [hcard10]
      _ ≤ matchingNumberUncovered g v + (p - p / 2) := add_le_add hle1 hM2bound
      _ ≤ max (Audit.A2370s1.matchingNumber g + p / 2)
          (matchingNumberUncovered g v + (p - p / 2)) := le_max_right _ _

lemma le_matchingNumber_attachPath {ι : Type*} [DecidableEq ι] [Fintype ι] (g : SimpleGraph ι) (v : ι)
    (p : ℕ) (hp : 2 ≤ p) :
    max (Audit.A2370s1.matchingNumber g + p / 2) (matchingNumberUncovered g v + (p - p / 2)) ≤
      Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) := by
  classical
  refine max_le ?_ ?_
  · have hne0 : (Finset.univ.filter (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e he => absurd he (Finset.notMem_empty e),
        fun e he => absurd he (Finset.notMem_empty e)⟩⟩
    obtain ⟨M0, hM0mem, hM0card⟩ :=
      Finset.exists_mem_eq_sup _ hne0 Finset.card
    have ha0 : Audit.A2370s1.matchingNumber g = M0.card := hM0card
    have hM0 : Audit.A2370s1.IsMatchingSet g M0 := (Finset.mem_filter.mp hM0mem).2
    obtain ⟨hM0', hcard0', hend0'⟩ := isMatchingSet_attach_inl hM0
    obtain ⟨Mseg, hseg, hcardseg, hsegend⟩ := exists_segment_matching g v p (p / 2) 0 (by omega)
    obtain ⟨hunion, hcardunion⟩ := isMatchingSet_union hM0' hseg (by
      intro e he f hf x hx1 hx2
      obtain ⟨a, hxa⟩ := hend0' e he x hx1
      obtain ⟨j, hjx, -⟩ := hsegend f hf x hx2
      rw [hxa] at hjx
      cases hjx)
    have hle : (M0.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin p)) ∪ Mseg).card ≤
        Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) := by
      unfold Audit.A2370s1.matchingNumber
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion⟩)
    rw [hcardunion, hcard0', hcardseg] at hle
    rw [ha0]
    exact hle
  · have hne1 : (Finset.univ.filter (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun e he => absurd he (Finset.notMem_empty e),
          fun e he => absurd he (Finset.notMem_empty e)⟩,
        fun e he => absurd he (Finset.notMem_empty e)⟩⟩
    obtain ⟨M1, hM1mem, hM1card⟩ :=
      Finset.exists_mem_eq_sup _ hne1 Finset.card
    have ha1 : matchingNumberUncovered g v = M1.card := by
      unfold matchingNumberUncovered
      rw [← hM1card]
      congr 1
      ext M
      simp [Finset.mem_filter]
    obtain ⟨hM1, hM1unc⟩ := (Finset.mem_filter.mp hM1mem).2
    obtain ⟨hM1', hcard1', -⟩ := isMatchingSet_attach_inl hM1
    obtain ⟨Mroot, hroot, hcardroot, hrootend⟩ :=
      exists_stem_segment_matching g v p (p - p / 2 - 1) (by omega)
    have hrootcard : Mroot.card = p - p / 2 := by
      rw [hcardroot]
      omega
    obtain ⟨hunion, hcardunion⟩ := isMatchingSet_union hM1' hroot (by
      intro e he f hf x hx1 hx2
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', ha'e0, ha'x⟩ := Sym2.mem_map.mp hx1
      have hav : a' ≠ v := fun hh => hM1unc e0 he0 (hh ▸ ha'e0)
      rcases hrootend f hf x hx2 with hxv | ⟨j, hjx⟩
      · exact hav (Sum.inl.inj (ha'x.trans hxv))
      · cases ha'x.trans hjx)
    have hle : (M1.image (Sym2.map (Sum.inl : ι → ι ⊕ Fin p)) ∪ Mroot).card ≤
        Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) := by
      unfold Audit.A2370s1.matchingNumber
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion⟩)
    rw [hcardunion, hcard1', hrootcard] at hle
    rw [ha1]
    exact hle



lemma matchingNumber_attachPath2_le {ι : Type*} [DecidableEq ι] [Fintype ι] (g : SimpleGraph ι) (v : ι)
    (p : ℕ) (hp : 2 ≤ p) :
    Audit.A2370s1.matchingNumber
        (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)) ≤
      max (Audit.A2370s1.matchingNumber g + p / 2) (matchingNumberUncovered g v + (p - p / 2)) := by
  classical
  unfold Audit.A2370s1.matchingNumber
  apply Finset.sup_le
  intro M hMmem
  have hM : Audit.A2370s1.IsMatchingSet
      (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)) M :=
    (Finset.mem_filter.mp hMmem).2
  set M1 := M.filter (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl (Sum.inl a)) with hM1def
  set M2 := M.filter (fun e => ¬∀ x ∈ e, ∃ a, x = Sum.inl (Sum.inl a)) with hM2def
  have hcard : M1.card + M2.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl (Sum.inl a))
  obtain ⟨hM1, hM2⟩ := isMatchingSet_filter hM (fun e => ∀ x ∈ e, ∃ a, x = Sum.inl (Sum.inl a))
  have hM1end : ∀ e ∈ M1, ∀ x ∈ e, ∃ a, x = Sum.inl (Sum.inl a) :=
    fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨Mmid, hMmid, hcardmid, hcovmid⟩ := exists_base_matching_of_inlOnly hM1 (by
    intro e he x hx
    obtain ⟨a, ha⟩ := hM1end e he x hx
    exact ⟨Sum.inl a, ha⟩)
  have hMmidend : ∀ e ∈ Mmid, ∀ x ∈ e, ∃ a, x = Sum.inl a := by
    intro e he x hx
    obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
    rw [Sym2.mem_iff] at hx
    obtain (a | a) := u <;> obtain (b | b) := w
    · rcases hx with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    · rcases hx with rfl | rfl
      · exact ⟨a, rfl⟩
      · exfalso
        obtain ⟨e1, he1, hx1⟩ := (hcovmid (Sum.inr b)).mpr ⟨_, he, by simp⟩
        obtain ⟨c, hc⟩ := hM1end e1 he1 _ hx1
        cases Sum.inl.inj hc
    · rcases hx with rfl | rfl
      · exfalso
        obtain ⟨e1, he1, hx1⟩ := (hcovmid (Sum.inr a)).mpr ⟨_, he, by simp⟩
        obtain ⟨c, hc⟩ := hM1end e1 he1 _ hx1
        cases Sum.inl.inj hc
      · exact ⟨b, rfl⟩
    · rcases hx with rfl | rfl
      · exfalso
        obtain ⟨e1, he1, hx1⟩ := (hcovmid (Sum.inr a)).mpr ⟨_, he, by simp⟩
        obtain ⟨c, hc⟩ := hM1end e1 he1 _ hx1
        cases Sum.inl.inj hc
      · exfalso
        obtain ⟨e1, he1, hx1⟩ := (hcovmid (Sum.inr b)).mpr ⟨_, he, by simp⟩
        obtain ⟨c, hc⟩ := hM1end e1 he1 _ hx1
        cases Sum.inl.inj hc
  obtain ⟨M10, hM10, hcard10, hcov10⟩ := exists_base_matching_of_inlOnly hMmid hMmidend
  have hcardM10 : M10.card = M1.card := by rw [hcard10, hcardmid]
  have hdisjM : ∀ e ∈ M1, ∀ f ∈ M2, e ≠ f := by
    intro e he f hf hEq
    subst hEq
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp he).2
  have hclass : ∀ e ∈ M2, ∀ x ∈ e,
      x = Sum.inl (Sum.inl v) ∨ (∃ b : Fin 2, x = Sum.inl (Sum.inr b)) ∨
        (∃ j : Fin (p - 2), x = Sum.inr j) := by
    intro e he x hx
    obtain ⟨⟨u, w⟩, rfl⟩ := Quot.exists_rep e
    have hadj := hM.1 _ (Finset.mem_filter.mp he).1 u w rfl
    have hnot1 := (Finset.mem_filter.mp he).2
    rw [Sym2.mem_iff] at hx
    obtain ((a | b) | c) := u <;> obtain ((d | e) | f) := w
    · exfalso
      apply hnot1
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨d, rfl⟩
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨rfl, -⟩ := hadj
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨h1, -⟩ := hadj
      have hav : a = v := Sum.inl.inj h1
      subst hav
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨f, rfl⟩)
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨rfl, -⟩ := hadj
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl ⟨b, rfl⟩)
      · exact Or.inl rfl
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inl ⟨b, rfl⟩)
      · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨h1, -⟩ := hadj
      cases h1
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨h1, -⟩ := hadj
      have hav : d = v := Sum.inl.inj h1
      subst hav
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
      · exact Or.inl rfl
    · simp only [Audit.A2370s1.attachPath, Audit.A2370s1.attachAdj] at hadj
      obtain ⟨h1, -⟩ := hadj
      cases h1
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
      · exact Or.inr (Or.inr ⟨f, rfl⟩)
  by_cases hcov : ∃ e ∈ M1, Sum.inl (Sum.inl v) ∈ e
  · have hle0 : M10.card ≤ Audit.A2370s1.matchingNumber g := by
      unfold Audit.A2370s1.matchingNumber
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM10⟩)
    have hM2bound : M2.card ≤ p / 2 := by
      have hUcard : ((insert (Sum.inl (Sum.inr (⟨0, by norm_num⟩ : Fin 2))) (insert (Sum.inl (Sum.inr (⟨1, by norm_num⟩ : Fin 2))) ((Finset.univ : Finset (Fin (p - 2))).image (Sum.inr : Fin (p - 2) → (ι ⊕ Fin 2) ⊕ Fin (p - 2)))) : Finset ((ι ⊕ Fin 2) ⊕ Fin (p - 2)))).card = p := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
        · omega
        · intro hmem
          obtain ⟨j, -, hh⟩ := Finset.mem_image.mp hmem
          cases hh
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hh | hmem
          · have hvv := congrArg Fin.val (Sum.inr.inj (Sum.inl.inj hh))
            dsimp only at hvv
            omega
          · obtain ⟨j, -, hh⟩ := Finset.mem_image.mp hmem
            cases hh
      have hcount := two_mul_card_le_of_matching hM2 (insert (Sum.inl (Sum.inr (⟨0, by norm_num⟩ : Fin 2))) (insert (Sum.inl (Sum.inr (⟨1, by norm_num⟩ : Fin 2))) ((Finset.univ : Finset (Fin (p - 2))).image (Sum.inr : Fin (p - 2) → (ι ⊕ Fin 2) ⊕ Fin (p - 2)))) : Finset ((ι ⊕ Fin 2) ⊕ Fin (p - 2))) (by
        intro e he x hx
        rcases hclass e he x hx with hxv | ⟨b, hxb⟩ | ⟨j, hjx⟩
        · exfalso
          obtain ⟨e1, he1, hv1⟩ := hcov
          subst hxv
          exact hM.2 e1 (Finset.mem_filter.mp he1).1 e (Finset.mem_filter.mp he).1
            (hdisjM e1 he1 e he) _ hv1 hx
        · have hbv : b = ⟨0, by norm_num⟩ ∨ b = ⟨1, by norm_num⟩ := by
            have hb2 := b.isLt
            have hvv : b.val = 0 ∨ b.val = 1 := by omega
            rcases hvv with hvv | hvv
            · exact Or.inl (Fin.ext hvv)
            · exact Or.inr (Fin.ext hvv)
          rcases hbv with hbv | hbv
          · exact Finset.mem_insert.mpr (Or.inl (by rw [hxb, hbv]))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by rw [hxb, hbv]))))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjx.symm⟩)))))
      have hcount2 : 2 * M2.card ≤ p := le_trans hcount hUcard.le
      omega
    calc M.card = M1.card + M2.card := hcard.symm
      _ = M10.card + M2.card := by rw [hcardM10]
      _ ≤ Audit.A2370s1.matchingNumber g + p / 2 := add_le_add hle0 hM2bound
      _ ≤ max (Audit.A2370s1.matchingNumber g + p / 2)
          (matchingNumberUncovered g v + (p - p / 2)) := le_max_left _ _
  · have hle1 : M10.card ≤ matchingNumberUncovered g v := by
      unfold matchingNumberUncovered
      letI : DecidablePred (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e) := Classical.decPred _
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM10,
        fun e he hv => hcov ((hcovmid (Sum.inl v)).mpr ((hcov10 v).mpr ⟨e, he, hv⟩))⟩)
    have hM2bound : M2.card ≤ p - p / 2 := by
      have hUcard : (insert (Sum.inl (Sum.inl v)) (insert (Sum.inl (Sum.inr (⟨0, by norm_num⟩ : Fin 2))) (insert (Sum.inl (Sum.inr (⟨1, by norm_num⟩ : Fin 2))) ((Finset.univ : Finset (Fin (p - 2))).image (Sum.inr : Fin (p - 2) → (ι ⊕ Fin 2) ⊕ Fin (p - 2)))) : Finset ((ι ⊕ Fin 2) ⊕ Fin (p - 2)))).card = p + 1 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
        · omega
        · intro hmem
          obtain ⟨j, -, hh⟩ := Finset.mem_image.mp hmem
          cases hh
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hh | hmem
          · have hvv := congrArg Fin.val (Sum.inr.inj (Sum.inl.inj hh))
            dsimp only at hvv
            omega
          · obtain ⟨j, -, hh⟩ := Finset.mem_image.mp hmem
            cases hh
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hh | hmem
          · cases Sum.inl.inj hh
          · rcases Finset.mem_insert.mp hmem with hh | hmem
            · cases Sum.inl.inj hh
            · obtain ⟨j, -, hh⟩ := Finset.mem_image.mp hmem
              cases hh
      have hcount := two_mul_card_le_of_matching hM2 (insert (Sum.inl (Sum.inl v)) (insert (Sum.inl (Sum.inr (⟨0, by norm_num⟩ : Fin 2))) (insert (Sum.inl (Sum.inr (⟨1, by norm_num⟩ : Fin 2))) ((Finset.univ : Finset (Fin (p - 2))).image (Sum.inr : Fin (p - 2) → (ι ⊕ Fin 2) ⊕ Fin (p - 2)))) : Finset ((ι ⊕ Fin 2) ⊕ Fin (p - 2)))) (by
        intro e he x hx
        rcases hclass e he x hx with hxv | ⟨b, hxb⟩ | ⟨j, hjx⟩
        · exact Finset.mem_insert.mpr (Or.inl hxv)
        · have hbv : b = ⟨0, by norm_num⟩ ∨ b = ⟨1, by norm_num⟩ := by
            have hb2 := b.isLt
            have hvv : b.val = 0 ∨ b.val = 1 := by omega
            rcases hvv with hvv | hvv
            · exact Or.inl (Fin.ext hvv)
            · exact Or.inr (Fin.ext hvv)
          rcases hbv with hbv | hbv
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by rw [hxb, hbv]))))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by rw [hxb, hbv]))))))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjx.symm⟩)))))))
      have hcount2 : 2 * M2.card ≤ p + 1 := le_trans hcount hUcard.le
      omega
    calc M.card = M1.card + M2.card := hcard.symm
      _ = M10.card + M2.card := by rw [hcardM10]
      _ ≤ matchingNumberUncovered g v + (p - p / 2) := add_le_add hle1 hM2bound
      _ ≤ max (Audit.A2370s1.matchingNumber g + p / 2)
          (matchingNumberUncovered g v + (p - p / 2)) := le_max_right _ _

lemma le_matchingNumber_attachPath2 {ι : Type*} [DecidableEq ι] [Fintype ι] (g : SimpleGraph ι) (v : ι)
    (p : ℕ) (hp : 2 ≤ p) :
    max (Audit.A2370s1.matchingNumber g + p / 2) (matchingNumberUncovered g v + (p - p / 2)) ≤
      Audit.A2370s1.matchingNumber
        (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)) := by
  classical
  refine max_le ?_ ?_
  · have hne0 : (Finset.univ.filter (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e he => absurd he (Finset.notMem_empty e),
        fun e he => absurd he (Finset.notMem_empty e)⟩⟩
    obtain ⟨M0, hM0mem, hM0card⟩ :=
      Finset.exists_mem_eq_sup _ hne0 Finset.card
    have ha0 : Audit.A2370s1.matchingNumber g = M0.card := hM0card
    have hM0 : Audit.A2370s1.IsMatchingSet g M0 := (Finset.mem_filter.mp hM0mem).2
    obtain ⟨hM0mid, hcard0mid, -⟩ := isMatchingSet_attach_inl hM0
    obtain ⟨hM0'', hcard0'', -⟩ := isMatchingSet_attach_inl (G := Audit.A2370s1.attachPath g v 2)
      (v := Sum.inl v) (L := p - 2) hM0mid
    obtain ⟨Mseg2, hseg2, hcardseg2, hseg2end⟩ := exists_segment_matching g v 2 1 0 (by omega)
    obtain ⟨hMseg2'', hcardseg2'', -⟩ := isMatchingSet_attach_inl (G := Audit.A2370s1.attachPath g v 2)
      (v := Sum.inl v) (L := p - 2) hseg2
    obtain ⟨MsegTop, hsegTop, hcardsegTop, hsegTopend⟩ :=
      exists_segment_matching (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2) ((p - 2) / 2) 0 (by omega)
    obtain ⟨hunion1, hcardunion1⟩ := isMatchingSet_union hM0'' hMseg2'' (by
      intro e he f hf x hx1 hx2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b, hbex, hbx⟩ := Sym2.mem_map.mp hx1
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨a, hae0, hax⟩ := Sym2.mem_map.mp hbex
      obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨b2, hb2ex, hb2x⟩ := Sym2.mem_map.mp hx2
      obtain ⟨j, hbj, -⟩ := hseg2end f1 hf1 b2 hb2ex
      have hEq : Sum.inl (Sum.inl a) = Sum.inl (Sum.inr j) :=
        (congrArg Sum.inl hax).trans (hbx.trans (hb2x.symm.trans (congrArg Sum.inl hbj)))
      cases Sum.inl.inj hEq)
    obtain ⟨hunion, hcardunion⟩ := isMatchingSet_union hunion1 hsegTop (by
      intro e he f hf x hx1 hx2
      obtain ⟨j, hjx, -⟩ := hsegTopend f hf x hx2
      rw [Finset.mem_union] at he
      rcases he with he | he
      · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b, hbex, hbx⟩ := Sym2.mem_map.mp hx1
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨a, hae0, hax⟩ := Sym2.mem_map.mp hbex
        have hEq : Sum.inl (Sum.inl a) = Sum.inr j :=
          (congrArg Sum.inl hax).trans (hbx.trans hjx)
        cases hEq
      · obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b2, hb2ex, hb2x⟩ := Sym2.mem_map.mp hx1
        obtain ⟨j2, hbj2, -⟩ := hseg2end f1 hf1 b2 hb2ex
        have hEq : Sum.inl (Sum.inr j2) = Sum.inr j :=
          (congrArg Sum.inl hbj2).symm.trans (hb2x.trans hjx)
        cases hEq)
    have hle := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion⟩)
    rw [hcardunion, hcardunion1, hcard0'', hcard0mid, hcardseg2'', hcardseg2, hcardsegTop] at hle
    rw [ha0]
    exact le_trans (by omega) hle
  · have hne1 : (Finset.univ.filter (fun M : Finset (Sym2 ι) =>
        Audit.A2370s1.IsMatchingSet g M ∧ ∀ e ∈ M, v ∉ e)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun e he => absurd he (Finset.notMem_empty e),
          fun e he => absurd he (Finset.notMem_empty e)⟩,
        fun e he => absurd he (Finset.notMem_empty e)⟩⟩
    obtain ⟨M1, hM1mem, hM1card⟩ :=
      Finset.exists_mem_eq_sup _ hne1 Finset.card
    have ha1 : matchingNumberUncovered g v = M1.card := by
      unfold matchingNumberUncovered
      rw [← hM1card]
      congr 1
      ext M
      simp [Finset.mem_filter]
    obtain ⟨hM1, hM1unc⟩ := (Finset.mem_filter.mp hM1mem).2
    obtain ⟨hM1mid, hcard1mid, -⟩ := isMatchingSet_attach_inl hM1
    obtain ⟨hM1'', hcard1'', -⟩ := isMatchingSet_attach_inl (G := Audit.A2370s1.attachPath g v 2)
      (v := Sum.inl v) (L := p - 2) hM1mid
    obtain ⟨Mseg2, hseg2, hcardseg2, hseg2end⟩ := exists_segment_matching g v 2 1 0 (by omega)
    obtain ⟨hMseg2'', hcardseg2'', -⟩ := isMatchingSet_attach_inl (G := Audit.A2370s1.attachPath g v 2)
      (v := Sum.inl v) (L := p - 2) hseg2
    by_cases hp2 : p = 2
    · obtain ⟨hunion, hcardunion⟩ := isMatchingSet_union hM1'' hMseg2'' (by
        intro e he f hf x hx1 hx2
        obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b, hbex, hbx⟩ := Sym2.mem_map.mp hx1
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨a, hae0, hax⟩ := Sym2.mem_map.mp hbex
        obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨b2, hb2ex, hb2x⟩ := Sym2.mem_map.mp hx2
        obtain ⟨j, hbj, -⟩ := hseg2end f1 hf1 b2 hb2ex
        have hEq : Sum.inl (Sum.inl a) = Sum.inl (Sum.inr j) :=
          (congrArg Sum.inl hax).trans (hbx.trans (hb2x.symm.trans (congrArg Sum.inl hbj)))
        cases Sum.inl.inj hEq)
      have hle := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion⟩)
      rw [hcardunion, hcard1'', hcard1mid, hcardseg2'', hcardseg2] at hle
      rw [ha1]
      exact le_trans (by omega) hle
    · have hp3 : 3 ≤ p := by omega
      obtain ⟨MrootTop, hrootTop, hcardrootTop, hrootTopend⟩ :=
        exists_stem_segment_matching (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)
          (p - p / 2 - 2) (by omega)
      have hrootcard : MrootTop.card = p - p / 2 - 1 := by
        rw [hcardrootTop]
        omega
      obtain ⟨hunion1, hcardunion1⟩ := isMatchingSet_union hM1'' hMseg2'' (by
        intro e he f hf x hx1 hx2
        obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b, hbex, hbx⟩ := Sym2.mem_map.mp hx1
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨a, hae0, hax⟩ := Sym2.mem_map.mp hbex
        obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨b2, hb2ex, hb2x⟩ := Sym2.mem_map.mp hx2
        obtain ⟨j, hbj, -⟩ := hseg2end f1 hf1 b2 hb2ex
        have hEq : Sum.inl (Sum.inl a) = Sum.inl (Sum.inr j) :=
          (congrArg Sum.inl hax).trans (hbx.trans (hb2x.symm.trans (congrArg Sum.inl hbj)))
        cases Sum.inl.inj hEq)
      obtain ⟨hunion, hcardunion⟩ := isMatchingSet_union hunion1 hrootTop (by
        intro e he f hf x hx1 hx2
        rw [Finset.mem_union] at he
        rcases he with he | he
        · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨b, hbex, hbx⟩ := Sym2.mem_map.mp hx1
          obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
          obtain ⟨a, hae0, hax⟩ := Sym2.mem_map.mp hbex
          have hav : a ≠ v := fun hh => hM1unc e0 he0 (hh ▸ hae0)
          rcases hrootTopend f hf x hx2 with hxv | ⟨j, hjx⟩
          · have hEq : Sum.inl (Sum.inl a) = Sum.inl (Sum.inl v) :=
              (congrArg Sum.inl hax).trans (hbx.trans hxv)
            exact hav (Sum.inl.inj (Sum.inl.inj hEq))
          · have hEq : Sum.inl (Sum.inl a) = Sum.inr j :=
              (congrArg Sum.inl hax).trans (hbx.trans hjx)
            cases hEq
        · obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨b2, hb2ex, hb2x⟩ := Sym2.mem_map.mp hx1
          obtain ⟨j2, hbj2, -⟩ := hseg2end f1 hf1 b2 hb2ex
          rcases hrootTopend f hf x hx2 with hxv | ⟨j, hjx⟩
          · have hEq : Sum.inl (Sum.inr j2) = Sum.inl (Sum.inl v) :=
              (congrArg Sum.inl hbj2).symm.trans (hb2x.trans hxv)
            cases Sum.inl.inj hEq
          · have hEq : Sum.inl (Sum.inr j2) = Sum.inr j :=
              (congrArg Sum.inl hbj2).symm.trans (hb2x.trans hjx)
            cases hEq)
      have hle := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion⟩)
      rw [hcardunion, hcardunion1, hcard1'', hcard1mid, hcardseg2'', hcardseg2, hrootcard] at hle
      rw [ha1]
      exact le_trans (by omega) hle

lemma matchingNumber_attachPath_eq {ι : Type*} [DecidableEq ι] [Fintype ι] (g : SimpleGraph ι) (v : ι)
    (p : ℕ) (hp : 2 ≤ p) :
    Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) =
      Audit.A2370s1.matchingNumber
        (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)) := by
  have hT : Audit.A2370s1.matchingNumber (Audit.A2370s1.attachPath g v p) =
      max (Audit.A2370s1.matchingNumber g + p / 2)
        (matchingNumberUncovered g v + (p - p / 2)) :=
    le_antisymm (matchingNumber_attachPath_le g v p hp) (le_matchingNumber_attachPath g v p hp)
  have hT2 : Audit.A2370s1.matchingNumber
        (Audit.A2370s1.attachPath (Audit.A2370s1.attachPath g v 2) (Sum.inl v) (p - 2)) =
      max (Audit.A2370s1.matchingNumber g + p / 2)
        (matchingNumberUncovered g v + (p - p / 2)) :=
    le_antisymm (matchingNumber_attachPath2_le g v p hp) (le_matchingNumber_attachPath2 g v p hp)
  rw [hT, hT2]

theorem solution : Audit.A2370.claim_1 ↔ Audit.A2370s1.claim_1 := by
  constructor
  · intro hOrig α hα0 hα1 N p hp T1 hT1 v
    obtain ⟨q, rfl⟩ : ∃ q, p = 2 + q := ⟨p - 2, by omega⟩
    classical
    have hlt := hOrig N q T1 v α hT1 hα0 hα1
    refine ⟨matchingNumber_attachPath_eq T1 v (2 + q) (by omega), ?_⟩
    rw [← alphaRadius_false_eq T1 v α hα0 hα1, ← alphaRadius_true_eq T1 v α hα0 hα1,
      show (2 + q) - 2 = q by omega]
    exact hlt
  · intro hOurs n q g inst root α hT hα0 hα1
    have h := hOurs α hα0 hα1 n (2 + q) (by omega) g hT root
    rw [show (2 + q) - 2 = q by omega] at h
    rw [alphaRadius_false_eq g root α hα0 hα1, alphaRadius_true_eq g root α hα0 hα1]
    exact h.2

end Sub.S4555
