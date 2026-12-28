import Mathlib
import Audit.A9073

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10648

open scoped BigOperators Matrix

private lemma fin_cast_val {a b : ℕ} (h : a = b) (k : Fin a) :
    (cast (congrArg Fin h) k).val = k.val := by
  subst h
  rfl

private lemma eigenList_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A9073.eigenList M hM = List.ofFn hM.eigenvalues₀ := by
  classical
  set n := Fintype.card V
  let e : V ≃ Fin n := (Fintype.equivOfCardEq (Fintype.card_fin n)).symm
  have hmult : (Audit.A9073.eigenList M hM : Multiset ℝ) = ↑(List.ofFn hM.eigenvalues₀) := by
    unfold Audit.A9073.eigenList
    rw [Multiset.sort_eq]
    have hV : (Finset.univ.val : Multiset V) =
        (Finset.univ.val : Multiset (Fin n)).map (e.symm : Fin n → V) := by
      have h := Finset.univ_map_equiv_to_embedding e.symm
      rw [← h]
      simp
    rw [hV, Multiset.map_map]
    have hcomp : (hM.eigenvalues ∘ (e.symm : Fin n → V)) = hM.eigenvalues₀ := by
      funext i
      change hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin n)).symm (e.symm i)) =
        hM.eigenvalues₀ i
      have he : (Fintype.equivOfCardEq (Fintype.card_fin n)).symm = e := rfl
      rw [he]
      simp
    rw [hcomp, Fin.univ_val_map]
  have hperm : (Audit.A9073.eigenList M hM).Perm (List.ofFn hM.eigenvalues₀) :=
    Multiset.coe_eq_coe.mp hmult
  have h1 : (Audit.A9073.eigenList M hM).SortedGE := by
    unfold Audit.A9073.eigenList
    have hp := Multiset.pairwise_sort (s := (Finset.univ.val.map hM.eigenvalues : Multiset ℝ))
      (r := fun a b : ℝ => b ≤ a)
    rw [List.sortedGE_iff_pairwise]
    exact hp
  have h2 : (List.ofFn hM.eigenvalues₀).SortedGE := by
    rw [List.sortedGE_ofFn_iff]
    exact hM.eigenvalues₀_antitone
  exact hperm.eq_of_sortedGE h1 h2

private lemma lambdaKG_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (k : Fin (Fintype.card V)) :
    Audit.A9073.lambdaKG G α k =
      (Audit.A9073.aMatrix_isHermitian G α).eigenvalues₀ k := by
  unfold Audit.A9073.lambdaKG Audit.A9073.lambdaK
  set hM := Audit.A9073.aMatrix_isHermitian G α
  have heq := eigenList_eq (Audit.A9073.aMatrix G α) hM
  have h1 : (Audit.A9073.eigenList (Audit.A9073.aMatrix G α) hM).get
      (by rw [Audit.A9073.eigenList_length]; exact k) =
      (List.ofFn hM.eigenvalues₀)[k.val]'(by simp) := by
    rw [List.get_eq_getElem]
    simp only [heq]
    congr 1
    exact fin_cast_val (Audit.A9073.eigenList_length (Audit.A9073.aMatrix G α) hM).symm k
  rw [h1, List.getElem_ofFn]

private lemma lap_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    dotProduct x ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i - x j) ^ 2 := by
  have hsum_deg :
      ∀ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j = (G.degree i : ℝ) := by
    intro i
    simpa [SimpleGraph.adjMatrix_apply] using
      (show (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) by
        rw [Finset.sum_boole]
        congr 1
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        congr 1
        ext j
        simp)
  have hdeg :
      dotProduct x ((SimpleGraph.degMatrix ℝ G).mulVec x) =
        ∑ i : V, (G.degree i : ℝ) * x i ^ 2 := by
    simp [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hadj :
      dotProduct x ((SimpleGraph.adjMatrix ℝ G).mulVec x) =
        ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have hleft :
      ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x i ^ 2 =
        ∑ i : V, (G.degree i : ℝ) * x i ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_mul, hsum_deg i]
  have hright :
      ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x j ^ 2 =
        ∑ j : V, (G.degree j : ℝ) * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsym : ∀ i : V, SimpleGraph.adjMatrix ℝ G i j = SimpleGraph.adjMatrix ℝ G j i := by
      intro i
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    rw [← Finset.sum_mul, hsum_deg j]
  have hexpand :
      ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i - x j) ^ 2 =
        (∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x i ^ 2) +
        (∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x j ^ 2) -
        2 * (∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i * x j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hdeg, hadj, hexpand, hleft, hright]
  ring

private lemma lap_quad_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ dotProduct x ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec x) := by
  rw [lap_quad_eq]
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg ?_
  intro i _
  refine Finset.sum_nonneg ?_
  intro j _
  have ha : 0 ≤ SimpleGraph.adjMatrix ℝ G i j := by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  exact mul_nonneg ha (sq_nonneg _)

private lemma const_of_lap_quad_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {x : V → ℝ}
    (h0 : dotProduct x ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec x) = 0) :
    ∀ u v : V, x u = x v := by
  rw [lap_quad_eq] at h0
  have hsum0 : ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i - x j) ^ 2 = 0 := by
    linarith
  have hadj_eq : ∀ i j : V, G.Adj i j → x i = x j := by
    intro i j hij
    have hnn_outer : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V, SimpleGraph.adjMatrix ℝ G a b * (x a - x b) ^ 2 := by
      intro a _
      refine Finset.sum_nonneg ?_
      intro b _
      have ha : 0 ≤ SimpleGraph.adjMatrix ℝ G a b := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      exact mul_nonneg ha (sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hsum0 i (Finset.mem_univ i)
    have hnn_inner : ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ SimpleGraph.adjMatrix ℝ G i b * (x i - x b) ^ 2 := by
      intro b _
      have ha : 0 ≤ SimpleGraph.adjMatrix ℝ G i b := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      exact mul_nonneg ha (sq_nonneg _)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hi0 j (Finset.mem_univ j)
    simp only [SimpleGraph.adjMatrix_apply, hij, ↓reduceIte, one_mul] at hij0
    have hsub0 : x i - x j = 0 := sq_eq_zero_iff.mp hij0
    linarith
  have hwalk_eq : ∀ {u v : V}, G.Walk u v → x u = x v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_eq _ _ h).trans ih
  intro u v
  exact hwalk_eq (hconn u v).some

private lemma aMatrix_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) :
    Audit.A9073.aMatrix G α - Audit.A9073.aMatrix G β =
      (α - β) • (SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G) := by
  ext i j
  simp [Audit.A9073.aMatrix]
  split_ifs <;> ring

private lemma aMatrix_mulVec_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ c : ℝ) (v : V) :
    ((Audit.A9073.aMatrix G γ).mulVec (fun _ => c)) v = c * (G.degree v : ℝ) := by
  have hsum_deg : ∑ j : V, SimpleGraph.adjMatrix ℝ G v j = (G.degree v : ℝ) := by
    simpa [SimpleGraph.adjMatrix_apply] using
      (show (∑ j : V, if G.Adj v j then (1 : ℝ) else 0) = (G.degree v : ℝ) by
        rw [Finset.sum_boole]
        congr 1
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        congr 1
        ext j
        simp)
  unfold Audit.A9073.aMatrix
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, hsum_deg]
  ring

private lemma inner_toEuclideanLin {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    inner ℝ x ((Matrix.toEuclideanLin M) x) = dotProduct x.ofLp (M.mulVec x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial]
  rw [show (Matrix.toEuclideanLin M) x = Matrix.toLpLin 2 2 M x from rfl, Matrix.toLpLin_apply]

theorem prove_claim_1 : Audit.A9073.claim_1 := by
  intro V instF instD G instAdj α β _hβ0 hβα hα1 k
  let _ : Fintype V := instF
  let _ : DecidableEq V := instD
  let _ : DecidableRel G.Adj := instAdj
  rw [lambdaKG_eq_eigenvalues₀ G β k, lambdaKG_eq_eigenvalues₀ G α k]
  let Mβ : Matrix V V ℝ := Audit.A9073.aMatrix G β
  let Mα : Matrix V V ℝ := Audit.A9073.aMatrix G α
  let hMβ : Mβ.IsHermitian := Audit.A9073.aMatrix_isHermitian G β
  let hMα : Mα.IsHermitian := Audit.A9073.aMatrix_isHermitian G α
  let n : ℕ := Fintype.card V
  let E := EuclideanSpace ℝ V
  let Tβ : E →ₗ[ℝ] E := Matrix.toEuclideanLin Mβ
  let Tα : E →ₗ[ℝ] E := Matrix.toEuclideanLin Mα
  have hTβ : Tβ.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMβ
  have hTα : Tα.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMα
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace
  let bβ : OrthonormalBasis (Fin n) ℝ E := hTβ.eigenvectorBasis hn
  let bα : OrthonormalBasis (Fin n) ℝ E := hTα.eigenvectorBasis hn
  let I : Type _ := {i : Fin n // i.val ≤ k.val}
  let J : Type _ := {j : Fin n // k.val ≤ j.val}
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range (fun i : I => bβ i.val))
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range (fun j : J => bα j.val))
  have hIcard : Fintype.card I = k.val + 1 := by
    have hbij : (Finset.univ : Finset I).card = (Finset.Iic k.val).card := by
      refine Finset.card_bij (fun i _ => i.val.val) ?_ ?_ ?_
      · intro i _; exact Finset.mem_Iic.mpr i.property
      · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
      · intro m hm
        have hmk : m ≤ k.val := Finset.mem_Iic.mp hm
        exact ⟨⟨⟨m, lt_of_le_of_lt hmk k.isLt⟩, hmk⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_univ, hbij, Nat.card_Iic]
  have hJcard : Fintype.card J = n - k.val := by
    have hbij : (Finset.univ : Finset J).card = (Finset.Ico k.val n).card := by
      refine Finset.card_bij (fun j _ => j.val.val) ?_ ?_ ?_
      · intro j _; exact Finset.mem_Ico.mpr ⟨j.property, j.val.isLt⟩
      · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
      · intro m hm
        obtain ⟨hkm, hmn⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨⟨m, hmn⟩, hkm⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_univ, hbij, Nat.card_Ico]
  have hUli : LinearIndependent ℝ (fun i : I => bβ i.val) :=
    bβ.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hWli : LinearIndependent ℝ (fun j : J => bα j.val) :=
    bα.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hUdim : Module.finrank ℝ U = k.val + 1 := by
    simpa [hIcard] using finrank_span_eq_card hUli
  have hWdim : Module.finrank ℝ W = n - k.val := by
    simpa [hJcard] using finrank_span_eq_card hWli
  have hsup_le : Module.finrank ℝ ↥(U ⊔ W) ≤ n := by
    calc Module.finrank ℝ ↥(U ⊔ W) ≤ Module.finrank ℝ E := Submodule.finrank_le _
      _ = n := hn
  have hinf_pos : 0 < Module.finrank ℝ ↥(U ⊓ W) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hklt : k.val < n := k.isLt
    omega
  have hinf_ne : U ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  have hxU : x ∈ U := hxUW.1
  have hxW : x ∈ W := hxUW.2
  have hzero_β : ∀ i : Fin n, ¬ i.val ≤ k.val → (bβ.repr x).ofLp i = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxU
    · rintro _ ⟨j, rfl⟩
      have hne : j.val ≠ i := fun h => hi (h ▸ j.property)
      simp [bβ.repr_self, hne]
    · simp
    · intro y1 y2 _ _ hy1 hy2; simp [hy1, hy2]
    · intro c y1 _ hy1; simp [hy1]
  have hzero_α : ∀ j : Fin n, ¬ k.val ≤ j.val → (bα.repr x).ofLp j = 0 := by
    intro j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
    · rintro _ ⟨i, rfl⟩
      have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
      simp [bα.repr_self, hne]
    · simp
    · intro y1 y2 _ _ hy1 hy2; simp [hy1, hy2]
    · intro c y1 _ hy1; simp [hy1]
  have hinner_β_eq : inner ℝ x (Tβ x) =
      ∑ i : Fin n, hMβ.eigenvalues₀ i * ((bβ.repr x).ofLp i) ^ 2 := by
    calc inner ℝ x (Tβ x)
        = inner ℝ (bβ.repr x) (bβ.repr (Tβ x)) := (bβ.repr.inner_map_map x (Tβ x)).symm
      _ = ∑ i : Fin n, (bβ.repr (Tβ x)).ofLp i * (bβ.repr x).ofLp i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct]
      _ = ∑ i : Fin n, (hMβ.eigenvalues₀ i * (bβ.repr x).ofLp i) * (bβ.repr x).ofLp i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hc := hTβ.eigenvectorBasis_apply_self_apply hn x i
          change (bβ.repr (Tβ x)).ofLp i * (bβ.repr x).ofLp i =
            (hMβ.eigenvalues₀ i * (bβ.repr x).ofLp i) * (bβ.repr x).ofLp i
          simpa [bβ, Matrix.IsHermitian.eigenvalues₀] using congrArg (· * (bβ.repr x).ofLp i) hc
      _ = ∑ i : Fin n, hMβ.eigenvalues₀ i * ((bβ.repr x).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
  have hinner_α_eq : inner ℝ x (Tα x) =
      ∑ j : Fin n, hMα.eigenvalues₀ j * ((bα.repr x).ofLp j) ^ 2 := by
    calc inner ℝ x (Tα x)
        = inner ℝ (bα.repr x) (bα.repr (Tα x)) := (bα.repr.inner_map_map x (Tα x)).symm
      _ = ∑ j : Fin n, (bα.repr (Tα x)).ofLp j * (bα.repr x).ofLp j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct]
      _ = ∑ j : Fin n, (hMα.eigenvalues₀ j * (bα.repr x).ofLp j) * (bα.repr x).ofLp j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hc := hTα.eigenvectorBasis_apply_self_apply hn x j
          change (bα.repr (Tα x)).ofLp j * (bα.repr x).ofLp j =
            (hMα.eigenvalues₀ j * (bα.repr x).ofLp j) * (bα.repr x).ofLp j
          simpa [bα, Matrix.IsHermitian.eigenvalues₀] using congrArg (· * (bα.repr x).ofLp j) hc
      _ = ∑ j : Fin n, hMα.eigenvalues₀ j * ((bα.repr x).ofLp j) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
  have hnorm_β : ‖x‖ ^ 2 = ∑ i : Fin n, ((bβ.repr x).ofLp i) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ‖bβ.repr x‖ ^ 2 := by rw [bβ.repr.norm_map]
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_α : ‖x‖ ^ 2 = ∑ j : Fin n, ((bα.repr x).ofLp j) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ‖bα.repr x‖ ^ 2 := by rw [bα.repr.norm_map]
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [Real.norm_eq_abs, sq_abs]
  have hlow : hMβ.eigenvalues₀ k * ‖x‖ ^ 2 ≤ inner ℝ x (Tβ x) := by
    rw [hinner_β_eq, hnorm_β, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    by_cases hi : i.val ≤ k.val
    · exact mul_le_mul_of_nonneg_right (hMβ.eigenvalues₀_antitone hi) (sq_nonneg _)
    · simp [hzero_β i hi]
  have hup : inner ℝ x (Tα x) ≤ hMα.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hinner_α_eq, hnorm_α, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hj : k.val ≤ j.val
    · exact mul_le_mul_of_nonneg_right (hMα.eigenvalues₀_antitone hj) (sq_nonneg _)
    · simp [hzero_α j hj]
  have hdiff_eq :
      inner ℝ x (Tα x) - inner ℝ x (Tβ x) =
        (α - β) * dotProduct x.ofLp
          ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec x.ofLp) := by
    rw [inner_toEuclideanLin Mα x, inner_toEuclideanLin Mβ x, ← dotProduct_sub, ← Matrix.sub_mulVec]
    have hsub := aMatrix_sub_eq G α β
    change dotProduct x.ofLp ((Audit.A9073.aMatrix G α - Audit.A9073.aMatrix G β).mulVec x.ofLp) = _
    rw [hsub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmid : inner ℝ x (Tβ x) ≤ inner ℝ x (Tα x) := by
    have hnn := lap_quad_nonneg G x.ofLp
    have hpos : 0 < α - β := by linarith
    nlinarith [hdiff_eq]
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  have hle : hMβ.eigenvalues₀ k ≤ hMα.eigenvalues₀ k :=
    le_of_mul_le_mul_right ((hlow.trans hmid).trans hup) hnorm_pos
  refine ⟨hle, ?_⟩
  intro hconn
  by_cases hlt : hMβ.eigenvalues₀ k < hMα.eigenvalues₀ k
  · exact Or.inl hlt
  · right
    have heq : hMβ.eigenvalues₀ k = hMα.eigenvalues₀ k := le_antisymm hle (not_lt.mp hlt)
    have hup' : inner ℝ x (Tα x) ≤ hMβ.eigenvalues₀ k * ‖x‖ ^ 2 := by
      rw [heq]; exact hup
    have hlow_eq : inner ℝ x (Tβ x) = hMβ.eigenvalues₀ k * ‖x‖ ^ 2 := by
      linarith [hlow, hmid, hup']
    have hmid_eq : inner ℝ x (Tα x) - inner ℝ x (Tβ x) = 0 := by
      linarith [hlow, hmid, hup']
    have hlap0 : dotProduct x.ofLp
        ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec x.ofLp) = 0 := by
      have hpos : 0 < α - β := by linarith
      nlinarith [hdiff_eq, hmid_eq]
    have hx_const : ∀ u v : V, x.ofLp u = x.ofLp v :=
      const_of_lap_quad_eq_zero G hconn hlap0
    -- Show Tβ x = (hMβ.eigenvalues₀ k) • x
    have hTeig : Tβ x = (hMβ.eigenvalues₀ k) • x := by
      apply bβ.repr.injective
      apply WithLp.ofLp_injective 2
      funext i
      have hcoord : (bβ.repr (Tβ x)).ofLp i = hMβ.eigenvalues₀ i * (bβ.repr x).ofLp i := by
        simpa [bβ, Matrix.IsHermitian.eigenvalues₀] using
          hTβ.eigenvectorBasis_apply_self_apply hn x i
      rw [hcoord, map_smul]
      change hMβ.eigenvalues₀ i * (bβ.repr x).ofLp i =
        hMβ.eigenvalues₀ k * (bβ.repr x).ofLp i
      by_cases hi : i.val ≤ k.val
      · have hsum_diff :
            ∑ j : Fin n, (hMβ.eigenvalues₀ j - hMβ.eigenvalues₀ k) * ((bβ.repr x).ofLp j) ^ 2 = 0 := by
          have h1 :
              ∑ j : Fin n, (hMβ.eigenvalues₀ j - hMβ.eigenvalues₀ k) * ((bβ.repr x).ofLp j) ^ 2 =
                inner ℝ x (Tβ x) - hMβ.eigenvalues₀ k * ‖x‖ ^ 2 := by
            rw [hinner_β_eq, hnorm_β, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
          linarith [h1, hlow_eq]
        have hnn_term : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ (hMβ.eigenvalues₀ j - hMβ.eigenvalues₀ k) * ((bβ.repr x).ofLp j) ^ 2 := by
          intro j _
          by_cases hj : j.val ≤ k.val
          · exact mul_nonneg (sub_nonneg.mpr (hMβ.eigenvalues₀_antitone hj)) (sq_nonneg _)
          · simp [hzero_β j hj]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hsum_diff i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hterm0 with hsub0 | hsq0
        · have heigi : hMβ.eigenvalues₀ i = hMβ.eigenvalues₀ k := by linarith
          rw [heigi]
        · have hxi0 : (bβ.repr x).ofLp i = 0 := sq_eq_zero_iff.mp hsq0
          simp [hxi0]
      · simp [hzero_β i hi]
    -- Extract a vertex v0 from nonempty V (since k : Fin (Fintype.card V))
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by
      intro h0
      have := k.isLt
      omega))
    obtain ⟨v0⟩ := hVne
    set c : ℝ := x.ofLp v0
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hxne
      apply WithLp.ofLp_injective 2
      funext v
      have := hx_const v v0
      simpa [c, hc0] using this
    have hx_fun : x.ofLp = fun _ : V => c := by
      funext v
      exact hx_const v v0
    have hMx : Mβ.mulVec x.ofLp = (hMβ.eigenvalues₀ k) • x.ofLp := by
      have h1 := congrArg WithLp.ofLp hTeig
      rw [show (Tβ x).ofLp = Mβ.mulVec x.ofLp from by
        rw [show Tβ x = Matrix.toLpLin 2 2 Mβ x from rfl, Matrix.toLpLin_apply]] at h1
      exact h1
    have hdeg_eq : ∀ v : V, (G.degree v : ℝ) = hMβ.eigenvalues₀ k := by
      intro v
      have hv := congr_fun hMx v
      rw [hx_fun, aMatrix_mulVec_const G β c v] at hv
      simp only [Pi.smul_apply, smul_eq_mul] at hv
      have : c * (G.degree v : ℝ) = c * hMβ.eigenvalues₀ k := by linarith
      exact mul_left_cancel₀ hc_ne this
    set d : ℕ := G.degree v0
    have hreg : G.IsRegularOfDegree d := by
      intro v
      have hv : (G.degree v : ℝ) = (d : ℝ) := by
        rw [hdeg_eq v, ← hdeg_eq v0]
      exact Nat.cast_injective hv
    have hd_eig : hMβ.eigenvalues₀ k = (d : ℝ) := (hdeg_eq v0).symm
    refine ⟨?_, ⟨d, hreg⟩⟩
    -- Prove k.val = 0 using orthogonality of bβ 0 and bβ 1 if k.val ≠ 0
    by_contra hk0
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    let i0 : Fin n := ⟨0, lt_trans hk_pos k.isLt⟩
    let i1 : Fin n := ⟨1, Nat.succ_le_of_lt hk_pos |>.trans_lt k.isLt⟩
    have hconst_of_eig_d : ∀ i : Fin n, i.val ≤ k.val →
        ∀ u v : V, (bβ i).ofLp u = (bβ i).ofLp v := by
      intro i hik
      have hge : (d : ℝ) ≤ hMβ.eigenvalues₀ i := by
        rw [← hd_eig]
        exact hMβ.eigenvalues₀_antitone hik
      have hTb : Tβ (bβ i) = (hMβ.eigenvalues₀ i) • (bβ i) := by
        simpa [bβ, Matrix.IsHermitian.eigenvalues₀] using hTβ.apply_eigenvectorBasis hn i
      have hnorm1 : ‖bβ i‖ = 1 := bβ.orthonormal.1 i
      have hinner_i : inner ℝ (bβ i) (Tβ (bβ i)) = hMβ.eigenvalues₀ i := by
        rw [hTb, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1]
        ring
      have hdot_i : dotProduct (bβ i).ofLp (Mβ.mulVec (bβ i).ofLp) = hMβ.eigenvalues₀ i := by
        rw [← inner_toEuclideanLin Mβ (bβ i), hinner_i]
      have hdeg_dot : dotProduct (bβ i).ofLp ((SimpleGraph.degMatrix ℝ G).mulVec (bβ i).ofLp) =
          (d : ℝ) := by
        have h1 : dotProduct (bβ i).ofLp ((SimpleGraph.degMatrix ℝ G).mulVec (bβ i).ofLp) =
            ∑ v : V, (G.degree v : ℝ) * ((bβ i).ofLp v) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal]
          refine Finset.sum_congr rfl ?_
          intro v _
          ring
        have h2 : ∑ v : V, ((bβ i).ofLp v) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq (bβ i)
          rw [hnorm1, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        rw [h1]
        have h3 : ∑ v : V, (G.degree v : ℝ) * ((bβ i).ofLp v) ^ 2 =
            (d : ℝ) * ∑ v : V, ((bβ i).ofLp v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro v _
          rw [hreg v]
        rw [h3, h2, mul_one]
      have hdiff_d :
          dotProduct (bβ i).ofLp ((SimpleGraph.degMatrix ℝ G).mulVec (bβ i).ofLp) -
            dotProduct (bβ i).ofLp (Mβ.mulVec (bβ i).ofLp) =
            (1 - β) * dotProduct (bβ i).ofLp
              ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec (bβ i).ofLp) := by
        rw [← dotProduct_sub, ← Matrix.sub_mulVec]
        have hmat : SimpleGraph.degMatrix ℝ G - Mβ =
            (1 - β) • (SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G) := by
          ext u v
          simp [Mβ, Audit.A9073.aMatrix]
          split_ifs <;> ring
        rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1β_pos : 0 < 1 - β := by linarith
      have hlap_nn := lap_quad_nonneg G (bβ i).ofLp
      have hlap_i0 : dotProduct (bβ i).ofLp
          ((SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G).mulVec (bβ i).ofLp) = 0 := by
        nlinarith [hdiff_d, hdeg_dot, hdot_i, hge, h1β_pos, hlap_nn]
      exact const_of_lap_quad_eq_zero G hconn hlap_i0
    have hc0 : ∀ v : V, (bβ i0).ofLp v = (bβ i0).ofLp v0 := fun v =>
      hconst_of_eig_d i0 (Nat.zero_le _) v v0
    have hc1 : ∀ v : V, (bβ i1).ofLp v = (bβ i1).ofLp v0 := fun v =>
      hconst_of_eig_d i1 (Nat.succ_le_of_lt hk_pos) v v0
    have ha0_ne : (bβ i0).ofLp v0 ≠ 0 := by
      intro hz
      have h0vec : bβ i0 = 0 := by
        apply WithLp.ofLp_injective 2
        funext v
        rw [hc0 v, hz]
        rfl
      have hnorm := bβ.orthonormal.1 i0
      rw [h0vec, norm_zero] at hnorm
      norm_num at hnorm
    have ha1_ne : (bβ i1).ofLp v0 ≠ 0 := by
      intro hz
      have h0vec : bβ i1 = 0 := by
        apply WithLp.ofLp_injective 2
        funext v
        rw [hc1 v, hz]
        rfl
      have hnorm := bβ.orthonormal.1 i1
      rw [h0vec, norm_zero] at hnorm
      norm_num at hnorm
    have horth : inner ℝ (bβ i0) (bβ i1) = 0 := by
      have hne : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        norm_num [i0, i1] at this
      exact bβ.orthonormal.2 hne
    have hinner_val : inner ℝ (bβ i0) (bβ i1) =
        (Fintype.card V : ℝ) * ((bβ i1).ofLp v0 * (bβ i0).ofLp v0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      have hcongr : ∑ v : V, (bβ i1).ofLp v * (bβ i0).ofLp v =
          ∑ _v : V, (bβ i1).ofLp v0 * (bβ i0).ofLp v0 := by
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [hc1 v, hc0 v]
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (lt_trans hk_pos k.isLt)
    have hprod_ne : (Fintype.card V : ℝ) * ((bβ i1).ofLp v0 * (bβ i0).ofLp v0) ≠ 0 :=
      mul_ne_zero (ne_of_gt hcard_pos) (mul_ne_zero ha1_ne ha0_ne)
    exact hprod_ne (hinner_val.symm.trans horth)

end Sub.S10648
