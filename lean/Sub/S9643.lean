import Mathlib
import Audit.A9073

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9643

open scoped BigOperators Matrix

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

private lemma fin_cast_val {a b : ℕ} (h : a = b) (k : Fin a) :
    (cast (congrArg Fin h) k).val = k.val := by
  subst h
  rfl

private lemma fin_mpr_val {a b : ℕ} (h : a = b) (k : Fin b) :
    ((congrArg Fin h).mpr k).val = k.val := by
  subst h
  rfl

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

private lemma aMatrix_quad_le_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : V → ℝ) :
    dotProduct x ((Audit.A9073.aMatrix G α).mulVec x) ≤
      ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
  have hdeg_dot :
      dotProduct x ((SimpleGraph.degMatrix ℝ G).mulVec x) =
        ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
    simp [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal]
    refine Finset.sum_congr rfl ?_
    intro v _
    ring
  have hadj_le :
      dotProduct x ((SimpleGraph.adjMatrix ℝ G).mulVec x) ≤
        ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
    have hsum1 :
        dotProduct x ((SimpleGraph.adjMatrix ℝ G).mulVec x) =
          ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i * x j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
    have hsum2 :
        ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * (x i * x j) ≤
          ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * ((x i ^ 2 + x j ^ 2) / 2) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine Finset.sum_le_sum ?_
      intro j _
      have ha : 0 ≤ SimpleGraph.adjMatrix ℝ G i j := by
        simp only [SimpleGraph.adjMatrix_apply]
        split_ifs <;> norm_num
      have hxy : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by nlinarith [sq_nonneg (x i - x j)]
      exact mul_le_mul_of_nonneg_left hxy ha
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
    have hsum3 :
        ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * ((x i ^ 2 + x j ^ 2) / 2) =
          ∑ i : V, (G.degree i : ℝ) * x i ^ 2 := by
      have hsplit :
          ∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * ((x i ^ 2 + x j ^ 2) / 2) =
            (∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x i ^ 2) / 2 +
            (∑ i : V, ∑ j : V, SimpleGraph.adjMatrix ℝ G i j * x j ^ 2) / 2 := by
        simp_rw [Finset.sum_div]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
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
      rw [hsplit, hleft, hright]
      ring
    linarith [hsum1, hsum2, hsum3]
  have hexp :
      dotProduct x ((Audit.A9073.aMatrix G α).mulVec x) =
        α * dotProduct x ((SimpleGraph.degMatrix ℝ G).mulVec x) +
        (1 - α) * dotProduct x ((SimpleGraph.adjMatrix ℝ G).mulVec x) := by
    simp [Audit.A9073.aMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hexp, hdeg_dot]
  have h1a : 0 ≤ 1 - α := by linarith
  nlinarith [hadj_le]

private lemma card_deg_le_degreeK {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    Fintype.card V - k.val ≤
      (Finset.univ.filter (fun v : V => G.degree v ≤ Audit.A9073.degreeK G k)).card := by
  classical
  set l := Audit.A9073.degreeList G
  have hlen : l.length = Fintype.card V := Audit.A9073.degreeList_length G
  have hsorted : l.SortedGE := by
    have hp := Multiset.pairwise_sort
      (s := (Finset.univ.val.map (fun v : V => G.degree v) : Multiset ℕ))
      (r := fun a b : ℕ => b ≤ a)
    rw [List.sortedGE_iff_pairwise]
    exact hp
  have hcount_eq :
      (Finset.univ.filter (fun v : V => G.degree v ≤ Audit.A9073.degreeK G k)).card =
        l.countP (fun d => decide (d ≤ Audit.A9073.degreeK G k)) := by
    have hms : (l : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) :=
      Multiset.sort_eq _ _
    rw [List.countP_eq_length_filter]
    have h2 : (l.filter (fun d => decide (d ≤ Audit.A9073.degreeK G k))).length =
        Multiset.card ((l : Multiset ℕ).filter (fun d => d ≤ Audit.A9073.degreeK G k)) := by
      simp [Multiset.filter_coe]
    rw [h2, hms, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcount_eq]
  have hsub :
      (Finset.univ.filter (fun i : Fin l.length => k.val ≤ i.val)).card ≤
        l.countP (fun d => decide (d ≤ Audit.A9073.degreeK G k)) := by
    have hcp : l.countP (fun d => decide (d ≤ Audit.A9073.degreeK G k)) =
        (Finset.univ.filter (fun i : Fin l.length => l.get i ≤ Audit.A9073.degreeK G k)).card := by
      have hmap : (Finset.univ.val : Multiset (Fin l.length)).map l.get = (l : Multiset ℕ) := by
        rw [Fin.univ_val_map, List.ofFn_get]
      rw [List.countP_eq_length_filter]
      have h2 : (l.filter (fun d => decide (d ≤ Audit.A9073.degreeK G k))).length =
          Multiset.card ((l : Multiset ℕ).filter (fun d => d ≤ Audit.A9073.degreeK G k)) := by
        simp [Multiset.filter_coe]
      rw [h2, ← hmap, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hcp]
    refine Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hki : (⟨k.val, by rw [hlen]; exact k.isLt⟩ : Fin l.length) ≤ i := hi
    have hge := (List.sortedGE_iff_antitone_get.mp hsorted) hki
    have hdegk : Audit.A9073.degreeK G k = l.get ⟨k.val, by rw [hlen]; exact k.isLt⟩ := by
      have h1 : Audit.A9073.degreeK G k = l[k.val]'(by rw [hlen]; exact k.isLt) := by
        unfold Audit.A9073.degreeK
        rw [List.get_eq_getElem]
        change (Audit.A9073.degreeList G)[(Eq.mpr (congrArg Fin (Audit.A9073.degreeList_length G)) k).val] = _
        congr 1
        exact fin_mpr_val (Audit.A9073.degreeList_length G) k
      rw [h1, List.get_eq_getElem]
    rw [hdegk]
    exact hge
  have hcard_tail :
      (Finset.univ.filter (fun i : Fin l.length => k.val ≤ i.val)).card = l.length - k.val := by
    have hbij :
        (Finset.univ.filter (fun i : Fin l.length => k.val ≤ i.val)).card =
          (Finset.Ico k.val l.length).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨hkm, hml⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, hml⟩, by simp [hkm], rfl⟩
    rw [hbij, Nat.card_Ico]
  calc Fintype.card V - k.val = l.length - k.val := by rw [hlen]
    _ = (Finset.univ.filter (fun i : Fin l.length => k.val ≤ i.val)).card := hcard_tail.symm
    _ ≤ l.countP (fun d => decide (d ≤ Audit.A9073.degreeK G k)) := hsub

theorem prove_claim_2 : Audit.A9073.claim_2 := by
  intro V instF instD G instAdj α hα0 hα1
  letI : Fintype V := instF
  letI : DecidableEq V := instD
  letI : DecidableRel G.Adj := instAdj
  set M : Matrix V V ℝ := Audit.A9073.aMatrix G α
  set hM : M.IsHermitian := Audit.A9073.aMatrix_isHermitian G α
  constructor
  · intro k
    rw [lambdaKG_eq_eigenvalues₀ G α k]
    let n := Fintype.card V
    let E := EuclideanSpace ℝ V
    let T : E →ₗ[ℝ] E := Matrix.toEuclideanLin M
    have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    have hn : Module.finrank ℝ E = n := finrank_euclideanSpace
    let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis hn
    let d : ℝ := (Audit.A9073.degreeK G k : ℝ)
    let I : Type _ := {i : Fin n // i.val ≤ k.val}
    let U : Submodule ℝ E := Submodule.span ℝ (Set.range (fun i : I => b i.val))
    have hIcard : Fintype.card I = k.val + 1 := by
      have hbij : (Finset.univ : Finset I).card = (Finset.Iic k.val).card := by
        refine Finset.card_bij (fun i _ => i.val.val) ?_ ?_ ?_
        · intro i _; exact Finset.mem_Iic.mpr i.property
        · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
        · intro m hm
          have hmk : m ≤ k.val := Finset.mem_Iic.mp hm
          exact ⟨⟨⟨m, lt_of_le_of_lt hmk k.isLt⟩, hmk⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_univ, hbij, Nat.card_Iic]
    have hUli : LinearIndependent ℝ (fun i : I => b i.val) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hUdim : Module.finrank ℝ U = k.val + 1 := by
      simpa [hIcard] using finrank_span_eq_card hUli
    let S : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ Audit.A9073.degreeK G k)
    let eb : OrthonormalBasis V ℝ E := EuclideanSpace.basisFun V ℝ
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range (fun v : S => eb v.val))
    have hWli : LinearIndependent ℝ (fun v : S => eb v.val) :=
      eb.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hWdim : Module.finrank ℝ W = S.card := by
      simpa [Fintype.card_coe] using finrank_span_eq_card hWli
    have hScard : n - k.val ≤ S.card := card_deg_le_degreeK G k
    have hsup_le : Module.finrank ℝ ↥(U ⊔ W) ≤ n := by
      calc Module.finrank ℝ ↥(U ⊔ W) ≤ Module.finrank ℝ E := Submodule.finrank_le _
        _ = n := hn
    have hinf_pos : 0 < Module.finrank ℝ ↥(U ⊓ W) := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
      omega
    have hinf_ne : U ⊓ W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hxU : x ∈ U := hxUW.1
    have hxW : x ∈ W := hxUW.2
    -- Lower bound: inner ℝ x (T x) ≥ hM.eigenvalues₀ k * ‖x‖^2
    have hinner_low : hM.eigenvalues₀ k * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
      have hinner_eq : inner ℝ x (T x) =
          ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr x).ofLp i) ^ 2 := by
        calc inner ℝ x (T x)
            = inner ℝ (b.repr x) (b.repr (T x)) := (b.repr.inner_map_map x (T x)).symm
          _ = ∑ i : Fin n, (b.repr (T x)).ofLp i * (b.repr x).ofLp i := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              simp [dotProduct]
          _ = ∑ i : Fin n, (hM.eigenvalues₀ i * (b.repr x).ofLp i) * (b.repr x).ofLp i := by
              refine Finset.sum_congr rfl ?_
              intro i _
              have hc := hT.eigenvectorBasis_apply_self_apply hn x i
              change (b.repr (T x)).ofLp i * (b.repr x).ofLp i =
                (hM.eigenvalues₀ i * (b.repr x).ofLp i) * (b.repr x).ofLp i
              simpa [b, Matrix.IsHermitian.eigenvalues₀] using congrArg (· * (b.repr x).ofLp i) hc
          _ = ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr x).ofLp i) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      have hnorm_eq : ‖x‖ ^ 2 = ∑ i : Fin n, ((b.repr x).ofLp i) ^ 2 := by
        have h1 : ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [b.repr.norm_map]
        rw [h1, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Real.norm_eq_abs, sq_abs]
      have hzero_out : ∀ i : Fin n, ¬ i.val ≤ k.val → (b.repr x).ofLp i = 0 := by
        intro i hi
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxU
        · rintro _ ⟨j, rfl⟩
          have hne : j.val ≠ i := fun h => hi (h ▸ j.property)
          simp [b.repr_self, hne]
        · simp
        · intro y1 y2 _ _ hy1 hy2; simp [hy1, hy2]
        · intro c y1 _ hy1; simp [hy1]
      rw [hinner_eq, hnorm_eq, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hi : i.val ≤ k.val
      · have hle : hM.eigenvalues₀ k ≤ hM.eigenvalues₀ i :=
          hM.eigenvalues₀_antitone hi
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · simp [hzero_out i hi]
    -- Upper bound: inner ℝ x (T x) ≤ d * ‖x‖^2
    have hinner_up : inner ℝ x (T x) ≤ d * ‖x‖ ^ 2 := by
      have hdot : inner ℝ x (T x) = dotProduct x.ofLp (M.mulVec x.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp only [star_trivial]
        have hTx_eq : (T x).ofLp = M.mulVec x.ofLp := by
          rw [show T x = Matrix.toLpLin 2 2 M x from rfl, Matrix.toLpLin_apply]
        rw [hTx_eq]
      have hquad := aMatrix_quad_le_deg G hα0 hα1 x.ofLp
      have hsupp : ∀ v : V, v ∉ S → x.ofLp v = 0 := by
        intro v hv
        have hmem : ∀ y ∈ W, (eb.repr y).ofLp v = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨u, rfl⟩
            have hne : u.val ≠ v := fun h => hv (h ▸ u.property)
            simp [eb.repr_self, hne]
          · simp
          · intro y1 y2 _ _ hy1 hy2; simp [hy1, hy2]
          · intro c y1 _ hy1; simp [hy1]
        have := hmem x hxW
        exact this
      have hsum_le : ∑ v : V, (G.degree v : ℝ) * (x.ofLp v) ^ 2 ≤ d * ∑ v : V, (x.ofLp v) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro v _
        by_cases hv : v ∈ S
        · have hdv : (G.degree v : ℝ) ≤ d := by
            exact Nat.cast_le.mpr (Finset.mem_filter.mp hv).2
          exact mul_le_mul_of_nonneg_right hdv (sq_nonneg _)
        · simp [hsupp v hv]
      have hnorm_std : ‖x‖ ^ 2 = ∑ v : V, (x.ofLp v) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp [Real.norm_eq_abs, sq_abs]
      rw [hdot, hnorm_std]
      exact hquad.trans hsum_le
    have hnorm_pos : 0 < ‖x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hxne)
    have hfin : hM.eigenvalues₀ k ≤ d :=
      le_of_mul_le_mul_right (hinner_low.trans hinner_up) hnorm_pos
    exact hfin
  · -- Part 2: lambdaMaxG G α ≤ G.maxDegree
    unfold Audit.A9073.lambdaMaxG Audit.A9073.lambdaMax
    by_cases hempty : IsEmpty V
    · have he : Audit.A9073.eigenSet M = ∅ := by
        ext μ
        simp only [Audit.A9073.eigenSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hxne, _⟩
        apply hxne
        funext v
        exact hempty.elim v
      rw [he, Real.sSup_empty]
      exact Nat.cast_nonneg _
    · haveI : Nonempty V := not_isEmpty_iff.mp hempty
      have hne_set : (Audit.A9073.eigenSet M).Nonempty := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        let k0 : Fin (Fintype.card V) := ⟨0, hpos⟩
        let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
        let v0 : V := e.symm k0
        refine ⟨hM.eigenvalues v0, ⇑(hM.eigenvectorBasis v0), ?_, hM.mulVec_eigenvectorBasis v0⟩
        intro hz
        have hnorm := hM.eigenvectorBasis.orthonormal.1 v0
        have : ‖hM.eigenvectorBasis v0‖ = 0 := by
          have : hM.eigenvectorBasis v0 = 0 :=
            WithLp.ofLp_injective 2 hz
          simp [this]
        linarith
      refine csSup_le hne_set ?_
      rintro μ ⟨x, hxne, hμx⟩
      have hdot : dotProduct x (M.mulVec x) = μ * dotProduct x x := by
        rw [hμx, dotProduct_smul, smul_eq_mul]
      have hquad := aMatrix_quad_le_deg G hα0 hα1 x
      have hdeg_le : ∑ v : V, (G.degree v : ℝ) * x v ^ 2 ≤
          (G.maxDegree : ℝ) * dotProduct x x := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro v _
        have hle : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by
          exact_mod_cast G.degree_le_maxDegree v
        calc (G.degree v : ℝ) * x v ^ 2 ≤ (G.maxDegree : ℝ) * x v ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = (G.maxDegree : ℝ) * (x v * x v) := by ring
      have hxx_pos : 0 < dotProduct x x := by
        obtain ⟨v, hv⟩ := Function.ne_iff.mp hxne
        have hsum_nn : ∀ u : V, 0 ≤ x u * x u := fun u => mul_self_nonneg _
        have hlt : 0 < x v * x v := mul_self_pos.mpr hv
        exact lt_of_lt_of_le hlt (Finset.single_le_sum (fun u _ => hsum_nn u) (Finset.mem_univ v))
      nlinarith [hdot, hquad, hdeg_le, hxx_pos]

end Sub.S9643
