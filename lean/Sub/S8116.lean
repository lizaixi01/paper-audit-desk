import Mathlib
import Audit.A7292

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8116

open Audit.A7292

open Finset Matrix SimpleGraph Classical

theorem prove_claim_1 : Audit.A7292.claim_1 := by
  intro V fV dV A m f Q _ hs h
  let C := charVectorMatrix f
  have hc (v : V) (y : Fin m → ℝ) : (C *ᵥ y) v = y (f v) := by
    simp [Matrix.mulVec, dotProduct,C,charVectorMatrix]
  have hi : Function.Injective C.mulVec := by
    intro a b he
    funext i
    obtain ⟨v,rfl⟩ := hs i
    exact (hc v a).symm.trans ((congrFun he v).trans (hc v b))
  have ha : A * C = C * Q := by
    ext v j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simpa [C,charVectorMatrix] using h (f v) j v rfl
  have he (y : Fin m → ℝ) : A *ᵥ (C *ᵥ y) = C *ᵥ (Q *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ha, Matrix.mulVec_mulVec]
  refine ⟨?_,?_,?_⟩
  · intro μ y hy hh
    refine ⟨?_,fun h0 => hy (hi (h0.trans (Matrix.mulVec_zero _).symm))⟩
    rw [he, hh, Matrix.mulVec_smul]
  · rintro x μ hx ⟨y,rfl⟩ hh
    refine ⟨y,fun h0 => hx (by rw [h0,Matrix.mulVec_zero]),rfl,hi ?_⟩
    rw [← he,hh,Matrix.mulVec_smul]
  intro B hB x μ _ horth hAx
  choose b hb using hB
  have hrow (v : V) : (∑ w, b (f v) (f w) * x w) = 0 := by
    calc
      _ = ∑ i, b (f v) i * ∑ w, (if f w = i then (1:ℝ) else 0) * x w := by
        simp only [Finset.mul_sum]
        rw [sum_comm (f := fun i w => b (f v) i * ((if f w = i then (1:ℝ) else 0) * x w))]
        simp
      _ = 0 := by simp only [horth, mul_zero,sum_const_zero]
  rw [← hAx]
  funext v
  have hh (w : V) : B v w = A v w + b (f v) (f w) := hb _ _ _ _ rfl rfl
  simp only [Matrix.mulVec,dotProduct,hh,add_mul,sum_add_distrib,hrow,add_zero]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private lemma adjHerm (G : SimpleGraph V) : (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_adjMatrix G)

private noncomputable def value (G : SimpleGraph V) : V → ℝ := (adjHerm G).eigenvalues

private noncomputable def coeff (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  ((adjHerm G).eigenvectorBasis i).ofLp ⬝ᵥ x

private lemma sum_coeff (G : SimpleGraph V) (x : V → ℝ) :
    (∑ i, coeff G x i ^ 2) = x ⬝ᵥ x := by
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have h := (adjHerm G).eigenvectorBasis.sum_sq_norm_inner_right u
  have he : ‖u‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u,dotProduct,sq]
  rw [he] at h
  simpa only [PiLp.inner_apply, Real.inner_apply, Real.norm_eq_abs, sq_abs, coeff, dotProduct,
    u] using h

private lemma bilinear_coeff (G : SimpleGraph V) (x y : V → ℝ) :
    (∑ i, coeff G x i * coeff G y i) = x ⬝ᵥ y := by
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have h := (adjHerm G).eigenvectorBasis.sum_inner_mul_inner u v
  have ht (i : V) : inner ℝ u ((adjHerm G).eigenvectorBasis i) =
      inner ℝ ((adjHerm G).eigenvectorBasis i) u := real_inner_comm _ _
  simp only [ht,PiLp.inner_apply,Real.inner_apply] at h
  exact h

private lemma coeff_apply (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    coeff G (G.adjMatrix ℝ *ᵥ x) i = value G i * coeff G x i := by
  have ht : (G.adjMatrix ℝ).transpose = G.adjMatrix ℝ := (SimpleGraph.isSymm_adjMatrix G)
  rw [coeff, Matrix.dotProduct_mulVec, ←Matrix.mulVec_transpose, ht,
    (adjHerm G).mulVec_eigenvectorBasis,smul_dotProduct,smul_eq_mul]
  rfl

private lemma square_lower (h : HasTwoExceptions G) (x : V → ℝ) :
    x ⬝ᵥ x ≤ (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  obtain ⟨r,s,hr,hs,hers⟩ := h
  rw [←sum_coeff G, ←sum_coeff G]
  refine sum_le_sum fun i _ => ?_
  have hv : 1 ≤ value G i ^ 2 := by
    rcases eq_or_ne (value G i) 1 with hv|hv
    · rw [hv]; norm_num
    rcases eq_or_ne (value G i) (-1) with hw|hw
    · rw [hw]; norm_num
    have hx : value G i ∈ spectralExceptions G :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩,hv,hw⟩
    rw [hers] at hx
    simp at hx
    rcases hx with h1|h1 <;> rw [h1] <;> nlinarith
  rw [coeff_apply,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) hv

private lemma one_outlier (h : HasTwoExceptions G) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    ∃ i, ∀ j, j ≠ i → t * value G j ≤ 1 := by
  obtain ⟨a,b,ha,hb,hs⟩ := h
  let p := fun x : ℝ => 1 < t*x
  have hf : (graphSpectrum G).filter p = (spectralExceptions G).filter p := by
    unfold spectralExceptions
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun x _ => ?_
    change 1 < t*x ↔ 1 < t*x ∧ x ≠ 1 ∧ x ≠ -1
    rcases ht with rfl|rfl <;> constructor
    all_goals first | exact fun h => h.1 | intro h; exact ⟨h,by linarith,by linarith⟩
  have hc : (univ.filter (fun i => p (value G i))).card = 1 := by
    have hm : ((graphSpectrum G).filter p).card = 1 := by
      rw [hf,hs]
      rcases ht with rfl|rfl
      · rw [Multiset.filter_cons_of_pos _ (by dsimp [p]; linarith : p a),
          Multiset.filter_cons_of_neg _ (by dsimp [p]; linarith : ¬p b)]
        simp
      rw [Multiset.filter_cons_of_neg _ (by dsimp [p]; linarith : ¬p a),
        Multiset.filter_cons_of_pos _ (by dsimp [p]; linarith : p b)]
      simp
    change (Multiset.filter p (univ.val.map (value G))).card = 1 at hm
    rw [Multiset.filter_map,Multiset.card_map] at hm
    exact hm
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  refine ⟨i,fun j hj => le_of_not_gt fun hgt => ?_⟩
  have hm : j ∈ univ.filter (fun i => p (value G i)) := mem_filter.mpr ⟨mem_univ _,hgt⟩
  exact hj (mem_singleton.mp (hi ▸ hm))

private noncomputable def test (G : SimpleGraph V) (t : ℝ) (x y : V → ℝ) : ℝ :=
  t * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) - x ⬝ᵥ y

private lemma unique_positive (h : HasTwoExceptions G) (t : ℝ) (ht : t = 1 ∨ t = -1)
    (x y : V → ℝ) (hx : 0 < test G t x x) (hy : 0 < test G t y y)
    (hxy : test G t x y = 0) : False := by
  obtain ⟨i,hi⟩ := one_outlier h t ht
  have hnon (u : V → ℝ) (hu : coeff G u i = 0) : test G t u u ≤ 0 := by
    rw [test,sub_nonpos,←sum_coeff G,←bilinear_coeff G,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [coeff_apply]
    rcases eq_or_ne j i with rfl|hne
    · simp [hu]
    calc
      _ = (t * value G j) * coeff G u j ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hi j hne)
  have hne : coeff G x i ≠ 0 := fun he => hx.not_ge (hnon x he)
  let a := coeff G y i
  let b := coeff G x i
  have hz : coeff G (a • x - b • y) i = 0 := by
    unfold coeff
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
    change a * b - b * a = 0
    ring
  have hsym : test G t y x = 0 := by
    have ha : (G.adjMatrix ℝ).transpose = G.adjMatrix ℝ := (SimpleGraph.isSymm_adjMatrix G)
    rw [test,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,ha,dotProduct_comm,
      dotProduct_comm y]
    exact hxy
  have he :
      test G t (a • x-b • y) (a • x-b • y) =
        a^2 * test G t x x + b^2 * test G t y y -
        a*b*(test G t x y + test G t y x) := by
    simp only [test,Matrix.mulVec_sub, Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hn := hnon _ hz
  rw [he,hxy,hsym,zero_add,mul_zero,sub_zero] at hn
  exact hn.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hx.le)
    (mul_pos (sq_pos_of_ne_zero hne) hy))

private noncomputable def common (G : SimpleGraph V) (u v : V) : ℝ :=
  (G.adjMatrix ℝ * G.adjMatrix ℝ) u v

omit [DecidableEq V] in
private lemma common_eq (G : SimpleGraph V) (u v : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u v = common G u v := rfl

private lemma right_act (u v : ℝ) : MulOpposite.op u • v = v*u := rfl

omit [DecidableEq V] in
private lemma common_diag (G : SimpleGraph V) (u : V) :
    common G u u = (vertexDegree G u:ℝ) := by
  rw [common,adjMatrix_mul_self_apply_self,vertexDegree,ncard_neighborSet]

omit [DecidableEq V] in
private lemma common_sym (G : SimpleGraph V) (u v : V) : common G u v = common G v u := by
  rw [common,common,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm, mul_comm]

omit [DecidableEq V] in
private lemma common_sum (G : SimpleGraph V) (u v : V) :
    common G u v = ∑ w ∈ G.neighborFinset u, if G.Adj w v then (1:ℝ) else 0 := by
  rw [common,Matrix.mul_apply, G.neighborFinset_eq_filter, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj u w <;> simp [SimpleGraph.adjMatrix_apply,h]

private lemma pair_bound (h : HasTwoExceptions G) {u v : V} (hne : u ≠ v) (a b : ℝ) :
    a^2 + b^2 ≤ (vertexDegree G u:ℝ) * a^2 +
      2 * common G u v * a * b + (vertexDegree G v:ℝ) * b^2 := by
  let x : V → ℝ := Pi.single u a + Pi.single v b
  have he := square_lower h x
  have hs : (G.adjMatrix ℝ).transpose = G.adjMatrix ℝ := G.isSymm_adjMatrix
  conv_rhs at he =>
    lhs
    rw [← hs, Matrix.mulVec_transpose]
  conv_rhs at he => rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hx : x ⬝ᵥ x = a^2 + b^2 := by
    simp [x,dotProduct_add,hne,hne.symm,sq]
  rw [hx] at he
  refine he.trans_eq ?_
  simp only [x, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct, single_dotProduct,
    Pi.add_apply, Pi.smul_apply, Matrix.col_apply, right_act]
  simp only [common_eq, common_diag, common_sym G v u]
  ring

private lemma positive_degree (h : HasTwoExceptions G) (u : V) :
    0 < vertexDegree G u := by
  have he := square_lower h (Pi.single u 1)
  have hs : (G.adjMatrix ℝ).transpose = G.adjMatrix ℝ := G.isSymm_adjMatrix
  conv_rhs at he =>
    lhs
    rw [← hs, Matrix.mulVec_transpose]
  conv_rhs at he => rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [single_dotProduct, Pi.single_eq_same,one_mul, Matrix.mulVec_single,
    Pi.smul_apply, right_act, Matrix.col_apply,mul_one,common_eq,common_diag] at he
  exact_mod_cast (show (0:ℝ) < (vertexDegree G u:ℝ) by linarith)

private lemma leaf_common (h : HasTwoExceptions G) {u : V} (hu : vertexDegree G u = 1)
    (v : V) (hne : u ≠ v) : common G u v = 0 := by
  let d := (vertexDegree G v:ℝ)
  have hh := pair_bound h hne (-(d+1)) 1
  rw [hu, Nat.cast_one] at hh
  have hs : common G u v = 0 ∨ 1 ≤ common G u v := by
    rw [common_sum]
    by_cases hall : ∃ w ∈ G.neighborFinset u, G.Adj w v
    · obtain ⟨w,hw,hv⟩ := hall
      right
      refine le_trans ?_ (single_le_sum (f := fun i => if G.Adj i v then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hw)
      rw [ite_eq_left hv]
    left
    push Not at hall
    exact sum_eq_zero fun w hw => ite_eq_right (hall w hw)
  refine hs.resolve_right fun hl => ?_
  have hdn : 0 ≤ d := Nat.cast_nonneg _
  change _ ≤ _ + _ + d * 1^2 at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ d+1 by linarith)]

private lemma degree_gap (h : HasTwoExceptions G) (u v : V) (hne : u ≠ v)
    (hsub : ∀ w, G.Adj u w → G.Adj v w) : vertexDegree G u + 3 ≤ vertexDegree G v := by
  have he : common G u v = (vertexDegree G u:ℝ) := by
    rw [common_sum]
    have hq (w : V) (hw : w ∈ G.neighborFinset u) :
        (if G.Adj w v then (1:ℝ) else 0) = 1 :=
      ite_eq_left (hsub w ((G.mem_neighborFinset _ _).mp hw)).symm
    rw [sum_congr rfl hq,sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      vertexDegree,ncard_neighborSet]
  let d := (vertexDegree G u:ℝ)
  have hh := pair_bound h hne (d+1) (-d)
  rw [he] at hh
  by_contra! hn
  have hs : (vertexDegree G v:ℝ) ≤ d+2 := by unfold d; exact_mod_cast (show vertexDegree G v ≤ vertexDegree G u+2 by omega)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have heq : (vertexDegree G u:ℝ) = d := rfl
  rw [heq] at hh
  nlinarith only [hh,hd,mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

private lemma big_vertex (h : HasTwoExceptions G) : ∃ u, 2 ≤ vertexDegree G u := by
  by_contra! hlt
  have hd (u : V) : vertexDegree G u = 1 := by have := positive_degree h u; have := hlt u; omega
  have he : G.adjMatrix ℝ * G.adjMatrix ℝ = 1 := by
    ext i j
    rw [common_eq,Matrix.one_apply]
    rcases eq_or_ne i j with rfl|hne
    · simp [common_diag,hd]
    rw [ite_eq_right hne,leaf_common h (hd i) j hne]
  obtain ⟨r,s,hr,_,hs⟩ := h
  have hm : r ∈ spectralExceptions G := by rw [hs]; simp
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp (show r ∈ univ.val.map (value G) from
    (Multiset.mem_filter.mp hm).1)
  let x := ((adjHerm G).eigenvectorBasis i).ofLp
  have hx : G.adjMatrix ℝ *ᵥ x = r • x := by
    rw [←hi]
    exact (adjHerm G).mulVec_eigenvectorBasis i
  have hx' : x ≠ 0 := by
    intro h0
    exact (adjHerm G).eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext (fun k => congrFun h0 k))
  have hh : G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,he,one_mulVec]
  rw [hx,Matrix.mulVec_smul,hx,smul_smul] at hh
  have hz : (r*r-1) • x = 0 := by rw [sub_smul,hh,one_smul,sub_self]
  have := (smul_eq_zero.mp hz).resolve_right hx'
  nlinarith

omit [DecidableEq V] in
private lemma two_neighbors {x : V} (hx : 2 ≤ vertexDegree G x) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z := by
  rw [vertexDegree,ncard_neighborSet,← card_neighborFinset_eq_degree] at hx
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp hx
  exact ⟨y,z,(G.mem_neighborFinset _ _).mp hy,(G.mem_neighborFinset _ _).mp hz,hne⟩

private def unitVec (v : V) : V → ℝ := Pi.single v 1
private def triple (a b c : V) := unitVec a + unitVec b + unitVec c

private lemma exceeds (G : SimpleGraph V) {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj x z)
    (hne : y ≠ z) : 0 < test G 1 (triple x y z) (triple x y z) := by
  have ha := h1.ne
  have hb := h2.ne
  have hr : (triple x y z) ⬝ᵥ (triple x y z) = 3 := by
    simp [triple,unitVec,dotProduct_add,ha,ha.symm,hb,hb.symm,hne,hne.symm]
    norm_num
  rw [test,hr,one_mul]
  simp only [triple,unitVec,Matrix.mulVec_add,Matrix.mulVec_single,add_dotProduct,
    single_dotProduct, Pi.add_apply,Pi.smul_apply,Matrix.col_apply,right_act,one_mul,mul_one]
  by_cases h3 : G.Adj y z
  · norm_num [SimpleGraph.adjMatrix_apply,h1,h2,h3,h1.symm,h2.symm,h3.symm]
  norm_num [SimpleGraph.adjMatrix_apply,h1,h2,h3,h1.symm,h2.symm,
    show ¬G.Adj z y from fun h => h3 h.symm]

private lemma one_component (h : HasTwoExceptions G) {x u : V}
    (hx : 2 ≤ vertexDegree G x) (hu : 2 ≤ vertexDegree G u) :
    G.connectedComponentMk x = G.connectedComponentMk u := by
  obtain ⟨y,z,hxy,hxz,hyz⟩ := two_neighbors hx
  obtain ⟨v,w,huv,huw,hvw⟩ := two_neighbors hu
  by_contra hne
  refine unique_positive h 1 (.inl rfl) _ _ (exceeds G hxy hxz hyz) (exceeds G huv huw hvw) ?_
  have hzero (i j : V) (hi : G.connectedComponentMk x = G.connectedComponentMk i)
      (hj : G.connectedComponentMk u = G.connectedComponentMk j) :
      unitVec i ⬝ᵥ (G.adjMatrix ℝ *ᵥ unitVec j) = 0 ∧ unitVec i ⬝ᵥ unitVec j = 0 := by
    have he : G.connectedComponentMk i ≠ G.connectedComponentMk j := by rwa [←hi,←hj]
    have hn : i ≠ j := fun h => he (by rw [h])
    have hnad : ¬G.Adj i j := fun h => he (ConnectedComponent.connectedComponentMk_eq_of_adj h)
    simp [unitVec,Matrix.mulVec_single,SimpleGraph.adjMatrix_apply,hnad,hn]
  have hadj := @ConnectedComponent.connectedComponentMk_eq_of_adj V G
  have hc (i) (hi : G.connectedComponentMk x = G.connectedComponentMk i) :
      unitVec i ⬝ᵥ (G.adjMatrix ℝ *ᵥ triple u v w) = 0 ∧ unitVec i ⬝ᵥ triple u v w = 0 := by
    simp only [triple,Matrix.mulVec_add,dotProduct_add,
      (hzero i u hi rfl).1,(hzero i u hi rfl).2,
      (hzero i v hi (hadj huv)).1,(hzero i v hi (hadj huv)).2,
      (hzero i w hi (hadj huw)).1,(hzero i w hi (hadj huw)).2,add_zero,and_self]
  rw [test,show triple x y z = _ from rfl]
  change 1 * ((unitVec x + unitVec y + unitVec z) ⬝ᵥ _) - ((unitVec x + unitVec y + unitVec z) ⬝ᵥ _) = _
  simp only [add_dotProduct,(hc x rfl).1,(hc x rfl).2,(hc y (hadj hxy)).1,(hc y (hadj hxy)).2,
    (hc z (hadj hxz)).1,(hc z (hadj hxz)).2,add_zero,mul_zero,sub_zero]

private lemma leaf_pair (h : HasTwoExceptions G) {x : V} (hx : vertexDegree G x = 1)
    {y : V} (ha : G.Adj x y) : vertexDegree G y = 1 := by
  rw [vertexDegree,ncard_neighborSet,degree_eq_one_iff_existsUnique_adj]
  refine ⟨x,ha.symm,fun z hz => ?_⟩
  by_contra hne
  have hh := leaf_common h hx z (Ne.symm hne)
  rw [common_sum] at hh
  have ht : (if G.Adj y z then (1:ℝ) else 0) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => by split <;> norm_num)).mp hh y
      ((G.mem_neighborFinset _ _).mpr ha)
  simp [hz] at ht

private lemma leaf_class (h : HasTwoExceptions G) {x : V} (hx : vertexDegree G x = 1)
    (C : G.ConnectedComponent) (hmem : x ∈ C.supp) :
    (∀ z ∈ C.supp, vertexDegree G z = 1) ∧ IsK2Component G C := by
  have h1 := hx
  rw [vertexDegree,ncard_neighborSet,degree_eq_one_iff_existsUnique_adj] at h1
  obtain ⟨y,ha,hu⟩ := h1
  have hy := leaf_pair h hx ha
  have hy' : y ∈ C.supp :=
    (C.mem_supp_iff y).mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans
      ((C.mem_supp_iff _).mp hmem))
  have hv (z) (hz : G.Adj y z) : z = x := by
    have hy1 := hy
    rw [vertexDegree,ncard_neighborSet,degree_eq_one_iff_existsUnique_adj] at hy1
    exact hy1.unique hz ha.symm
  have hcut (z : V) (hz : z ∈ C.supp) : z = x ∨ z = y := by
    have hh := (reachable_iff_reflTransGen x z).mp (C.reachable_of_mem_supp hmem hz)
    clear hz
    induction hh with
    | refl => exact .inl rfl
    | tail _ hw ih =>
      rcases ih with rfl|rfl
      · exact .inr (hu _ hw)
      exact .inl (hv _ hw)
  refine ⟨fun z hz => ?_,?_⟩
  · rcases hcut z hz with he|he <;> rw [he] <;> assumption
  let a : ↥C := ⟨x,hmem⟩
  let b : ↥C := ⟨y,hy'⟩
  have hne : a ≠ b := fun he => ha.ne (congrArg Subtype.val he)
  have hc (z : ↥C) : z = a ∨ z = b :=
    (hcut z.val z.property).imp Subtype.ext Subtype.ext
  let f : ↥C ≃ Fin 2 := {
    toFun := fun z => if z = a then 0 else 1
    invFun := fun i => if i = 0 then a else b
    left_inv := by intro z; rcases hc z with rfl|rfl <;> simp [hne.symm]
    right_inv := by intro i; fin_cases i <;> simp [hne.symm]
  }
  have hab : C.toSimpleGraph.Adj a b := ha
  refine ⟨⟨f,?_⟩⟩
  intro v w
  rw [completeGraph_eq_top,top_adj,f.injective.ne_iff]
  exact ⟨fun hne' => by
    rcases hc v with rfl|rfl <;> rcases hc w with rfl|rfl <;>
      first | exact (hne' rfl).elim | exact hab | exact hab.symm,fun he => he.ne⟩

theorem prove_claim_3 : Audit.A7292.claim_3 := by
  intro V fV dV G h
  obtain ⟨x,hx⟩ := big_vertex h
  refine ⟨⟨G.connectedComponentMk x,?_,?_⟩,degree_gap h⟩
  · intro u hu
    by_contra! hlt
    have hh : vertexDegree G u = 1 := by have := positive_degree h u; omega
    have h1 := (leaf_class h hh (G.connectedComponentMk x) hu).1 x
      ConnectedComponent.connectedComponentMk_mem
    omega
  intro C hc
  obtain ⟨u,hu⟩ := C.nonempty_supp
  have hlow : vertexDegree G u < 2 := by
    by_contra! hh
    exact hc (((C.mem_supp_iff u).mp hu).symm.trans (one_component h hh hx))
  have hh : vertexDegree G u = 1 := by have := positive_degree h u; omega
  exact (leaf_class h hh C hu).2

variable {m : ℕ}

private def listed (L : List (Fin m × Fin m)) (i j : Fin m) : Prop :=
  i ≠ j ∧ ((i,j) ∈ L ∨ (j,i) ∈ L)

private instance (L : List (Fin m × Fin m)) (i j : Fin m) : Decidable (listed L i j) := by
  unfold listed
  infer_instance

private lemma listed_adj (L : List (Fin m × Fin m)) (i j : Fin m) :
    (graphFromEdges m L).Adj i j ↔ listed L i j := by
  have haux (B : SimpleGraph (Fin m)) :
      (L.foldl (fun g e => g ⊔ SimpleGraph.edge e.1 e.2) B).Adj i j ↔
        B.Adj i j ∨ listed L i j := by
    induction L generalizing B with
    | nil => simp [listed]
    | cons t L ih =>
      rcases t with ⟨u,v⟩
      rw [List.foldl_cons,ih]
      simp only [sup_adj,edge_adj,listed,List.mem_cons,Prod.mk.injEq]
      grind
  simpa [graphFromEdges] using haux ⊥

private def score (L : List (Fin m × Fin m)) (t : ℤ) (x y : Fin m → ℤ) : ℤ :=
  t * (∑ i, x i * ∑ j, (if listed L i j then 1 else 0) * y j) - ∑ i, x i * y i

private noncomputable def liftVec (f : Fin m → V) (x : Fin m → ℤ) : V → ℝ :=
  ∑ i, Pi.single (f i) (x i:ℝ)

private lemma lift_pairing (f : Fin m → V) (x : Fin m → ℤ) (z : V → ℝ) :
    liftVec f x ⬝ᵥ z = ∑ i, (x i:ℝ) * z (f i) := by
  simp only [dotProduct, liftVec,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact single_dotProduct z _ _

private lemma score_real {f : Fin m → V} (hf : Function.Injective f)
    {L : List (Fin m × Fin m)}
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (graphFromEdges m L).Adj i j)
    (t : ℤ) (x y : Fin m → ℤ) :
    test G t (liftVec f x) (liftVec f y) = (score L t x y:ℝ) := by
  have he (i j : Fin m) : G.adjMatrix ℝ (f i) (f j) =
      if listed L i j then (1:ℝ) else 0 := by
    simp only [SimpleGraph.adjMatrix_apply, ha,listed_adj]
  have hx (i : Fin m) : liftVec f y (f i) = y i := by
    simp [liftVec,Finset.sum_apply,Pi.single_apply,hf.eq_iff]
  rw [test,lift_pairing,lift_pairing,score]
  simp_rw [hx]
  simp only [liftVec,Matrix.mulVec_sum,Finset.sum_apply,Matrix.mulVec_single,Pi.smul_apply,
    right_act,Matrix.col_apply,he]
  push_cast
  simp

private lemma reject (h : HasTwoExceptions G) (L : List (Fin m × Fin m)) (t : ℤ)
    (x y : Fin m → ℤ)
    (hs : (t = 1 ∨ t = -1) ∧ 0 < score L t x x ∧ 0 < score L t y y ∧ score L t x y = 0) :
    ¬HasInducedCopy G (graphFromEdges m L) := by
  rintro ⟨f,hf,ha⟩
  refine unique_positive h (t:ℝ) (by exact_mod_cast hs.1) (liftVec f x) (liftVec f y) ?_ ?_ ?_
  · rw [score_real hf ha]; exact_mod_cast hs.2.1
  · rw [score_real hf ha]; exact_mod_cast hs.2.2.1
  rw [score_real hf ha]; exact_mod_cast hs.2.2.2

theorem prove_claim_4 : Audit.A7292.claim_4 := by
  intro V fV dV G h
  rintro (hA|hB|hC|hD|hE|hF|hG|hH|hJ|hK|hL|hM|hN|hP|hQ|hR|hS|hT)
  · unfold forbiddenA at hA
    exact reject h.2 _ (-1) ![0,0,-1,-1,1] ![1,-1,-1,0,0] (by decide +kernel) hA
  · unfold forbiddenB at hB
    exact reject h.2 _ (-1) ![-1,1,1,0,0] ![0,1,-1,-1,2] (by decide +kernel) hB
  · unfold forbiddenC at hC
    exact reject h.2 _ (-1) ![-1,0,1,0,-1] ![0,-1,0,1,-1] (by decide +kernel) hC
  · unfold forbiddenD at hD
    exact reject h.2 _ (-1) ![-1,0,1,0,-1] ![0,-1,-1,1,0] (by decide +kernel) hD
  · unfold forbiddenE at hE
    exact reject h.2 _ (-1) ![0,-1,0,1,-1] ![1,-1,-1,0,0] (by decide +kernel) hE
  · unfold forbiddenF at hF
    exact reject h.2 _ (-1) ![0,-1,-1,1,0] ![-1,0,0,2,-1] (by decide +kernel) hF
  · unfold forbiddenG at hG
    exact reject h.2 _ (1) ![0,0,0,-1,-1,-1] ![-1,1,-1,0,-1,1] (by decide +kernel) hG
  · unfold forbiddenH at hH
    exact reject h.2 _ (1) ![1,0,1,0,1,0] ![1,-1,1,-1,0,-1] (by decide +kernel) hH
  · unfold forbiddenJ at hJ
    exact reject h.2 _ (1) ![0,0,1,0,1,1] ![-2,1,-1,1,0,1] (by decide +kernel) hJ
  · unfold forbiddenK at hK
    exact reject h.2 _ (1) ![0,0,0,-1,-1,-1] ![1,-1,1,0,1,0] (by decide +kernel) hK
  · unfold forbiddenL at hL
    exact reject h.2 _ (1) ![0,0,0,-1,-1,-1] ![-1,1,-1,1,0,1] (by decide +kernel) hL
  · unfold forbiddenM at hM
    exact reject h.2 _ (1) ![0,1,0,1,0,1] ![1,0,1,0,1,-1] (by decide +kernel) hM
  · unfold forbiddenN at hN
    exact reject h.2 _ (-1) ![0,-1,0,0,1,1] ![1,0,-1,1,1,-1] (by decide +kernel) hN
  · unfold forbiddenP at hP
    exact reject h.2 _ (1) ![0,-1,0,-1,0,-1] ![1,0,1,0,1,0] (by decide +kernel) hP
  · unfold forbiddenQ at hQ
    exact reject h.2 _ (1) ![0,1,0,1,0,1] ![1,0,1,0,1,0] (by decide +kernel) hQ
  · unfold forbiddenR at hR
    exact reject h.2 _ (-1) ![1,0,1,0,-1,0] ![0,1,0,1,0,-1] (by decide +kernel) hR
  · unfold forbiddenS at hS
    exact reject h.2 _ (1) ![0,-1,0,-1,0,-1,1] ![1,0,1,0,-1,-1,1] (by decide +kernel) hS
  · unfold forbiddenT at hT
    exact reject h.2 _ (1) ![0,0,0,-1,-1,-1,0] ![1,-1,1,-1,-1,-1,1] (by decide +kernel) hT

private def partitioned (G : SimpleGraph V) :=
  ∀ x y, G.connectedComponentMk x = G.connectedComponentMk y → x ≠ y → G.Adj x y

private lemma beyond (G : SimpleGraph V) (t : ℝ) (ht : t = 1 ∨ t = -1) (x : V → ℝ)
    (hx : 0 < test G t x x) : ∃ a ∈ spectralExceptions G, 1 < t * a := by
  by_contra! hn
  have hle (i : V) : t * value G i ≤ 1 := by
    rcases eq_or_ne (value G i) 1 with h1|h1
    · rcases ht with rfl|rfl <;> norm_num [h1]
    rcases eq_or_ne (value G i) (-1) with h2|h2
    · rcases ht with rfl|rfl <;> norm_num [h2]
    exact hn _ (Multiset.mem_filter.mpr
      ⟨Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩,h1,h2⟩)
  rw [test,sub_pos,←sum_coeff G,←bilinear_coeff G,Finset.mul_sum] at hx
  apply hx.not_ge
  refine sum_le_sum fun i _ => ?_
  rw [coeff_apply]
  calc
    _ = (t * value G i) * coeff G x i ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hle i)

private lemma clique_or_outliers (G : SimpleGraph V)
    (h : ¬ ((∃ a ∈ spectralExceptions G, 1 < a) ∧ (∃ b ∈ spectralExceptions G, b < -1))) :
    partitioned G := by
  have hpath (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
      G.Adj x z := by
    by_contra hno
    have hp := exceeds G hxy.symm hyz hxz
    let a := unitVec x - unitVec y + unitVec z
    have hneg : 0 < test G (-1) a a := by
      have ha := hxy.ne
      have hb := hyz.ne
      have hh : a ⬝ᵥ a = 3 := by
        simp [a,unitVec,dotProduct_add,dotProduct_sub,ha,ha.symm,hb,hb.symm,hxz,hxz.symm]
        norm_num
      rw [test,hh]
      simp only [a,unitVec,Matrix.mulVec_add,Matrix.mulVec_sub, Matrix.mulVec_single,add_dotProduct,
        sub_dotProduct,single_dotProduct, Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
        Matrix.col_apply,right_act,one_mul,mul_one]
      norm_num [SimpleGraph.adjMatrix_apply,hxy,hyz,hxy.symm,hyz.symm,hno,
        show ¬G.Adj z x from fun h' => hno h'.symm]
    obtain ⟨a,ha,ht⟩ := beyond G 1 (.inl rfl) _ hp
    obtain ⟨b,hb,hs⟩ := beyond G (-1) (.inr rfl) _ hneg
    exact h ⟨⟨a,ha,by linarith⟩,b,hb,by linarith⟩
  intro x y he
  have hr := (reachable_iff_reflTransGen x y).mp (ConnectedComponent.exact he)
  clear he
  induction hr with
  | refl => exact fun hn => (hn rfl).elim
  | @tail u v _ ha ih =>
    intro hne
    rcases eq_or_ne x u with rfl|hu
    · exact ha
    exact hpath x u v (ih hu) ha hne

omit [Fintype V] [DecidableEq V] in
private lemma component_complete (h : partitioned G) (C : G.ConnectedComponent) :
    C.toSimpleGraph = ⊤ := by
  refine eq_top_iff.mpr fun x y hxy => ?_
  have hc : G.connectedComponentMk x.val = G.connectedComponentMk y.val :=
    ((C.mem_supp_iff _).mp x.property).trans ((C.mem_supp_iff _).mp y.property).symm
  exact h _ _ hc (fun he => ((top_adj _ _).mp hxy) (Subtype.ext he))

private lemma exception_order {r s : ℝ} (h : spectralExceptions G = r ::ₘ s ::ₘ 0)
    (hrs : s ≤ r) (hne : ¬ (r > 1 ∧ s < -1)) : partitioned G := by
  apply clique_or_outliers
  rw [h]
  simp
  grind

private lemma drop_trivial {W : Type} [Fintype W] [DecidableEq W]
    (B : Matrix V W ℝ) :
    (B * B.transpose - 1).charpoly.roots.filter (fun x => x ≠ 1 ∧ x ≠ -1) =
      (B.transpose * B - 1).charpoly.roots.filter (fun x => x ≠ 1 ∧ x ≠ -1) := by
  let Y := (Polynomial.X : Polynomial ℝ) + Polynomial.C 1
  have shift : ∀ {T : Type} [Fintype T] [DecidableEq T] (M : Matrix T T ℝ) (x : ℝ),
      Polynomial.eval x (M - 1).charpoly = Polynomial.eval (x+1) M.charpoly := by
    intro T ft dt M x
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, map_add, map_one]
    congr 1
    abel
  have hh : Y ^ Fintype.card W * (B * B.transpose - 1).charpoly =
      Y ^ Fintype.card V * (B.transpose * B - 1).charpoly := by
    apply Polynomial.funext
    intro x
    have ht := congrArg (Polynomial.eval (x+1)) (Matrix.charpoly_mul_comm' B B.transpose)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at ht
    simp only [Y,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,shift]
    exact ht
  have hy : Y ≠ 0 := by
    intro hz
    have h0 := congrArg (Polynomial.eval 0) hz
    simp [Y] at h0
  let p := fun x : ℝ => x ≠ 1 ∧ x ≠ -1
  have hremove (k : ℕ) : (Y^k).roots.filter p = 0 := by
    rw [Polynomial.roots_pow,show Y = _ from rfl,Polynomial.roots_X_add_C]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,Multiset.filter_add,ih]
      simp [p]
  have hr := congrArg (fun f : Polynomial ℝ => f.roots.filter p) hh
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ hy) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ hy) (Matrix.charpoly_monic _).ne_zero),
    Multiset.filter_add, Multiset.filter_add, hremove, hremove, zero_add, zero_add] at hr
  exact hr

private noncomputable def componentSize (G : SimpleGraph V) (C : G.ConnectedComponent) : ℕ :=
  (univ.filter (fun x => G.connectedComponentMk x = C)).card

omit [DecidableEq V] in
private lemma component_positive (C : G.ConnectedComponent) : 0 < componentSize G C := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(C.mem_supp_iff _).mp hx⟩⟩

omit [DecidableEq V] in
private lemma component_card (C : G.ConnectedComponent) :
    componentSize G C = Fintype.card ↥C := by
  have ht : C.supp = ↑(univ.filter (fun x => G.connectedComponentMk x = C)) := by
    ext x
    simp [C.mem_supp_iff]
  rw [← Nat.card_eq_fintype_card]
  change _ = Nat.card ↥C.supp
  rw [Nat.card_coe_set_eq,ht,Set.ncard_coe_finset]
  rfl

omit [DecidableEq V] in
private lemma size_two (h : partitioned G) (C : G.ConnectedComponent) :
    IsK2Component G C ↔ componentSize G C = 2 := by
  rw [component_card]
  constructor
  · rintro ⟨f⟩
    exact (Fintype.card_congr f.toEquiv).trans (Fintype.card_fin _)
  intro hc
  let e := Fintype.equivFinOfCardEq hc
  rw [IsK2Component, component_complete h,completeGraph_eq_top]
  exact ⟨⟨e,fun {_ _} => e.injective.ne_iff⟩⟩

private lemma count_exceptions (h : partitioned G) :
    (spectralExceptions G).card =
      (univ.filter (fun C : G.ConnectedComponent => ¬ IsK2Component G C)).card := by
  let B : Matrix V G.ConnectedComponent ℝ := Matrix.of
    fun v C => if G.connectedComponentMk v = C then 1 else 0
  have h1 : B * B.transpose - 1 = G.adjMatrix ℝ := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.mul_apply,Matrix.transpose_apply,B, Matrix.of_apply,
      ite_mul, one_mul,zero_mul, sum_ite_eq, mem_univ,ite_true]
    rcases eq_or_ne u v with rfl|hne
    · simp
    have he : G.connectedComponentMk v = G.connectedComponentMk u ↔ G.Adj u v :=
      ⟨fun hc => h u v hc.symm hne,fun he => (ConnectedComponent.connectedComponentMk_eq_of_adj he).symm⟩
    simp [SimpleGraph.adjMatrix_apply,hne,he]
  let f (C : G.ConnectedComponent) := (componentSize G C:ℝ) - 1
  have h2 : B.transpose * B - 1 = diagonal f := by
    ext C D
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,B, Matrix.of_apply]
    rcases eq_or_ne C D with rfl|hne
    · rw [diagonal_apply_eq,Matrix.one_apply_eq]
      have hs : ∀ v : V, (if G.connectedComponentMk v = C then (1:ℝ) else 0) *
          (if G.connectedComponentMk v = C then (1:ℝ) else 0) =
          if G.connectedComponentMk v = C then (1:ℝ) else 0 := fun v => by split <;> simp
      simp_rw [hs]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [diagonal_apply_ne _ hne, Matrix.one_apply_ne hne, sub_zero]
    exact sum_eq_zero fun i _ => by split_ifs <;> first | norm_num; done | grind
  have he := drop_trivial B
  have hr : (G.adjMatrix ℝ).charpoly.roots = graphSpectrum G :=
    (adjHerm G).roots_charpoly_eq_eigenvalues
  have hf : (diagonal f).charpoly.roots = univ.val.map f := by
    rw [Matrix.charpoly_diagonal]
    have hp := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map f)
    rw [Multiset.map_map] at hp
    exact hp
  rw [h1,h2,hr,hf] at he
  rw [spectralExceptions,he,Multiset.filter_map,Multiset.card_map]
  apply congrArg Multiset.card
  rw [filter_val]
  refine Multiset.filter_congr fun C _ => ?_
  have hpos : (0:ℝ) < componentSize G C := by exact_mod_cast component_positive C
  have hc : (componentSize G C:ℝ) = 2 ↔ componentSize G C = 2 := by norm_cast
  simp only [Function.comp_apply, f, size_two h]
  rw [← hc]
  constructor <;> intro h' <;> grind

private lemma all_matching (h : partitioned G) (hall : ∀ C : G.ConnectedComponent, IsK2Component G C) :
    Nonempty (G ≃g kCopiesK2 (Fintype.card V / 2)) := by
  let f := G.connectedComponentMk
  have hc (C : G.ConnectedComponent) : Fintype.card {x : V // f x = C} = 2 := by
    rw [Fintype.card_subtype]
    exact (size_two h C).mp (hall C)
  let b (C : G.ConnectedComponent) := Fintype.equivFinOfCardEq (hc C)
  let F := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv b)
  have hh : Fintype.card G.ConnectedComponent = Fintype.card V / 2 := by
    have ht := Fintype.card_congr F
    rw [Fintype.card_prod,Fintype.card_fin] at ht
    omega
  let e := Fintype.equivFinOfCardEq hh
  let φ := F.trans (Equiv.prodCongr e (Equiv.refl (Fin 2)))
  have hφ (i : V) : (φ i).1 = e (f i) := rfl
  refine ⟨⟨φ,?_⟩⟩
  intro u v
  change ((φ u).1 = (φ v).1 ∧ (φ u).2 ≠ (φ v).2) ↔ G.Adj u v
  constructor
  · rintro ⟨h1,h2⟩
    rw [hφ,hφ,e.injective.eq_iff] at h1
    exact h u v h1 (fun he => h2 (by rw [he]))
  intro huv
  have ht : (φ u).1 = (φ v).1 :=
    congrArg e (ConnectedComponent.connectedComponentMk_eq_of_adj huv)
  exact ⟨ht,fun hc => huv.ne (φ.injective (Prod.ext ht hc))⟩

theorem prove_claim_2 : Audit.A7292.claim_2 := by
  intro V fV dV G
  refine ⟨?_,?_,?_⟩
  · intro hz
    have h := clique_or_outliers G (by simp [hz])
    have he := count_exceptions h
    rw [hz, Multiset.card_zero,eq_comm,card_eq_zero] at he
    apply all_matching h
    intro C
    by_contra hne
    have hm : C ∈ univ.filter (fun D : G.ConnectedComponent => ¬IsK2Component G D) :=
      mem_filter.mpr ⟨mem_univ _,hne⟩
    simp [he] at hm
  · rintro ⟨x,hx⟩
    have h := clique_or_outliers G (by rw [hx]; simp; grind)
    refine ⟨component_complete h,?_⟩
    have ht := (count_exceptions h).symm
    rw [hx] at ht
    obtain ⟨C,hC⟩ := card_eq_one.mp (show
      (univ.filter (fun D : G.ConnectedComponent => ¬ IsK2Component G D)).card = 1 from ht)
    refine ⟨C,fun D => ?_⟩
    simpa using (show D ∈ univ.filter (fun D : G.ConnectedComponent => ¬ IsK2Component G D) ↔
      D = C by rw [hC,mem_singleton])
  intro r s hrs hex
  by_cases he : r > 1 ∧ s < -1
  · exact .inl he
  have h := exception_order hex hrs he
  refine .inr ⟨component_complete h,?_⟩
  have ht := (count_exceptions h).symm
  rw [hex] at ht
  obtain ⟨D,E,hne,hD⟩ := card_eq_two.mp (show
    (univ.filter (fun D : G.ConnectedComponent => ¬ IsK2Component G D)).card = 2 from ht)
  refine ⟨D,E,hne,fun C => ?_⟩
  simpa using (show C ∈ univ.filter (fun D : G.ConnectedComponent => ¬ IsK2Component G D) ↔
    C = D ∨ C = E by rw [hD,mem_insert,mem_singleton])

end Sub.S8116
