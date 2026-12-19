import Mathlib
import Audit.A5417

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7737

open Audit.A5417

open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ}

theorem ev_set (h : A.IsHermitian) : eigenSet A = Set.range h.eigenvalues := by
  ext μ
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← h.spectrum_real_eq_range_eigenvalues,← Matrix.spectrum_toLin',
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    intro z
    have m : x ∈ Module.End.eigenspace A.toLin' μ := Module.End.mem_eigenspace_iff.mpr e
    change Module.End.eigenspace A.toLin' μ = ⊥ at z
    rw [z] at m
    exact hx m
  rintro ⟨i,rfl⟩
  exact ⟨(h.eigenvectorBasis i).ofLp,
    (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i),
    h.mulVec_eigenvectorBasis i⟩

theorem max_ev (h : A.IsHermitian) (i : V) : h.eigenvalues i ≤ lambdaMax A := by
  rw [lambdaMax,ev_set h]
  exact le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem min_ev (h : A.IsHermitian) (i : V) : lambdaMin A ≤ h.eigenvalues i := by
  rw [lambdaMin,ev_set h]
  exact csInf_le (Set.finite_range _).bddBelow ⟨i,rfl⟩

theorem max_idx [Nonempty V] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = lambdaMax A := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨i, (IsGreatest.csSup_eq (s := eigenSet A) ?_).symm⟩
  rw [ev_set h]
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

theorem min_idx [Nonempty V] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = lambdaMin A := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨i, (IsLeast.csInf_eq (s := eigenSet A) ?_).symm⟩
  rw [ev_set h]
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

theorem positive_shifts (h : A.IsHermitian) :
    (lambdaMax A • (1 : Matrix V V ℝ) - A).PosSemidef ∧
    (A - lambdaMin A • (1 : Matrix V V ℝ)).PosSemidef := by
  let U := h.eigenvectorUnitary.val
  have spec : A = U * diagonal h.eigenvalues * Uᴴ := h.spectral_theorem
  have scaled (r : ℝ) : U * diagonal (fun _ : V => r) * Uᴴ = r • (1 : Matrix V V ℝ) := by
    have d : diagonal (fun _ : V => r) = r • (1 : Matrix V V ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [d,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show U * Uᴴ = 1 from h.eigenvectorUnitary.property.2]
  constructor
  · have p : (diagonal (fun _ : V => lambdaMax A) - diagonal h.eigenvalues).PosSemidef := by
      rw [diagonal_sub,posSemidef_diagonal_iff]
      exact fun i => sub_nonneg.mpr (max_ev h i)
    have q := p.mul_mul_conjTranspose_same U
    rwa [mul_sub,sub_mul,scaled,← spec] at q
  have p : (diagonal h.eigenvalues - diagonal (fun _ : V => lambdaMin A)).PosSemidef := by
    rw [diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (min_ev h i)
  have q := p.mul_mul_conjTranspose_same U
  rwa [mul_sub,sub_mul,scaled,← spec] at q

omit [DecidableEq V] in
theorem unit_dot (x : V → ℝ) (hx : IsUnitVec x) : x ⬝ᵥ x = 1 := by
  simpa [IsUnitVec,dotProduct,pow_two] using hx

theorem basis_unit (h : A.IsHermitian) (i : V) :
    IsUnitVec (h.eigenvectorBasis i).ofLp := by
  have b := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis i)
  rw [h.eigenvectorBasis.orthonormal.norm_eq_one] at b
  simpa [IsUnitVec,Real.norm_eq_abs,sq_abs] using b.symm

theorem max_form (h : A.IsHermitian) (x : V → ℝ) :
    qform A x ≤ lambdaMax A * (x ⬝ᵥ x) := by
  have p := (positive_shifts h).1.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem min_form (h : A.IsHermitian) (x : V → ℝ) :
    lambdaMin A * (x ⬝ᵥ x) ≤ qform A x := by
  have p := (positive_shifts h).2.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem max_eq_form (h : A.IsHermitian) (x : V → ℝ) (hx : IsUnitVec x) :
    lambdaMax A = qform A x ↔ A *ᵥ x = lambdaMax A • x := by
  have p := (positive_shifts h).1.dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    unit_dot x hx,mul_one,sub_eq_zero,sub_eq_zero] at p
  exact p.trans eq_comm

theorem min_eq_form (h : A.IsHermitian) (x : V → ℝ) (hx : IsUnitVec x) :
    lambdaMin A = qform A x ↔ A *ᵥ x = lambdaMin A • x := by
  have p := (positive_shifts h).2.dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    unit_dot x hx,mul_one,sub_eq_zero,sub_eq_zero] at p
  exact eq_comm.trans p

noncomputable def rankIndex (V : Type*) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

theorem sorted_spectrum (h : A.IsHermitian) : eigenList A h = List.ofFn h.eigenvalues₀ := by
  have m : Finset.univ.val.map h.eigenvalues = ↑(List.ofFn h.eigenvalues₀) := by
    let e := rankIndex V
    have eq : h.eigenvalues = h.eigenvalues₀ ∘ e.toEmbedding := rfl
    rw [eq,← Multiset.map_map,← Finset.map_val,Finset.map_univ_equiv,Fin.univ_val_map]
  rw [eigenList,m,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  rw [List.pairwise_ofFn]
  intro i j hij
  exact decide_eq_true (h.eigenvalues₀_antitone hij.le)

theorem lambdaK_eq (h : A.IsHermitian) (k : Fin (Fintype.card V)) :
    lambdaK A h k = h.eigenvalues₀ k := by
  unfold lambdaK
  rw [List.get_eq_getElem]
  simp [sorted_spectrum h,Fin.cast_eq_cast']

theorem real_energy (h : A.IsHermitian) (x : V → ℝ) :
    qform A x = ∑ i, h.eigenvalues i * ((star h.eigenvectorUnitary.val *ᵥ x) i)^2 := by
  let U := h.eigenvectorUnitary.val
  have spec : A = U * diagonal h.eigenvalues * star U := h.spectral_theorem
  have e : x ᵥ* U = star U *ᵥ x := by
    rw [← Matrix.mulVec_transpose,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold qform
  conv_lhs => rw [spec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,e]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  unfold U
  ring

theorem real_mass (U : Matrix.unitaryGroup V ℝ) (x : V → ℝ) :
    ∑ i, ((star U.val *ᵥ x) i)^2 = x ⬝ᵥ x := by
  have e : x ᵥ* U.val = star U.val *ᵥ x := by
    rw [← Matrix.mulVec_transpose,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
  change ∑ i, ((star U.val *ᵥ x) i)^2 = _
  simp only [pow_two]
  change (star U.val *ᵥ x) ⬝ᵥ (star U.val *ᵥ x) = _
  conv_lhs => lhs; rw [← e]
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show U.val * star U.val = 1 from U.property.2,one_mulVec]

-- The two forbidden sets of spectral coordinates occupy at most n-1 dimensions.
-- A nonzero kernel vector has Rayleigh quotient above the first k-th eigenvalue
-- and below the second k-th eigenvalue.
theorem joint_vector {B : Matrix V V ℝ} (h : A.IsHermitian) (g : B.IsHermitian)
    (k : Fin (Fintype.card V)) :
    ∃ x : V → ℝ, 0 < x ⬝ᵥ x ∧
      lambdaK A h k * (x ⬝ᵥ x) ≤ qform A x ∧
      qform B x ≤ lambdaK B g k * (x ⬝ᵥ x) := by
  let e := rankIndex V
  let I := Finset.univ.filter (fun i => k < e i)
  let J := Finset.univ.filter (fun i => e i < k)
  have dis : Disjoint I J := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_filter.mp a).2.not_ge (Finset.mem_filter.mp b).2.le
  have lt : I.card + J.card < Fintype.card V := by
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_lt_univ_of_notMem (x := e.symm k) (by simp [I,J])
  let U := star h.eigenvectorUnitary.val
  let W := star g.eigenvectorUnitary.val
  let p : (V → ℝ) →ₗ[ℝ] (I → ℝ) × (J → ℝ) :=
    { toFun := fun x => (fun i => (U *ᵥ x) i.val, fun j => (W *ᵥ x) j.val)
      map_add' := by intros; ext <;> simp [Matrix.mulVec_add]
      map_smul' := by intros; ext <;> simp [Matrix.mulVec_smul] }
  have rk : Module.finrank ℝ ((I → ℝ) × (J → ℝ)) < Module.finrank ℝ (V → ℝ) := by
    simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] using lt
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := p) rk)
  have z := LinearMap.mem_ker.mp hx
  have pos : 0 < x ⬝ᵥ x := by
    have a := dotProduct_star_self_nonneg x
    rw [star_trivial] at a
    exact lt_of_le_of_ne a (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  refine ⟨x,pos,?_,?_⟩
  · rw [lambdaK_eq h,real_energy h,← real_mass h.eigenvectorUnitary x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases a : k < e i
    · have zero : (U *ᵥ x) i = 0 :=
        congrFun (congrArg Prod.fst z) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
      change _ * ((U *ᵥ x) i)^2 ≤ _ * ((U *ᵥ x) i)^2
      simp [zero]
    exact mul_le_mul_of_nonneg_right (h.eigenvalues₀_antitone (not_lt.mp a)) (sq_nonneg _)
  rw [lambdaK_eq g,real_energy g,← real_mass g.eigenvectorUnitary x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : e i < k
  · have zero : (W *ᵥ x) i = 0 :=
      congrFun (congrArg Prod.snd z) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
    change _ * ((W *ᵥ x) i)^2 ≤ _ * ((W *ᵥ x) i)^2
    simp [zero]
  exact mul_le_mul_of_nonneg_right (g.eigenvalues₀_antitone (not_lt.mp a)) (sq_nonneg _)

theorem form_affine (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) :
    qform (aMatrix G α) x =
      α * qform (G.degMatrix ℝ) x + (1-α) * qform (G.adjMatrix ℝ) x := by
  simp only [qform,aMatrix,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem degree_bounds (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    (G.minDegree : ℝ) * (x ⬝ᵥ x) ≤ qform (G.degMatrix ℝ) x ∧
      qform (G.degMatrix ℝ) x ≤ (G.maxDegree : ℝ) * (x ⬝ᵥ x) := by
  simp only [qform,dotProduct,Finset.mul_sum,G.degMatrix_mulVec_apply]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (x i)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.minDegree_le_degree i)
      (mul_self_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (x i)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree i)
    (mul_self_nonneg _)

-- Proposition 10. Compare the two quadratic forms on the joint test vector.
theorem prove_claim_8 : Audit.A5417.claim_8 := by
  intro V f d G adj α ha hb k
  have h := aMatrix_isHermitian G α
  have g := adjMatrix_isHermitian G
  unfold lambdaKG lambdaKAdj
  constructor
  · obtain ⟨x,p,l,u⟩ := joint_vector g h k
    apply le_of_mul_le_mul_right _ p
    rw [add_mul,mul_assoc,mul_assoc (1-α)]
    rw [form_affine] at u
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (degree_bounds G x).1 ha)
      (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb))) u
  obtain ⟨x,p,l,u⟩ := joint_vector h g k
  apply le_of_mul_le_mul_right _ p
  rw [add_mul,mul_assoc,mul_assoc (1-α)]
  rw [form_affine] at l
  exact le_trans l (add_le_add (mul_le_mul_of_nonneg_left (degree_bounds G x).2 ha)
    (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hb)))

theorem lap_step (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V))
    (α β : ℝ) : lambdaKG G α k - lambdaKG G β k ≤ |lambdaMax (G.lapMatrix ℝ)| * |α-β| := by
  obtain ⟨x,p,l,u⟩ := joint_vector (aMatrix_isHermitian G α) (aMatrix_isHermitian G β) k
  have step : qform (aMatrix G α) x - qform (aMatrix G β) x =
      (α-β) * qform (G.lapMatrix ℝ) x := by
    rw [form_affine,form_affine]
    simp only [qform,SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub]
    ring
  have b : 0 ≤ qform (G.lapMatrix ℝ) x := by
    have v := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    rwa [star_trivial] at v
  have a := (max_form (G.isHermitian_lapMatrix ℝ) x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) p.le)
  apply le_of_mul_le_mul_right _ p
  rw [sub_mul,mul_comm _ |α-β|,mul_assoc]
  exact le_trans (sub_le_sub l u) (step.le.trans ((mul_le_mul_of_nonneg_right
    (le_abs_self _) b).trans (mul_le_mul_of_nonneg_left a (abs_nonneg _))))

theorem form_mix (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (α β a b : ℝ) (mix : a + b = 1) :
    qform (aMatrix G (a*α+b*β)) x =
      a * qform (aMatrix G α) x + b * qform (aMatrix G β) x := by
  rw [form_affine,form_affine,form_affine]
  linear_combination -qform (G.adjMatrix ℝ) x * mix

theorem max_unit (h : A.IsHermitian) [Nonempty V] :
    ∃ x, IsUnitVec x ∧ lambdaMax A = qform A x := by
  obtain ⟨i,hi⟩ := max_idx h
  exact ⟨_,basis_unit h i,(max_eq_form h _ (basis_unit h i)).mpr
    (by rw [← hi]; exact h.mulVec_eigenvectorBasis i)⟩

theorem min_unit (h : A.IsHermitian) [Nonempty V] :
    ∃ x, IsUnitVec x ∧ lambdaMin A = qform A x := by
  obtain ⟨i,hi⟩ := min_idx h
  exact ⟨_,basis_unit h i,(min_eq_form h _ (basis_unit h i)).mpr
    (by rw [← hi]; exact h.mulVec_eigenvectorBasis i)⟩

-- Proposition 4: the Laplacian gives a common Lipschitz constant for all k.
theorem prove_claim_4 : Audit.A5417.claim_4 := by
  intro V f d G adj
  constructor
  · intro k
    refine ⟨⟨|lambdaMax (G.lapMatrix ℝ)|,abs_nonneg _⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro α _ β _
    simp only [Real.dist_eq]
    refine abs_le.mpr ⟨?_,lap_step G k α β⟩
    have e := lap_step G k β α
    rw [abs_sub_comm β α] at e
    rw [← neg_sub (lambdaKG G β k) (lambdaKG G α k)]
    exact neg_le_neg e
  cases isEmpty_or_nonempty V with
  | inl e =>
    have z (x : V → ℝ) : x = 0 := Subsingleton.elim _ _
    constructor
    · refine ⟨convex_Icc _ _,?_⟩
      intros
      simp [lambdaMaxG,lambdaMax,eigenSet,z]
    refine ⟨convex_Icc _ _,?_⟩
    intros
    simp [lambdaMinG,lambdaMin,eigenSet,z]
  | inr ne =>
    constructor
    · refine ⟨convex_Icc _ _,?_⟩
      intro α _ β _ a b ha hb mix
      simp only [smul_eq_mul,lambdaMaxG]
      obtain ⟨x,un,eq⟩ := max_unit (aMatrix_isHermitian G (a*α+b*β))
      rw [eq,form_mix G x α β a b mix]
      have bound (t : ℝ) : qform (aMatrix G t) x ≤ lambdaMax (aMatrix G t) := by
        simpa only [unit_dot x un,mul_one] using max_form (aMatrix_isHermitian G t) x
      exact add_le_add (mul_le_mul_of_nonneg_left (bound α) ha)
        (mul_le_mul_of_nonneg_left (bound β) hb)
    refine ⟨convex_Icc _ _,?_⟩
    intro α _ β _ a b ha hb mix
    simp only [smul_eq_mul,lambdaMinG]
    obtain ⟨x,un,eq⟩ := min_unit (aMatrix_isHermitian G (a*α+b*β))
    rw [eq,form_mix G x α β a b mix]
    have bound (t : ℝ) : lambdaMin (aMatrix G t) ≤ qform (aMatrix G t) x := by
      simpa only [unit_dot x un,mul_one] using min_form (aMatrix_isHermitian G t) x
    exact add_le_add (mul_le_mul_of_nonneg_left (bound α) ha)
      (mul_le_mul_of_nonneg_left (bound β) hb)

end Sub.S7737
