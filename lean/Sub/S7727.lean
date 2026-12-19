import Mathlib
import Audit.A5417

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7727

open Audit.A5417
open Matrix

theorem scalar_max {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (r : ℝ) :
    lambdaMax (r • (1 : Matrix V V ℝ)) = r := by
  have eq : eigenSet (r • (1 : Matrix V V ℝ)) = {r} := by
    ext μ
    constructor
    · rintro ⟨x,hx,e⟩
      rw [smul_mulVec,one_mulVec] at e
      exact (smul_left_injective ℝ hx e).symm
    rintro (rfl : μ = r)
    exact ⟨1, one_ne_zero, by rw [smul_mulVec,one_mulVec]⟩
  rw [lambdaMax,eq,csSup_singleton]

-- Proposition 8. The edgeless graph is regular but has chromatic number one.
theorem refute_claim_6 : ¬ Audit.A5417.claim_6 := by
  intro h
  have b := h (ULift (Fin 2)) inferInstance inferInstance ⊥ inferInstance 0
    ⟨0,SimpleGraph.IsRegularOfDegree.bot⟩ (by simp [SimpleGraph.chromaticNumber_bot]) (by simp [SimpleGraph.chromaticNumber_bot])
    (by simp [SimpleGraph.chromaticNumber_bot])
  apply b
  simp only [aMatrix,zero_smul,SimpleGraph.adjMatrix_bot,smul_zero,add_zero]
  exact Matrix.PosSemidef.zero

theorem zero_max {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] :
    lambdaMax (0 : Matrix V V ℝ) = 0 := by simpa using (scalar_max (V := V) 0)

-- Corollary 12. At α = 1/2 the claimed lower bound is 1/2, while the matrix vanishes.
theorem refute_claim_10 : ¬ Audit.A5417.claim_10 := by
  intro h
  have b := (h (ULift (Fin 2)) inferInstance inferInstance ⊥ inferInstance (1/2)).1
    (by norm_num) le_rfl
  norm_num [lambdaMaxG,aMatrix,zero_max,SimpleGraph.maxDegree_bot_eq_zero] at b

theorem top_one {V : Type*} [Fintype V] [DecidableEq V] :
    aMatrix (⊤ : SimpleGraph V) 1 = ((Fintype.card V - 1 : ℕ) : ℝ) • (1 : Matrix V V ℝ) := by
  ext i j
  simp [aMatrix,Matrix.one_apply,Matrix.natCast_apply]

theorem top_one_max {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] :
    lambdaMaxG (⊤ : SimpleGraph V) 1 = (Fintype.card V - 1 : ℕ) := by
  rw [lambdaMaxG,top_one,scalar_max]

-- Proposition 11. At α = 1 the complete triangle attains equality but is not a star.
theorem refute_claim_9 : ¬ Audit.A5417.claim_9 := by
  intro h
  have eq := ((h (ULift (Fin 3)) inferInstance inferInstance inferInstance ⊤ inferInstance
    1 zero_le_one le_rfl).2 SimpleGraph.connected_top).mp
  obtain ⟨r,e,_⟩ := eq (by norm_num [top_one_max,SimpleGraph.maxDegree_top])
  obtain ⟨u,v,a,b,c⟩ := (show ∀ r : Fin 3, ∃ u v, u ≠ v ∧ u ≠ r ∧ v ≠ r by decide) r.down
  have he : (SimpleGraph.starGraph r).Adj (ULift.up u) (ULift.up v) := by
    rw [← e]
    simpa
  rcases (SimpleGraph.starGraph_adj.mp he).2 with hu|hv
  · exact b (congrArg ULift.down hu)
  exact c (congrArg ULift.down hv)

-- Proposition 16. At α = 1, K₂ has Aα = I. Its automorphism interchanges the coordinates.
theorem refute_claim_14 : ¬ Audit.A5417.claim_14 := by
  intro h
  have b := h (ULift (Fin 2)) inferInstance inferInstance ⊤ inferInstance 1 zero_le_one le_rfl
    SimpleGraph.connected_top (ULift.up 0) (ULift.up 1)
  have e := b ⟨⟨Equiv.swap _ _, by intro u v; simp⟩, Equiv.swap_apply_left _ _⟩
    (fun x => if x.down = 0 then 1 else 2) (by
      rw [top_one_max,top_one,smul_mulVec,one_mulVec])
  norm_num at e

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem degree_estimate (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα : α ≤ 1)
    (x : V → ℝ) :
    (2 * α - 1) * ∑ i, (G.degree i : ℝ) * x i ^ 2 ≤ star x ⬝ᵥ aMatrix G α *ᵥ x := by
  let A := G.adjMatrix ℝ
  let D := ∑ i, (G.degree i : ℝ) * x i ^ 2
  have d1 : ∑ i, ∑ j, A i j * x i ^ 2 = D := by
    apply Finset.sum_congr rfl
    intro i _
    have s : ∑ j, A i j = (G.degree i : ℝ) := by
      simpa [Matrix.mulVec,dotProduct,A] using
        (SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (v := i) (a := (1:ℝ)))
    rw [← Finset.sum_mul,s]
  have d2 : ∑ i, ∑ j, A i j * x j ^ 2 = D := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ d1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show A j i = A i j from (G.isSymm_adjMatrix (α := ℝ)).apply i j]
  have b : -(2 : ℝ) * (x ⬝ᵥ A *ᵥ x) ≤ D + D := by
    rw [← d1]
    conv_rhs => rhs; rw [d1,← d2]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h : 0 ≤ A i j := by
      simp [A,SimpleGraph.adjMatrix_apply]
      split <;> norm_num
    nlinarith only [mul_nonneg h (sq_nonneg (x i + x j))]
  have v : x ⬝ᵥ G.degMatrix ℝ *ᵥ x = D := by
    exact Finset.sum_congr rfl fun i _ => by rw [G.degMatrix_mulVec_apply]; ring
  rw [star_trivial,aMatrix,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,v,smul_eq_mul,smul_eq_mul]
  change (2 * α - 1) * D ≤ α * D + (1 - α) * (x ⬝ᵥ A *ᵥ x)
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hα)]

-- Proposition 6. The positive coefficient of the degree form gives strictness.
theorem prove_claim_5 : Audit.A5417.claim_5 := by
  intro V f d G adj α ha hb
  have p : 0 < 2 * α - 1 := by linarith
  constructor
  · refine posSemidef_iff_dotProduct_mulVec.mpr ⟨aMatrix_isHermitian G α, ?_⟩
    intro x
    exact le_trans (mul_nonneg p.le (Finset.sum_nonneg fun i _ => by positivity))
      (degree_estimate G α hb x)
  intro h
  refine posDef_iff_dotProduct_mulVec.mpr ⟨aMatrix_isHermitian G α, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have e : 0 < (G.degree i : ℝ) := by
    exact_mod_cast (G.degree_pos_iff_exists_adj i).mpr (h i)
  exact lt_of_lt_of_le (mul_pos p (Finset.sum_pos' (fun i _ => by positivity)
    ⟨i,Finset.mem_univ _,mul_pos e (sq_pos_of_ne_zero hi)⟩)) (degree_estimate G α hb x)

theorem comp_regular_degree (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (d : ℕ) (r : componentRegular G C d) (v : V) (hv : v ∈ C.supp) : G.degree v = d := by
  classical
  let w : C := ⟨v,hv⟩
  have h : G.neighborSet w.val ⊆ C.supp := fun _ adj => C.mem_supp_of_adj_mem_supp hv adj
  have e := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (v := w) h
  refine e.symm.trans ?_
  have rr := r w
  convert rr using 1
  congr 1
  exact Subsingleton.elim _ _

-- Proposition 18, equality in (15). At α=0 equality is automatic, even on P₃.
theorem refute_claim_16 : ¬ Audit.A5417.claim_16 := by
  intro h
  have b := (h (ULift (Fin 3)) inferInstance inferInstance (SimpleGraph.starGraph (ULift.up 0))
    inferInstance 0 le_rfl zero_le_one).2.2.1
  obtain ⟨C,d,r,_⟩ := b (by simp [lambdaMaxG,aMatrix])
  have con := SimpleGraph.connected_starGraph (ULift.up (0 : Fin 3))
  obtain ⟨u,hu⟩ := C.nonempty_supp
  have allv (v) : v ∈ C.supp := by
    exact (SimpleGraph.ConnectedComponent.sound (con.preconnected v u)).trans hu
  have e0 := comp_regular_degree _ C d r (ULift.up 0) (allv _)
  have e1 := comp_regular_degree _ C d r (ULift.up 1) (allv _)
  rw [SimpleGraph.degree_starGraph_center] at e0
  rw [SimpleGraph.degree_starGraph_of_ne_center (by simp)] at e1
  norm_num at e0
  omega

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

-- Proposition 1. Equality in the quadratic bound is the kernel condition for a PSD shift.
theorem prove_claim_1 : Audit.A5417.claim_1 := by
  intro V f d G adj α _ _
  let M := aMatrix G α
  have h := aMatrix_isHermitian G α
  let S := {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧ r = qform M x}
  refine ⟨?_,?_,fun x hx => ⟨max_eq_form h x hx,min_eq_form h x hx⟩⟩
  · change lambdaMax M = sSup S
    cases isEmpty_or_nonempty V with
    | inl e =>
      have b : S = ∅ := by simp [S,IsUnitVec]
      have he : Set.range h.eigenvalues = ∅ := by ext; simp [Set.mem_range]
      rw [lambdaMax,ev_set h,b,he]
    | inr ne =>
      obtain ⟨i,hi⟩ := max_idx h
      apply Eq.symm
      apply IsGreatest.csSup_eq
      refine ⟨⟨_,basis_unit h i,(max_eq_form h _ (basis_unit h i)).mpr ?_⟩,?_⟩
      · rw [← hi]; exact h.mulVec_eigenvectorBasis i
      rintro _ ⟨x,hx,rfl⟩
      simpa only [unit_dot x hx,mul_one] using max_form h x
  change lambdaMin M = sInf S
  cases isEmpty_or_nonempty V with
  | inl e =>
    have b : S = ∅ := by simp [S,IsUnitVec]
    have he : Set.range h.eigenvalues = ∅ := by ext; simp [Set.mem_range]
    rw [lambdaMin,ev_set h,b,he]
  | inr ne =>
    obtain ⟨i,hi⟩ := min_idx h
    apply Eq.symm
    apply IsLeast.csInf_eq
    refine ⟨⟨_,basis_unit h i,(min_eq_form h _ (basis_unit h i)).mpr ?_⟩,?_⟩
    · rw [← hi]; exact h.mulVec_eigenvectorBasis i
    rintro _ ⟨x,hx,rfl⟩
    simpa only [unit_dot x hx,mul_one] using min_form h x

variable {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}

theorem mat_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (ha : 0 ≤ α) (hb : α ≤ 1)
    (i j : V) : 0 ≤ aMatrix G α i j := by
  simp only [aMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg (sub_nonneg.mpr hb) ?_)
  · simp [SimpleGraph.degMatrix,Matrix.diagonal_apply]; split <;> positivity
  simp [SimpleGraph.adjMatrix_apply]; split <;> norm_num

theorem nonneg_top_vector [Nonempty V] (h : A.IsHermitian) (nonneg : ∀ i j, 0 ≤ A i j) :
    ∃ x, HasNonnegEigen A (lambdaMax A) x := by
  obtain ⟨i,hi⟩ := max_idx h
  let u := (h.eigenvectorBasis i).ofLp
  let x := fun j => |u j|
  have un : IsUnitVec u := basis_unit h i
  have xn : IsUnitVec x := by simpa [x,IsUnitVec,sq_abs] using un
  have uz : lambdaMax A = qform A u := (max_eq_form h u un).mpr (by
    rw [← hi]; exact h.mulVec_eigenvectorBasis i)
  have lower : qform A u ≤ qform A x := by
    simp only [qform,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    simpa only [abs_mul,abs_of_nonneg (nonneg j k),x] using
      (le_abs_self (u j * (A j k * u k)))
  have upper := max_form h x
  rw [unit_dot x xn,mul_one] at upper
  have ne : x ≠ 0 := by
    intro e
    have b := unit_dot x xn
    simp [e] at b
  exact ⟨x,ne,fun j => abs_nonneg _,(max_eq_form h x xn).mp
    (le_antisymm (uz.le.trans lower) upper)⟩

omit [DecidableEq V] in
theorem left_eigen (h : A.IsHermitian) {x : V → ℝ} {r : ℝ}
    (hx : A *ᵥ x = r • x) (y : V → ℝ) :
    x ⬝ᵥ A *ᵥ y = r * (x ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h.isSymm.eq,hx,smul_dotProduct,
      smul_eq_mul]

omit [DecidableEq V] in
noncomputable def degrees (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  fun i => G.degree i

theorem row_formula (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) (i : V) :
    (aMatrix G α *ᵥ x) i = α * (G.degree i : ℝ) * x i +
      (1-α) * ∑ j ∈ G.neighborFinset i, x j := by
  rw [aMatrix,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    G.degMatrix_mulVec_apply,G.adjMatrix_mulVec_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem row_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    aMatrix G α *ᵥ 1 = degrees G := by
  funext i
  rw [row_formula]
  simp [degrees]
  ring

theorem row_degree (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    aMatrix G α *ᵥ degrees G = secondBoundTerm G α := by
  funext i
  rw [row_formula]
  simp [degrees,secondBoundTerm,neighborDegreeSum,pow_two,mul_assoc]

omit [DecidableEq V] in
theorem mass_pos {x : V → ℝ} (ne : x ≠ 0) (h : ∀ i, 0 ≤ x i) : 0 < x ⬝ᵥ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  simpa [dotProduct] using Finset.sum_pos' (s := Finset.univ) (fun i _ => h i)
    ⟨i,Finset.mem_univ _,(h i).lt_of_ne (Ne.symm hi)⟩

omit [DecidableEq V] in
theorem weighted_bounds {w x y : V → ℝ} {r a b : ℝ} (nn : ∀ i, 0 ≤ w i)
    (p : 0 < w ⬝ᵥ x) (eq : w ⬝ᵥ y = r * (w ⬝ᵥ x))
    (bounds : ∀ i, y i ≤ b * x i ∧ a * x i ≤ y i) : r ≤ b ∧ a ≤ r := by
  constructor
  · apply le_of_mul_le_mul_right _ p
    rw [← eq,dotProduct,dotProduct,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm b]; exact mul_le_mul_of_nonneg_left (bounds i).1 (nn i)
  apply le_of_mul_le_mul_right _ p
  rw [← eq,dotProduct,dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm a]; exact mul_le_mul_of_nonneg_left (bounds i).2 (nn i)

theorem edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i : V) :
    ∑ j ∈ G.neighborFinset i, edgeTerm G α i j = secondBoundTerm G α i := by
  simp [edgeTerm,secondBoundTerm,neighborDegreeSum,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem leading_pos_of_adj {v w : V} (h : G.Adj v w) (α : ℝ) : 0 < lambdaMaxG G α := by
  have p : 0 < qform (aMatrix G α) 1 := by
    rw [qform,row_one,dotProduct]
    simp only [Pi.one_apply,one_mul,degrees]
    have hp := (G.degree_pos_iff_exists_adj v).mpr ⟨w,h⟩
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨v,Finset.mem_univ _,by exact_mod_cast hp⟩
  have b := p.trans_le (max_form (aMatrix_isHermitian G α) 1)
  exact pos_of_mul_pos_left b (by simp [dotProduct])

-- Corollary 21, including both orders of every edge as specified on p.14.
theorem prove_claim_19 : Audit.A5417.claim_19 := by
  intro V f d G adj α ha hb hE
  obtain ⟨⟨u,v⟩,huv⟩ := hE
  have a : G.Adj u v := (Finset.mem_filter.mp huv).2
  have : Nonempty V := ⟨u⟩
  have h := aMatrix_isHermitian G α
  obtain ⟨x,ne,nn,eq⟩ := nonneg_top_vector h (mat_nonneg G ha hb)
  have p : 0 < x ⬝ᵥ degrees G := by
    rw [← row_one G α,left_eigen h eq]
    exact mul_pos (leading_pos_of_adj a α) (mass_pos ne nn)
  have b := left_eigen h eq (degrees G)
  rw [row_degree] at b
  apply weighted_bounds nn p b
  intro i
  let t := fun z : V × V => edgeTerm G α z.1 z.2
  have mem (j : V) (m : j ∈ G.neighborFinset i) : (i,j) ∈ edgePairs G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(G.mem_neighborFinset i j).mp m⟩
  rw [← edge_sum]
  constructor
  · have s : (∑ j ∈ G.neighborFinset i, t (i,j)) ≤
        (∑ _j ∈ G.neighborFinset i, (edgePairs G).sup' ⟨(u,v),huv⟩ t) :=
      Finset.sum_le_sum (fun j m => Finset.le_sup' t (mem j m))
    simpa [degrees,t,mul_comm] using s
  have s : (∑ _j ∈ G.neighborFinset i, (edgePairs G).inf' ⟨(u,v),huv⟩ t) ≤
      (∑ j ∈ G.neighborFinset i, t (i,j)) :=
    Finset.sum_le_sum (fun j m => Finset.inf'_le t (mem j m))
  simpa [degrees,t,mul_comm] using s

-- Proposition 23. The row sums of Aα² are the stated degree expressions.
theorem prove_claim_20 : Audit.A5417.claim_20 := by
  intro V f d n G adj α ha hb
  have h := aMatrix_isHermitian G α
  obtain ⟨x,ne,nn,eq⟩ := nonneg_top_vector h (mat_nonneg G ha hb)
  have b : x ⬝ᵥ secondBoundTerm G α = lambdaMaxG G α ^ 2 * (x ⬝ᵥ 1) := by
    rw [← row_degree,left_eigen h eq,← row_one G α,left_eigen h eq,lambdaMaxG,pow_two,mul_assoc]
  apply weighted_bounds nn (mass_pos ne nn) b
  intro i
  rw [Pi.one_apply,mul_one,mul_one]
  exact ⟨Finset.le_sup' _ (Finset.mem_univ _),Finset.inf'_le _ (Finset.mem_univ _)⟩

theorem positive_on_connected {x : V → ℝ} {r : ℝ} (hb : α < 1)
    (con : G.Connected) (hx : HasNonnegEigen (aMatrix G α) r x) : ∀ i, 0 < x i := by
  obtain ⟨ne,nn,eq⟩ := hx
  have step {i j : V} (a : G.Adj i j) (hj : 0 < x j) : 0 < x i := by
    by_contra! hn
    have z := (nn i).antisymm hn
    have p : 0 < ∑ k ∈ G.neighborFinset i, x k :=
      Finset.sum_pos' (fun k _ => nn k) ⟨j,(G.mem_neighborFinset i j).mpr a,hj⟩
    have f := congrFun eq i
    rw [row_formula,Pi.smul_apply,smul_eq_mul,← z,mul_zero,mul_zero,zero_add] at f
    exact (mul_pos (sub_pos.mpr hb) p).ne' f
  have spread {i j : V} (w : G.Walk i j) : 0 < x j → 0 < x i := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun t => step a (ih t)
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨w⟩ := con.preconnected i j
  exact spread w ((nn j).lt_of_ne (Ne.symm hj))

theorem constant_regular [Nonempty V] (pos : ∀ v, 0 < (G.degree v : ℝ))
    (ha : 1/2 < α) (hb : α ≤ 1) (r : ℝ)
    (eq : ∀ i, secondBoundTerm G α i = r * degrees G i) :
    ∃ d, G.IsRegularOfDegree d := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (degrees G) Finset.univ_nonempty
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ (degrees G) Finset.univ_nonempty
  have lower : α * degrees G u + (1-α) * degrees G v ≤ r := by
    apply le_of_mul_le_mul_right _ (pos u)
    have s : (∑ _j ∈ G.neighborFinset u, (α * degrees G u + (1-α) * degrees G v)) ≤
        ∑ j ∈ G.neighborFinset u, edgeTerm G α u j :=
      Finset.sum_le_sum fun j _ => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hv j (Finset.mem_univ _)) (sub_nonneg.mpr hb))
    rw [edge_sum,eq] at s
    simpa [degrees,mul_comm,mul_add,add_mul] using s
  have upper : r ≤ α * degrees G v + (1-α) * degrees G u := by
    apply le_of_mul_le_mul_right _ (pos v)
    have s : (∑ j ∈ G.neighborFinset v, edgeTerm G α v j) ≤
        ∑ _j ∈ G.neighborFinset v, (α * degrees G v + (1-α) * degrees G u) :=
      Finset.sum_le_sum fun j _ => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hu j (Finset.mem_univ _)) (sub_nonneg.mpr hb))
    rw [edge_sum,eq] at s
    simpa [degrees,mul_comm,mul_add,add_mul] using s
  have a : degrees G u ≤ degrees G v := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*α-1 by linarith)
    linarith only [lower,upper]
  refine ⟨G.degree v,fun i => ?_⟩
  have e := ((hu i (Finset.mem_univ _)).trans a).antisymm (hv i (Finset.mem_univ _))
  unfold degrees at e
  exact_mod_cast e

theorem merris_product (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i : V)
    (p : 0 < (G.degree i : ℝ)) : secondBoundTerm G α i = merrisRow G α i * degrees G i := by
  rw [secondBoundTerm,merrisRow,degrees,add_mul,div_mul_cancel₀ _ p.ne']
  ring

omit [DecidableEq V] in
theorem weighted_eq {w x y : V → ℝ} (pw : ∀ i, 0 < w i)
    (s : w ⬝ᵥ x = w ⬝ᵥ y) (b : ∀ i, x i ≤ y i) : ∀ i, x i = y i := by
  have le (i : V) (_ : i ∈ Finset.univ) : w i * x i ≤ w i * y i :=
    mul_le_mul_of_nonneg_left (b i) (pw i).le
  intro i
  exact mul_left_cancel₀ (pw i).ne' ((Finset.sum_eq_sum_iff_of_le le).mp s i (Finset.mem_univ _))

-- Proposition 20. Equality in either weighted average forces equal row ratios
-- on the whole connected support. The extreme degrees then coincide when α > 1/2.
theorem prove_claim_18 : Audit.A5417.claim_18 := by
  intro V f d n G adj α ha hb noisol
  have pos (i : V) : 0 < (G.degree i : ℝ) := by
    exact_mod_cast (G.degree_pos_iff_exists_adj i).mpr (noisol i)
  have h := aMatrix_isHermitian G α
  obtain ⟨x,hx⟩ := nonneg_top_vector h (mat_nonneg G ha hb)
  have nn := hx.2.1
  have p : 0 < x ⬝ᵥ degrees G := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (nn i) (pos i).le)
      ⟨i,Finset.mem_univ _,mul_pos ((nn i).lt_of_ne (Ne.symm hi)) (pos i)⟩
  have eq := left_eigen h hx.2.2 (degrees G)
  rw [row_degree] at eq
  let M := Finset.univ.sup' Finset.univ_nonempty (merrisRow G α)
  let m := Finset.univ.inf' Finset.univ_nonempty (merrisRow G α)
  let r := lambdaMaxG G α
  have bounds (i : V) : secondBoundTerm G α i ≤ M * degrees G i ∧
      m * degrees G i ≤ secondBoundTerm G α i := by
    rw [merris_product G α i (pos i)]
    exact ⟨mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ _)) (pos i).le,
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ _)) (pos i).le⟩
  have b : r ≤ M ∧ m ≤ r := weighted_bounds nn p eq bounds
  refine ⟨b.1,b.2,?_⟩
  intro a1 a2 con
  have pw := positive_on_connected a2 con hx
  have s : x ⬝ᵥ secondBoundTerm G α = x ⬝ᵥ (r • degrees G) := by
    rw [dotProduct_smul,smul_eq_mul]; exact eq
  have up (e : r = M) : ∃ k, G.IsRegularOfDegree k := by
    apply constant_regular (G := G) pos a1 hb r
    exact weighted_eq pw s (by intro i; rw [e]; exact (bounds i).1)
  have low (e : r = m) : ∃ k, G.IsRegularOfDegree k := by
    apply constant_regular (G := G) pos a1 hb r
    intro i
    exact (weighted_eq pw s.symm (by intro j; rw [e]; exact (bounds j).2) i).symm
  have regular (reg : ∃ k, G.IsRegularOfDegree k) : r = M ∧ r = m := by
    obtain ⟨k,hk⟩ := reg
    have c : merrisRow G α = fun _ => (k : ℝ) := by
      funext i
      have kp := pos i
      rw [hk.degree_eq i] at kp
      simp [merrisRow,neighborDegreeSum,hk.degree_eq]
      field_simp
      ring
    have t : M = m := by unfold M m; rw [c,Finset.sup'_const,Finset.inf'_const]
    exact ⟨b.1.antisymm (t.le.trans b.2),(b.1.trans t.le).antisymm b.2⟩
  exact ⟨⟨up,fun e => (regular e).1⟩,⟨low,fun e => (regular e).2⟩⟩

theorem sign_across_edge {u v : V} (e : G.Adj u v) (ha : 0 ≤ α) (hb : α < 1)
    (x : V → ℝ) (un : IsUnitVec x) (eq : aMatrix G α *ᵥ x = lambdaMaxG G α • x)
    (xu : 0 < x u) : 0 ≤ x v := by
  let M := aMatrix G α
  have h := aMatrix_isHermitian G α
  let y := fun i => |x i|
  have uy : IsUnitVec y := by simpa [IsUnitVec,y,sq_abs] using un
  have cmp (i j : V) : x i * (M i j * x j) ≤ y i * (M i j * y j) := by
    have p : 0 ≤ M i j := mat_nonneg G ha hb.le i j
    simpa only [abs_mul,abs_of_nonneg p,y] using le_abs_self (x i * (M i j * x j))
  have row (i : V) (_ : i ∈ Finset.univ) :
      x i * (M *ᵥ x) i ≤ y i * (M *ᵥ y) i := by
    simp only [mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cmp i j
  have z : qform M x = qform M y := by
    refine (Finset.sum_le_sum row).antisymm ?_
    have p := max_form h y
    rw [unit_dot y uy,mul_one,(max_eq_form h x un).mpr eq] at p
    exact p
  have a := (Finset.sum_eq_sum_iff_of_le row).mp z u (Finset.mem_univ _)
  simp only [mulVec,dotProduct,Finset.mul_sum] at a
  have b := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun j _ => cmp u j)).mp a v (Finset.mem_univ _)
  have p : 0 < M u v := by
    simpa [M,aMatrix,SimpleGraph.degMatrix,Matrix.diagonal_apply,e.ne,
      SimpleGraph.adjMatrix_apply,e] using sub_pos.mpr hb
  simp only [y,abs_of_pos xu] at b
  exact (mul_left_cancel₀ p.ne' (mul_left_cancel₀ xu.ne' b)).symm ▸ abs_nonneg (x v)

theorem neighbor_after_switch {u v w : V} (a : G.Adj u v) (b : ¬ G.Adj u w)
    [DecidableRel (switchEdge G u v w).Adj] :
    (switchEdge G u v w).neighborFinset v = (G.neighborFinset v).erase u := by
  ext t
  rw [Finset.mem_erase,SimpleGraph.mem_neighborFinset,SimpleGraph.mem_neighborFinset]
  change (v ≠ t ∧ ((G.Adj v t ∧ s(v,t) ≠ s(u,v)) ∨ s(v,t) = s(u,w))) ↔ _
  have p := a.ne
  have q : v ≠ w := fun e => b (e ▸ a)
  simp only [Ne,Sym2.eq_iff]
  grind

-- Proposition 15. If equality held, the same unit vector would maximize both forms.
-- The old endpoint v loses a strictly positive contribution, contradicting its eigen-equation.
theorem prove_claim_13 : Audit.A5417.claim_13 := by
  intro V f d G adj α ha hb u v w
  let : DecidableRel (switchEdge G u v w).Adj := Classical.decRel _
  intro a b x un eq xu grow
  have xv := sign_across_edge a ha hb x un eq xu
  have h := aMatrix_isHermitian G α
  have k := aMatrix_isHermitian (switchEdge G u v w) α
  have low := (max_eq_form h x un).mpr eq
  have up := max_form k x
  rw [unit_dot x un,mul_one] at up
  by_contra! le
  have bound : lambdaMaxG (switchEdge G u v w) α = qform (aMatrix G α) x :=
    le_antisymm (le.trans low.le) (grow.trans up)
  have same := (max_eq_form k x un).mp (bound.trans (le_antisymm grow (up.trans bound.le)))
  have z : (aMatrix G α *ᵥ x) v = (aMatrix (switchEdge G u v w) α *ᵥ x) v := by
    rw [eq,same]
    exact congrArg (fun r : ℝ => (r • x) v) (low.trans bound.symm)
  have m := (G.mem_neighborFinset v u).mpr a.symm
  rw [row_formula,row_formula,← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,neighbor_after_switch a b,
    ← Finset.sum_erase_add _ x m,← Finset.card_erase_add_one m] at z
  push_cast at z
  linarith only [z,mul_pos (sub_pos.mpr hb) xu,mul_nonneg ha xv]

noncomputable def componentSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (α : ℝ) : Set ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  eigenSet (aMatrix C.toSimpleGraph α)

theorem component_row (C : G.ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj]
    (x : V → ℝ) (i : C) :
    (aMatrix C.toSimpleGraph α *ᵥ (fun j => x j.val)) i = (aMatrix G α *ᵥ x) i.val := by
  have m : (C.toSimpleGraph.neighborFinset i).map (Function.Embedding.subtype (· ∈ C.supp)) =
      G.neighborFinset i.val := by
    ext v
    rw [Finset.mem_map,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (C.toSimpleGraph.mem_neighborFinset i w).mp hw
    intro adj
    exact ⟨⟨v,C.mem_supp_of_adj_mem_supp i.property adj⟩,
      (C.toSimpleGraph.mem_neighborFinset _ _).mpr adj,rfl⟩
  have de : C.toSimpleGraph.degree i = G.degree i.val := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree,
      ← m,Finset.card_map]
  rw [row_formula,row_formula,de,← m,Finset.sum_map]
  rfl

theorem component_subset (C : G.ConnectedComponent) :
    componentSet G C α ⊆ eigenSet (aMatrix G α) := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  rintro μ ⟨x,hx,eq⟩
  let y : V → ℝ := fun v => if h : v ∈ C.supp then x ⟨v,h⟩ else 0
  have res : (fun i : C => y i.val) = x := by
    funext i; exact dite_eq_left i.property
  have ne : y ≠ 0 := by
    intro e
    exact hx (by rw [← res,e]; rfl)
  refine ⟨y,ne,?_⟩
  funext i
  by_cases m : i ∈ C.supp
  · let j : C := ⟨i,m⟩
    have z := component_row (α := α) C y j
    rw [res,eq] at z
    rw [← res] at z
    exact z.symm
  have no (j : V) (hj : j ∈ G.neighborFinset i) : y j = 0 := by
    have a := (G.mem_neighborFinset i j).mp hj
    exact dite_eq_right (mt (C.mem_supp_congr_adj a).mpr m)
  rw [row_formula,Finset.sum_eq_zero no]
  rw [Pi.smul_apply,show y i = 0 from dite_eq_right m]
  simp

theorem restrict_some {μ : ℝ} (h : μ ∈ eigenSet (aMatrix G α)) :
    ∃ C, μ ∈ componentSet G C α := by
  obtain ⟨x,hx,eq⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let C := G.connectedComponentMk i
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  refine ⟨C,fun j => x j.val, ?_,?_⟩
  · intro z
    exact hi (congrFun z ⟨i,rfl⟩)
  funext j
  rw [component_row C x j,eq]
  rfl

-- Proposition 2. Extension by zero embeds each component eigenspace, and
-- restriction to a component containing a nonzero coordinate preserves the eigenvalue.
theorem prove_claim_2 : Audit.A5417.claim_2 := by
  intro V f d n G adj α _ _
  have h := aMatrix_isHermitian G α
  have fe : (eigenSet (aMatrix G α)).Finite := by rw [ev_set h]; exact Set.finite_range _
  have ne (C : G.ConnectedComponent) : (componentSet G C α).Nonempty := by
    let : Fintype C := Fintype.ofFinite C
    let : DecidableEq C := Classical.decEq C
    let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    let k := aMatrix_isHermitian C.toSimpleGraph α
    obtain ⟨i,hi⟩ := C.nonempty_supp
    change (eigenSet (aMatrix C.toSimpleGraph α)).Nonempty
    rw [ev_set k]
    exact ⟨_,⟨i,hi⟩,rfl⟩
  have hi (C : G.ConnectedComponent) : componentLambdaMax G C α ≤ lambdaMaxG G α :=
    csSup_le (ne C) fun _ m => le_csSup fe.bddAbove (component_subset C m)
  have lo (C : G.ConnectedComponent) : lambdaMinG G α ≤ componentLambdaMin G C α :=
    le_csInf (ne C) fun _ m => csInf_le fe.bddBelow (component_subset C m)
  refine ⟨hi,?_,lo,?_⟩
  · obtain ⟨i,e⟩ := max_idx h
    have m : lambdaMaxG G α ∈ eigenSet (aMatrix G α) := by
      rw [ev_set h]; exact ⟨i,e⟩
    obtain ⟨C,c⟩ := restrict_some m
    exact ⟨C,(hi C).antisymm (le_csSup (fe.subset (component_subset C)).bddAbove c)⟩
  obtain ⟨i,e⟩ := min_idx h
  have m : lambdaMinG G α ∈ eigenSet (aMatrix G α) := by
    rw [ev_set h]; exact ⟨i,e⟩
  obtain ⟨C,c⟩ := restrict_some m
  exact ⟨C,(lo C).antisymm (csInf_le (fe.subset (component_subset C)).bddBelow c)⟩

theorem quotient_roots (a b p q r : ℝ) :
    r ∈ eigenSet !![a,p*q;1,b] ↔ (r-a)*(r-b) = p*q := by
  constructor
  · rintro ⟨x,hx,eq⟩
    rw [mulVec_fin_two] at eq
    have e0 := congrFun eq 0
    have e1 := congrFun eq 1
    simp at e0 e1
    have nz : x 1 ≠ 0 := by
      intro t
      apply hx
      funext i
      fin_cases i
      · simp [t] at e1; exact e1
      exact t
    apply mul_right_cancel₀ nz
    linear_combination -e0 + (a-r)*e1
  intro e
  refine ⟨![r-b,1],?_,?_⟩
  · intro z
    have := congrFun z 1
    simp at this
  rw [mulVec_fin_two]
  funext i
  fin_cases i <;> simp
  · linarith

theorem top_quotient [Nonempty V] (h : A.IsHermitian) (nn : ∀ i j, 0 ≤ A i j)
    (u v : V → ℝ) (sum : u + v = 1)
    (ind : ∀ c d : ℝ, c • u + d • v = 0 → c = 0 ∧ d = 0)
    (a b p q : ℝ) (z : p = 0 → q = 0)
    (l : A *ᵥ u = a • u + p • v) (r : A *ᵥ v = q • u + b • v) :
    lambdaMax A = lambdaMax !![a,p*q;1,b] := by
  obtain ⟨x,hx,nx,eq⟩ := nonneg_top_vector h nn
  let L := lambdaMax A
  let X := x ⬝ᵥ u
  let Y := x ⬝ᵥ v
  have s : 0 < X + Y := by
    unfold X Y
    rw [← dotProduct_add,sum]
    exact mass_pos hx nx
  have e₁ : a*X + p*Y = L*X := by
    have e := left_eigen h eq u
    rw [l,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
    exact e
  have e₂ : q*X + b*Y = L*Y := by
    have e := left_eigen h eq v
    rw [r,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
    exact e
  change L = _
  symm
  apply IsGreatest.csSup_eq
  constructor
  · apply (quotient_roots a b p q L).mpr
    apply mul_right_cancel₀ s.ne'
    linear_combination (b-L-q)*e₁ + (a-L-p)*e₂
  intro μ m
  have root := (quotient_roots a b p q μ).mp m
  have mem : μ ∈ eigenSet A := by
    let y := (μ-b) • u + p • v
    by_cases zero : y = 0
    · obtain ⟨t,k⟩ := ind _ _ zero
      have nv : v ≠ 0 := by
        intro zv
        have bad := (ind 0 1 (by simp [zv])).2
        exact one_ne_zero bad
      exact ⟨v,nv,by rw [r,z k,zero_smul,zero_add,sub_eq_zero.mp t]⟩
    refine ⟨y,zero,?_⟩
    unfold y
    rw [mulVec_add,mulVec_smul,mulVec_smul,l,r]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -u i * root
  rw [ev_set h] at mem
  obtain ⟨i,rfl⟩ := mem
  exact max_ev h i

variable {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel (joinGraph G H).Adj]

noncomputable def halfVec (V W : Type*) (a b : ℝ) : V ⊕ W → ℝ :=
  Sum.elim (fun _ => a) (fun _ => b)

omit [DecidableEq V] [DecidableEq W] [DecidableRel H.Adj] in
theorem adj_join_left (a b : ℝ) (v : V) :
    ((joinGraph G H).adjMatrix ℝ *ᵥ halfVec V W a b) (.inl v) =
      G.degree v * a + (Fintype.card W : ℝ) * b := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  congr 1
  · rw [← SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (v := v) (a := a),
      mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [halfVec,Sum.elim_inl,Function.const_apply,SimpleGraph.adjMatrix_apply]
    split_ifs <;> first | rfl | contradiction
  have e (w : W) : (joinGraph G H).Adj (.inl v) (.inr w) := trivial
  simp [halfVec,SimpleGraph.adjMatrix_apply,e]

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] in
theorem adj_join_right (a b : ℝ) (w : W) :
    ((joinGraph G H).adjMatrix ℝ *ᵥ halfVec V W a b) (.inr w) =
      (Fintype.card V : ℝ) * a + H.degree w * b := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  congr 1
  · have e (v : V) : (joinGraph G H).Adj (.inr w) (.inl v) := trivial
    simp [halfVec,SimpleGraph.adjMatrix_apply,e]
  rw [← SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (v := w) (a := b),
    mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [halfVec,Sum.elim_inr,Function.const_apply,SimpleGraph.adjMatrix_apply]
  split_ifs <;> first | rfl | contradiction

theorem linear_join (a b : ℝ) (r₁ r₂ : ℕ) (g : G.IsRegularOfDegree r₁)
    (k : H.IsRegularOfDegree r₂) :
    aMatrix (joinGraph G H) α *ᵥ halfVec V W a b =
      halfVec V W ((r₁ + α * Fintype.card W) * a + (1-α) * Fintype.card W * b)
        ((1-α) * Fintype.card V * a + (r₂ + α * Fintype.card V) * b) := by
  have one : halfVec V W 1 1 = Function.const (V ⊕ W) (1:ℝ) := by
    funext i; cases i <;> rfl
  rw [aMatrix,add_mulVec,smul_mulVec,smul_mulVec]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,SimpleGraph.degMatrix_mulVec_apply]
  cases i with
  | inl v =>
    have e := adj_join_left (G := G) (H := H) 1 1 v
    rw [one,SimpleGraph.adjMatrix_mulVec_const_apply,mul_one,g.degree_eq,mul_one,mul_one] at e
    rw [e,adj_join_left,g.degree_eq]
    simp only [halfVec,Sum.elim_inl]
    ring
  | inr w =>
    have e := adj_join_right (G := G) (H := H) 1 1 w
    rw [one,SimpleGraph.adjMatrix_mulVec_const_apply,mul_one,k.degree_eq,mul_one,mul_one] at e
    rw [e,adj_join_right,k.degree_eq]
    simp only [halfVec,Sum.elim_inr]
    ring

-- Proposition 14. The two parts give an invariant plane. The quotient used
-- in the paper has the same eigenvalue equation as the two row-sum equations.
theorem prove_claim_12 : Audit.A5417.claim_12 := by
  intro V W f g nv nw d e G H aG aH
  let : DecidableRel (joinGraph G H).Adj := Classical.decRel _
  intro r₁ r₂ h₁ h₂ α ha hb
  have reg₁ : G.IsRegularOfDegree r₁ := by
    intro v
    convert h₁ v using 1
    congr 1
    exact Subsingleton.elim _ _
  have reg₂ : H.IsRegularOfDegree r₂ := by
    intro w
    convert h₂ w using 1
    congr 1
    exact Subsingleton.elim _ _
  let u := halfVec V W 1 0
  let v := halfVec V W 0 1
  unfold lambdaMaxG joinQuotientMatrix
  rw [show (1-α)^2 * (Fintype.card V : ℝ) * (Fintype.card W : ℝ) =
    ((1-α) * Fintype.card V) * ((1-α) * Fintype.card W) by ring]
  apply top_quotient (aMatrix_isHermitian (joinGraph G H) α)
    (mat_nonneg _ ha hb) u v
  · funext i
    cases i <;> simp [u,v,halfVec]
  · intro c b z
    obtain ⟨i⟩ := nv
    obtain ⟨j⟩ := nw
    exact ⟨by simpa [u,v,halfVec] using congrFun z (.inl i),
      by simpa [u,v,halfVec] using congrFun z (.inr j)⟩
  · intro z
    have t : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [(mul_eq_zero.mp z).resolve_right t,zero_mul]
  · unfold u v
    rw [linear_join _ _ _ _ reg₁ reg₂]
    funext i
    cases i <;> simp [halfVec]
  unfold u v
  rw [linear_join _ _ _ _ reg₁ reg₂]
  funext i
  cases i <;> simp [halfVec]

end Sub.S7727
