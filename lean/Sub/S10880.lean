import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10880

open Audit.A6993 Matrix Finset
open scoped Matrix
universe w

variable {ι : Type w} [Fintype ι] [DecidableEq ι]

lemma in_eigen_set {M : Matrix ι ι ℝ} (hm : M.IsHermitian) (i : ι) :
    hm.eigenvalues i ∈ eigenSet M :=
  ⟨_, (WithLp.ofLp_eq_zero 2).ne.mpr (hm.eigenvectorBasis.orthonormal.ne_zero i),
    hm.mulVec_eigenvectorBasis i⟩

lemma top_eigen [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian) :
    IsGreatest (eigenSet M) (lambdaMax M) := by
  have sub : eigenSet M ⊆ spectrum ℝ M.toLin' := by
    rintro μ ⟨x,ne,hx⟩
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector
      (x:=x) ⟨Module.End.mem_eigenspace_iff.mpr hx,ne⟩)
  have finite : (eigenSet M).Finite := (Module.End.finite_spectrum M.toLin').subset sub
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have ne : (eigenSet M).Nonempty := ⟨_,in_eigen_set hm i⟩
  obtain ⟨a,ma,more⟩ := finite.exists_maximalFor id _ ne
  have ha : IsGreatest (eigenSet M) a := ⟨ma,fun b hb =>
    (le_total b a).elim id (more hb)⟩
  unfold lambdaMax
  rw [ha.csSup_eq]
  exact ha

lemma top_gap_semidef [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian) :
    (lambdaMax M • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  have sym : (lambdaMax M • (1 : Matrix ι ι ℝ) - M).IsHermitian :=
    ((Matrix.isHermitian_one : (1 : Matrix ι ι ℝ).IsHermitian).smul (show IsSelfAdjoint (lambdaMax M) from star_trivial _)).sub hm
  apply sym.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  obtain ⟨x,ne,hx⟩ := in_eigen_set sym i
  rw [sub_mulVec,smul_mulVec,one_mulVec] at hx
  have mem : lambdaMax M - sym.eigenvalues i ∈ eigenSet M := by
    refine ⟨x,ne,?_⟩
    rw [sub_smul]
    rw [← hx, sub_sub_cancel]
  have le : lambdaMax M - sym.eigenvalues i ≤ lambdaMax M := (top_eigen hm).2 mem
  change 0 ≤ sym.eigenvalues i
  linarith

lemma top_form [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ lambdaMax M * (x ⬝ᵥ x) := by
  have h := (top_gap_semidef hm).dotProduct_mulVec_nonneg x
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul] at h
  simpa using (sub_nonneg.mp h)

omit [DecidableEq ι] in
lemma abs_increases {M : Matrix ι ι ℝ} (pos : ∀ i j, 0 ≤ M i j) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ (fun i => |x i|) ⬝ᵥ (M *ᵥ fun i => |x i|) := by
  unfold dotProduct
  apply sum_le_sum
  intro i _
  simp only [mulVec,dotProduct,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact (le_abs_self _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg (pos i j)])

lemma nonneg_top [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian)
    (pos : ∀ i j, 0 ≤ M i j) :
    ∃ y : ι → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧ M *ᵥ y = lambdaMax M • y := by
  obtain ⟨x,ne,hx⟩ := (top_eigen hm).1
  let y := fun i => |x i|
  have yn : y ≠ 0 := by
    intro e
    apply ne
    funext i
    simpa [y] using congrFun e i
  have eq : y ⬝ᵥ y = x ⬝ᵥ x := by
    unfold dotProduct
    exact sum_congr rfl fun i _ => by simp [y]
  have f := abs_increases pos x
  rw [hx,dotProduct_smul,← eq] at f
  have equal := le_antisymm (top_form hm y) f
  have zero : (lambdaMax M • (1 : Matrix ι ι ℝ) - M) *ᵥ y = 0 := by
    apply (top_gap_semidef hm).dotProduct_mulVec_zero_iff.mp
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul]
    simp [equal]
  rw [sub_mulVec,smul_mulVec,one_mulVec] at zero
  exact ⟨y,yn,fun i => abs_nonneg _,(sub_eq_zero.mp zero).symm⟩

omit [DecidableEq ι] in
lemma weighted_interval {x y z : ι → ℝ} (pos : ∀ i, 0 ≤ x i)
    {L U c : ℝ} (h : ∀ i, L * y i ≤ z i ∧ z i ≤ U * y i)
    (hy : 0 < x ⬝ᵥ y) (hc : x ⬝ᵥ z = c * (x ⬝ᵥ y)) :
    c ≤ U ∧ L ≤ c := by
  constructor
  · apply le_of_mul_le_mul_right _ hy
    rw [← hc, ← smul_eq_mul, ← dotProduct_smul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (pos i)
  · apply le_of_mul_le_mul_right _ hy
    rw [← hc, ← smul_eq_mul, ← dotProduct_smul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (pos i)

omit [DecidableEq ι] in
lemma eig_weight {M : Matrix ι ι ℝ} (hm : M.IsHermitian)
    {x : ι → ℝ} {a : ℝ} (hx : M *ᵥ x = a • x) (y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = a * (x ⬝ᵥ y) := by
  have e := vecMul_transpose M x
  rw [(Matrix.isHermitian_iff_isSymm.mp hm).eq,hx] at e
  rw [dotProduct_mulVec,e,smul_dotProduct,smul_eq_mul]

omit [DecidableEq ι] in
lemma pos_total {x : ι → ℝ} (ne : x ≠ 0) (pos : ∀ i, 0 ≤ x i) :
    0 < x ⬝ᵥ (fun _ => 1) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  simp only [dotProduct,mul_one]
  exact sum_pos' (fun j _ => pos j) ⟨i,mem_univ i,lt_of_le_of_ne (pos i) (Ne.symm hi)⟩

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (α : ℝ)

lemma matrix_nonneg (lo : 0 ≤ α) (hi : α ≤ 1) (i j : ι) : 0 ≤ aMatrix G α i j := by
  rw [aMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,SimpleGraph.degMatrix,
    Matrix.diagonal_apply,SimpleGraph.adjMatrix_apply,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg lo (by split <;> simp))
    (mul_nonneg (sub_nonneg.mpr hi) (by split <;> simp))

lemma row_eval (x : ι → ℝ) (i : ι) :
    (aMatrix G α *ᵥ x) i =
      α * (G.degree i * x i) + (1 - α) * ∑ j ∈ G.neighborFinset i, x j := by
  simp only [aMatrix,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    SimpleGraph.degMatrix,mulVec_diagonal,SimpleGraph.adjMatrix_mulVec_apply]

lemma deg_vec : aMatrix G α *ᵥ (fun _ => (1 : ℝ)) = (fun i => (G.degree i : ℝ)) := by
  funext i
  rw [row_eval]
  simp only [mul_one,sum_const,SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul]
  ring

lemma row_edge (i : ι) :
    (aMatrix G α *ᵥ (fun j => (G.degree j : ℝ))) i =
      ∑ j ∈ G.neighborFinset i, edgeTerm G α i j := by
  rw [row_eval]
  simp only [edgeTerm,sum_add_distrib,sum_const,SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

lemma pos_root [Nonempty ι] (hE : (edgePairs G).Nonempty) :
    0 < lambdaMax (aMatrix G α) := by
  have h := top_form (aMatrix_isHermitian G α) (fun _ => 1)
  rw [deg_vec] at h
  obtain ⟨⟨i,j⟩,e⟩ := hE
  have hij : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr (mem_filter.mp e).2
  have dp : 0 < G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨j,hij⟩
  have hp : 0 < (fun _ => (1 : ℝ)) ⬝ᵥ (fun k => (G.degree k : ℝ)) := by
    simp only [dotProduct,one_mul]
    exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨i,mem_univ i,by exact_mod_cast dp⟩
  exact pos_of_mul_pos_left (hp.trans_le h) (by simp [dotProduct])

theorem prove_claim_19 : Audit.A6993.claim_19 := by
  -- [REPAIR] PDF p. 13, Corollary 21 says any graph. The frozen hE guard
  -- makes the two ordinary real edge extrema defined. It requires at least one
  -- edge, not positive degree everywhere. Isolated vertices are still allowed.
  -- The caution on p. 14 specifies both orders of every pair of endpoints.
  intro V _ _ F _ a lo hi he
  have : Nonempty V := ⟨he.choose.1⟩
  let d := fun i => (F.degree i : ℝ)
  let b := fun p : V × V => edgeTerm F a p.1 p.2
  have hm := aMatrix_isHermitian F a
  obtain ⟨x,ne,pos,hx⟩ := nonneg_top hm (matrix_nonneg F a lo hi)
  have dp : 0 < x ⬝ᵥ d := by
    have h := eig_weight hm hx (fun _ => 1)
    rw [deg_vec] at h
    exact (mul_pos (pos_root F a he) (pos_total ne pos)).trans_eq h.symm
  refine weighted_interval pos ?_ dp (eig_weight hm hx d)
  intro i
  dsimp only [d]
  rw [row_edge]
  have edge : ∀ j ∈ F.neighborFinset i, (i,j) ∈ edgePairs F :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, (F.mem_neighborFinset i j).mp hj⟩
  have count (r : ℝ) : r * F.degree i = ∑ _j ∈ F.neighborFinset i, r := by
    rw [sum_const,nsmul_eq_mul,F.card_neighborFinset_eq_degree,mul_comm]
  rw [count,count]
  exact ⟨sum_le_sum fun j hj => inf'_le b (edge j hj),
    sum_le_sum fun j hj => le_sup' b (edge j hj)⟩

theorem prove_claim_20 : Audit.A6993.claim_20 := by
  -- [REPAIR] PDF p. 14, Proposition 23 uses a graph of order n.
  -- The frozen [Nonempty V] spells out positive order, needed for the largest
  -- eigenvalue and both real vertex extrema. A graph with no edges is allowed.
  intro V _ _ _ F _ a lo hi
  let d := fun i => (F.degree i : ℝ)
  let b := fun k => a * (F.degree k : ℝ)^2 + (1-a) * neighborDegreeSum F k
  have hm := aMatrix_isHermitian F a
  obtain ⟨x,ne,pos,hx⟩ := nonneg_top hm (matrix_nonneg F a lo hi)
  have hd := eig_weight hm hx (fun _ => 1)
  rw [deg_vec] at hd
  have h : x ⬝ᵥ (aMatrix F a *ᵥ d) = lambdaMaxG F a ^ 2 * (x ⬝ᵥ (fun _ => 1)) := by
    rw [eig_weight hm hx,lambdaMaxG,pow_two,mul_assoc,← hd]
  refine weighted_interval pos ?_ (pos_total ne pos) h
  intro i
  have e : (aMatrix F a *ᵥ d) i = b i := by
    rw [row_eval]
    simp only [d,b,pow_two,neighborDegreeSum]
  rw [e,mul_one,mul_one]
  exact ⟨inf'_le b (mem_univ i),le_sup' b (mem_univ i)⟩

end Sub.S10880
