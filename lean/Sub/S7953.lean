import Mathlib
import Audit.A7173

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7953

open Audit.A7173

open Matrix SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {N : Matrix V V ℝ}

noncomputable def tipRow (r : V) : Matrix V V ℝ :=
  Matrix.of fun i _ => if i = r then 1 else 0

noncomputable def pinned (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :=
  G.lapMatrix ℝ + Matrix.diagonal (fun i => if i = r then (1:ℝ) else 0)

def Green (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (N : Matrix V V ℝ) :=
  Nᵀ = N ∧ G.lapMatrix ℝ * N = 1 - tipRow r

theorem lap_const (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ 1 = 0 := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact fun _ _ _ => rfl

theorem pinned_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    pinned G r *ᵥ 1 = Pi.single r 1 := by
  rw [pinned,add_mulVec,lap_const,zero_add]
  funext i
  rw [Matrix.mulVec_diagonal,Pi.one_apply,mul_one,Pi.single_apply]

theorem pin_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (pinned G r)ᵀ = pinned G r := by
  rw [pinned,Matrix.transpose_add,Matrix.diagonal_transpose,(G.isSymm_lapMatrix ℝ).eq]

theorem ground_unit (con : G.Connected) (r : V) : IsUnit (pinned G r).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (pinned G r).mulVecLin
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x eq
  change pinned G r *ᵥ x = 0 at eq
  have xr : x r = 0 := by
    have m := congrArg (fun v => (1 : V → ℝ) ⬝ᵥ v) eq
    change 1 ⬝ᵥ (pinned G r *ᵥ x) = 1 ⬝ᵥ (0 : V → ℝ) at m
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,pin_transpose,pinned_eq_one,
      single_dotProduct,one_mul,dotProduct_zero] at m
    exact m
  have z : Matrix.diagonal (fun i => if i = r then (1:ℝ) else 0) *ᵥ x = 0 := by
    funext i
    by_cases e : i = r <;> simp [Matrix.mulVec_diagonal,e,xr]
  rw [pinned,add_mulVec,z,add_zero,G.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at eq
  exact funext fun i => (eq i r (con i r)).trans xr

theorem green_ground (con : G.Connected) (r : V) : Green G r (groundInv G r) := by
  let M := (pinned G r)⁻¹
  have sym : Mᵀ = M := by unfold M; rw [Matrix.transpose_nonsing_inv,pin_transpose]
  have col : M *ᵥ Pi.single r 1 = 1 := by
    rw [← pinned_eq_one G r,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (pinned G r) (ground_unit con r),one_mulVec]
  have t : Matrix.diagonal (fun i => if i = r then (1:ℝ) else 0) * M = tipRow r := by
    ext i j
    have e : M r j = 1 := by
      rw [← Matrix.transpose_apply M j r,sym]
      rw [Matrix.mulVec_single_one] at col
      exact congrFun col j
    rw [Matrix.diagonal_mul]
    by_cases h : i = r <;> simp [tipRow,h,e]
  have e : pinned G r * M = 1 := Matrix.mul_nonsing_inv _ (ground_unit con r)
  rw [pinned,add_mul,t] at e
  exact ⟨sym,eq_sub_of_add_eq e⟩

theorem green_connected (h : Green G r N) : G.Connected := by
  have p := congrArg Matrix.transpose h.2
  rw [Matrix.transpose_mul,h.1,(G.isSymm_lapMatrix ℝ).eq,Matrix.transpose_sub,
    Matrix.transpose_one] at p
  have : Nonempty V := ⟨r⟩
  refine ⟨?_⟩
  intro u v
  let x : V → ℝ := fun w => if G.Reachable u w then 1 else 0
  have z : G.lapMatrix ℝ *ᵥ x = 0 := by
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    intro i j rij
    have e : G.Reachable u i ↔ G.Reachable u j :=
      ⟨fun m => m.trans rij,fun m => m.trans rij.symm⟩
    simp [x,e]
  have eq := congrArg (fun M => M *ᵥ x) p
  change (N * G.lapMatrix ℝ) *ᵥ x = (1 - (tipRow r)ᵀ) *ᵥ x at eq
  rw [← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero,sub_mulVec,one_mulVec] at eq
  have b := sub_eq_zero.mp eq.symm
  have equal : x u = x v := by rw [b]; rfl
  by_contra ne
  simp [x,ne] at equal

theorem current (h : Green G r N) (i j : V) :
    G.lapMatrix ℝ *ᵥ (N.col i - N.col j) = Pi.single i 1 - Pi.single j 1 := by
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one,mulVec_sub,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.2,sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,
    Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  have e : (tipRow r).col i = (tipRow r).col j := rfl
  rw [e]; abel

theorem green_value (h : Green G r N) (i j : V) :
    resistance G i j = N i i + N j j - 2 * N i j := by
  let c := green_connected h
  let b := c.nonempty.some
  let M := groundInv G b
  have g : Green G b M := green_ground c b
  have e : G.lapMatrix ℝ *ᵥ ((M.col i - M.col j) - (N.col i - N.col j)) = 0 := by
    rw [mulVec_sub,current g,current h,sub_self]
  have a := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp e) i j (c i j)
  simp only [Pi.sub_apply,Matrix.col_apply,← Matrix.transpose_apply M i j,
    ← Matrix.transpose_apply N i j,g.1,h.1] at a
  rw [resistance,dite_eq_left c.nonempty]
  change M i i + M j j - 2 * M i j = _
  linarith

noncomputable def edgeTable (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V G.edgeSet ℝ := Matrix.of fun i e => G.incMatrix ℝ i e.val

omit [Fintype V] in
theorem end_points (i : V) (e : G.edgeSet) :
    edgeTable G i e = if i=e.val.out.1 ∨ i=e.val.out.2 then 1 else 0 := by
  have p : e.val ∈ G.incidenceSet i ↔ i=e.val.out.1 ∨ i=e.val.out.2 := by
    rw [SimpleGraph.edge_mem_incidenceSet_iff]
    have t : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq e.val
    exact (show i ∈ e.val ↔ i ∈ s(e.val.out.1,e.val.out.2) by rw [t]).trans Sym2.mem_iff
  rw [edgeTable,Matrix.of_apply,SimpleGraph.incMatrix_apply']
  simp only [p]

omit [DecidableEq V] in
theorem edge_sum_only (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ)
    (h : ∀ e, e ∉ G.edgeSet → f e = 0) : ∑ e : G.edgeSet, f e.val = ∑ e, f e := by
  have a := Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ G.edgeSet) f
  have b : ∑ e : {e // e ∉ G.edgeSet}, f e.val = 0 := Finset.sum_eq_zero fun e _ => h _ e.property
  rw [b,add_zero] at a
  exact a

theorem edge_row (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeTable G *ᵥ 1 = fun i => (G.degree i : ℝ) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,edgeTable,Matrix.of_apply]
  refine (edge_sum_only G (G.incMatrix ℝ i) ?_).trans (G.sum_incMatrix_apply (a := i))
  exact fun _ h => G.incMatrix_of_notMem_incidenceSet (fun t => h t.1)

theorem edge_col (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeTable G)ᵀ *ᵥ 1 = fun _ => (2 : ℝ) := by
  funext e
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,edgeTable,Matrix.of_apply,
    Matrix.transpose_apply]
  exact G.sum_incMatrix_apply_of_mem_edgeSet e.property

theorem edge_product (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeTable G * (edgeTable G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  have a : edgeTable G * (edgeTable G)ᵀ = G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact edge_sum_only G (fun e => G.incMatrix ℝ i e * G.incMatrix ℝ j e) (by
      intro e h
      rw [G.incMatrix_of_notMem_incidenceSet (fun t => h t.1),zero_mul])
  rw [a,G.incMatrix_mul_transpose]
  ext i j
  by_cases e : i=j
  · subst j; simp [SimpleGraph.degMatrix]
  simp [SimpleGraph.degMatrix,e,SimpleGraph.adjMatrix_apply]

def Replaces (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph (V ⊕ G.edgeSet)) [DecidableRel H.Adj] (a : ℝ) : Prop :=
  H.adjMatrix ℝ = Matrix.fromBlocks (a • G.adjMatrix ℝ) (edgeTable G) (edgeTable G)ᵀ 0

omit [Fintype V] in
theorem sub_replaces (G : SimpleGraph V) [DecidableRel G.Adj] :
    Replaces G (subdivision G) 0 := by
  unfold Replaces
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;> simp [subdivision,subAdj,end_points]

omit [Fintype V] in
theorem tri_replaces (G : SimpleGraph V) [DecidableRel G.Adj] :
    Replaces G (triangulation G) 1 := by
  unfold Replaces
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;> simp [triangulation,triAdj,end_points,SimpleGraph.adjMatrix_apply]

variable {H : SimpleGraph (V ⊕ G.edgeSet)} [DecidableRel H.Adj] {a s : ℝ}

theorem old_degree (h : Replaces G H a) (i : V) : (H.degree (.inl i) : ℝ) = (a+1)*G.degree i := by
  have e : (H.adjMatrix ℝ *ᵥ 1) (.inl i) = (H.degree (.inl i) : ℝ) :=
    (SimpleGraph.adjMatrix_mulVec_const_apply (v := Sum.inl i) (G := H) (a := (1:ℝ))).trans
      (mul_one _)
  rw [← e,h,Matrix.fromBlocks_mulVec]
  change ((a • G.adjMatrix ℝ) *ᵥ 1 + edgeTable G *ᵥ 1) i = _
  rw [Matrix.smul_mulVec,edge_row,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e' : (G.adjMatrix ℝ *ᵥ 1) i = (G.degree i : ℝ) :=
    (SimpleGraph.adjMatrix_mulVec_const_apply (v := i) (G := G) (a := (1:ℝ))).trans (mul_one _)
  rw [e']
  ring

theorem new_degree (h : Replaces G H a) (e : G.edgeSet) : (H.degree (.inr e) : ℝ) = 2 := by
  have u : (H.adjMatrix ℝ *ᵥ 1) (.inr e) = (H.degree (.inr e) : ℝ) :=
    (SimpleGraph.adjMatrix_mulVec_const_apply (v := Sum.inr e) (G := H) (a := (1:ℝ))).trans
      (mul_one _)
  rw [← u,h,Matrix.fromBlocks_mulVec]
  change ((edgeTable G)ᵀ *ᵥ 1 + (0 : Matrix G.edgeSet G.edgeSet ℝ) *ᵥ 1) e = _
  rw [edge_col,Matrix.zero_mulVec,add_zero]

theorem lap_shape (h : Replaces G H a) : H.lapMatrix ℝ =
    Matrix.fromBlocks (G.degMatrix ℝ + a • G.lapMatrix ℝ)
      (-edgeTable G) (-(edgeTable G)ᵀ) ((2:ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ)) := by
  rw [SimpleGraph.lapMatrix,h,SimpleGraph.lapMatrix]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases e : i = j <;> simp [e,SimpleGraph.degMatrix,old_degree h]
    ring
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  by_cases e : i = j <;> simp [e,SimpleGraph.degMatrix,new_degree h]

noncomputable def extendOld (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V ⊕ G.edgeSet) V ℝ := Matrix.fromRows 1 ((1/2:ℝ) • (edgeTable G)ᵀ)

noncomputable def correction (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V ⊕ G.edgeSet) (V ⊕ G.edgeSet) ℝ :=
  Matrix.fromBlocks 0 0 0 ((1/2:ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ))

theorem lap_extension (h : Replaces G H a) :
    H.lapMatrix ℝ * extendOld G = Matrix.fromRows ((a+1/2:ℝ) • G.lapMatrix ℝ)
      (0 : Matrix G.edgeSet V ℝ) := by
  rw [lap_shape h,extendOld,Matrix.fromBlocks_mul_fromRows]
  congr 1
  · rw [Matrix.mul_one,Matrix.mul_smul,Matrix.neg_mul,edge_product,SimpleGraph.lapMatrix]
    module
  rw [Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul]
  norm_num

theorem lap_correction (h : Replaces G H a) :
    H.lapMatrix ℝ * correction G =
      Matrix.fromBlocks 0 ((-1/2:ℝ) • edgeTable G) 0 1 := by
  rw [lap_shape h,correction,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,zero_add,add_zero,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  norm_num

theorem row_table (G : SimpleGraph V) [DecidableRel G.Adj] (r i : V) (e : G.edgeSet) :
    (tipRow r * edgeTable G) i e = if i = r then 2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases eq : i = r
  · simp [tipRow,eq]
    simpa [Matrix.mulVec,dotProduct] using congrFun (edge_col G) e
  simp [tipRow,eq]

noncomputable def propagated (G : SimpleGraph V) [DecidableRel G.Adj] (N : Matrix V V ℝ)
    (s : ℝ) := s • (extendOld G * N * (extendOld G)ᵀ) + correction G

-- Eliminate the new degree-two vertices. The remaining Laplacian is
-- (a + 1/2)L, with a=0 for subdivision and a=1 for triangulation.
theorem green_propagated (g : Green G r N) (h : Replaces G H a)
    (scale : s*(a+1/2) = 1) : Green H (.inl r) (propagated G N s) := by
  constructor
  · rw [propagated,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.transpose_mul,g.1,← Matrix.mul_assoc]
    simp [correction,Matrix.fromBlocks_transpose,Matrix.transpose_smul]
  rw [propagated,mul_add,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    lap_extension h,lap_correction h,Matrix.fromRows_mul,Matrix.smul_mul,g.2,Matrix.zero_mul]
  rw [extendOld,Matrix.transpose_fromRows,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.transpose_transpose,Matrix.fromRows_mul_fromCols,Matrix.mul_one,Matrix.zero_mul,
    Matrix.zero_mul,Matrix.fromBlocks_smul,smul_zero,Matrix.fromBlocks_add,
    smul_smul,scale,one_smul]
  have e : s • ((a+1/2) • ((1 : Matrix V V ℝ) - tipRow r) * ((1/2 : ℝ) • edgeTable G)) =
      (1/2 : ℝ) • (edgeTable G - tipRow r * edgeTable G) := by
    rw [Matrix.smul_mul,smul_smul,scale,one_smul,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul]
  rw [e]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [tipRow,Matrix.one_apply]
  · simp only [Matrix.fromBlocks_apply₁₂,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,row_table,Matrix.one_apply]
    by_cases eq : i = r <;> simp [tipRow,eq] <;> ring
  · simp [tipRow]
  simp [tipRow,Matrix.one_apply]

noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :=
  fun i => p + q * (G.degree i : ℝ)

noncomputable def indexSum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :=
  (1/2:ℝ) * ∑ i, ∑ j, x i * x j * resistance G i j

omit [DecidableEq V] in
theorem degree_mass (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i, (G.degree i : ℝ) = 2 * mReal G := by
  unfold mReal
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
theorem weight_mass (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :
    ∑ i, weight G p q i = p * nReal V + 2*q*mReal G := by
  rw [show weight G p q = fun i => p + q * (G.degree i : ℝ) from rfl,
    Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,degree_mass,
    Finset.card_univ,nsmul_eq_mul]
  unfold nReal
  ring

theorem three_indices (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :
    indexSum G (weight G p q) = p^2 * kirchhoff G + p*q * addKirchhoff G +
      q^2 * mulKirchhoff G := by
  have e (i j) : weight G p q i * weight G p q j * resistance G i j =
      p^2 * resistance G i j +
      p*q * (((G.degree i : ℝ) + G.degree j) * resistance G i j) +
      q^2 * ((G.degree i : ℝ) * G.degree j * resistance G i j) := by
    unfold weight
    ring
  simp only [indexSum,e,Finset.sum_add_distrib,← Finset.mul_sum,
    kirchhoff,addKirchhoff,mulKirchhoff]
  ring

theorem index_green (g : Green G r N) (x : V → ℝ) :
    indexSum G x = (∑ i, x i) * (x ⬝ᵥ N.diag) - x ⬝ᵥ N *ᵥ x := by
  have e (i j) : x i * x j * resistance G i j =
      (x i * N i i) * x j + x i * (x j * N j j) - 2 * (x i * (N i j * x j)) := by
    rw [green_value g]
    ring
  simp only [indexSum,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,dotProduct,Matrix.diag_apply,Matrix.mulVec]
  ring

theorem edge_trace (g : Green G r N) :
    ((edgeTable G)ᵀ * N * edgeTable G).trace =
      2*((fun i => (G.degree i : ℝ)) ⬝ᵥ N.diag) - (nReal V - 1) := by
  have defect : (tipRow r).trace = 1 := by simp [Matrix.trace,tipRow]
  have deg : (G.degMatrix ℝ * N).trace =
      (fun i => (G.degree i : ℝ)) ⬝ᵥ N.diag := by
    simp only [Matrix.trace,SimpleGraph.degMatrix,Matrix.diag_apply,Matrix.diagonal_mul,dotProduct]
  have lap := congrArg Matrix.trace g.2
  rw [SimpleGraph.lapMatrix,sub_mul,Matrix.trace_sub,Matrix.trace_sub,defect,deg,
    Matrix.trace_one] at lap
  rw [Matrix.trace_mul_cycle,edge_product,add_mul,Matrix.trace_add,deg]
  unfold nReal
  linarith

omit [DecidableEq V] in
theorem edge_number (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.edgeSet : ℝ) = mReal G := by
  rw [SimpleGraph.card_edgeSet]; rfl

theorem new_counts (h : Replaces G H a) :
    nReal (V ⊕ G.edgeSet) = nReal V + mReal G ∧ mReal H = (a+2)*mReal G := by
  constructor
  · unfold nReal
    rw [Fintype.card_sum,Nat.cast_add,edge_number]
  have e := degree_mass H
  rw [Fintype.sum_sum_type] at e
  simp only [old_degree h,new_degree h,← Finset.mul_sum,degree_mass,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,edge_number] at e
  linarith

variable {x : V ⊕ G.edgeSet → ℝ} {c : ℝ}

theorem transpose_action (e : ∀ j, x (.inr j) = c) :
    (extendOld G)ᵀ *ᵥ x = fun i => x (.inl i) + (c/2)*(G.degree i : ℝ) := by
  have q : x ∘ Sum.inr = c • (1 : G.edgeSet → ℝ) := by
    ext i; simp [e]
  rw [extendOld,Matrix.transpose_fromRows,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_transpose,Matrix.fromCols_mulVec,one_mulVec,q,Matrix.smul_mulVec,
    Matrix.mulVec_smul,edge_row]
  ext i
  simp
  ring

theorem transpose_mass (e : ∀ j, x (.inr j) = c) :
    ∑ i, ((extendOld G)ᵀ *ᵥ x) i = ∑ i, x i := by
  rw [transpose_action e,Fintype.sum_sum_type,Finset.sum_add_distrib,← Finset.mul_sum,degree_mass]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,edge_number]
  ring

theorem correction_energy (e : ∀ j, x (.inr j) = c) :
    x ⬝ᵥ correction G *ᵥ x = c^2 * mReal G / 2 := by
  rw [correction,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,
    Matrix.zero_mulVec,zero_add,zero_add,smul_mulVec,one_mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [e,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Pi.smul_apply,
    smul_eq_mul,mul_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,edge_number]
  ring

theorem propagated_energy (e : ∀ j, x (.inr j) = c) (N : Matrix V V ℝ) (s : ℝ) :
    x ⬝ᵥ propagated G N s *ᵥ x =
      s * (((extendOld G)ᵀ *ᵥ x) ⬝ᵥ (N *ᵥ (extendOld G)ᵀ *ᵥ x)) + c^2*mReal G/2 := by
  rw [propagated,add_mulVec,dotProduct_add,correction_energy e,smul_mulVec,
    dotProduct_smul,smul_eq_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x (extendOld G),← Matrix.mulVec_transpose]

theorem diag_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (N : Matrix V V ℝ) (s : ℝ) :
    (∀ i : V, (propagated G N s).diag (.inl i) = s * N i i) ∧
    (∀ e : G.edgeSet, (propagated G N s).diag (.inr e) =
      s * (1/4) * ((edgeTable G)ᵀ * N * edgeTable G).diag e + 1/2) := by
  rw [propagated,extendOld,Matrix.transpose_fromRows,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_transpose,Matrix.fromRows_mul,Matrix.fromRows_mul_fromCols]
  constructor
  · intro i
    simp [correction]
  intro e
  simp [correction,Matrix.smul_mul,Matrix.mul_smul]
  ring

theorem propagated_diagonal (g : Green G r N) (e : ∀ j, x (.inr j) = c) (s : ℝ) :
    x ⬝ᵥ (propagated G N s).diag =
      s * (((extendOld G)ᵀ *ᵥ x) ⬝ᵥ N.diag) + c * (mReal G/2 - s*(nReal V-1)/4) := by
  have d := diag_blocks G N s
  have b := edge_trace g
  rw [Matrix.trace,dotProduct] at b
  rw [dotProduct,Fintype.sum_sum_type,transpose_action e,dotProduct]
  simp only [d.1,d.2,e,Matrix.diag_apply,mul_add,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,edge_number]
  simp only [Matrix.diag_apply] at b
  simp_rw [show (fun i => x (.inl i) * (s * N i i)) = (fun i => s * (x (.inl i) * N i i)) by
    funext; ring]
  rw [← Finset.mul_sum,b]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem index_transfer (g : Green G r N) (h : Replaces G H a)
    (scale : s*(a+1/2) = 1) (e : ∀ j, x (.inr j) = c) :
    indexSum H x = s * indexSum G ((extendOld G)ᵀ *ᵥ x) +
      (∑ i, ((extendOld G)ᵀ *ᵥ x) i) * c * (mReal G/2 - s*(nReal V-1)/4) -
        c^2*mReal G/2 := by
  rw [index_green (green_propagated g h scale),propagated_diagonal g e,
    propagated_energy e,index_green g,transpose_mass e]
  ring

theorem weight_transfer (con : G.Connected) (h : Replaces G H a)
    (scale : s*(a+1/2) = 1) (p q : ℝ) :
    let b := p/2+q*(a+2)
    let d := p+2*q
    p^2 * kirchhoff H + p*q * addKirchhoff H + q^2 * mulKirchhoff H =
      s * (p^2 * kirchhoff G + p*b * addKirchhoff G + b^2 * mulKirchhoff G) +
        (p*nReal V + 2*b*mReal G) * d * (mReal G/2 - s*(nReal V-1)/4) - d^2*mReal G/2 := by
  let r := con.nonempty.some
  have e (j) : weight H p q (.inr j) = p+2*q := by
    rw [weight,new_degree h]; ring
  have t : (extendOld G)ᵀ *ᵥ weight H p q = weight G p (p/2+q*(a+2)) := by
    funext i
    rw [transpose_action e]
    simp only [weight,old_degree h]
    ring
  have formula := index_transfer (green_ground con r) h scale e
  rw [t,weight_mass,three_indices,three_indices] at formula
  exact formula

theorem sub_identities (con : G.Connected) :
    kirchhoff (subdivision G) =
      2 * kirchhoff G + addKirchhoff G + mulKirchhoff G/2 +
        ((mReal G)^2 - (nReal V)^2 + nReal V)/2 ∧
    addKirchhoff (subdivision G) =
      4 * addKirchhoff G + 4 * mulKirchhoff G +
      (mReal G+nReal V)*(mReal G-nReal V+1) + 2*mReal G*(mReal G-nReal V) ∧
    mulKirchhoff (subdivision G) =
      8*mulKirchhoff G + 2*mReal G*(2*mReal G-2*nReal V+1) := by
  have f := weight_transfer con (sub_replaces G) (s := 2) (by norm_num)
  have p := f 1 0
  have q := f 0 1
  have z := f 1 1
  dsimp only at p q z
  exact ⟨by linarith only [p],by linarith only [p,q,z],by linarith only [q]⟩

theorem tri_identities (con : G.Connected) :
    kirchhoff (triangulation G) =
      (2/3)*kirchhoff G + (1/3)*addKirchhoff G + (1/6)*mulKirchhoff G +
      (3*(mReal G)^2 - (nReal V)^2 + 2*mReal G*nReal V - 2*mReal G + nReal V)/6 ∧
    addKirchhoff (triangulation G) =
      2*addKirchhoff G + 2*mulKirchhoff G +
      (12*(mReal G)^2 - mReal G*nReal V - (nReal V)^2 - 2*mReal G + nReal V)/3 ∧
    mulKirchhoff (triangulation G) =
      6*mulKirchhoff G + 6*(mReal G)^2 - 2*mReal G*nReal V := by
  have f := weight_transfer con (tri_replaces G) (s := 2/3) (by norm_num)
  have p := f 1 0
  have q := f 0 1
  have z := f 1 1
  dsimp only at p q z
  exact ⟨by linarith only [p],by linarith only [p,q,z],by linarith only [q]⟩

theorem prove_claim_1 : Audit.A7173.claim_1 := by
  intro V f d G dg h _
  exact (sub_identities h).2.1

theorem prove_claim_2 : Audit.A7173.claim_2 := by
  intro V f d G dg h _
  exact (sub_identities h).2.2

theorem prove_claim_7 : Audit.A7173.claim_7 := by
  intro V f d G dg h _
  exact (tri_identities h).1

theorem prove_claim_8 : Audit.A7173.claim_8 := by
  intro V f d G dg h _
  exact (tri_identities h).2.1

abbrev completeThree := (⊤ : SimpleGraph (Fin 3))

noncomputable def greenThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,0,0;0,2/3,1/3;0,1/3,2/3]

theorem grounded_three : Green completeThree 0 greenThree := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [completeThree,SimpleGraph.lapMatrix,SimpleGraph.degMatrix,Matrix.mul_apply,
      Fin.sum_univ_succ,greenThree,tipRow,Matrix.one_apply,Matrix.diagonal_apply]

theorem base_numbers :
    nReal (Fin 3) = 3 ∧ mReal completeThree = 3 ∧ mulKirchhoff completeThree = 8 := by
  have e := degree_mass completeThree
  norm_num [completeThree,Fin.sum_univ_succ] at e
  refine ⟨by norm_num [nReal],by unfold completeThree; linarith,?_⟩
  have q := three_indices completeThree 0 1
  rw [index_green grounded_three] at q
  norm_num [completeThree,weight,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,greenThree] at q
  exact q.symm

-- Theorem 4.5 prints a different multiplicative formula. K₃ gives 84, not 100.
theorem refute_claim_9 : ¬ Audit.A7173.claim_9 := by
  intro h
  have eq := h (Fin 3) completeThree SimpleGraph.connected_top (by decide)
  have exactValue := (tri_identities (G := completeThree) SimpleGraph.connected_top).2.2
  obtain ⟨n,m,v⟩ := base_numbers
  linarith [show mulKirchhoff (triangulation completeThree) = 84 by
    rw [exactValue,n,m,v]; norm_num,
    show mulKirchhoff (triangulation completeThree) = 100 by
      rw [eq,n,m,v]; norm_num]

-- Theorem 5.1 already specializes to the previous false equation at k=1.
theorem refute_claim_11 : ¬ Audit.A7173.claim_11 := by
  intro h
  apply refute_claim_9
  intro V f d G dg con hn
  have eq := h 1 V G (by decide) con hn
  rw [show mulKirchhoff (iterTriGraph G 1) = mulKirchhoff (triangulation G) by rfl] at eq
  linarith

-- Theorem 5.2 at k=2 depends on the first multiplicative step.
theorem refute_claim_12 : ¬ Audit.A7173.claim_12 := by
  intro h
  have con : completeThree.Connected := SimpleGraph.connected_top
  have con' : (triangulation completeThree).Connected :=
    green_connected (green_propagated grounded_three (tri_replaces completeThree)
      (s := 2/3) (by norm_num))
  have eq := h 2 (Fin 3) completeThree (by decide) con (by decide)
  have first := (tri_identities con).2.1
  have second := (tri_identities con).2.2
  have third := (tri_identities con').2.1
  obtain ⟨nv,mv,v⟩ := base_numbers
  obtain ⟨n',m'⟩ := new_counts (tri_replaces completeThree)
  rw [show addKirchhoff (iterTriGraph completeThree 2) =
    addKirchhoff (triangulation (triangulation completeThree)) by rfl] at eq
  rw [third,first,second,n',m',nv,mv,v] at eq
  linarith

-- Theorem 5.3 at k=1 differs from the single-step formula by 560 m²/33.
theorem refute_claim_13 : ¬ Audit.A7173.claim_13 := by
  intro h
  have con : completeThree.Connected := SimpleGraph.connected_top
  have eq := h 1 (Fin 3) completeThree (by decide) con (by decide)
  have val := (tri_identities con).1
  rw [show kirchhoff (iterTriGraph completeThree 1) =
    kirchhoff (triangulation completeThree) by rfl,val,base_numbers.2.1] at eq
  linarith

variable {J : Type} [Fintype J] [DecidableEq J] {Y : SimpleGraph J} [DecidableRel Y.Adj]

theorem lap_relabel (e : G ≃g Y) :
    Y.lapMatrix ℝ = (G.lapMatrix ℝ).submatrix e.symm e.symm := by
  ext i j
  simp only [SimpleGraph.lapMatrix,Matrix.submatrix_apply,Matrix.sub_apply,
    SimpleGraph.degMatrix,Matrix.diagonal_apply,e.symm.degree_eq,e.symm.injective.eq_iff,
    SimpleGraph.adjMatrix_apply,e.symm.map_adj_iff]

theorem green_relabel (g : Green G r N) (e : G ≃g Y) :
    Green Y (e r) (N.submatrix e.symm e.symm) := by
  constructor
  · rw [Matrix.transpose_submatrix,g.1]
  rw [lap_relabel e]
  let E := e.symm.toEquiv
  change (G.lapMatrix ℝ).submatrix E E * N.submatrix E E = _
  rw [Matrix.submatrix_mul_equiv _ _ _ E,g.2]
  ext i j
  simp [tipRow,Matrix.one_apply,E,e.symm.injective.eq_iff,
    show e.symm i = r ↔ i = e r from e.toEquiv.symm_apply_eq]

theorem iso_values (con : G.Connected) (e : G ≃g Y) :
    Y.Connected ∧ ∀ i j, resistance Y (e i) (e j) = resistance G i j := by
  have g := green_ground con con.nonempty.some
  have t := green_relabel g e
  refine ⟨green_connected t,?_⟩
  intro i j
  rw [green_value t,green_value g]
  simp

theorem iso_weights (con : G.Connected) (e : G ≃g Y) (p q : ℝ) :
    indexSum Y (weight Y p q) = indexSum G (weight G p q) := by
  have eq (f : J → ℝ) : ∑ j, f j = ∑ i, f (e i) := (Equiv.sum_comp e.toEquiv f).symm
  unfold indexSum
  rw [eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [eq]
  exact Finset.sum_congr rfl fun j _ => by simp only [weight,e.degree_eq,(iso_values con e).2]

def Profile (G : SimpleGraph V) [DecidableRel G.Adj] (v m z y t : ℝ) : Prop :=
  G.Connected ∧ nReal V = v ∧ mReal G = m ∧ kirchhoff G = z ∧
    addKirchhoff G = y ∧ mulKirchhoff G = t

theorem transport_profile {v m z y t : ℝ} (e : G ≃g Y) (h : Profile G v m z y t) :
    Profile Y v m z y t := by
  obtain ⟨con,rfl,rfl,rfl,rfl,rfl⟩ := h
  have p := iso_weights con e 1 0
  have q := iso_weights con e 0 1
  have s := iso_weights con e 1 1
  rw [three_indices,three_indices] at p q s
  refine ⟨(iso_values con e).1,?_,?_,by linarith,by linarith,by linarith⟩
  · unfold nReal
    rw [Fintype.card_congr e.toEquiv]
  unfold mReal
  rw [e.card_edgeFinset_eq]

-- Index the edges of S^k by an original edge and a segment number.
variable {k : ℕ}

abbrev Segment (G : SimpleGraph V) (k : ℕ) := G.edgeSet × Fin (2^k)

noncomputable def before (p : Segment G k) : iterSubV G k :=
  if h : p.2.val = 0 then .inl p.1.val.out.1
  else .inr (p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩)

noncomputable def after (p : Segment G k) : iterSubV G k :=
  if h : p.2.val+1 = 2^k then .inl p.1.val.out.2
  else .inr (p.1,⟨p.2.val,by have := p.2.isLt; omega⟩)

theorem length_bound (hk : 1 ≤ k) : 2 ≤ 2^k := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk

omit [Fintype V] [DecidableRel G.Adj] in
theorem segment_adj (hk : 1 ≤ k) (p : Segment G k) :
    (iterSubGraph G k).Adj (before p) (after p) := by
  have := length_bound hk
  have := p.2.isLt
  unfold before after
  split <;> split <;> simp only [iterSubGraph,iterSubAdj,and_true,true_and] <;> omega

noncomputable def segmentEdge (G : SimpleGraph V) (hk : 1 ≤ k) (p : Segment G k) :
    (iterSubGraph G k).edgeSet := ⟨s(before p,after p),segment_adj hk p⟩

omit [Fintype V] in
theorem segment_inj (G : SimpleGraph V) (hk : 1 ≤ k) : Function.Injective (segmentEdge G hk) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ eq
  have h : s(before (G := G) (k := k) (e,i),after (e,i)) =
      s(before (G := G) (k := k) (f,j),after (f,j)) := congrArg Subtype.val eq
  have b := length_bound hk
  rw [Sym2.eq_iff] at h
  apply Prod.ext
  · simp only [before,after] at h
    split_ifs at h <;> simp [Fin.ext_iff] at h <;> first | omega | tauto
  · apply Fin.ext
    change i.val = j.val
    simp only [before,after] at h
    split_ifs at h <;> simp [Fin.ext_iff] at h <;> try omega
    all_goals
      have ne : e.val.out.1 ≠ e.val.out.2 := by
        have a : G.Adj e.val.out.1 e.val.out.2 := by
          rw [← SimpleGraph.mem_edgeSet,show s(e.val.out.1,e.val.out.2) = e.val from Quot.out_eq _]
          exact e.property
        exact a.ne
      grind

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem segment_left (hk : 1 ≤ k) (v : V) (e : G.edgeSet) (i : Fin (2^k-1))
    (h : (iterSubGraph G k).Adj (.inl v) (.inr (e,i))) :
    ∃ p : Segment G k, s(before p,after p) =
      s((Sum.inl v : iterSubV G k),Sum.inr (e,i)) := by
  have b := length_bound hk
  change (i.val=0 ∧ v=e.val.out.1) ∨ (i.val+1=2^k-1 ∧ v=e.val.out.2) at h
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
  · refine ⟨(e,⟨i.val,by omega⟩),?_⟩
    rw [Sym2.eq_iff]
    left
    simp only [before,after,dite_eq_left t,dite_eq_right (show i.val+1 ≠ 2^k by omega),and_true]
  refine ⟨(e,⟨i.val+1,by omega⟩),?_⟩
  rw [Sym2.eq_iff]
  right
  simp only [before,after,dite_eq_left (show i.val+1+1 = 2^k by omega),
    dite_eq_right (show i.val+1 ≠ 0 by omega),Nat.add_sub_cancel,and_true]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem segment_inner (e : G.edgeSet) (i j : Fin (2^k-1)) (h : i.val+1=j.val) :
    ∃ p : Segment G k, s(before p,after p) =
      s((Sum.inr (e,i) : iterSubV G k),Sum.inr (e,j)) := by
  refine ⟨(e,⟨j.val,by omega⟩),?_⟩
  rw [Sym2.eq_iff]
  left
  simp only [before,after,dite_eq_right (show j.val+1 ≠ 2^k by omega),
    dite_eq_right (show j.val ≠ 0 by omega),Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,and_true,true_and]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem segment_exists (hk : 1 ≤ k) {u v : iterSubV G k} (adj : (iterSubGraph G k).Adj u v) :
    ∃ p : Segment G k, s(before p,after p) = s(u,v) := by
  rcases u with u|⟨e,i⟩ <;> rcases v with v|⟨f,j⟩
  · exact False.elim adj
  · exact segment_left hk _ _ _ adj
  · rw [Sym2.eq_swap]
    exact segment_left hk _ _ _ adj.symm
  change e=f ∧ (i.val+1=j.val ∨ j.val+1=i.val) at adj
  obtain ⟨rfl,p|p⟩ := adj
  · exact segment_inner e i j p
  rw [Sym2.eq_swap]
  exact segment_inner e j i p

noncomputable def edgeIndex (G : SimpleGraph V) (hk : 1 ≤ k) :
    Segment G k ≃ (iterSubGraph G k).edgeSet :=
  Equiv.ofBijective (segmentEdge G hk) ⟨segment_inj _ hk,by
    intro e
    have out : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq _
    have adj : (iterSubGraph G k).Adj e.val.out.1 e.val.out.2 := by
      rw [← SimpleGraph.mem_edgeSet,out]; exact e.property
    obtain ⟨p,hp⟩ := segment_exists hk adj
    exact ⟨p,Subtype.ext (hp.trans out)⟩⟩

noncomputable def oldNext (G : SimpleGraph V) (k : ℕ) :
    iterSubV G k → iterSubV G (k+1)
  | .inl i => .inl i
  | .inr (e,j) => .inr (e,⟨2*j.val+1,by have := j.isLt; rw [pow_succ]; omega⟩)

noncomputable def newNext (G : SimpleGraph V) (k : ℕ) (p : Segment G k) :
    iterSubV G (k+1) :=
  .inr (p.1,⟨2*p.2.val,by have := p.2.isLt; rw [pow_succ]; omega⟩)

noncomputable def splitIndex (G : SimpleGraph V) (k : ℕ) :
    iterSubV G k ⊕ Segment G k ≃ iterSubV G (k+1) :=
  Equiv.ofBijective (Sum.elim (oldNext G k) (newNext G k)) (by
    constructor
    · rintro ((i|⟨e,i⟩)|⟨e,i⟩) ((j|⟨f,j⟩)|⟨f,j⟩) <;>
        simp [oldNext,newNext,Fin.ext_iff] <;> omega
    rintro (v|⟨e,i⟩)
    · exact ⟨.inl (.inl v),rfl⟩
    have upper := i.isLt
    have count := pow_succ 2 k
    by_cases ev : i.val % 2 = 0
    · refine ⟨.inr (e,⟨i.val/2,by omega⟩),?_⟩
      simp [newNext,Fin.ext_iff]
      omega
    refine ⟨.inl (.inr (e,⟨i.val/2,by omega⟩)),?_⟩
    simp [oldNext,Fin.ext_iff]
    omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem next_cross (u : iterSubV G k) (p : Segment G k) :
    (iterSubGraph G (k+1)).Adj (oldNext G k u) (newNext G k p) ↔
      u = before p ∨ u = after p := by
  rcases p with ⟨e,j⟩
  have m := j.isLt
  rcases u with i|⟨f,i⟩
  · simp only [iterSubGraph,iterSubAdj,oldNext,newNext,before,after]
    split_ifs <;> simp [pow_succ] <;> first | omega | grind
  have l := i.isLt
  simp only [iterSubGraph,iterSubAdj,oldNext,newNext,before,after]
  by_cases a : f=e
  · subst f
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  split_ifs <;> simp [a]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem next_old (u v : iterSubV G k) :
    ¬ (iterSubGraph G (k+1)).Adj (oldNext G k u) (oldNext G k v) := by
  rcases u with u|⟨e,i⟩ <;> rcases v with v|⟨f,j⟩ <;>
    simp only [iterSubGraph,iterSubAdj,oldNext] <;>
    first | trivial | (have q := pow_succ 2 k; omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem next_new (p q : Segment G k) :
    ¬ (iterSubGraph G (k+1)).Adj (newNext G k p) (newNext G k q) := by
  simp only [iterSubGraph,iterSubAdj,newNext]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sub_cross {I : Type} (M : SimpleGraph I) (i : I) (e : M.edgeSet) :
    (subdivision M).Adj (.inl i) (.inr e) ↔ i ∈ e.val := by
  have t : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq _
  exact Sym2.mem_iff.symm.trans (show i ∈ s(e.val.out.1,e.val.out.2) ↔ i ∈ e.val by rw [t])

noncomputable def chainIso (G : SimpleGraph V) (hk : 1 ≤ k) :
    subdivision (iterSubGraph G k) ≃g iterSubGraph G (k+1) := by
  let e := edgeIndex G hk
  let p := (Equiv.sumCongr (Equiv.refl (iterSubV G k)) e.symm).trans (splitIndex G k)
  have cross (i : iterSubV G k) (j : (iterSubGraph G k).edgeSet) :
      (iterSubGraph G (k+1)).Adj (p (.inl i)) (p (.inr j)) ↔
        (subdivision (iterSubGraph G k)).Adj (.inl i) (.inr j) := by
    obtain ⟨q,rfl⟩ := e.surjective j
    change (iterSubGraph G (k+1)).Adj (oldNext G k i) (newNext G k (e.symm (e q))) ↔ _
    rw [e.symm_apply_apply,next_cross,sub_cross]
    exact Sym2.mem_iff.symm
  refine ⟨p,?_⟩
  rintro (i|i) (j|j)
  · exact iff_of_false (next_old i j) id
  · exact cross i j
  · rw [SimpleGraph.adj_comm,SimpleGraph.adj_comm (G := subdivision (iterSubGraph G k))]
    exact cross j i
  exact iff_of_false (next_new (e.symm i) (e.symm j)) id

noncomputable def firstSubIndex (G : SimpleGraph V) : subV G ≃ iterSubV G 1 where
  toFun := Sum.map id (fun e => (e,⟨0,by decide⟩))
  invFun := Sum.map id Prod.fst
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by
    rintro (i|⟨e,i⟩)
    · rfl
    simp [Fin.ext_iff]

noncomputable def firstSubIso (G : SimpleGraph V) :
    subdivision G ≃g iterSubGraph G 1 := by
  refine ⟨firstSubIndex G,?_⟩
  rintro (i|i) (j|j) <;>
    simp [firstSubIndex,iterSubGraph,subdivision,iterSubAdj,subAdj]

-- Closed forms of the three subdivision recurrences.
noncomputable def subVertices (v m : ℝ) (k : ℕ) := v+((2:ℝ)^k-1)*m
noncomputable def subEdges (m : ℝ) (k : ℕ) := (2:ℝ)^k*m

noncomputable def subMul (v m t : ℝ) (k : ℕ) :=
  (8:ℝ)^k*t + ((8:ℝ)^k - (2:ℝ)^k)/3 * m*(2*m-2*v+1)

noncomputable def subAdd (v m y t : ℝ) (k : ℕ) :=
  (4:ℝ)^k*y + ((8:ℝ)^k - (4:ℝ)^k)*t +
    ((8:ℝ)^k-(2:ℝ)^k)/3 * m*(2*m-2*v+1) -
    ((4:ℝ)^k-1)/3 * (m-v)*(m-v+1)

noncomputable def subKirch (v m z y t : ℝ) (k : ℕ) :=
  (2:ℝ)^k*z + ((4:ℝ)^k-(2:ℝ)^k)/2*y +
    ((8:ℝ)^k-2*(4:ℝ)^k+(2:ℝ)^k)/4*t +
    ((8:ℝ)^k-(2:ℝ)^k)/12*m*(2*m-2*v+1) -
    ((4:ℝ)^k-1)/6*(m-v)*(m-v+1)

def AtSub (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (v m z y t : ℝ) : Prop :=
  Profile G (subVertices v m k) (subEdges m k)
    (subKirch v m z y t k) (subAdd v m y t k) (subMul v m t k)

theorem sub_step {v m z y t : ℝ} (h : AtSub G k v m z y t) :
    AtSub (subdivision G) (k+1) v m z y t := by
  obtain ⟨con,nv,me,ki,ad,mu⟩ := h
  have r := green_ground con con.nonempty.some
  have h' := green_propagated r (sub_replaces G) (s := 2) (by norm_num)
  obtain ⟨n',m'⟩ := new_counts (sub_replaces G)
  obtain ⟨k',a',u'⟩ := sub_identities con
  refine ⟨green_connected h',?_,?_,?_,?_,?_⟩
  · rw [n',nv,me]
    unfold subVertices subEdges
    rw [pow_succ]
    ring
  · rw [m',me]
    unfold subEdges
    rw [pow_succ]
    ring
  · rw [k',nv,me,ki,ad,mu]
    simp only [subVertices,subEdges,subMul,subAdd,subKirch,pow_succ]
    ring
  · rw [a',nv,me,ad,mu]
    simp only [subVertices,subEdges,subMul,subAdd,pow_succ]
    ring
  rw [u',nv,me,mu]
  simp only [subVertices,subEdges,subMul,pow_succ]
  ring

theorem relabel_step {v m z y t : ℝ} (e : subdivision G ≃g Y) (h : AtSub G k v m z y t) :
    AtSub Y (k+1) v m z y t :=
  transport_profile e (sub_step h)

theorem iter_value (con : G.Connected) (hk : 1 ≤ k) :
    AtSub (iterSubGraph G k) k (nReal V) (mReal G)
      (kirchhoff G) (addKirchhoff G) (mulKirchhoff G) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have base : AtSub G 0 (nReal V) (mReal G) (kirchhoff G) (addKirchhoff G)
          (mulKirchhoff G) := by
        norm_num [AtSub,Profile,subVertices,subEdges,subKirch,subAdd,subMul,con]
      exact relabel_step (G := G) (firstSubIso G) base
    | succ l =>
      exact relabel_step (G := iterSubGraph G (l+1)) (chainIso G (show 1 ≤ l+1 by omega))
        (ih (by omega))

theorem prove_claim_3 : Audit.A7173.claim_3 := by
  intro k V f d G dg hk con _
  exact (iter_value con hk).2.2.2.2.2

theorem prove_claim_4 : Audit.A7173.claim_4 := by
  intro k V f d G dg hk con _
  exact (iter_value con hk).2.2.2.2.1

theorem prove_claim_5 : Audit.A7173.claim_5 := by
  intro k V f d G dg hk con _
  exact (iter_value con hk).2.2.2.1

end Sub.S7953
