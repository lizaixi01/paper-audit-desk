import Mathlib
import Audit.A7173

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8516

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

variable {α : Type} [Fintype α] [DecidableEq α]

lemma groundInv_posDef (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) (r : α) :
    (Audit.A7173.groundInv G r).PosDef := by
  rw [Audit.A7173.groundInv]
  apply Matrix.PosDef.inv
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact ((G.isSymm_lapMatrix (R := ℝ)).add (isSymm_diagonal (fun i => if i = r then (1 : ℝ) else 0)))
  · intro x hx
    have hL : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
      simpa [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    have hD : x ⬝ᵥ (Matrix.diagonal (fun i => if i = r then (1 : ℝ) else 0) *ᵥ x) = x r * x r := by
      calc x ⬝ᵥ (Matrix.diagonal (fun i => if i = r then (1 : ℝ) else 0) *ᵥ x)
          = ∑ i, x i * ((if i = r then (1 : ℝ) else 0) * x i) := by
            simp [dotProduct, Matrix.mulVec, Matrix.diagonal]
        _ = ∑ i, if i = r then x i * x i else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs with hi <;> simp [hi]
        _ = x r * x r := by
            rw [Finset.sum_ite_eq']
            simp
    simp only [star_trivial]
    rw [Matrix.add_mulVec, dotProduct_add, hD]
    rcases eq_or_ne (x r) 0 with hr | hr
    · have hLpos : 0 < x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
        rcases lt_or_eq_of_le hL with hlt | heq
        · exact hlt
        · exfalso
          have hconst : ∀ i j : α, G.Reachable i j → x i = x j :=
            (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp (by
              rw [Matrix.toLinearMap₂'_apply']
              exact heq.symm)
          have hx0 : x = 0 := by
            funext i
            rw [hconst i r (hG i r)]
            exact hr
          exact hx hx0
      nlinarith
    · have hsq : 0 < x r * x r := mul_self_pos.mpr hr
      nlinarith

lemma quadForm_single_sub (M : Matrix α α ℝ) (hMsym : M.IsSymm) (i j : α) :
    (Pi.single i 1 - Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 - Pi.single j 1)) =
      M i i + M j j - 2 * M i j := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [single_dotProduct, one_mul, Matrix.col_apply]
  have h := hMsym.apply i j
  rw [h]
  ring

lemma resistance_nonneg (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) (i j : α) :
    0 ≤ Audit.A7173.resistance G i j := by
  rw [Audit.A7173.resistance]
  split_ifs with h
  · have hpsd : (Audit.A7173.groundInv G h.some).PosSemidef := (groundInv_posDef G hG h.some).posSemidef
    have hnn : 0 ≤ (Pi.single i 1 - Pi.single j 1 : α → ℝ) ⬝ᵥ
        (Audit.A7173.groundInv G h.some *ᵥ (Pi.single i 1 - Pi.single j 1)) := by
      have h' := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1 : α → ℝ)
      simpa [star_trivial] using h'
    rwa [quadForm_single_sub _ (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian) i j] at hnn
  · exact le_refl 0

lemma gi0 : Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) 0 = !![(1:ℝ), 1; 1, 2] := by
  rw [Audit.A7173.groundInv]
  have h : ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ + Matrix.diagonal (fun i => if i = (0:Fin 2) then (1:ℝ) else 0)) * !![(1:ℝ),1;1,2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] <;> norm_num
  rw [Matrix.inv_eq_right_inv h]

lemma gi1 : Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) 1 = !![(2:ℝ), 1; 1, 1] := by
  rw [Audit.A7173.groundInv]
  have h : ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ + Matrix.diagonal (fun i => if i = (1:Fin 2) then (1:ℝ) else 0)) * !![(2:ℝ),1;1,1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] <;> norm_num
  rw [Matrix.inv_eq_right_inv h]

lemma res_aux (r : Fin 2) :
    Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) r 0 0 +
    Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) r 1 1 -
    2 * Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) r 0 1 = 1 := by
  fin_cases r <;> simp [gi0, gi1] <;> norm_num

lemma res_00 : Audit.A7173.resistance (⊤ : SimpleGraph (Fin 2)) 0 0 = 0 := by
  rw [Audit.A7173.resistance, dif_pos (show Nonempty (Fin 2) from ⟨0⟩)]
  ring

lemma res_01 : Audit.A7173.resistance (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  rw [Audit.A7173.resistance, dif_pos (show Nonempty (Fin 2) from ⟨0⟩)]
  exact res_aux _

lemma groundInv_symm (G : SimpleGraph α) [DecidableRel G.Adj] (r : α) :
    (Audit.A7173.groundInv G r).IsSymm := by
  rw [Audit.A7173.groundInv]
  exact ((G.isSymm_lapMatrix (R := ℝ)).add (isSymm_diagonal (fun i => if i = r then (1 : ℝ) else 0))).inv

lemma res_10 : Audit.A7173.resistance (⊤ : SimpleGraph (Fin 2)) 1 0 = 1 := by
  rw [Audit.A7173.resistance, dif_pos (show Nonempty (Fin 2) from ⟨0⟩)]
  have hs : Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) (show Nonempty (Fin 2) from ⟨0⟩).some 1 0 =
      Audit.A7173.groundInv (⊤ : SimpleGraph (Fin 2)) (show Nonempty (Fin 2) from ⟨0⟩).some 0 1 :=
    (groundInv_symm _ _).apply 0 1
  have h := res_aux (show Nonempty (Fin 2) from ⟨0⟩).some
  dsimp only
  rw [hs]
  linarith

lemma res_11 : Audit.A7173.resistance (⊤ : SimpleGraph (Fin 2)) 1 1 = 0 := by
  rw [Audit.A7173.resistance, dif_pos (show Nonempty (Fin 2) from ⟨0⟩)]
  ring

lemma degree_top_fin2 (i : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top]
  simp [Finset.card_compl]

lemma mReal_top : Audit.A7173.mReal (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [Audit.A7173.mReal, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  norm_num

lemma nReal_fin2 : Audit.A7173.nReal (Fin 2) = 2 := by
  simp [Audit.A7173.nReal]

lemma kirchhoff_top : Audit.A7173.kirchhoff (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [Audit.A7173.kirchhoff]
  simp [Fin.sum_univ_two, res_00, res_01, res_10, res_11]
  norm_num

lemma addKirchhoff_top : Audit.A7173.addKirchhoff (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [Audit.A7173.addKirchhoff]
  simp [Fin.sum_univ_two, degree_top_fin2, res_00, res_01, res_10, res_11]
  norm_num

lemma mulKirchhoff_top : Audit.A7173.mulKirchhoff (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [Audit.A7173.mulKirchhoff]
  simp [Fin.sum_univ_two, degree_top_fin2, res_00, res_01, res_10, res_11]
  norm_num

lemma A7173_resistance_self (hG : G.Connected) (i : V) :
    resistance G i i = 0 := by
  have hne : Nonempty V := hG.nonempty
  rw [Audit.A7173.resistance, dite_eq_left hne]
  ring

lemma A7173_resistance_symm (hG : G.Connected) (i j : V) :
    resistance G i j = resistance G j i := by
  have hne : Nonempty V := hG.nonempty
  simp only [Audit.A7173.resistance, dite_eq_left hne]
  have h := (groundInv_symm G hne.some).apply i j
  rw [h]
  ring

lemma A7173_resistance_pos (hG : G.Connected) {i j : V} (hij : i ≠ j) :
    0 < resistance G i j := by
  have hne : Nonempty V := hG.nonempty
  have hne0 : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : V → ℝ) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    rw [Pi.sub_apply, Pi.single_eq_same] at hi
    have hj0 : (Pi.single j (1 : ℝ) : V → ℝ) i = 0 := Pi.single_eq_of_ne hij _
    rw [hj0, sub_zero] at hi
    exact one_ne_zero hi
  have hpd := groundInv_posDef G hG hne.some
  have h := hpd.dotProduct_mulVec_pos hne0
  simp only [star_trivial] at h
  rw [quadForm_single_sub _ (Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian) i j] at h
  rw [Audit.A7173.resistance, dite_eq_left hne]
  exact h

lemma A7173_kirchhoff_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    kirchhoff G = (1 / 2) * ∑ i, ∑ j, resistance G i j := rfl

lemma A7173_weighted (con : G.Connected) :
    2 * kirchhoff G + addKirchhoff G + mulKirchhoff G / 2 =
      (1 / 4) * ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j := by
  have h3 := three_indices G 2 1
  rw [indexSum] at h3
  simp only [weight] at h3
  have hsum : (∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j)
      = ∑ i, ∑ j, (2 + 1 * (G.degree i : ℝ)) * (2 + 1 * (G.degree j : ℝ)) * resistance G i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  linarith [h3]

lemma A7173_sub_kirchhoff (con : G.Connected) :
    kirchhoff (subdivision G) =
      (1 / 4) * ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j +
        ((mReal G)^2 - (nReal V)^2 + nReal V) / 2 := by
  rw [(sub_identities con).1, A7173_weighted con]

lemma A7173_sum_le (con : G.Connected) :
    ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j
      ≤ ((G.maxDegree : ℝ) + 2)^2 * (2 * kirchhoff G) := by
  have hK : (2 : ℝ) * kirchhoff G = ∑ i, ∑ j, resistance G i j := by
    rw [A7173_kirchhoff_eq_half_sum]
    ring
  rw [hK]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hd1 : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G i
  have hd2 : (G.degree j : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G j
  have hΩ := resistance_nonneg G con i j
  have h1 : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) ≤ ((G.maxDegree : ℝ) + 2)^2 := by
    have hmul := mul_le_mul (show (G.degree i : ℝ) + 2 ≤ (G.maxDegree : ℝ) + 2 by linarith)
      (show (G.degree j : ℝ) + 2 ≤ (G.maxDegree : ℝ) + 2 by linarith)
      (show (0 : ℝ) ≤ (G.degree j : ℝ) + 2 by positivity)
      (show (0 : ℝ) ≤ (G.maxDegree : ℝ) + 2 by positivity)
    rw [pow_two]
    exact hmul
  exact mul_le_mul_of_nonneg_right h1 hΩ

lemma A7173_sum_ge (con : G.Connected) :
    ((G.minDegree : ℝ) + 2)^2 * (2 * kirchhoff G)
      ≤ ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j := by
  have hK : (2 : ℝ) * kirchhoff G = ∑ i, ∑ j, resistance G i j := by
    rw [A7173_kirchhoff_eq_half_sum]
    ring
  rw [hK]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hd1 : (G.minDegree : ℝ) ≤ G.degree i := by exact_mod_cast minDegree_le_degree G i
  have hd2 : (G.minDegree : ℝ) ≤ G.degree j := by exact_mod_cast minDegree_le_degree G j
  have hΩ := resistance_nonneg G con i j
  have h1 : ((G.minDegree : ℝ) + 2)^2 ≤ ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) := by
    have hmul := mul_le_mul (show (G.minDegree : ℝ) + 2 ≤ (G.degree i : ℝ) + 2 by linarith)
      (show (G.minDegree : ℝ) + 2 ≤ (G.degree j : ℝ) + 2 by linarith)
      (show (0 : ℝ) ≤ (G.minDegree : ℝ) + 2 by positivity)
      (show (0 : ℝ) ≤ (G.degree i : ℝ) + 2 by positivity)
    rw [pow_two]
    exact hmul
  exact mul_le_mul_of_nonneg_right h1 hΩ
lemma A7173_sum_sub_const (C : ℝ) :
    ∑ i, ∑ j, (((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) - C) * resistance G i j
      = (∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j)
        - C * (∑ i, ∑ j, resistance G i j) := by
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]

theorem prove_claim_14 : Audit.A7173.claim_14 := by
  intro X _ _ G _ hG hn
  haveI hneX : Nonempty X := hG.nonempty
  have hS := A7173_sub_kirchhoff hG
  have hle := A7173_sum_le hG
  have hge := A7173_sum_ge hG
  have hK : (2 : ℝ) * kirchhoff G = ∑ i, ∑ j, resistance G i j := by
    rw [A7173_kirchhoff_eq_half_sum]
    ring
  have hineq1 : ((G.minDegree : ℝ) + 2)^2 / 2 * kirchhoff G +
      ((mReal G)^2 - (nReal X)^2 + nReal X) / 2 ≤ kirchhoff (subdivision G) := by
    rw [hS]
    linarith [hge]
  have hineq2 : kirchhoff (subdivision G) ≤ ((G.maxDegree : ℝ) + 2)^2 / 2 * kirchhoff G +
      ((mReal G)^2 - (nReal X)^2 + nReal X) / 2 := by
    rw [hS]
    linarith [hle]
  refine ⟨hineq1, hineq2, ?_, ?_⟩
  · constructor
    · intro heq
      have hSeq : ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j
          = ((G.minDegree : ℝ) + 2)^2 * (2 * kirchhoff G) := by
        rw [hS] at heq
        linarith [heq]
      have hterm : ∀ i j, 0 ≤ (((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) -
          ((G.minDegree : ℝ) + 2)^2) * resistance G i j := by
        intro i j
        apply mul_nonneg _ (resistance_nonneg G hG i j)
        have hd1 : (G.minDegree : ℝ) ≤ G.degree i := by exact_mod_cast minDegree_le_degree G i
        have hd2 : (G.minDegree : ℝ) ≤ G.degree j := by exact_mod_cast minDegree_le_degree G j
        have hmul := mul_le_mul (show (G.minDegree : ℝ) + 2 ≤ (G.degree i : ℝ) + 2 by linarith)
          (show (G.minDegree : ℝ) + 2 ≤ (G.degree j : ℝ) + 2 by linarith)
          (show (0 : ℝ) ≤ (G.minDegree : ℝ) + 2 by positivity)
          (show (0 : ℝ) ≤ (G.degree i : ℝ) + 2 by positivity)
        rw [pow_two]
        linarith [hmul]
      have hsum0 : ∑ i, ∑ j, (((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) -
          ((G.minDegree : ℝ) + 2)^2) * resistance G i j = 0 := by
        rw [A7173_sum_sub_const, hSeq, hK]
        ring
      have hz : ∀ i j, (((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) -
          ((G.minDegree : ℝ) + 2)^2) * resistance G i j = 0 := by
        have houter := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).mp hsum0
        intro i j
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hterm i j)).mp (houter i (Finset.mem_univ i))
        exact hinner j (Finset.mem_univ j)
      refine ⟨G.minDegree, fun i => ?_⟩
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card X by omega) i
      have hzij := hz i j
      have hpos := A7173_resistance_pos hG hj.symm
      have hfac : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) -
          ((G.minDegree : ℝ) + 2)^2 = 0 := by
        rcases mul_eq_zero.mp hzij with h | h
        · exact h
        · exact absurd h (ne_of_gt hpos)
      have hd1 : (G.minDegree : ℝ) ≤ G.degree i := by exact_mod_cast minDegree_le_degree G i
      have hd2 : (G.minDegree : ℝ) ≤ G.degree j := by exact_mod_cast minDegree_le_degree G j
      have e1 : ((G.minDegree : ℝ) + 2) * ((G.minDegree : ℝ) + 2) ≤
          ((G.degree i : ℝ) + 2) * ((G.minDegree : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e2 : ((G.degree i : ℝ) + 2) * ((G.minDegree : ℝ) + 2) ≤
          ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have heq2 : ((G.minDegree : ℝ) + 2) * ((G.minDegree : ℝ) + 2) =
          ((G.degree i : ℝ) + 2) * ((G.minDegree : ℝ) + 2) := by
        have hfac' : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) =
            ((G.minDegree : ℝ) + 2)^2 := by linarith [hfac]
        rw [pow_two] at hfac'
        linarith [e1, e2, hfac']
      have hdi : (G.degree i : ℝ) = (G.minDegree : ℝ) := by
        have hδ2 : (0 : ℝ) < (G.minDegree : ℝ) + 2 := by positivity
        have hcan := mul_right_cancel₀ (ne_of_gt hδ2) heq2
        linarith [hcan]
      exact_mod_cast hdi
    · intro hreg
      obtain ⟨d, hd⟩ := hreg
      have hmin : G.minDegree = d := hd.minDegree_eq
      have hdeg : ∀ i, G.degree i = d := hd
      have hS2 : ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j
          = ((d : ℝ) + 2)^2 * (2 * kirchhoff G) := by
        rw [hK]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hdeg i, hdeg j]
        ring
      rw [hS, hS2, hmin]
      ring
  · constructor
    · intro heq
      have hSeq : ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j
          = ((G.maxDegree : ℝ) + 2)^2 * (2 * kirchhoff G) := by
        rw [hS] at heq
        linarith [heq]
      have hterm : ∀ i j, 0 ≤ (((G.maxDegree : ℝ) + 2)^2 -
          ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2)) * resistance G i j := by
        intro i j
        apply mul_nonneg _ (resistance_nonneg G hG i j)
        have hd1 : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G i
        have hd2 : (G.degree j : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G j
        have hmul := mul_le_mul (show (G.degree i : ℝ) + 2 ≤ (G.maxDegree : ℝ) + 2 by linarith)
          (show (G.degree j : ℝ) + 2 ≤ (G.maxDegree : ℝ) + 2 by linarith)
          (show (0 : ℝ) ≤ (G.degree j : ℝ) + 2 by positivity)
          (show (0 : ℝ) ≤ (G.maxDegree : ℝ) + 2 by positivity)
        rw [pow_two]
        linarith [hmul]
      have hsum0 : ∑ i, ∑ j, (((G.maxDegree : ℝ) + 2)^2 -
          ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2)) * resistance G i j = 0 := by
        have hsplit : ∑ i, ∑ j, (((G.maxDegree : ℝ) + 2)^2 -
            ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2)) * resistance G i j
            = ((G.maxDegree : ℝ) + 2)^2 * (∑ i, ∑ j, resistance G i j)
              - (∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) *
                resistance G i j) := by
          simp only [Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]
        rw [hsplit, hSeq, hK]
        ring
      have hz : ∀ i j, (((G.maxDegree : ℝ) + 2)^2 -
          ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2)) * resistance G i j = 0 := by
        have houter := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).mp hsum0
        intro i j
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hterm i j)).mp (houter i (Finset.mem_univ i))
        exact hinner j (Finset.mem_univ j)
      refine ⟨G.maxDegree, fun i => ?_⟩
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card X by omega) i
      have hzij := hz i j
      have hpos := A7173_resistance_pos hG hj.symm
      have hfac : ((G.maxDegree : ℝ) + 2)^2 -
          ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) = 0 := by
        rcases mul_eq_zero.mp hzij with h | h
        · exact h
        · exact absurd h (ne_of_gt hpos)
      have hd1 : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G i
      have hd2 : (G.degree j : ℝ) ≤ G.maxDegree := by exact_mod_cast degree_le_maxDegree G j
      have e1 : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) ≤
          ((G.maxDegree : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have heq2 : ((G.degree i : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) =
          ((G.maxDegree : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) := by
        have hfac' : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) =
            ((G.maxDegree : ℝ) + 2)^2 := by linarith [hfac]
        rw [pow_two] at hfac'
        have e2 : ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) ≤
            ((G.degree i : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e3 : ((G.degree i : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) ≤
            ((G.maxDegree : ℝ) + 2) * ((G.maxDegree : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [e2, e3, hfac']
      have hdi : (G.degree i : ℝ) = (G.maxDegree : ℝ) := by
        have hΔ2 : (0 : ℝ) < (G.maxDegree : ℝ) + 2 := by positivity
        have hcan := mul_right_cancel₀ (ne_of_gt hΔ2) heq2
        linarith [hcan]
      exact_mod_cast hdi
    · intro hreg
      obtain ⟨d, hd⟩ := hreg
      have hmax : G.maxDegree = d := hd.maxDegree_eq
      have hdeg : ∀ i, G.degree i = d := hd
      have hS2 : ∑ i, ∑ j, ((G.degree i : ℝ) + 2) * ((G.degree j : ℝ) + 2) * resistance G i j
          = ((d : ℝ) + 2)^2 * (2 * kirchhoff G) := by
        rw [hK]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hdeg i, hdeg j]
        ring
      rw [hS, hS2, hmax]
      ring

end Sub.S8516
