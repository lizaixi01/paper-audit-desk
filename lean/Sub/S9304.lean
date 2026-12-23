import Mathlib
import Audit.A8530

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9304

-- Solve the two re-formalised claims of A7173 (Proposition 4.2 and
-- Proposition 4.6 of arXiv:1403.1851). Green-function machinery and
-- subdivision / triangulation identities reused from issue #7953.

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

theorem green_ground (con : G.Connected) (r : V) : Green G r (Audit.A8530.groundInv G r) := by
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
    Audit.A8530.resistance G i j = N i i + N j j - 2 * N i j := by
  let c := green_connected h
  let b := c.nonempty.some
  let M := Audit.A8530.groundInv G b
  have g : Green G b M := green_ground c b
  have e : G.lapMatrix ℝ *ᵥ ((M.col i - M.col j) - (N.col i - N.col j)) = 0 := by
    rw [mulVec_sub,current g,current h,sub_self]
  have a := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp e) i j (c i j)
  simp only [Pi.sub_apply,Matrix.col_apply,← Matrix.transpose_apply M i j,
    ← Matrix.transpose_apply N i j,g.1,h.1] at a
  rw [Audit.A8530.resistance,dite_eq_left c.nonempty]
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
    Replaces G (Audit.A8530.subdivision G) 0 := by
  unfold Replaces
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;> simp [Audit.A8530.subdivision,Audit.A8530.subAdj,end_points]

omit [Fintype V] in
theorem tri_replaces (G : SimpleGraph V) [DecidableRel G.Adj] :
    Replaces G (Audit.A8530.triangulation G) 1 := by
  unfold Replaces
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;> simp [Audit.A8530.triangulation,Audit.A8530.triAdj,end_points,SimpleGraph.adjMatrix_apply]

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
  (1/2:ℝ) * ∑ i, ∑ j, x i * x j * Audit.A8530.resistance G i j

omit [DecidableEq V] in
theorem degree_mass (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i, (G.degree i : ℝ) = 2 * Audit.A8530.mReal G := by
  unfold Audit.A8530.mReal
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
theorem weight_mass (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :
    ∑ i, weight G p q i = p * Audit.A8530.nReal V + 2*q*Audit.A8530.mReal G := by
  rw [show weight G p q = fun i => p + q * (G.degree i : ℝ) from rfl,
    Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,degree_mass,
    Finset.card_univ,nsmul_eq_mul]
  unfold Audit.A8530.nReal
  ring

theorem three_indices (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :
    indexSum G (weight G p q) = p^2 * Audit.A8530.kirchhoff G + p*q * Audit.A8530.addKirchhoff G +
      q^2 * Audit.A8530.mulKirchhoff G := by
  have e (i j) : weight G p q i * weight G p q j * Audit.A8530.resistance G i j =
      p^2 * Audit.A8530.resistance G i j +
      p*q * (((G.degree i : ℝ) + G.degree j) * Audit.A8530.resistance G i j) +
      q^2 * ((G.degree i : ℝ) * G.degree j * Audit.A8530.resistance G i j) := by
    unfold weight
    ring
  simp only [indexSum,e,Finset.sum_add_distrib,← Finset.mul_sum,
    Audit.A8530.kirchhoff,Audit.A8530.addKirchhoff,Audit.A8530.mulKirchhoff]
  ring

theorem index_green (g : Green G r N) (x : V → ℝ) :
    indexSum G x = (∑ i, x i) * (x ⬝ᵥ N.diag) - x ⬝ᵥ N *ᵥ x := by
  have e (i j) : x i * x j * Audit.A8530.resistance G i j =
      (x i * N i i) * x j + x i * (x j * N j j) - 2 * (x i * (N i j * x j)) := by
    rw [green_value g]
    ring
  simp only [indexSum,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,dotProduct,Matrix.diag_apply,Matrix.mulVec]
  ring

theorem edge_trace (g : Green G r N) :
    ((edgeTable G)ᵀ * N * edgeTable G).trace =
      2*((fun i => (G.degree i : ℝ)) ⬝ᵥ N.diag) - (Audit.A8530.nReal V - 1) := by
  have defect : (tipRow r).trace = 1 := by simp [Matrix.trace,tipRow]
  have deg : (G.degMatrix ℝ * N).trace =
      (fun i => (G.degree i : ℝ)) ⬝ᵥ N.diag := by
    simp only [Matrix.trace,SimpleGraph.degMatrix,Matrix.diag_apply,Matrix.diagonal_mul,dotProduct]
  have lap := congrArg Matrix.trace g.2
  rw [SimpleGraph.lapMatrix,sub_mul,Matrix.trace_sub,Matrix.trace_sub,defect,deg,
    Matrix.trace_one] at lap
  rw [Matrix.trace_mul_cycle,edge_product,add_mul,Matrix.trace_add,deg]
  unfold Audit.A8530.nReal
  linarith

omit [DecidableEq V] in
theorem edge_number (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.edgeSet : ℝ) = Audit.A8530.mReal G := by
  rw [SimpleGraph.card_edgeSet]; rfl

theorem new_counts (h : Replaces G H a) :
    Audit.A8530.nReal (V ⊕ G.edgeSet) = Audit.A8530.nReal V + Audit.A8530.mReal G ∧ Audit.A8530.mReal H = (a+2)*Audit.A8530.mReal G := by
  constructor
  · unfold Audit.A8530.nReal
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
    x ⬝ᵥ correction G *ᵥ x = c^2 * Audit.A8530.mReal G / 2 := by
  rw [correction,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,
    Matrix.zero_mulVec,zero_add,zero_add,smul_mulVec,one_mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [e,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Pi.smul_apply,
    smul_eq_mul,mul_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,edge_number]
  ring

theorem propagated_energy (e : ∀ j, x (.inr j) = c) (N : Matrix V V ℝ) (s : ℝ) :
    x ⬝ᵥ propagated G N s *ᵥ x =
      s * (((extendOld G)ᵀ *ᵥ x) ⬝ᵥ (N *ᵥ (extendOld G)ᵀ *ᵥ x)) + c^2*Audit.A8530.mReal G/2 := by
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
      s * (((extendOld G)ᵀ *ᵥ x) ⬝ᵥ N.diag) + c * (Audit.A8530.mReal G/2 - s*(Audit.A8530.nReal V-1)/4) := by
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
      (∑ i, ((extendOld G)ᵀ *ᵥ x) i) * c * (Audit.A8530.mReal G/2 - s*(Audit.A8530.nReal V-1)/4) -
        c^2*Audit.A8530.mReal G/2 := by
  rw [index_green (green_propagated g h scale),propagated_diagonal g e,
    propagated_energy e,index_green g,transpose_mass e]
  ring

theorem weight_transfer (con : G.Connected) (h : Replaces G H a)
    (scale : s*(a+1/2) = 1) (p q : ℝ) :
    let b := p/2+q*(a+2)
    let d := p+2*q
    p^2 * Audit.A8530.kirchhoff H + p*q * Audit.A8530.addKirchhoff H + q^2 * Audit.A8530.mulKirchhoff H =
      s * (p^2 * Audit.A8530.kirchhoff G + p*b * Audit.A8530.addKirchhoff G + b^2 * Audit.A8530.mulKirchhoff G) +
        (p*Audit.A8530.nReal V + 2*b*Audit.A8530.mReal G) * d * (Audit.A8530.mReal G/2 - s*(Audit.A8530.nReal V-1)/4) - d^2*Audit.A8530.mReal G/2 := by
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
    Audit.A8530.kirchhoff (Audit.A8530.subdivision G) =
      2 * Audit.A8530.kirchhoff G + Audit.A8530.addKirchhoff G + Audit.A8530.mulKirchhoff G/2 +
        ((Audit.A8530.mReal G)^2 - (Audit.A8530.nReal V)^2 + Audit.A8530.nReal V)/2 ∧
    Audit.A8530.addKirchhoff (Audit.A8530.subdivision G) =
      4 * Audit.A8530.addKirchhoff G + 4 * Audit.A8530.mulKirchhoff G +
      (Audit.A8530.mReal G+Audit.A8530.nReal V)*(Audit.A8530.mReal G-Audit.A8530.nReal V+1) + 2*Audit.A8530.mReal G*(Audit.A8530.mReal G-Audit.A8530.nReal V) ∧
    Audit.A8530.mulKirchhoff (Audit.A8530.subdivision G) =
      8*Audit.A8530.mulKirchhoff G + 2*Audit.A8530.mReal G*(2*Audit.A8530.mReal G-2*Audit.A8530.nReal V+1) := by
  have f := weight_transfer con (sub_replaces G) (s := 2) (by norm_num)
  have p := f 1 0
  have q := f 0 1
  have z := f 1 1
  dsimp only at p q z
  exact ⟨by linarith only [p],by linarith only [p,q,z],by linarith only [q]⟩

theorem tri_identities (con : G.Connected) :
    Audit.A8530.kirchhoff (Audit.A8530.triangulation G) =
      (2/3)*Audit.A8530.kirchhoff G + (1/3)*Audit.A8530.addKirchhoff G + (1/6)*Audit.A8530.mulKirchhoff G +
      (3*(Audit.A8530.mReal G)^2 - (Audit.A8530.nReal V)^2 + 2*Audit.A8530.mReal G*Audit.A8530.nReal V - 2*Audit.A8530.mReal G + Audit.A8530.nReal V)/6 ∧
    Audit.A8530.addKirchhoff (Audit.A8530.triangulation G) =
      2*Audit.A8530.addKirchhoff G + 2*Audit.A8530.mulKirchhoff G +
      (12*(Audit.A8530.mReal G)^2 - Audit.A8530.mReal G*Audit.A8530.nReal V - (Audit.A8530.nReal V)^2 - 2*Audit.A8530.mReal G + Audit.A8530.nReal V)/3 ∧
    Audit.A8530.mulKirchhoff (Audit.A8530.triangulation G) =
      6*Audit.A8530.mulKirchhoff G + 6*(Audit.A8530.mReal G)^2 - 2*Audit.A8530.mReal G*Audit.A8530.nReal V := by
  have f := weight_transfer con (tri_replaces G) (s := 2/3) (by norm_num)
  have p := f 1 0
  have q := f 0 1
  have z := f 1 1
  dsimp only at p q z
  exact ⟨by linarith only [p],by linarith only [p,q,z],by linarith only [q]⟩

theorem edge_out_ne (e : G.edgeSet) : e.val.out.1 ≠ e.val.out.2 := by
  intro heq
  have h2 := Sym2.mk_fst_out_snd_out e.val
  rw [heq] at h2
  have hmem : s(e.val.out.1, e.val.out.1) ∈ G.edgeSet := by
    rw [heq, h2]
    exact e.property
  have hadj : G.Adj e.val.out.1 e.val.out.1 := (SimpleGraph.mem_edgeSet G).mp hmem
  exact (G.ne_of_adj hadj) rfl

theorem edgeTable_sum (F : V → ℝ) (e : G.edgeSet) :
    ∑ k, F k * edgeTable G k e = F e.val.out.1 + F e.val.out.2 := by
  have huv := edge_out_ne e
  have hterm : ∀ k : V, F k * edgeTable G k e =
      if k = e.val.out.1 ∨ k = e.val.out.2 then F k else 0 := by
    intro k
    rw [end_points]
    by_cases hk : k = e.val.out.1 ∨ k = e.val.out.2
    · rw [if_pos hk, if_pos hk, mul_one]
    · rw [if_neg hk, if_neg hk, mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  have key : ∑ k ∈ ({e.val.out.1, e.val.out.2} : Finset V),
      (if k = e.val.out.1 ∨ k = e.val.out.2 then F k else 0) =
        ∑ k, (if k = e.val.out.1 ∨ k = e.val.out.2 then F k else 0) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [if_neg (by simpa using hk)]
  rw [← key, Finset.sum_pair huv, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]

theorem edgeTable_sum' (F : V → ℝ) (e : G.edgeSet) :
    ∑ k, edgeTable G k e * F k = F e.val.out.1 + F e.val.out.2 := by
  have h : ∑ k, edgeTable G k e * F k = ∑ k, F k * edgeTable G k e :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, edgeTable_sum]

theorem mul_edgeTable_entry (i : V) (e : G.edgeSet) :
    (N * edgeTable G) i e = N i e.val.out.1 + N i e.val.out.2 := by
  rw [Matrix.mul_apply]
  exact edgeTable_sum (fun k => N i k) e

theorem edgeTable_transpose_mul_entry (e f : G.edgeSet) :
    ((edgeTable G)ᵀ * N * edgeTable G) e f =
      (N e.val.out.1 f.val.out.1 + N e.val.out.1 f.val.out.2) +
        (N e.val.out.2 f.val.out.1 + N e.val.out.2 f.val.out.2) := by
  have h1 : ∀ l, ((edgeTable G)ᵀ * N) e l = N e.val.out.1 l + N e.val.out.2 l := by
    intro l
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    exact edgeTable_sum' (fun k => N k l) e
  rw [Matrix.mul_apply]
  simp only [h1, add_mul, Finset.sum_add_distrib]
  rw [edgeTable_sum, edgeTable_sum]

theorem propagated_old_old (N : Matrix V V ℝ) (s : ℝ) (i j : V) :
    (propagated G N s) (.inl i) (.inl j) = s * N i j := by
  rw [propagated, extendOld, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]
  simp [correction]

theorem propagated_old_new (N : Matrix V V ℝ) (s : ℝ) (i : V) (e : G.edgeSet) :
    (propagated G N s) (.inl i) (.inr e) = s * (1/2) * (N * edgeTable G) i e := by
  rw [propagated, extendOld, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.one_mul, Matrix.mul_smul, Matrix.zero_apply, smul_eq_mul, add_zero, correction]
  ring

theorem propagated_new_new (N : Matrix V V ℝ) (s : ℝ) (e f : G.edgeSet) :
    (propagated G N s) (.inr e) (.inr f) =
      s * (1/4) * ((edgeTable G)ᵀ * N * edgeTable G) e f +
        (1/2 : ℝ) * (if e = f then (1 : ℝ) else 0) := by
  rw [propagated, extendOld, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_mul, correction,
    Matrix.one_apply]
  ring

-- Resistance distance is symmetric for any graph with a Green function.
theorem resistance_symm {W : Type} [Fintype W] [DecidableEq W]
    {Y : SimpleGraph W} [DecidableRel Y.Adj] {q : W} {M : Matrix W W ℝ}
    (g : Green Y q M) (x y : W) : Audit.A8530.resistance Y x y = Audit.A8530.resistance Y y x := by
  rw [green_value g, green_value g]
  have hsym : M x y = M y x := by
    rw [← Matrix.transpose_apply M y x, g.1]
  rw [hsym]
  ring

-- Resistance distances in a replacement graph, in terms of resistance
-- distances in G. The bracketed expressions are the same for subdivision
-- (scale 2) and triangulation (scale 2/3); only the scale and the additive
-- constant differ, which is what makes Proposition 4.2 true.
theorem resistance_propagated_old_old (g : Green G r N) (h : Replaces G H a)
    (scale : s * (a + 1/2) = 1) (i j : V) :
    Audit.A8530.resistance H (.inl i) (.inl j) = s * Audit.A8530.resistance G i j := by
  have gH := green_propagated g h scale
  rw [green_value gH]
  simp only [green_value g, propagated_old_old]
  ring

theorem resistance_propagated_old_new (g : Green G r N) (h : Replaces G H a)
    (scale : s * (a + 1/2) = 1) (i : V) (e : G.edgeSet) :
    Audit.A8530.resistance H (.inl i) (.inr e) =
      s * ((Audit.A8530.resistance G i e.val.out.1 + Audit.A8530.resistance G i e.val.out.2) / 2 -
        Audit.A8530.resistance G e.val.out.1 e.val.out.2 / 4) + 1 / 2 := by
  have gH := green_propagated g h scale
  have hsym : ∀ a b : V, N a b = N b a := fun a b => by
    rw [← Matrix.transpose_apply N b a, g.1]
  rw [green_value gH]
  simp only [green_value g, propagated_old_old, propagated_new_new, propagated_old_new,
    if_true]
  rw [mul_edgeTable_entry, edgeTable_transpose_mul_entry,
    hsym e.val.out.2 e.val.out.1]
  ring

theorem resistance_propagated_new_new (g : Green G r N) (h : Replaces G H a)
    (scale : s * (a + 1/2) = 1) (e f : G.edgeSet) (hne : e ≠ f) :
    Audit.A8530.resistance H (.inr e) (.inr f) =
      s * ((Audit.A8530.resistance G e.val.out.1 f.val.out.1 + Audit.A8530.resistance G e.val.out.1 f.val.out.2 +
        Audit.A8530.resistance G e.val.out.2 f.val.out.1 + Audit.A8530.resistance G e.val.out.2 f.val.out.2 -
        Audit.A8530.resistance G e.val.out.1 e.val.out.2 - Audit.A8530.resistance G f.val.out.1 f.val.out.2) / 4) + 1 := by
  have gH := green_propagated g h scale
  have hsym : ∀ a b : V, N a b = N b a := fun a b => by
    rw [← Matrix.transpose_apply N b a, g.1]
  rw [green_value gH]
  simp only [green_value g, propagated_new_new, if_true]
  have hif3 : (if e = f then (1 : ℝ) else 0) = 0 := if_neg hne
  rw [edgeTable_transpose_mul_entry, edgeTable_transpose_mul_entry,
    edgeTable_transpose_mul_entry, hif3,
    hsym e.val.out.2 e.val.out.1, hsym f.val.out.2 f.val.out.1]
  ring

theorem prove_claim_1 : Audit.A8530.claim_1 := by
  intro X _ _ G _ con _
  obtain ⟨r⟩ := con.nonempty
  have g : Green G r (Audit.A8530.groundInv G r) := green_ground con r
  have hS := sub_replaces G
  have hT := tri_replaces G
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [resistance_propagated_old_old g hT (s := 2/3) (by norm_num : (2/3 : ℝ) * (1 + 1/2) = 1) i j,
      resistance_propagated_old_old g hS (s := 2) (by norm_num : (2 : ℝ) * (0 + 1/2) = 1) i j]
    ring
  · intro e j
    rw [resistance_symm (green_propagated g hT (s := 2/3) (by norm_num : (2/3 : ℝ) * (1 + 1/2) = 1)),
      resistance_symm (green_propagated g hS (s := 2) (by norm_num : (2 : ℝ) * (0 + 1/2) = 1))]
    rw [resistance_propagated_old_new g hT (s := 2/3) (by norm_num : (2/3 : ℝ) * (1 + 1/2) = 1) j e,
      resistance_propagated_old_new g hS (s := 2) (by norm_num : (2 : ℝ) * (0 + 1/2) = 1) j e]
    ring
  · intro e f hef
    rw [resistance_propagated_new_new g hT (s := 2/3) (by norm_num : (2/3 : ℝ) * (1 + 1/2) = 1) e f hef,
      resistance_propagated_new_new g hS (s := 2) (by norm_num : (2 : ℝ) * (0 + 1/2) = 1) e f hef]
    ring

end Sub.S9304
