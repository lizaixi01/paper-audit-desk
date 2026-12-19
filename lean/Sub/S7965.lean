import Mathlib
import Audit.A3036

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7965

open Audit.A3036

open Matrix SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def incidence (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V G.edgeSet ℝ := Matrix.of fun i e => G.incMatrix ℝ i e.val

omit [Fintype V] in
theorem inc_entry (i : V) (e : G.edgeSet) :
    incidence G i e = if i ∈ e.val then 1 else 0 := by
  rw [incidence,Matrix.of_apply,SimpleGraph.incMatrix_apply']
  simp only [SimpleGraph.edge_mem_incidenceSet_iff]

omit [DecidableEq V] in
theorem edges_only (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ)
    (h : ∀ e, e ∉ G.edgeSet → f e = 0) : ∑ e : G.edgeSet, f e.val = ∑ e, f e := by
  have a := Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ G.edgeSet) f
  have b : ∑ e : {e // e ∉ G.edgeSet}, f e.val = 0 := Finset.sum_eq_zero fun e _ => h _ e.property
  rw [b,add_zero] at a
  exact a

theorem inc_product (G : SimpleGraph V) [DecidableRel G.Adj] :
    incidence G * (incidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  have a : incidence G * (incidence G)ᵀ = G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact edges_only G (fun e => G.incMatrix ℝ i e * G.incMatrix ℝ j e) (by
      intro e h
      rw [G.incMatrix_of_notMem_incidenceSet (fun t => h t.1),zero_mul])
  rw [a,G.incMatrix_mul_transpose]
  ext i j
  by_cases e : i=j
  · subst j; simp [SimpleGraph.degMatrix]
  simp [SimpleGraph.degMatrix,e,SimpleGraph.adjMatrix_apply]

theorem inc_row (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ e, incidence G i e = (G.degree i : ℝ) := by
  refine (edges_only G (G.incMatrix ℝ i) ?_).trans (G.sum_incMatrix_apply (a := i))
  exact fun _ h => G.incMatrix_of_notMem_incidenceSet (fun t => h t.1)

theorem sum_adjacencies {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) :
    ∑ j, H.adjMatrix ℝ a j = H.degree a := by
  simpa [Matrix.mulVec,dotProduct] using
    (SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (v := a) (a := (1:ℝ)))

variable (G)

theorem degree_original [DecidableRel (oneStep G).Adj] (i : V) : (oneStep G).degree (.inl i) = 2 * G.degree i := by
  have e : ∑ j, (oneStep G).adjMatrix ℝ (.inl i) j = ∑ j, G.adjMatrix ℝ i j +
      ∑ a, incidence G i a := by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by
        rw [adjMatrix_apply,adjMatrix_apply]; by_cases p : G.Adj i j <;> simp [oneStep,oneStepAdj,p]
    exact Finset.sum_congr rfl fun j _ => by
      rw [adjMatrix_apply,inc_entry]; by_cases p : i ∈ j.val <;> simp [oneStep,oneStepAdj,p]
  rw [sum_adjacencies,sum_adjacencies,inc_row,← two_mul] at e
  exact_mod_cast e

theorem degree_inserted [DecidableRel (oneStep G).Adj] (e : G.edgeSet) : (oneStep G).degree (.inr e) = 2 := by
  have s : ∑ j, (oneStep G).adjMatrix ℝ (.inr e) j = ((oneStep G).degree (.inr e) : ℝ) := by
    simpa [Matrix.mulVec,dotProduct] using
      (SimpleGraph.adjMatrix_mulVec_const_apply (G := oneStep G) (v := .inr e) (a := (1:ℝ)))
  have t : ∑ j, (oneStep G).adjMatrix ℝ (.inr e) j = 2 := by
    rw [Fintype.sum_sum_type]
    have z : ∑ j : G.edgeSet, (oneStep G).adjMatrix ℝ (.inr e) (.inr j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [adjMatrix_apply]
      simp [oneStep,oneStepAdj]
    rw [z,add_zero]
    refine Eq.trans ?_ (G.sum_incMatrix_apply_of_mem_edgeSet e.property)
    apply Finset.sum_congr rfl
    intro i _
    rw [adjMatrix_apply,SimpleGraph.incMatrix_apply']
    by_cases p : i ∈ e.val <;> simp [oneStep,oneStepAdj,SimpleGraph.edge_mem_incidenceSet_iff,p]
  exact_mod_cast s.symm.trans t

noncomputable def scaledInc := diagonal (fun i => (Real.sqrt (G.degree i : ℝ))⁻¹) * incidence G

def PositiveDegree (G : SimpleGraph V) [DecidableRel G.Adj] := ∀ i, 0 < G.degree i

omit [DecidableEq V] in
theorem original_positive (con : G.Connected) (nn : Nontrivial V) : PositiveDegree G := by
  intro v
  rw [SimpleGraph.degree_pos_iff_exists_adj]
  obtain ⟨w,h⟩ := exists_ne v
  obtain ⟨p⟩ := con v w
  exact ⟨p.snd,p.adj_snd (by intro t; cases t; exact h rfl)⟩

theorem step_positive [DecidableRel (oneStep G).Adj] (pos : PositiveDegree G) : PositiveDegree (oneStep G) := by
  rintro (v|e)
  · rw [degree_original G]
    exact Nat.mul_pos (by decide) (pos v)
  rw [degree_inserted G]
  decide

theorem inc_normalized (pos : PositiveDegree G) :
    scaledInc G * (scaledInc G)ᵀ =
      (2:ℝ) • (1 : Matrix V V ℝ) - normLap G := by
  rw [scaledInc,Matrix.transpose_mul,Matrix.diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (incidence G),inc_product]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,normLap_apply]
  by_cases e : i = j
  · subst j
    have p : 0 < (G.degree i : ℝ) := by exact_mod_cast pos i
    simp [SimpleGraph.degMatrix]
    field_simp
    nlinarith [Real.sq_sqrt p.le]
  by_cases a : G.Adj i j
  · simp [SimpleGraph.degMatrix,e,a,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]
  simp [SimpleGraph.degMatrix,e,a]

theorem twice_sqrt (x y : ℕ) :
    (Real.sqrt (((2*x)*(2*y) : ℕ) : ℝ))⁻¹ = (1/2) * (Real.sqrt ((x*y:ℕ) : ℝ))⁻¹ := by
  rw [show 2*x*(2*y) = 4*(x*y) by ring,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  norm_num [show Real.sqrt 4 = 2 by norm_num, mul_comm]

theorem step_block [DecidableRel (oneStep G).Adj] :
    normLap (oneStep G) =
      Matrix.fromBlocks ((1/2 : ℝ) • (1 + normLap G)) ((-1/2 : ℝ) • scaledInc G)
        ((-1/2 : ℝ) • (scaledInc G)ᵀ) (1 : Matrix G.edgeSet G.edgeSet ℝ) := by
  have cross (i : V) (e : G.edgeSet) :
      normLap (oneStep G) (.inl i) (.inr e) = (-1/2:ℝ) * scaledInc G i e := by
    rw [normLap_apply,degree_original G,degree_inserted G,scaledInc,
      Matrix.diagonal_mul,inc_entry,show 2*G.degree i*2 = 2*G.degree i*(2*1) by omega,
      twice_sqrt]
    by_cases m : i ∈ e.val <;> simp [oneStep,oneStepAdj,m]
    ring
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rw [normLap_apply,degree_original G,degree_original G,twice_sqrt,
      Matrix.fromBlocks_apply₁₁,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,normLap_apply]
    by_cases eq : i=j
    · subst j; simp [oneStep]; norm_num
    by_cases adj : G.Adj i j <;> simp [oneStep,oneStepAdj,eq,adj]
  · exact cross i j
  · rw [(normLap_isSymm _).apply,cross]
    rfl
  rw [normLap_apply]
  simp [oneStep,oneStepAdj,Matrix.one_apply]

open Polynomial
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem scalar_id (V : Type*) [Fintype V] [DecidableEq V] (x : ℝ) :
    Matrix.scalar V x = x • (1 : Matrix V V ℝ) := by
  ext i j
  simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply]

-- Schur elimination of the new vertices yields a polynomial identity.
-- Multiplication by (X-1)^n keeps the formula valid even for trees.
theorem char_step (L : Matrix V V ℝ) (B : Matrix V W ℝ)
    (inc : B * Bᵀ = (2:ℝ) • 1 - L) :
    let M := Matrix.fromBlocks ((1/2 : ℝ) • (1 + L)) ((-1/2 : ℝ) • B)
      ((-1/2 : ℝ) • Bᵀ) (1 : Matrix W W ℝ)
    M.charpoly * (X - C 1)^Fintype.card V =
      (X - C (3/2))^Fintype.card V * (X - C 1)^Fintype.card W *
        ((1/2:ℝ) • L).charpoly := by
  intro M
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℝ)).mono
  intro x hx
  have p : 0 < x-1 := sub_pos.mpr hx
  let D := (x-1) • (1 : Matrix W W ℝ)
  let P := (1/2 : ℝ) • B
  let R := (1/2 : ℝ) • Bᵀ
  let A := x • (1 : Matrix V V ℝ) - (1/2:ℝ) • (1 + L)
  have d : D.det = (x-1)^Fintype.card W := by
    unfold D; rw [Matrix.det_smul,Matrix.det_one,mul_one]
  let : Invertible D := Matrix.invertibleOfIsUnitDet _ (by
    rw [d,isUnit_iff_ne_zero]; exact pow_ne_zero _ p.ne')
  have inv : D⁻¹ = (x-1)⁻¹ • (1 : Matrix W W ℝ) := by
    apply Matrix.inv_eq_right_inv
    unfold D
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  have shape : Matrix.scalar (V ⊕ W) x - M = Matrix.fromBlocks A P R D := by
    rw [scalar_id]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [A,P,R,D,M,Matrix.one_apply] <;> (try split) <;> ring
  have small : (x-1) • (A - P * D⁻¹ * R) =
      (x-3/2) • (Matrix.scalar V x - (1/2:ℝ) • L) := by
    rw [inv,Matrix.mul_smul P,Matrix.mul_one,Matrix.smul_mul,smul_sub,
      smul_inv_smul₀ p.ne',scalar_id]
    unfold A P R
    rw [Matrix.smul_mul,Matrix.mul_smul,inc]
    module
  have h := congrArg Matrix.det small
  rw [Matrix.det_smul,Matrix.det_smul] at h
  change Polynomial.eval x _ = Polynomial.eval x _
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,eval_X,eval_C,
    Matrix.eval_charpoly,shape,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,d]
  linear_combination (x-1)^Fintype.card W * h

theorem scaled_char (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((1/2:ℝ) • normLap G).charpoly =
      ∏ i, (X - C (specEig G i / 2)) := by
  let h := normLap_hermitian G
  let U := h.eigenvectorUnitary.val
  let d := fun i => specEig G i / 2
  have e : (1/2:ℝ) • normLap G = U * diagonal d * star U := by
    have q : d = (1/2:ℝ) • h.eigenvalues := by
      funext i; change h.eigenvalues i / 2 = 1/2 * _; ring
    rw [q,Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun M => (1/2:ℝ) • M) h.spectral_theorem
  rw [e,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,
    show star U * U = 1 from h.eigenvectorUnitary.property.1,Matrix.one_mul,Matrix.charpoly_diagonal]

theorem no_three (pos : PositiveDegree G) : ¬ hasEig G 3 := by
  rintro ⟨i,hi⟩
  let h := normLap_hermitian G
  let x := (h.eigenvectorBasis i).ofLp
  have ne : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have eig : normLap G *ᵥ x = (3:ℝ) • x := by
    rw [← hi]
    exact h.mulVec_eigenvectorBasis i
  have sumNonneg (u : V → ℝ) : 0 ≤ u ⬝ᵥ u := by
    simpa using dotProduct_star_self_nonneg u
  let y := (scaledInc G)ᵀ *ᵥ x
  have yn : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_star_self_nonneg y
  have e : x ⬝ᵥ ((scaledInc G * (scaledInc G)ᵀ) *ᵥ x) = y ⬝ᵥ y := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  rw [inc_normalized G pos,sub_mulVec,eig,smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
  exact ne (dotProduct_self_eq_zero.mp (by linarith [sumNonneg x]))

theorem spectrum_step [DecidableRel (oneStep G).Adj] (pos : PositiveDegree G) :
    specMS (oneStep G) + Multiset.replicate (Fintype.card V) 1 =
      Multiset.replicate (Fintype.card V) (3/2) +
      Multiset.replicate (Fintype.card G.edgeSet) 1 + (specMS G).map (fun x => x/2) := by
  have h := char_step (normLap G) _ (inc_normalized G pos)
  dsimp only at h
  rw [← step_block G] at h
  have a : (normLap (oneStep G)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have b := pow_ne_zero (Fintype.card V) (Polynomial.X_sub_C_ne_zero (1:ℝ))
  have c := pow_ne_zero (Fintype.card V) (Polynomial.X_sub_C_ne_zero (3/2:ℝ))
  have d := pow_ne_zero (Fintype.card G.edgeSet) (Polynomial.X_sub_C_ne_zero (1:ℝ))
  have f := (((1/2:ℝ) • normLap G).charpoly_monic).ne_zero
  have z := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero a b),Polynomial.roots_mul (mul_ne_zero (mul_ne_zero c d) f),
    Polynomial.roots_mul (mul_ne_zero c d)] at z
  rw [scaled_char G,Polynomial.roots_prod _ _ (by rw [← scaled_char G]; exact f)] at z
  have p : (normLap (oneStep G)).charpoly.roots = specMS (oneStep G) :=
    (normLap_hermitian _).roots_charpoly_eq_eigenvalues
  rw [p] at z
  simpa only [Polynomial.roots_pow,Polynomial.roots_X_sub_C,Multiset.nsmul_singleton,
    Multiset.bind_singleton,specMS,Multiset.map_map,Function.comp_def] using z

theorem spec_count (a : ℝ) : (specMS G).count a = specMult G a := by
  rw [specMS,Multiset.count_map]
  unfold specMult
  congr 1
  exact Multiset.filter_congr (by intro i _; exact eq_comm)

theorem has_iff (a : ℝ) : hasEig G a ↔ 0 < specMult G a := by
  rw [← spec_count,Multiset.count_pos,specMS,Multiset.mem_map]
  simp [hasEig]

theorem count_step [DecidableRel (oneStep G).Adj] (pos : PositiveDegree G)
    (a : ℝ) (ne : a ≠ 1) :
    specMult (oneStep G) a = (if a = 3/2 then Fintype.card V else 0) + specMult G (2*a) := by
  have e := congrArg (Multiset.count a) (spectrum_step G pos)
  have m : Multiset.count a ((specMS G).map (fun x => x/2)) = Multiset.count (2*a) (specMS G) := by
    have t := Multiset.count_map_eq_count' (fun x : ℝ => x/2) (specMS G)
      (by intro x y h; linarith) (2*a)
    simpa using t
  simpa only [Multiset.count_add,Multiset.count_replicate,m,spec_count,ne.symm,ite_false,
    add_zero,eq_comm (a := (3/2:ℝ))] using e

omit [DecidableEq V] in
theorem edge_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCardVal G = Fintype.card G.edgeSet := Nat.card_eq_fintype_card

theorem edge_step [DecidableRel (oneStep G).Adj] :
    edgeCardVal (oneStep G) = 3 * edgeCardVal G := by
  have e := (oneStep G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at e
  simp only [degree_original G,degree_inserted G,← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,SimpleGraph.card_edgeSet] at e
  rw [edge_card,edge_card,SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet]
  omega

theorem reciprocal_step [DecidableRel (oneStep G).Adj] (pos : PositiveDegree G) :
    kemenyVal (oneStep G) = 2 * kemenyVal G + edgeCardVal G - (Nat.card V : ℝ)/3 := by
  let f := fun x : ℝ => x⁻¹
  have e := congrArg (fun s => (Multiset.map f s).sum) (spectrum_step G pos)
  simp only [Multiset.map_add,Multiset.map_replicate,Multiset.sum_add,Multiset.sum_replicate,
    Multiset.map_map,nsmul_eq_mul] at e
  have c : ((Multiset.map (f ∘ (fun x : ℝ => x/2)) (specMS G)).sum) = 2*kemenyVal G := by
    simp only [specMS,Multiset.map_map]
    change ∑ i, (specEig G i / 2)⁻¹ = 2 * ∑ i, (specEig G i)⁻¹
    simp [Finset.mul_sum,div_eq_mul_inv,mul_comm]
  rw [c] at e
  have top : ((specMS (oneStep G)).map f).sum = kemenyVal (oneStep G) := by
    rw [specMS,Multiset.map_map]; rfl
  rw [top] at e
  unfold f at e
  rw [edge_card,Nat.card_eq_fintype_card]
  norm_num at e ⊢
  linarith

theorem step_precise (d : DecidableRel (oneStep G).Adj) (f : Fintype (V ⊕ G.edgeSet))
    (q : DecidableEq (V ⊕ G.edgeSet)) (pos : PositiveDegree G) :
    @PositiveDegree _ f (oneStep G) d ∧
    (∀ a : ℝ, a ≠ 1 →
      @specMult _ f q (oneStep G) d a =
        (if a=3/2 then Nat.card V else 0) + specMult G (2*a)) ∧
    @kemenyVal _ f q (oneStep G) d = 2*kemenyVal G + edgeCardVal G - (Nat.card V:ℝ)/3 := by
  revert f q
  let f₀ : Fintype (V ⊕ G.edgeSet) := inferInstance
  let q₀ : DecidableEq (V ⊕ G.edgeSet) := inferInstance
  intro f q
  rw [Subsingleton.elim f f₀,Subsingleton.elim q q₀]
  rw [Nat.card_eq_fintype_card]
  refine ⟨step_positive G pos,count_step G pos,?_⟩
  simpa only [Nat.card_eq_fintype_card] using reciprocal_step G pos

theorem all_positive (con : G.Connected) (nn : Nontrivial V) (k : ℕ) :
    PositiveDegree (triGraph G k) := by
  induction k with
  | zero => exact original_positive G con nn
  | succ k ih =>
    exact (step_precise (triGraph G k) (triGraphDecRel G (k+1))
      (triTypeFintype G (k+1)) (triTypeDecEq G (k+1)) ih).1

theorem layer_count (con : G.Connected) (nn : Nontrivial V) (k : ℕ) (a : ℝ) (ne : a ≠ 1) :
    specMult (triGraph G (k+1)) a =
      (if a=3/2 then Nat.card (triType G k) else 0) + specMult (triGraph G k) (2*a) := by
  exact (step_precise (triGraph G k) (triGraphDecRel G (k+1))
    (triTypeFintype G (k+1)) (triTypeDecEq G (k+1)) (all_positive G con nn k)).2.1 a ne

theorem count_size (k : ℕ) : edgeCardVal (triGraph G (k+1)) = 3*edgeCardVal (triGraph G k) ∧
    Nat.card (triType G (k+1)) = Nat.card (triType G k) + edgeCardVal (triGraph G k) := by
  let : DecidableRel (oneStep (triGraph G k)).Adj := triGraphDecRel G (k+1)
  have e : Nat.card (triType G k ⊕ (triGraph G k).edgeSet) =
      Nat.card (triType G k) + Nat.card (triGraph G k).edgeSet := Nat.card_sum
  exact ⟨edge_step (triGraph G k),e⟩

theorem all_reciprocal (con : G.Connected) (nn : Nontrivial V) (k : ℕ) :
    kemenyVal (triGraph G (k+1)) = 2 * kemenyVal (triGraph G k) +
      edgeCardVal (triGraph G k) - (Nat.card (triType G k):ℝ)/3 := by
  exact (step_precise (triGraph G k) (triGraphDecRel G (k+1))
    (triTypeFintype G (k+1)) (triTypeDecEq G (k+1)) (all_positive G con nn k)).2.2

theorem sizes (k : ℕ) :
    (edgeCardVal (triGraph G k) : ℝ) = 3^k*edgeCardVal G ∧
    (Nat.card (triType G k) : ℝ) =
      (Nat.card V : ℝ) + (3^k-1)/2*edgeCardVal G := by
  induction k with
  | zero =>
    change (edgeCardVal G : ℝ) = _ ∧ (Nat.card V : ℝ) = _
    simp
  | succ k ih =>
    obtain ⟨e,v⟩ := count_size G k
    rw [e,v,Nat.cast_mul,Nat.cast_add,ih.1,ih.2,pow_succ]
    norm_num
    constructor <;> ring

-- Lemmas 3.1 and 3.2, including the multiplicity at 3/2.
theorem prove_claim_1 : Audit.A3036.claim_1 := by
  intro V f d G dg con nn k a has ne one
  have e := layer_count G con nn k a ne
  rw [ite_eq_right one,zero_add] at e
  refine ⟨⟨(has_iff _ _).mpr (e ▸ (has_iff _ _).mp has),e⟩,?_⟩
  have z : specMult (triGraph G k) 3 = 0 := by
    have no := no_three (triGraph G k) (all_positive G con nn k)
    rw [has_iff] at no
    omega
  rw [layer_count G con nn k (3/2) (by norm_num),ite_eq_left rfl,
    show (2:ℝ)*(3/2) = 3 by norm_num,z,add_zero]

theorem prove_claim_2 : Audit.A3036.claim_2 := by
  intro V f d G dg con nn k a has ne
  have no : a ≠ 3 := by
    intro eq
    rw [eq] at has
    exact no_three (triGraph G k) (all_positive G con nn k) has
  have e := layer_count G con nn k (a/2) (fun t => ne (by linarith))
  rw [ite_eq_right (show a/2 ≠ 3/2 by intro b; exact no (by linarith)),zero_add,
    show 2*(a/2) = a by ring] at e
  exact ⟨(has_iff _ _).mpr (e.symm ▸ (has_iff _ _).mp has),e⟩

-- Theorem 4.1. Sum reciprocal eigenvalues in the exact multiset identity.
theorem prove_claim_4 : Audit.A3036.claim_4 := by
  intro V f d G dg con nn
  have recurrence (k : ℕ) : kfStarVal (triGraph G (k+1)) =
      6 * kfStarVal (triGraph G k) - 2 * (3^k : ℝ) * (Nat.card V : ℝ) * (edgeCardVal G : ℝ) +
      (5 * (3^(2*k) : ℝ) + (3^k : ℝ)) * (edgeCardVal G : ℝ)^2 := by
    obtain ⟨e,v⟩ := sizes G k
    rw [kfStarVal,kfStarVal,all_reciprocal G con nn,sizes G (k+1) |>.1,e,v,
      pow_succ,show (3:ℝ)^(2*k) = (3^k)^2 by rw [Nat.mul_comm,pow_mul]]
    ring
  exact ⟨recurrence,prove_claim_7 (fun k => kfStarVal (triGraph G k))
    (Nat.card V) (edgeCardVal G) recurrence⟩

open SimpleGraph
open scoped Classical
variable {β : Type*} {R S : SimpleGraph β}

abbrev Tr (R : SimpleGraph β) := {T : SimpleGraph β // T ≤ R ∧ T.IsTree}
abbrev TV (R : SimpleGraph β) := β ⊕ R.edgeSet

def Legal (S : SimpleGraph β) (e : R.edgeSet) (c : Option β) : Prop :=
  match c with
  | none => e.val ∈ S.edgeSet
  | some i => i ∈ e.val

def Spoke (e : R.edgeSet) (c : Option β) (i : β) := i ∈ e.val ∧ (c = none ∨ c = some i)

def assembledRel (S : SimpleGraph β) (f : R.edgeSet → Option β) : TV R → TV R → Prop
  | .inl i, .inl j => S.Adj i j ∧ ∀ e, e.val = s(i,j) → f e ≠ none
  | .inl i, .inr e => Spoke e (f e) i
  | .inr e, .inl i => Spoke e (f e) i
  | .inr _, .inr _ => False

def assembled (S : SimpleGraph β) (f : R.edgeSet → Option β) : SimpleGraph (TV R) where
  Adj := assembledRel S f
  symm := ⟨by
    rintro (i|e) (j|d) h
    · exact ⟨h.1.symm,fun a t => h.2 a (t.trans (Sym2.eq_swap))⟩
    · exact h
    · exact h
    exact h⟩
  loopless := ⟨by
    rintro (i|e) h
    · exact S.irrefl h.1
    exact h⟩

def contracted (R : SimpleGraph β) (J : SimpleGraph (TV R)) : SimpleGraph β where
  Adj i j := R.Adj i j ∧ (J.Adj (.inl i) (.inl j) ∨
    ∃ e, J.Adj (.inl i) (.inr e) ∧ J.Adj (.inl j) (.inr e))
  symm := ⟨by
    rintro i j ⟨a,h|⟨e,x,y⟩⟩
    · exact ⟨a.symm,Or.inl h.symm⟩
    exact ⟨a.symm,Or.inr ⟨e,y,x⟩⟩⟩
  loopless := ⟨by rintro i ⟨a,_⟩; exact R.irrefl a⟩

theorem refines {S : SimpleGraph β} (sub : S ≤ R) (f : R.edgeSet → Option β) :
    assembled S f ≤ oneStep R := by
  rintro (i|e) (j|d) h
  · exact sub h.1
  · exact h.1
  · exact h.1
  exact h

theorem walk_map_reachable {B C : Type*} {H : SimpleGraph B} {J : SimpleGraph C}
    (f : B → C) (step : ∀ i j, H.Adj i j → J.Reachable (f i) (f j))
    {i j} (h : H.Reachable i j) : J.Reachable (f i) (f j) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons a _ ih => exact (step _ _ a).trans ih

theorem edge_ends (e : R.edgeSet) :
    ∃ a b, e.val = s(a,b) ∧ R.Adj a b := by
  have t : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq _
  exact ⟨_,_,t.symm,(R.mem_edgeSet).mp (t.symm ▸ e.property)⟩

theorem incident_link (f : R.edgeSet → Option β) (i j : β) (h : S.Adj i j) :
    (assembled S f).Reachable (.inl i) (.inl j) := by
  by_cases a : ∀ e : R.edgeSet, e.val = s(i,j) → f e ≠ none
  · exact SimpleGraph.Adj.reachable (show (assembled S f).Adj (.inl i) (.inl j) from ⟨h,a⟩)
  push Not at a
  obtain ⟨e,ed,t⟩ := a
  have u : (assembled S f).Adj (.inl i) (.inr e) := ⟨by rw [ed]; simp,Or.inl t⟩
  have v : (assembled S f).Adj (.inl j) (.inr e) := ⟨by rw [ed]; simp,Or.inl t⟩
  exact u.reachable.trans v.symm.reachable

theorem has_spoke (f : R.edgeSet → Option β) (good : ∀ e, Legal S e (f e)) (e : R.edgeSet) :
    ∃ i, (assembled S f).Adj (.inl i) (.inr e) := by
  cases h : f e with
  | none =>
    obtain ⟨a,b,eq,_⟩ := edge_ends e
    exact ⟨a,by rw [assembled]; exact ⟨by rw [eq]; simp,Or.inl h⟩⟩
  | some i =>
    have p := good e
    rw [h] at p
    exact ⟨i,p,Or.inr h⟩

theorem lift_connected (con : S.Connected)
    (f : R.edgeSet → Option β) (good : ∀ e, Legal S e (f e)) : (assembled S f).Connected := by
  have old (i j) : (assembled S f).Reachable (.inl i) (.inl j) :=
    walk_map_reachable Sum.inl (incident_link f) (con i j)
  have a (i : TV R) : ∃ v, (assembled S f).Reachable i (.inl v) := by
    cases i with
    | inl v => exact ⟨v,SimpleGraph.Reachable.rfl⟩
    | inr e =>
      obtain ⟨v,p⟩ := has_spoke f good e
      exact ⟨v,p.symm.reachable⟩
  have : Nonempty (TV R) := ⟨.inl con.nonempty.some⟩
  refine ⟨?_⟩
  intro i j
  obtain ⟨v,hv⟩ := a i
  obtain ⟨w,hw⟩ := a j
  exact (hv.trans (old v w)).trans hw.symm

variable {J : SimpleGraph (TV R)}

theorem gets_old_neighbor [Nonempty β] (le : J ≤ oneStep R) (con : J.Connected) (e : R.edgeSet) :
    ∃ i, J.Adj (.inl i) (.inr e) := by
  obtain ⟨v⟩ := ‹Nonempty β›
  obtain ⟨p⟩ := con (.inr e) (.inl v)
  have a := p.adj_snd (by intro h; cases h)
  cases h : p.snd with
  | inl i => exact ⟨i,(h ▸ a).symm⟩
  | inr d =>
    have b : J.Adj (.inr e) (.inr d) := h ▸ a
    exact False.elim (le b)

theorem squeeze_connected [Nonempty β] (le : J ≤ oneStep R) (con : J.Connected) :
    (contracted R J).Connected := by
  choose point hp using gets_old_neighbor le con
  let f : TV R → β := Sum.elim id point
  have step (i : β) (e : R.edgeSet) (t : J.Adj (.inl i) (.inr e)) :
      (contracted R J).Reachable i (point e) := by
    by_cases h : i = point e
    · rw [h]
    have p := (Sym2.mem_and_mem_iff (z := e.val) h).mp ⟨le t,le (hp e)⟩
    have r : R.Adj i (point e) := R.mem_edgeSet.mp (p ▸ e.property)
    have q : (contracted R J).Adj i (point e) := ⟨r,Or.inr ⟨e,t,hp e⟩⟩
    exact q.reachable
  have edges : ∀ u v, J.Adj u v → (contracted R J).Reachable (f u) (f v) := by
    rintro (a|a) (b|b) h
    · have s : (contracted R J).Adj a b := ⟨le h,Or.inl h⟩
      exact s.reachable
    · exact step _ _ h
    · exact (step _ _ h.symm).symm
    exact False.elim (le h)
  exact ⟨fun i j => walk_map_reachable f edges (con (.inl i) (.inl j))⟩

theorem retained_or_both (le : J ≤ oneStep R) (sub : S ≤ contracted R J)
    (e : R.edgeSet) (hl : e.val ∈ S.edgeSet)
    (no : e.val ∉ (J.comap Sum.inl).edgeSet) (i : β) (hi : i ∈ e.val) :
    J.Adj (.inl i) (.inr e) := by
  obtain ⟨a,b,q,r⟩ := edge_ends e
  rw [q,S.mem_edgeSet] at hl
  rw [q,SimpleGraph.mem_edgeSet] at no
  rw [q,Sym2.mem_iff] at hi
  rcases (sub hl).2 with h|⟨u,v,w⟩
  · exact (no h).elim
  have t : u.val = s(a,b) := (Sym2.mem_and_mem_iff r.ne).mp ⟨le v,le w⟩
  have h : u = e := Subtype.ext (t.trans q.symm)
  subst u
  rcases hi with rfl|rfl
  · exact v
  exact w

theorem contains_lift [Nonempty β] (le : J ≤ oneStep R) (con : J.Connected)
    (sub : S ≤ contracted R J) :
    ∃ f : R.edgeSet → Option β, (∀ e, Legal S e (f e)) ∧ assembled S f ≤ J := by
  choose point hp using gets_old_neighbor le con
  let f : R.edgeSet → Option β := fun e =>
    if e.val ∈ S.edgeSet ∧ e.val ∉ (J.comap Sum.inl).edgeSet then none else some (point e)
  have cross (i : β) (e : R.edgeSet) (s : Spoke e (f e) i) : J.Adj (.inl i) (.inr e) := by
    unfold f at s
    split at s
    · next h => exact retained_or_both le sub e h.1 h.2 i s.1
    have p : point e = i := by simpa using s.2
    rw [← p]; exact hp e
  refine ⟨f,?_,?_⟩
  · intro e
    unfold f
    split
    · next h => exact h.1
    exact le (hp e)
  rintro (i|i) (j|j) h
  · have ed : R.Adj i j := (sub h.1).1
    let e : R.edgeSet := ⟨s(i,j),ed⟩
    by_contra bad
    apply h.2 e rfl
    exact ite_eq_left ⟨h.1,bad⟩
  · exact cross _ _ h
  · exact (cross _ _ h).symm
  exact False.elim h

theorem squeeze_lift (le : S ≤ R) (f : R.edgeSet → Option β)
    (good : ∀ e, Legal S e (f e)) : contracted R (assembled S f) = S := by
  apply le_antisymm
  · intro i j h
    rcases h.2 with p|⟨e,u,v⟩
    · exact p.1
    have t : e.val = s(i,j) := (Sym2.mem_and_mem_iff h.1.ne).mp ⟨u.1,v.1⟩
    have z : f e = none := by
      rcases u.2 with a|a
      · exact a
      rcases v.2 with b|b
      · exact b
      exact (h.1.ne (Option.some.inj (a.symm.trans b))).elim
    have m := good e
    rw [z] at m
    exact S.mem_edgeSet.mp (t ▸ (show e.val ∈ S.edgeSet from m))
  intro i j h
  refine ⟨le h,?_⟩
  by_cases p : ∀ e : R.edgeSet, e.val = s(i,j) → f e ≠ none
  · exact Or.inl ⟨h,p⟩
  push Not at p
  obtain ⟨e,t,z⟩ := p
  exact Or.inr ⟨e,⟨by rw [t]; simp,Or.inl z⟩,⟨by rw [t]; simp,Or.inl z⟩⟩

theorem squeeze_mono {L : SimpleGraph (TV R)} (le : J ≤ L) :
    contracted R J ≤ contracted R L := by
  rintro i j ⟨h,p|⟨e,u,v⟩⟩
  · exact ⟨h,Or.inl (le p)⟩
  exact ⟨h,Or.inr ⟨e,le u,le v⟩⟩

theorem one_choice {f g : R.edgeSet → Option β}
    (good : ∀ e, Legal S e (f e)) (other : ∀ e, Legal S e (g e))
    (le : assembled S f ≤ assembled S g) : f = g := by
  funext e
  obtain ⟨a,b,q,r⟩ := edge_ends e
  have trans (i : β) : Spoke e (f e) i → Spoke e (g e) i :=
    fun h => le (show (assembled S f).Adj (.inl i) (.inr e) from h)
  cases z : f e with
  | none =>
    have p := (trans a ⟨by rw [q]; simp,Or.inl z⟩).2
    have t := (trans b ⟨by rw [q]; simp,Or.inl z⟩).2
    rcases p with h|h
    · exact h.symm
    rcases t with s|s
    · exact s.symm
    exact (r.ne (Option.some.inj (h.symm.trans s))).elim
  | some i =>
    have m := good e
    rw [z] at m
    rcases (trans i ⟨m,Or.inr z⟩).2 with p|p
    · have t := other e
      rw [p] at t
      have edge : S.Adj a b := S.mem_edgeSet.mp (q ▸ (show e.val ∈ S.edgeSet from t))
      have old : (assembled S f).Adj (.inl a) (.inl b) := by
        refine ⟨edge,?_⟩
        intro e' qe'
        have u : e' = e := Subtype.ext (qe'.trans q.symm)
        rw [u,z]
        exact Option.some_ne_none _
      exact ((le old).2 e q p).elim
    exact p.symm

theorem lift_below [Nonempty β] (sub : J ≤ oneStep R) (con : J.Connected) :
    ∃ S : SimpleGraph β, (S ≤ R ∧ S.IsTree) ∧
      ∃ f : R.edgeSet → Option β, (∀ e, Legal S e (f e)) ∧ assembled S f ≤ J := by
  obtain ⟨S,le,t⟩ := (squeeze_connected sub con).exists_isTree_le
  exact ⟨S,⟨fun _ _ h => (le h).1,t⟩,contains_lift sub con le⟩

theorem lift_injective {U : SimpleGraph β} (s : S ≤ R ∧ S.IsTree)
    (u : U ≤ R ∧ U.IsTree) {f g : R.edgeSet → Option β}
    (good : ∀ e, Legal S e (f e)) (other : ∀ e, Legal U e (g e))
    (le : assembled S f ≤ assembled U g) : S = U ∧ f = g := by
  have e : S ≤ U := by
    have t := squeeze_mono le
    rw [squeeze_lift s.1 _ good,squeeze_lift u.1 _ other] at t
    exact t
  have eq := le_antisymm e ((isTree_iff_minimal_connected.mp u.2).2 s.2.connected e)
  subst U
  exact ⟨rfl,one_choice good other le⟩

theorem lifted_tree [Nonempty β] (s : S ≤ R ∧ S.IsTree) {f : R.edgeSet → Option β}
    (good : ∀ e, Legal S e (f e)) : (assembled S f).IsTree := by
  rw [SimpleGraph.isTree_iff_minimal_connected]
  refine ⟨lift_connected s.2.connected f good,?_⟩
  intro J con le
  obtain ⟨U,u,g,other,k⟩ := lift_below (le.trans (refines s.1 f)) con
  obtain ⟨rfl,rfl⟩ := lift_injective u s other good (k.trans le)
  exact k

abbrev ChoiceAt (S : SimpleGraph β) (e : R.edgeSet) := {c // Legal S e c}
abbrev TreePlan (R : SimpleGraph β) := Σ T : Tr R, ∀ e : R.edgeSet, ChoiceAt T.val e

def realize [Nonempty β] (p : TreePlan R) : Tr (oneStep R) :=
  ⟨assembled p.1.val (fun e => (p.2 e).val),
    refines p.1.property.1 _,lifted_tree p.1.property (fun e => (p.2 e).property)⟩

theorem plan_injective (R : SimpleGraph β) [Nonempty β] :
    Function.Injective (realize (R := R)) := by
  rintro ⟨⟨S,s⟩,f⟩ ⟨⟨U,u⟩,g⟩ eq
  have same : assembled S (fun e => (f e).val) = assembled U (fun e => (g e).val) :=
    congrArg Subtype.val eq
  obtain ⟨t,v⟩ := lift_injective s u (fun e => (f e).property) (fun e => (g e).property) same.le
  subst U
  have e : f = g := funext (fun i => Subtype.ext (congrFun v i))
  subst g
  rfl

theorem plan_surjective (R : SimpleGraph β) [Nonempty β] :
    Function.Surjective (realize (R := R)) := by
  rintro ⟨J,le,tree⟩
  obtain ⟨S,s,f,good,sub⟩ := lift_below le tree.connected
  refine ⟨⟨⟨S,s⟩,fun e => ⟨f e,good e⟩⟩,Subtype.ext ?_⟩
  exact le_antisymm sub ((SimpleGraph.isTree_iff_minimal_connected.mp tree).2
    (lift_connected s.2.connected f good) sub)

theorem choice_count [Fintype β] [DecidableEq β] (S : SimpleGraph β) (e : R.edgeSet) :
    Nat.card (ChoiceAt S e) = if e.val ∈ S.edgeSet then 3 else 2 := by
  let : Fintype (ChoiceAt S e) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_option]
  have size : (∑ i : β, if Legal S e (some i) then 1 else 0) = 2 := by
    have p : (Finset.univ.filter (fun i => Legal S e (some i))) = e.val.toFinset := by
      ext i
      rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),Sym2.mem_toFinset]
      rfl
    rw [← Finset.card_filter,p]
    exact Sym2.card_toFinset_of_not_isDiag _ (R.not_isDiag_of_mem_edgeSet e.property)
  rw [size]
  by_cases h : e.val ∈ S.edgeSet <;> simp [Legal,h]

theorem edge_count_on [Fintype β] [DecidableRel R.Adj] (S : Tr R) :
    (Finset.univ.filter fun e : R.edgeSet => e.val ∈ S.val.edgeSet).card + 1 = Nat.card β := by
  let : Fintype S.val.edgeSet := Fintype.ofFinite _
  let p := fun e : R.edgeSet => e.val ∈ S.val.edgeSet
  have q : (Finset.univ.filter p).card = Fintype.card S.val.edgeSet := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun i m => (⟨i.val,(Finset.mem_filter.mp m).2⟩ : S.val.edgeSet))
    · simp
    · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun v : S.val.edgeSet => v.val) h)
    intro e _
    let u : R.edgeSet := ⟨e.val,SimpleGraph.edgeSet_mono S.property.1 e.property⟩
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.property⟩,rfl⟩
  change (Finset.univ.filter p).card + 1 = _
  rw [q,← Nat.card_eq_fintype_card]
  exact S.property.2.ncard_edgeSet_add_one

theorem plan_weight [Fintype β] [DecidableEq β] [DecidableRel R.Adj] (S : Tr R) :
    (Nat.card (∀ e : R.edgeSet, ChoiceAt S.val e) : ℚ) =
      3^(Nat.card β-1) * (2:ℚ)^((edgeCardVal R : ℤ) - Nat.card β + 1) := by
  let p := fun e : R.edgeSet => e.val ∈ S.val.edgeSet
  let a := (Finset.univ.filter p).card
  let b := (Finset.univ.filter (fun e => ¬p e)).card
  have on : a + 1 = Nat.card β := edge_count_on S
  have all : a+b = edgeCardVal R := by
    change (Finset.univ.filter p).card + (Finset.univ.filter (fun e => ¬p e)).card = _
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  have e1 : Nat.card β - 1 = a := by omega
  have e2 : (edgeCardVal R : ℤ) - Nat.card β + 1 = (b:ℤ) := by omega
  rw [Nat.card_pi,e1,e2,zpow_natCast]
  simp_rw [choice_count S.val]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  norm_num
  rfl

-- The three ways to link the old endpoints, or the two ways to attach
-- the new vertex as a leaf, count all spanning trees without overlap.
theorem tree_step (R : SimpleGraph β) [Fintype β] [DecidableEq β] [DecidableRel R.Adj]
    [Nonempty β] :
    (treeCount (oneStep R) : ℚ) =
      3^(Nat.card β-1) * (2:ℚ)^((edgeCardVal R : ℤ) - Nat.card β + 1) * treeCount R := by
  let e : TreePlan R ≃ Tr (oneStep R) :=
    Equiv.ofBijective realize ⟨plan_injective R,plan_surjective R⟩
  let : Fintype (Tr R) := Fintype.ofFinite _
  change (Nat.card (Tr (oneStep R)) : ℚ) = _ * (Nat.card (Tr R) : ℚ)
  rw [← Nat.card_congr e,TreePlan,Nat.card_sigma,Nat.cast_sum]
  simp_rw [plan_weight]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card (α := Tr R),mul_comm]

theorem tree_total (R : SimpleGraph β) [Fintype β] [DecidableEq β] [DecidableRel R.Adj]
    (nonempty : Nonempty β) (k : ℕ) :
    (treeCount (triGraph R k) : ℚ) =
      (3:ℚ)^((∑ i ∈ Finset.range k, Nat.card (triType R i))-k) *
      (2:ℚ)^((∑ i ∈ Finset.range k, (Nat.card (triType R i):ℤ)) -
        (k:ℤ)*(2*(Nat.card β:ℤ) - edgeCardVal R - 1)) * treeCount R := by
  have nz (j : ℕ) : 1 ≤ Nat.card (triType R j) := by
    induction j with
    | zero =>
      change 1 ≤ Nat.card β
      exact Nat.card_pos
    | succ j ih => rw [(count_size R j).2]; omega
  have sum (j : ℕ) : j ≤ ∑ i ∈ Finset.range j, Nat.card (triType R i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have := nz j
      omega
  have drift (j : ℕ) : (edgeCardVal (triGraph R j):ℤ) - 2*Nat.card (triType R j) =
      (edgeCardVal R:ℤ) - 2*Nat.card β := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [(count_size R j).1,(count_size R j).2]
      push_cast
      linarith
  induction k with
  | zero =>
    change (treeCount R : ℚ) = _
    simp
  | succ k ih =>
    have : Nonempty (triType R k) := Nat.card_pos_iff.mp (nz k) |>.1
    have a : (∑ i ∈ Finset.range k, Nat.card (triType R i)) +
        Nat.card (triType R k) - (k+1) =
        (Nat.card (triType R k)-1) + ((∑ i ∈ Finset.range k, Nat.card (triType R i))-k) := by
      have := nz k
      have := sum k
      omega
    have b : (∑ i ∈ Finset.range k, (Nat.card (triType R i):ℤ)) + Nat.card (triType R k) -
        ((k+1:ℕ):ℤ)*(2*(Nat.card β:ℤ) - edgeCardVal R - 1) =
        ((edgeCardVal (triGraph R k):ℤ) - Nat.card (triType R k) + 1) +
        ((∑ i ∈ Finset.range k, (Nat.card (triType R i):ℤ)) -
          (k:ℤ)*(2*(Nat.card β:ℤ) - edgeCardVal R - 1)) := by
      push_cast
      linarith [drift k]
    have e : treeCount (triGraph R (k+1)) = treeCount (oneStep (triGraph R k)) := rfl
    rw [e,tree_step,ih,Finset.sum_range_succ,Finset.sum_range_succ,a,b,
      pow_add]
    conv_rhs => rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    ring

-- Theorem 4.3. The one-step count telescopes because E_i - 2N_i is constant.
theorem prove_claim_6 : Audit.A3036.claim_6 := by
  intro β f d R dr con _ k
  exact tree_total R con.nonempty (k+1)

end Sub.S7965
