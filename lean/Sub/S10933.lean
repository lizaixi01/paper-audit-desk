import Mathlib
import Audit.A9039

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10933

open Audit.A9039 Finset

theorem smallL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ 1 ↔ IsEmptyGraph G ∨ IsSingleEdge G := by
  have mem (i j) : s(i,j) ∈ G.edgeFinset ↔ G.Adj i j :=
    SimpleGraph.mem_edgeFinset.trans (G.mem_edgeSet)
  constructor
  · intro small
    by_cases empty : IsEmptyGraph G
    · exact Or.inl empty
    unfold IsEmptyGraph at empty
    push Not at empty
    obtain ⟨i,j,e⟩ := empty
    refine Or.inr ⟨i,j,e.ne,?_⟩
    intro a b
    rw [← mem,← Sym2.eq_iff]
    exact ⟨fun g => card_le_one.mp small _ g _ ((mem _ _).mpr e),
      fun g => g.symm ▸ ((mem _ _).mpr e)⟩
  rintro (emp|⟨i,j,_,edges⟩)
  · have eq : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ i j => simp only [mem,emp i j,notMem_empty]
    simp [eq]
  have eq : G.edgeFinset = {s(i,j)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => rw [mem,mem_singleton,Sym2.eq_iff,edges]
  simp [eq]

theorem graphMomL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let A := G.lapMatrix ℝ
    A.trace = 2*m ∧ (A*A).trace ≤ 2*m+2*m^2 ∧
    ((A*A).trace = 4*m ↔ IsMatchingGraph G) := by
  intro m A
  have deg : (∑ i, (G.degree i:ℝ)) = 2*m := by
    rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
  have diag (i) : A i i = (G.degree i:ℝ) := by
    simp [A,SimpleGraph.lapMatrix,SimpleGraph.degMatrix]
  have pair (i j) : A i j * A j i = (if G.Adj i j then (1:ℝ) else 0)
      + if i=j then (G.degree i:ℝ)^2 else 0 := by
    rw [show A j i = A i j from (G.isSymm_lapMatrix ℝ).apply i j]
    by_cases eq : i = j
    · subst j; simp [diag, sq]
    by_cases adj : G.Adj i j <;>
      simp [A,SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix_apply,eq,adj]
  have quad (i) : (A*A) i i = (G.degree i:ℝ) + (G.degree i:ℝ)^2 := by
    rw [Matrix.mul_apply]
    simp_rw [pair]
    rw [sum_add_distrib,← G.degree_eq_sum_if_adj,Fintype.sum_ite_eq]
  have moment : (A*A).trace = 2*m + ∑ i, (G.degree i:ℝ)^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,quad,sum_add_distrib,deg]
  have low (i : Fin n) (_ : i ∈ univ) : (G.degree i:ℝ) ≤ (G.degree i:ℝ)^2 := by
    by_cases h : G.degree i = 0
    · simp [h]
    have le : (1:ℝ) ≤ G.degree i := by exact_mod_cast (show 1 ≤ G.degree i by omega)
    nlinarith
  refine ⟨?_,?_,?_⟩
  · simpa only [Matrix.trace,Matrix.diag_apply,diag] using deg
  · have high : (∑ i, (G.degree i:ℝ)^2) ≤ ∑ i, m * (G.degree i:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have le : (G.degree i:ℝ) ≤ m := by unfold m; exact_mod_cast G.degree_le_card_edgeFinset i
      rw [sq]
      exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)
    rw [←mul_sum,deg] at high
    linarith
  constructor
  · intro eq i
    have total : (∑ j, (G.degree j:ℝ)) = ∑ j, (G.degree j:ℝ)^2 := by linarith
    have same := (sum_eq_sum_iff_of_le low).mp total i (mem_univ i)
    have maxd : (G.degree i:ℝ) ≤ 1 := by nlinarith
    exact_mod_cast maxd
  intro matchG
  have eq (i) : (G.degree i:ℝ)^2 = G.degree i := by
    have : G.degree i = 0 ∨ G.degree i = 1 := by have := matchG i; omega
    rcases this with e|e <;> simp [e]
  simp only [moment,eq,deg]
  ring

theorem rankEdgeL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).rank ≤ G.edgeFinset.card := by
  -- An arbitrary orientation identifies one difference coordinate per edge.
  have rep (a : Sym2 (Fin n)) : ∃ u v, a = s(u,v) :=
    Sym2.inductionOn a (fun u v => ⟨u,v,rfl⟩)
  choose u v h using rep
  let D : (Fin n → ℝ) →ₗ[ℝ] (↥G.edgeFinset → ℝ) :=
    { toFun := fun x e => x (u e.val) - x (v e.val)
      map_add' := by
        intro x y; funext e
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro a x; funext e
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub] }
  let L := (G.lapMatrix ℝ).toLin'
  have sub : D.ker ≤ L.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker,Matrix.toLin'_apply,G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro i j e
    let b : ↥G.edgeFinset := ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr e⟩
    have eq : x (u s(i,j)) = x (v s(i,j)) := sub_eq_zero.mp (congrFun hx b)
    rcases Sym2.eq_iff.mp (h s(i,j)) with p|p
    · exact (congrArg x p.1).trans (eq.trans (congrArg x p.2.symm))
    exact (congrArg x p.1).trans (eq.symm.trans (congrArg x p.2.symm))
  have cmp := Submodule.finrank_mono sub
  have ub := D.range.finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at ub
  have d := D.finrank_range_add_finrank_ker
  have l := L.finrank_range_add_finrank_ker
  change Module.finrank ℝ L.range ≤ _
  omega


open Audit.A9039 Finset

-- The definition omits the last ordered eigenvalue. For a nonempty
-- graph the Laplacian kills the constants, so that term contributes zero.
theorem dropLastL {n m : ℕ} (same : n = m) (f : Fin m → ℝ)
    (ord : Antitone f) (zero : 0 < n → ∃ i, f i = 0) :
    (∑ i : Fin (n-1), Real.sqrt (f (Fin.castLE (by omega) i))) =
    ∑ i, Real.sqrt (f i) := by
  subst m
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨i,eq⟩ := zero (Nat.succ_pos _)
    have neg : f (Fin.last n) ≤ 0 := (ord (Fin.le_last i)).trans_eq eq
    rw [Fin.sum_univ_castSucc (fun j => Real.sqrt (f j)),Real.sqrt_eq_zero_of_nonpos neg,add_zero]
    rfl

theorem sqTraceL {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    ∑ i, (h.eigenvalues i)^2 = (A*A).trace := by
  conv_rhs =>
    rw [h.spectral_theorem,← map_mul,Matrix.diagonal_mul_diagonal,Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm,← mul_assoc,Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [pow_two]

theorem graphSpecL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let A := G.lapMatrix ℝ
    ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i) ∧ LEL G = ∑ i, Real.sqrt (f i) ∧
      (∑ i, f i) = A.trace ∧ (∑ i, (f i)^2) = (A*A).trace ∧
      (Finset.univ.filter (fun i => f i ≠ 0)).card = A.rank := by
  let h := G.isHermitian_lapMatrix ℝ
  dsimp only
  refine ⟨h.eigenvalues,(G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg,?_,?_,sqTraceL h,?_⟩
  · let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have zero (hn : 0 < n) : ∃ i, h.eigenvalues₀ i = 0 := by
      let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      have prod : (∏ i, h.eigenvalues i) = 0 := by
        exact h.det_eq_prod_eigenvalues.symm.trans (G.det_lapMatrix_eq_zero ℝ)
      obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp prod
      exact ⟨e i,hi⟩
    exact (dropLastL (Fintype.card_fin n).symm h.eigenvalues₀ h.eigenvalues₀_antitone zero).trans
      (e.sum_comp (fun i => Real.sqrt (h.eigenvalues₀ i))).symm
  · exact h.trace_eq_sum_eigenvalues.symm
  rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]

open Finset

theorem lowL {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : (∑ i, f i) = 2*m) (le : (∑ i, (f i)^2) ≤ 2*m + 2*m^2) :
    Real.sqrt (2*m) ≤ ∑ i, Real.sqrt (f i) ∧
      ((∑ i, Real.sqrt (f i)) = Real.sqrt (2*m) → m ≤ 1) := by
  let y (i : Fin n) := Real.sqrt (f i)
  let E := ∑ i, y i
  have yn (i) : 0 ≤ y i := Real.sqrt_nonneg _
  have yy (i) : y i * y i = f i := Real.mul_self_sqrt (hf i)
  have ep : 0 ≤ E := sum_nonneg (fun i _ => yn i)
  have low (i : Fin n) (hi : i ∈ univ) : f i ≤ E * y i := by
    rw [←yy i]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := y) (fun j _ => yn j) hi) (yn i)
  have total : ∑ i, E * y i = E^2 := by rw [←mul_sum,sq]
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨ep,ht.symm.le.trans ((sum_le_sum low).trans total.le)⟩
  intro equal
  have me : 0 ≤ 2*m := ht ▸ (sum_nonneg (fun i _ => hf i))
  have esq : E^2 = 2*m := (congrArg (fun r : ℝ => r^2) equal).trans (Real.sq_sqrt me)
  have bound (i) : (f i)^2 = (2*m) * f i := by
    have eq := (sum_eq_sum_iff_of_le low).mp (ht.trans (total.trans esq).symm) i (mem_univ i)
    calc
      _ = (E * y i)^2 := by rw [←eq]
      _ = _ := by rw [mul_pow,esq,sq,yy]
  simp_rw [bound] at le
  rw [←mul_sum,ht] at le
  nlinarith [sq_nonneg (m-1)]


open Finset

-- Completing squares on the nonzero support gives the upper bound.
-- Either equality forces every nonzero eigenvalue to equal two.
theorem highL {n : ℕ} (f : Fin n → ℝ) (m : ℝ)
    (hf : ∀ i, 0 ≤ f i) (ht : (∑ i, f i) = 2*m)
    (r : ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℝ) ≤ m) :
    (∑ i, Real.sqrt (f i)) ≤ Real.sqrt 2 * m ∧
    ((∑ i, Real.sqrt (f i)) = Real.sqrt 2 * m ↔ (∑ i, (f i)^2) = 4*m) := by
  let S := univ.filter (fun i => f i ≠ 0)
  change (S.card:ℝ) ≤ m at r
  have trim (g : ℝ → ℝ) (hz : g 0 = 0) :
      (∑ i ∈ S, g (f i)) = ∑ i, g (f i) := by
    apply sum_subset (subset_univ _)
    intro i hi he
    have z : f i = 0 := by by_contra ne; exact he (mem_filter.mpr ⟨hi,ne⟩)
    rw [z,hz]
  have mass : ∑ i ∈ S, f i = 2*m := (trim (fun t => t) rfl).trans ht
  rw [← trim Real.sqrt Real.sqrt_zero,← trim (fun t => t^2) (by norm_num)]
  have root : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have pos : 0 < Real.sqrt 2 := by positivity
  have sum1 : (∑ i ∈ S, (Real.sqrt (f i) - Real.sqrt 2)^2) =
      2*m - 2 * Real.sqrt 2 * (∑ i ∈ S, Real.sqrt (f i)) + S.card * (2:ℝ) := by
    have one (i) : (Real.sqrt (f i) - Real.sqrt 2)^2 =
        f i - 2 * Real.sqrt 2 * Real.sqrt (f i) + 2 := by
      nlinarith [Real.sq_sqrt (hf i)]
    simp only [one,sum_add_distrib,sum_sub_distrib,← mul_sum,mass,sum_const,nsmul_eq_mul]
  have nn : 0 ≤ ∑ i ∈ S, (Real.sqrt (f i) - Real.sqrt 2)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have id : Real.sqrt 2 * (Real.sqrt 2 * m) = 2*m := by rw [←mul_assoc,←pow_two,root]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [sum1,nn,r,id]
  constructor
  · intro eq
    have zero : (∑ i ∈ S, (Real.sqrt (f i) - Real.sqrt 2)^2) = 0 := by
      rw [eq] at sum1
      linarith only [sum1,nn,r,id]
    have each := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero
    calc
      _ = ∑ i ∈ S, 2 * f i := by
        refine sum_congr rfl fun i hi => ?_
        have ri : Real.sqrt (f i) = Real.sqrt 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (each i hi))
        have e := Real.sq_sqrt (hf i)
        rw [ri,root] at e
        rw [←e];norm_num
      _ = _ := by rw [←mul_sum,mass]; ring
  intro eq
  have sum2 : (∑ i ∈ S, (f i - 2)^2) = 4*m - 4*(2*m) + S.card*(4:ℝ) := by
    have one (i) : (f i - 2)^2 = f i^2 - 4*f i + 4 := by ring
    simp only [one,sum_add_distrib,sum_sub_distrib,←mul_sum,eq,mass,sum_const,nsmul_eq_mul]
  have nz : 0 ≤ ∑ i ∈ S, (f i - 2)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have zero : (∑ i ∈ S, (f i - 2)^2) = 0 := by linarith only [sum2,nz,r]
  have size : (S.card:ℝ) = m := by linarith only [sum2,zero]
  have each := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero
  calc
    _ = ∑ _i ∈ S, Real.sqrt 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (each i hi))]
    _ = _ := by rw [sum_const,nsmul_eq_mul,size,mul_comm]


open Audit.A9039 Finset

-- [REPAIR] SAFE_GENERALIZATION L76-L78,L264-L271: we include disconnected finite simple graphs as well. The equality cases expressly include isolated vertices and disjoint edges. At n=0 the empty sums are zero.
theorem prove_claim_1 : Audit.A9039.claim_1 := by
  intro n G _ m
  obtain ⟨f,hf,eq,ht,hq,hr⟩ := graphSpecL G
  obtain ⟨t,q,mat⟩ := graphMomL G
  have mass : (∑ i, f i) = 2*m := ht.trans t
  have r : ((univ.filter (fun i => f i ≠ 0)).card : ℝ) ≤ m := by
    rw [hr]
    unfold m
    exact_mod_cast rankEdgeL G
  obtain ⟨lo,low⟩ := lowL f m hf mass (hq.trans_le q)
  obtain ⟨hi,high⟩ := highL f m hf mass r
  rw [eq]
  refine ⟨lo,hi,?_,high.trans ?_⟩
  · rw [← smallL]
    constructor
    · intro h
      have mm := low h
      unfold m at mm
      exact_mod_cast mm
    intro h
    refine le_antisymm (hi.trans ?_) lo
    have casesM : m = 0 ∨ m = 1 := by
      rcases (show G.edgeFinset.card = 0 ∨ G.edgeFinset.card = 1 from by omega) with h|h <;> simp [m,h]
    rcases casesM with h|h <;> simp [h]
  · rw [hq]
    exact mat

end Sub.S10933
