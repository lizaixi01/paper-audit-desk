import Mathlib
import Audit.A3591

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11334

open Audit.A3591 Matrix Finset

/- A pair of distinct edges has at most one common endpoint. Thus the
   absolute value in the signed line graph can be taken term by term.
   The diagonal removes two incidences from each column total. -/
lemma lineDegree {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} {k : ℝ} (h : sgInc A H) (d : sgRegular A k) :
    sgRegular (sgLine H) (2*k-2) := by
  classical
  have row (i : V) : ∑ f, |H i f| = k := by
    have eq := congrArg (fun M : SgM V => M i i) (prove_claim_43 V E A H h)
    simp only [Matrix.mul_apply, transpose_apply, sgL, sgD, Matrix.sub_apply,
      diagonal_apply_eq, h.1.1, sub_zero, d i] at eq
    simp_rw [fun e => (sgAbs (h.2.1 i e)).1] at eq
    exact eq
  have unit (i : V) (e : E) (nz : H i e ≠ 0) : |H i e| = 1 := by
    rcases h.2.1 i e with a|a|a
    · exact (nz a).elim
    · simp [a]
    · simp [a]
  intro e
  have pair (f : E) : |sgLine H e f| =
      (∑ i, |H i e| * |H i f|) - (if e=f then 2 else 0) := by
    by_cases ef : e = f
    · subst f
      simp only [sgLine, of_apply, ite_true, abs_zero]
      simp_rw [fun i => (sgAbs (h.2.1 i e)).2, h.2.2.1, sub_self]
    simp only [sgLine, of_apply, ite_eq_right ef, abs_neg, sub_zero]
    by_cases hv : ∃ i, H i e * H i f ≠ 0
    · obtain ⟨i, hi⟩ := hv
      have rest (j : V) (ji : j ≠ i) : H j e * H j f = 0 := by
        by_contra hj
        obtain ⟨ie,ife⟩ := mul_ne_zero_iff.mp hi
        obtain ⟨je,jf⟩ := mul_ne_zero_iff.mp hj
        have bound : (∑ t ∈ ({e,f} : Finset E), |H i t| * |H j t|) ≤
            ∑ t, |H i t| * |H j t| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => by positivity)
        rw [(h.2.2.2 i j ji.symm).1, sum_pair ef, unit i e ie, unit j e je,
          unit i f ife, unit j f jf] at bound
        rcases h.1.2.2 i j with a|a|a <;> norm_num [a] at bound
      rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => rest j hj), abs_mul]
      symm
      exact sum_eq_single_of_mem i (mem_univ _) fun j _ hj => by rw [← abs_mul, rest j hj, abs_zero]
    · push Not at hv
      simp_rw [← abs_mul, hv, abs_zero, sum_const_zero, abs_zero]
  unfold sgDeg
  simp_rw [pair]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, h.2.2.1]
  simp



open Audit.A3591 Finset SimpleGraph
open scoped Classical Matrix

-- The support graph forgets the signs and retains exactly the nonzero entries.
def forestGraph {V : Type} {A : SgM V} (h : sgGraph A) : SimpleGraph V where
  Adj i j := A i j ≠ 0
  symm := ⟨fun i j hij => by rw [h.2.1]; exact hij⟩
  loopless := ⟨fun i hii => hii (h.1 i)⟩

lemma forestAcyclic {V : Type} {A : SgM V} {G : SimpleGraph V}
    (h : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgAcyclic A ↔ G.IsAcyclic := by
  constructor
  · intro ha x p hp
    apply ha p.length p.getVert
    refine ⟨hp.three_le_length, by rw [p.getVert_length, p.getVert_zero], ?_,
      fun i hi => (h _ _).mp (p.adj_getVert_succ hi)⟩
    exact hp.getVert_injOn'.mono (fun i hi => Nat.le_sub_one_of_lt hi)
  · intro ha n v hc
    obtain ⟨hn, hend, hinj, hedges⟩ := hc
    have key {i j : Fin n} (he : (j - i).val = 1) : G.Adj (v i) (v j) := by
      apply (h _ _).mpr
      have e := hedges i i.isLt
      by_cases hij : j < i
      · rw [Fin.coe_sub_iff_lt.mpr hij] at he
        rw [show i.val + 1 = n by omega, hend] at e
        rw [show j.val = 0 by omega]
        exact e
      · rw [Fin.sub_val_of_le (le_of_not_gt hij)] at he
        rw [show j.val = i.val + 1 by omega]
        exact e
    apply (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp ha) n hn
    refine ⟨⟨fun i => v i, fun hij => ?_⟩, fun i j hij => ?_⟩
    · exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun e => (key e).symm) key
    · exact Fin.ext (hinj i.isLt j.isLt hij)

lemma forestSupp {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) (v : V) :
    (G.connectedComponentMk v).supp =
      {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) v j} := by
  ext j
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm, hr]
  rfl

lemma forestComponent {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0))
    (c : G.ConnectedComponent) : sgComp A c.supp := by
  induction c using ConnectedComponent.ind with
  | _ i => exact ⟨i, forestSupp hr i⟩

lemma forestComponentCount {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) :
    Nat.card G.ConnectedComponent = sgC A := by
  let f : G.ConnectedComponent → {s : Set V // sgComp A s} :=
    fun c => ⟨c.supp, forestComponent hr c⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ e => ConnectedComponent.supp_injective (congrArg Subtype.val e)
  · rintro ⟨s, i, he⟩
    exact ⟨G.connectedComponentMk i, Subtype.ext ((forestSupp hr i).trans he.symm)⟩

lemma forestDegree {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) (x : V) :
    sgDeg A x = ((forestGraph h).degree x : ℝ) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_boole]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rcases h.2.2 x y with e | e | e <;> norm_num [forestGraph, e]

lemma forestSizeEdges {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    sgSize A = ((forestGraph h).edgeSet.ncard : ℝ) := by
  unfold sgSize
  simp_rw [forestDegree h]
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, edgeFinset_card,
    ← Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * ((forestGraph h).edgeSet.ncard : ℝ) / 2 = _
  ring

lemma forestIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Equality holds precisely when a spanning forest already uses every edge.
lemma forestEquality {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    (forestGraph h).edgeSet.ncard + sgC A = Fintype.card V ↔ sgAcyclic A := by
  let G := forestGraph h
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  rw [forestAcyclic (G := G) (A := A) (fun _ _ => Iff.rfl), ← Nat.card_eq_fintype_card]
  constructor
  · intro he
    obtain ⟨F, hle, hf, hre⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
    have hcard := hf.ncard_edgeSet_add_card_connectedComponent
    rw [forestComponentCount (hre.trans hr)] at hcard
    have eq : F = G := by
      apply SimpleGraph.edgeSet_injective
      exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
        (Nat.le_of_eq (Nat.add_right_cancel (he.trans hcard.symm)))
    exact eq ▸ hf
  · intro ha
    rw [← forestComponentCount hr]
    exact ha.ncard_edgeSet_add_card_connectedComponent

-- [REPAIR] The forest criterion in the proof of Corollary 4.14 is a
-- graph identity. It holds in both directions without the surrounding
-- regularity or positive-degree assumptions, including isolated vertices
-- and the empty graph. We write m + c(G) = n to avoid truncated subtraction.

variable {V E : Type} [Fintype V] [Fintype E]
  {A : SgM V} {H : Matrix V E ℝ} {a b n : ℕ} {k : ℝ}

lemma cardComponents (A : SgM V) : sgC A ≤ Fintype.card V := by
  classical
  let f : {s : Set V // sgComp A s} → V := fun s => s.property.choose
  rw [sgC,← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective f
  intro s t h
  apply Subtype.ext
  have e : s.val = {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) (f s) j} := s.property.choose_spec
  rw [e,h]; exact t.property.choose_spec.symm

lemma cardBalanced (A : SgM V) : sgB A ≤ Fintype.card V := by
  refine le_trans ?_ (cardComponents A)
  unfold sgC sgB
  apply Nat.card_le_card_of_injective (fun s => ⟨s.val,s.property.1⟩)
  intro s t e
  have q := congrArg (fun u : {s : Set V // sgComp A s} => u.val) e
  exact Subtype.ext q

lemma zeroBalanced (d : sgRegular A 0) : Fintype.card V ≤ sgB A := by
  have z (i j : V) : A i j = 0 := by
    apply abs_eq_zero.mp
    exact (single_le_sum (f:=fun x => |A i x|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (d i).le |>.antisymm (abs_nonneg _)
  let f := fun i : V => ({i} : Set V)
  have g (i : V) : sgComp A (f i) := by
    refine ⟨i,?_⟩
    ext x
    change x = i ↔ Relation.ReflTransGen (fun v w => A v w ≠ 0) i x
    constructor
    · rintro rfl; exact .refl
    · intro h
      cases h with
      | refl => rfl
      | tail _ e => exact (e (z _ _)).elim
  have u (i : V) : sgBalanced (A.submatrix (Subtype.val : f i → V) Subtype.val) := by
    intro j v c
    exact (c.2.2.2 0 (by have := c.1; omega) (z _ _)).elim
  rw [← Nat.card_eq_fintype_card,sgB]
  apply Nat.card_le_card_of_injective (fun i => ⟨f i,g i,u i⟩)
  intro i j e
  exact Set.singleton_injective (congrArg Subtype.val e)

lemma firstCount (hb : b ≤ n) : (sgFirst (n:=n) b).card = n - b := by
  by_cases e : b = 0
  · simp [sgFirst,e]
  let i : Fin n := ⟨n-b,by omega⟩
  have h : sgFirst b = Iio i := by
    ext j
    simp [sgFirst, Fin.lt_def,i]
  rw [h,Fin.card_Iio]


lemma tail_split (hb : b ≤ n) (u : Fin n → ℝ)
    (hu : ∀ i : Fin n, n-b ≤ i.val → u i = 0) :
    sgValues u = (sgFirst b).val.map u + Multiset.replicate b 0 := by
  let p := fun i : Fin n => i.val < n-b
  let s := (univ : Finset (Fin n)).val
  let t := s.filter (fun i => ¬ p i)
  have hc : t.card = b := by
    have he := congrArg Multiset.card (Multiset.filter_add_not p s)
    rw [Multiset.card_add] at he
    change (sgFirst (n:=n) b).card + t.card = (univ : Finset (Fin n)).card at he
    rw [firstCount hb,card_fin] at he
    omega
  have hm : t.map u = Multiset.replicate b 0 := by
    rw [← hc,← Multiset.map_const]
    apply Multiset.map_congr rfl
    intro i hi
    exact hu i (le_of_not_gt (Multiset.mem_filter.mp hi).2)
  change s.map u = _
  rw [← Multiset.filter_add_not p s,Multiset.map_add]
  exact congrArg ((sgFirst b).val.map u + ·) hm

variable [DecidableEq E]

lemma lineLapSpec [DecidableEq V] (g : sgGraph A) (d : sgRegular A k) :
    sgSpec (sgL A) = (sgSpec A).map (fun u => k-u) := by
  have he : sgL A = k • (1:SgM V) - A := by
    unfold sgL sgD
    congr 1
    ext i j
    by_cases e : i=j <;> simp [e,d j]
  rw [he]; exact sgRef A (sgHerm g) k

lemma regData [DecidableEq V] (g : sgGraph A) (d : sgRegular A k) (hb : b ≤ Fintype.card V)
    (pos : Fintype.card V > b → 0 < k)
    {f : Fin (Fintype.card V) → ℝ} (v : sgRData A k a b f) :
    sgLData A b ((sgFirst b).val.map (fun i => k - f i)) := by
  constructor
  · rw [lineLapSpec g d,v.1,sgValues,Multiset.map_map]
    apply tail_split hb (fun i => k - f i)
    intro i hi
    rw [(v.2 i).2.2 hi,sub_self]
  · intro x hx
    obtain ⟨i,h,e⟩ := Multiset.mem_map.mp hx
    rw [← e]
    have hi : i.val < Fintype.card V - b := by simpa [sgFirst] using h
    by_cases c : i.val < a
    · rw [(v.2 i).1 c]
      linarith [pos (by omega)]
    · exact sub_pos.mpr ((v.2 i).2.1 (le_of_not_gt c) hi).2

lemma lineSymmetric (h : sgInc A H) : (sgLine H).IsHermitian := by
  rw [sgLineId A H h]
  exact (show ((2:ℝ) • (1:SgM E)).IsHermitian by simp [Matrix.IsHermitian]).sub (sgHt H)

lemma lineLap (h : sgInc A H) (d : sgRegular A k) :
    sgSpec (sgL (sgLine H)) = (sgSpec (sgLine H)).map (fun t => 2*k-2-t) := by
  have r := lineDegree h d
  have e : sgL (sgLine H) = (2*k-2) • (1:SgM E) - sgLine H := by
    unfold sgL sgD
    congr 1
    ext i j
    by_cases a : i=j <;> simp [a,r j]
  rw [e]
  exact sgRef _ (lineSymmetric h) _

lemma regularEnergy (h : sgInc A H) (d : sgRegular A k) :
    sgEnergy (sgLine H) = sgLE (sgLine H) := by
  rw [sgEnergy,sgLE,lineLap h d,Multiset.map_map]
  by_cases he : Nonempty E
  · have avg : sgAvg (sgLine H) = 2*k-2 := by
      unfold sgAvg
      simp_rw [show ∀ i, sgDeg (sgLine H) i = 2*k-2 from lineDegree h d]
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    rw [avg]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp_apply]
    rw [show 2*k-2-x-(2*k-2) = -x by ring,abs_neg]
  · have e : sgSpec (sgLine H) = 0 := by
      rw [← Multiset.card_eq_zero,sgCard (lineSymmetric h)]
      exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp he)
    rw [e]; simp


lemma regularResult [DecidableEq V] (h : sgInc A H) (d : sgRegular A k)
    (hb : b ≤ Fintype.card V) (pos : Fintype.card V > b → 0 < k)
    {f : Fin (Fintype.card V) → ℝ} (v : sgRData A k a b f) : sgRegRes H k a b f := by
  obtain ⟨le,sp,_,en⟩ := sgLineSpectrum h (regData h.1 d hb pos v)
  let δ := Fintype.card E + b - Fintype.card V
  let y := fun i => f i - k + 2
  have l : sgSpec (sgLine H) = (sgFirst b).val.map y + Multiset.replicate δ 2 := by
    rw [sp,Multiset.map_map]
    apply congrArg (· + Multiset.replicate δ (2:ℝ))
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply,y]
    ring
  refine ⟨le,l,?_,?_,?_,regularEnergy h d,?_⟩
  · rw [lineLap h d,l,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
        show 2*k-2-2 = 2*k-4 by ring]
    apply congrArg (· + Multiset.replicate δ (2*k-4))
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply,y]
    ring
  · intro i hi
    dsimp only
    rw [(v.2 i).1 hi]
    constructor <;> ring
  · intro i hi
    simp only [sgMiddle,sgFirst,mem_filter,mem_univ,true_and] at hi
    obtain ⟨lo,up⟩ := (v.2 i).2.1 hi.2 hi.1
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rw [← regularEnergy h d,en,Multiset.map_map]
    apply congrArg (· + 2*(δ:ℝ))
    change _ = ((sgFirst b).val.map (fun i => |f i - (k-2)|)).sum
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply]
    rw [show k-f i-2 = -(f i-(k-2)) by ring,abs_neg]

theorem prove_claim_19 : Audit.A3591.claim_19 := by
  -- [REPAIR] At L496 the extremal blocks are indexed with multiplicity, and can be empty.
  -- The zero-regular graph has no edges and every vertex is a balanced component.
  -- Its line graph has empty spectrum and both energies zero. No positivity of k is assumed.
  intro V E _ _ _ _ A H k h d f v
  refine regularResult h d (cardBalanced A) ?_ v
  intro hcard
  by_cases e : k=0
  · subst k
    have le := zeroBalanced (A:=A) (by simpa using d)
    exact (not_lt_of_ge le hcard).elim
  · positivity


theorem prove_claim_35 : Audit.A3591.claim_35 := by
  -- [REPAIR] L849 and L851 give extrema with their multiplicities. An extremal
  -- block of multiplicity zero contributes no eigenvalue. In particular a
  -- non-bipartite connected graph need not attain the lower endpoint.
  -- The forest exception is proved by counting edges in a spanning forest.
  intro V E _ _ _ _ A H k hk _ h d f v
  have res := regularResult h d (cardComponents A) (fun _ => by positivity) v
  refine ⟨res,?_⟩
  intro nc
  have he : (forestGraph h.1).edgeSet.ncard = Fintype.card E := by
    exact_mod_cast (forestSizeEdges h.1).symm.trans (forestIncSize h)
  have ne : Fintype.card E + sgC A ≠ Fintype.card V := by
    rw [← he]
    exact mt (forestEquality h.1).mp nc
  have le : Fintype.card V ≤ Fintype.card E + sgC A := res.1
  have pos : 0 < Fintype.card E + sgC A - Fintype.card V := by omega
  rw [res.2.1]
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨pos.ne',rfl⟩))

end Sub.S11334
