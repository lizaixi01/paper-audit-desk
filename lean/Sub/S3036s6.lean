import Mathlib
import Audit.A3036
import Audit.A3036s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s6

open SimpleGraph Audit.A3036 Audit.A3036s6
open scoped Classical
universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

private def pullGraph (e : V ≃ W) : SimpleGraph V ≃ SimpleGraph W where
  toFun := SimpleGraph.comap e.symm
  invFun := SimpleGraph.comap e
  left_inv T := by ext; simp [comap_adj]
  right_inv T := by ext; simp [comap_adj]

private theorem sameTree [Finite V] [Finite W] (e : G ≃g H) :
    treeCount G = treeCount H := by
  unfold treeCount
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (pullGraph e.toEquiv) fun T => ?_
  let T' := (pullGraph e.toEquiv) T
  let hi : T ≃g T' := ⟨e.toEquiv, by
    intro a b
    change T.Adj (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b)) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]⟩
  have ht : T.IsTree ↔ T'.IsTree := by
    rw [isTree_iff_connected_and_card,isTree_iff_connected_and_card,
      hi.connected_iff, Nat.card_congr hi.mapEdgeSet,Nat.card_congr hi.toEquiv]
  refine and_congr ?_ ht
  constructor
  · intro h x y hxy
    exact (e.symm.map_adj_iff).mp (h hxy)
  · intro h x y hxy
    exact (e.map_adj_iff).mp (h (hi.map_adj_iff.mpr hxy))

private theorem mapVertex (e : G ≃g H) (x : V) (d : G.edgeSet) :
    e x ∈ (e.mapEdgeSet d).val ↔ x ∈ d.val := by
  change e x ∈ d.val.map e ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨_,p,h⟩ => e.injective h ▸ p,fun h => ⟨_,h,rfl⟩⟩

private def stepIso (e : G ≃g H) : oneStep G ≃g oneStep H where
  toEquiv := e.toEquiv.sumCongr e.mapEdgeSet
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · exact e.map_adj_iff
    · exact mapVertex e _ _
    · exact mapVertex e _ _
    · exact Iff.rfl

private def iterIso (e : G ≃g H) (n : ℕ) : triGraph G n ≃g triGraph H n := by
  induction n with
  | zero => exact e
  | succ n ih => exact stepIso ih

private theorem epair (U : Type) [Fintype U] (K : SimpleGraph U) :
    treeCount K = paperSpanningTreeCount (paperBaseGraph U K) := by
  let Q := fun S : Finset (Sym2 U) =>
    (∀ d : Sym2 U, d ∈ S → d ∈ K.edgeSet) ∧ (fromEdgeSet (S : Set (Sym2 U))).Connected ∧
       S.card + 1 = Fintype.card U
  let D := {T : SimpleGraph U // T ≤ K ∧ T.IsTree}
  have safe (S : Finset (Sym2 U)) (h : Q S) :
      (fromEdgeSet (S : Set (Sym2 U))).edgeSet = (S : Set (Sym2 U)) := by
    rw [edgeSet_fromEdgeSet]
    ext d
    exact ⟨fun p => p.1,fun p => ⟨p,K.not_isDiag_of_mem_edgeSet (h.1 d p)⟩⟩
  let m : D → Subtype Q := fun T => ⟨T.val.edgeFinset, by
    have t := isTree_iff_connected_and_card.mp T.property.2
    unfold Q
    rw [coe_edgeFinset,fromEdgeSet_edgeSet,edgeFinset_card]
    exact ⟨fun _ p => edgeSet_mono T.property.1 (mem_edgeFinset.mp p),t.1,by
      simpa only [Nat.card_eq_fintype_card] using t.2⟩⟩
  have e : Function.Bijective m := by
    constructor
    · intro x y h
      have p : x.val.edgeFinset = y.val.edgeFinset := congrArg Subtype.val h
      exact Subtype.ext (edgeSet_inj.mp (by rw [← coe_edgeFinset,← coe_edgeFinset,p]))
    · rintro ⟨S,h⟩
      let T := fromEdgeSet (S : Set (Sym2 U))
      have hk : T ≤ K := by
        intro x y hxy
        have he : s(x,y) ∈ T.edgeSet := hxy
        rw [show T.edgeSet = _ from safe S h] at he
        exact h.1 _ he
      have ht : T.IsTree := by
        refine isTree_iff_connected_and_card.mpr ⟨h.2.1,?_⟩
        rw [show T.edgeSet = _ from safe S h]
        simpa using h.2.2
      refine ⟨⟨T,hk,ht⟩,Subtype.ext ?_⟩
      dsimp only [m]
      apply Finset.coe_injective
      rw [coe_edgeFinset]
      exact safe S h
  exact (Nat.card_congr (Equiv.ofBijective m e)).trans Nat.card_eq_fintype_card

private theorem paperStep (P : PaperFinGraph) : paperTriGraph P = oneStep P.graph := by
  ext x y
  cases x <;> cases y
  · rename_i a b
    change (SimpleGraph.fromRel (paperTriRel P)).Adj (.inl a) (.inl b) ↔ P.graph.Adj a b
    rw [SimpleGraph.fromRel_adj]
    simp only [paperTriRel, Sum.inl.injEq]
    exact ⟨fun h => h.2.elim id (fun z => z.symm), fun h => ⟨fun x => h.ne (Sum.inl.inj x),Or.inl h⟩⟩
  all_goals simp [paperTriGraph,SimpleGraph.fromRel_adj,paperTriRel,oneStep,oneStepAdj]

private noncomputable def paperIso (P : PaperFinGraph) (n : ℕ) :
    triGraph P.graph n ≃g (paperIterFinGraph P n).graph := by
  induction n with
  | zero => exact SimpleGraph.Iso.refl
  | succ n ih =>
    change oneStep (triGraph P.graph n) ≃g paperTriGraph (paperIterFinGraph P n)
    rw [paperStep]
    exact stepIso ih

private theorem paperV (P : PaperFinGraph) (n : ℕ) :
    paperVertexCount (paperIterFinGraph P n) = Nat.card (triType P.graph n) := by
  letI := (paperIterFinGraph P n).fintype
  exact Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (paperIso P n).toEquiv.symm)

private theorem paperT (P : PaperFinGraph) (n : ℕ) :
    paperSpanningTreeCount (paperIterFinGraph P n) = treeCount (triGraph P.graph n) := by
  letI := P.fintype
  letI := (paperIterFinGraph P n).fintype
  rw [sameTree (paperIso P n),epair]
  rfl

private theorem paperE (P : PaperFinGraph) : paperEdgeCount P = edgeCardVal P.graph := by
  letI := P.fintype
  change P.graph.edgeFinset.card = Nat.card P.graph.edgeSet
  rw [edgeFinset_card,Nat.card_eq_fintype_card]

private theorem triple [Fintype V] (K : SimpleGraph V) :
    edgeCardVal (oneStep K) = 3 * edgeCardVal K := by
  let L := Sum.inl (β := K.edgeSet) (α := V)
  let R := Sum.inr (α := V) (β := K.edgeSet)
  let D := Σ d : K.edgeSet, ↥d.val.toFinset
  let old : K.edgeSet → (oneStep K).edgeSet := fun d =>
    ⟨d.val.map L, by
      have h := d.property
      generalize d.val = t at h ⊢
      induction t using Sym2.inductionOn with | _ a b => exact h⟩
  let new : D → (oneStep K).edgeSet := fun p =>
    ⟨s(L p.2.val,R p.1),Sym2.mem_toFinset.mp p.2.property⟩
  have ne : ∀ d p, old d ≠ new p := by
    intro d p h
    have eq : d.val.map L = s(L p.2.val,R p.1) := congrArg Subtype.val h
    have h' : R p.1 ∈ d.val.map L := by rw [eq];simp
    obtain ⟨a,_,he⟩ := Sym2.mem_map.mp h'
    contradiction
  have ni : Function.Injective new := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    have eq : s(L x.val,R d) = s(L y.val,R e) := congrArg Subtype.val h
    simp [Sym2.eq_iff,L,R] at eq
    obtain ⟨hxy,rfl⟩ := eq
    rw [Subtype.ext hxy]
  have bi : Function.Bijective (Sum.elim old new) := by
    constructor
    · rintro (d|p) (e|q) h
      · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective
          (congrArg Subtype.val h)))
      · exact (ne d q h).elim
      · exact (ne e p h.symm).elim
      · exact congrArg Sum.inr (ni h)
    · rintro ⟨t,ht⟩
      induction t using Sym2.inductionOn with
      | _ x y =>
        cases x <;> cases y
        · rename_i a b
          exact ⟨Sum.inl ⟨s(a,b),ht⟩,rfl⟩
        · rename_i a d
          exact ⟨Sum.inr ⟨d,a,Sym2.mem_toFinset.mpr ht⟩,rfl⟩
        · rename_i d a
          exact ⟨Sum.inr ⟨d,a,Sym2.mem_toFinset.mpr ht⟩,Subtype.ext (Sym2.eq_swap)⟩
        · exact False.elim ht
  have cardD : Nat.card D = 2 * Nat.card K.edgeSet := by
    have two (d : K.edgeSet) : Nat.card ↥d.val.toFinset = 2 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact d.val.card_toFinset_of_not_isDiag (K.not_isDiag_of_mem_edgeSet d.property)
    unfold D
    rw [Nat.card_sigma]
    simp only [two,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    ring
  unfold edgeCardVal
  rw [← Nat.card_congr (Equiv.ofBijective _ bi),Nat.card_sum,cardD]
  ring

private noncomputable def kap (G : SimpleGraph V) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, Nat.card (triType G i)

private theorem edgeN [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    edgeCardVal (triGraph G n) = 3^n * edgeCardVal G := by
  induction n with
  | zero => change edgeCardVal G = _; simp
  | succ n ih =>
    change edgeCardVal (oneStep (triGraph G n)) = _
    rw [triple,ih,pow_succ',mul_assoc]

private theorem vertexN [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    Nat.card (triType G (n+1)) = Nat.card (triType G n) + 3^n * edgeCardVal G := by
  rw [← edgeN]
  exact Nat.card_sum (α := triType G n) (β := ↥(triGraph G n).edgeSet)

private theorem kapClosed [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (kap G n : ℚ) = ((3^n-1) / 4) * (edgeCardVal G : ℚ) +
      (n : ℚ) * ((Nat.card V : ℚ) - (edgeCardVal G : ℚ)/2) := by
  have vn (k : ℕ) : (Nat.card (triType G k) : ℚ) =
      Nat.card V + ((3^k - 1) / 2) * (edgeCardVal G : ℚ) := by
    induction k with
    | zero => change (Nat.card V : ℚ) = _; simp
    | succ i ih =>
      rw [vertexN,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ih,pow_succ]
      push_cast
      ring
  unfold kap
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_add,ih,vn,pow_succ]
    push_cast
    ring

private theorem kap_ge [Fintype V] [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    n ≤ kap G n := by
  have h (i : ℕ) : 1 ≤ Nat.card (triType G i) := by
    induction i with
    | zero => exact Nat.card_pos (α := V)
    | succ i ih => rw [vertexN];omega
  simpa [kap] using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)

private def formula (G : SimpleGraph V) (n : ℕ) : Prop :=
    (treeCount (triGraph G n) : ℚ) =
      (3 : ℚ) ^ (kap G n - n) *
      (2 : ℚ) ^ ((kap G n : ℤ) - (n : ℤ) *
        (2 * (Nat.card V : ℤ) - (edgeCardVal G : ℤ) - 1)) *
      (treeCount G : ℚ)

private theorem move [Fintype V] [Fintype W] (e : G ≃g H) (n : ℕ) :
    formula G n ↔ formula H n := by
  have hkap : kap G n = kap H n :=
    Finset.sum_congr rfl fun i _ => Nat.card_congr (iterIso e i).toEquiv
  have he : edgeCardVal G = edgeCardVal H := Nat.card_congr e.mapEdgeSet
  unfold formula
  rw [hkap,he,sameTree e,sameTree (iterIso e n),Nat.card_congr e.toEquiv]

private theorem powZ (a : ℕ) (z : ℤ) : paperIntPow a z = (a:ℚ)^z := by
  unfold paperIntPow
  split
  · rename_i h
    rw [← zpow_natCast,Int.toNat_of_nonneg h]
  · rename_i h
    rw [← zpow_natCast,Int.toNat_of_nonneg (show 0 ≤ -z by omega),zpow_neg,one_div,inv_inv]

private theorem firstCondition :
    Audit.A3036.claim_6.{u} ↔
    ∀ (U : Type u) [Fintype U] (K : SimpleGraph U), K.Connected → Nontrivial U →
      ∀ n : ℕ, 0 < n → formula K n := by
  constructor
  · intro h U _ K hc hn n hp
    obtain _|m := n
    · omega
    simpa only [formula,kap,Nat.cast_sum] using h K hc hn m
  · intro h U _ _ K _ hc hn m
    simpa only [formula,kap,Nat.cast_sum] using h U K hc hn (m+1) (by omega)

private theorem secondCondition :
    Audit.A3036s6.claim_1 ↔
    ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      ∀ n : ℕ, 0 < n → formula K n := by
  have hp (U : Type) [Fintype U] (K : SimpleGraph U) (hc : K.Connected) (n : ℕ) :
      paperIntPow 3 ((kap K n : ℤ) - n) = (3:ℚ)^(kap K n - n) := by
    letI := hc.nonempty
    have hk := kap_ge K n
    rw [powZ,← Int.ofNat_sub hk,zpow_natCast]
    norm_num
  have ht (U : Type) [Fintype U] (K : SimpleGraph U) (i : ℕ) :
      paperSpanningTreeCount (paperIterFinGraph (paperBaseGraph U K) i) =
      treeCount (triGraph K i) := paperT _ _
  have hs (U : Type) [Fintype U] (K : SimpleGraph U) (n : ℕ) :
      paperSumFirst (fun k => paperVertexCount (paperIterFinGraph (paperBaseGraph U K) k)) n =
        kap K n := Finset.sum_congr rfl fun i _ => paperV (paperBaseGraph U K) i
  have he (U : Type) [Fintype U] (K : SimpleGraph U) :
      paperEdgeCount (paperBaseGraph U K) = edgeCardVal K := paperE _
  have h0 (U : Type) (K : SimpleGraph U) : treeCount (triGraph K 0) = treeCount K := rfl
  constructor
  · intro h U _ K hc n hn
    have ht' := (h U K hc n hn).1
    simp only [ht,hs,he,h0,hp U K hc,powZ,Nat.cast_ofNat,← Nat.card_eq_fintype_card] at ht'
    exact ht'
  · intro h U _ K hc n hn
    dsimp only
    rw [ht,ht,h0,hs,he,hp U K hc,powZ,← Nat.card_eq_fintype_card]
    push_cast
    exact ⟨h U K hc n hn,kapClosed K n⟩

private theorem lone [Fintype V] [Subsingleton V] [Nonempty V] (G : SimpleGraph V)
    (n : ℕ) : formula G n := by
  have hG : G = ⊥ := by
    ext x y
    exact iff_of_false (fun h => h.ne (Subsingleton.elim _ _)) (by simp)
  haveI : IsEmpty G.edgeSet := Set.isEmpty_coe_sort.mpr (edgeSet_eq_empty.mpr hG)
  let d : oneStep G ≃g G := ⟨Equiv.sumEmpty _ _,by
    intro x y
    cases x <;> cases y
    · exact Iff.rfl
    all_goals exact isEmptyElim (show ↥G.edgeSet by assumption)⟩
  have e (k : ℕ) : triGraph G k ≃g G := by
    induction k with
    | zero => exact SimpleGraph.Iso.refl
    | succ k ih => exact RelIso.trans (stepIso ih) d
  have c (k : ℕ) : Nat.card (triType G k) = 1 :=
    (Nat.card_congr (e k).toEquiv).trans Nat.card_unique
  have hf : kap G n = n := by unfold kap; simp only [c,Finset.sum_const,
    Finset.card_range,smul_eq_mul,mul_one]
  have hg : edgeCardVal G = 0 := Nat.card_of_isEmpty
  unfold formula
  rw [hf,hg,Nat.card_unique,sameTree (e n)]
  norm_num

theorem solution : Audit.A3036.claim_6.{u} ↔ Audit.A3036s6.claim_1 := by
  rw [firstCondition,secondCondition]
  constructor
  · intro h U _ K hc n hp
    rcases subsingleton_or_nontrivial U with hs | hn
    · letI := hc.nonempty
      exact lone K n
    let j := Equiv.ulift.{u} (α := U)
    let e : SimpleGraph.comap j K ≃g K := ⟨j,Iff.rfl⟩
    exact (move e n).mp (h _ _ (e.connected_iff.mpr hc) j.nontrivial n hp)
  · intro h U _ K hc _ n hp
    let j := (equivShrink.{0} U).symm
    let e : SimpleGraph.comap j K ≃g K := ⟨j,Iff.rfl⟩
    exact (move e n).mp (h _ _ (e.connected_iff.mpr hc) n hp)

end Sub.S3036s6
