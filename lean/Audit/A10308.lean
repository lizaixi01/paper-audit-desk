import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10308

open Set Matroid
open scoped Classical
variable {α : Type} [Fintype α] {M : Matroid α} {w u : α → ℝ}
  {X Y B C : Set α} {e : α}

noncomputable def enumS (B : Set α) := B.toFinset
theorem memS : e ∈ enumS B ↔ e ∈ B := Set.mem_toFinset
noncomputable def cost (w : α → ℝ) (B : Set α) := ∑ e ∈ enumS B, w e
def best (M : Matroid α) (w : α → ℝ) (B : Set α) :=
  M.IsBase B ∧ ∀ C, M.IsBase C → cost w B ≤ cost w C
def flag (w : α → ℝ) : Set (Set α) :=
  {X | ∀ x ∈ X, ∀ y ∉ X, w x < w y}
def aboveCut (w : α → ℝ) (t : ℝ) := {x | w x ≤ t}
def lowCut (w : α → ℝ) (t : ℝ) := {x | w x < t}
def layer (w : α → ℝ) (t : ℝ) := {x | w x=t}
noncomputable def rankOf (M : Matroid α) (X : Set α) := (M.eRk X).toNat
def fits (M : Matroid α) (f : Set (Set α)) (B : Set α) :=
  M.IsBase B ∧ ∀ X ∈ f, (B ∩ X).ncard=rankOf M X
def countsRight (M : Matroid α) (w : α → ℝ) (B : Set α) := ∀ t : ℝ,
  (B ∩ layer w t).ncard = rankOf M (aboveCut w t)-rankOf M (lowCut w t)
def valid (M : Matroid α) (w : α → ℝ) := ∀ e, ∃ B, best M w B ∧ e ∈ B

theorem optimum (M : Matroid α) (w : α → ℝ) : ∃ B, best M w B := by
  let s := Finset.univ.filter M.IsBase
  obtain ⟨B,b⟩ := M.exists_isBase
  obtain ⟨C,c,h⟩ := Finset.exists_min_image s (cost w)
    ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  exact ⟨C,(Finset.mem_filter.mp c).2,fun D d => h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)⟩

omit [Fintype α] in
theorem replaceOne (b : M.IsBase B) (n : e ∉ B) (i : M.Indep (insert e (B ∩ X))) :
    ∃ f ∈ B, f ∉ X ∧ M.IsBase (insert e (B \ {f})) := by
  obtain ⟨C,c,l,t⟩ := i.exists_isBase_subset_union_isBase b
  have h : ¬B ⊆ C := fun a => n ((b.eq_of_subset_isBase c a).symm ▸ l (mem_insert _ _))
  obtain ⟨f,p,q⟩ := not_subset.mp h
  obtain ⟨y,⟨u,v⟩,s⟩ := b.exchange c ⟨p,q⟩
  have g : y=e := ((t u).resolve_right v).resolve_right (fun a => v a.1)
  exact ⟨f,p,fun d => q (l (mem_insert_of_mem _ ⟨p,d⟩)),g ▸ s⟩

theorem costSwap (w : α → ℝ) {f : α} (n : e ∉ B) (p : f ∈ B) :
    cost w (insert e (B \ {f}))=cost w B + w e-w f := by
  have k : e ∉ B \ {f} := fun m => n m.1
  have add (x) (a : x ∉ B \ {f}) :
      cost w (insert x (B \ {f}))=w x+cost w (B \ {f}) := by
    unfold cost
    have q : enumS (insert x (B \ {f})) =
        insert x (enumS (B \ {f})) := by ext;simp [memS]
    rw [q,Finset.sum_insert (by simpa [memS] using a)]
  have b := add f (by simp)
  rw [insert_sdiff_self_of_mem p] at b
  rw [add e k,b]
  ring

theorem greedy (g : M.E=univ) (a : best M w B) (t : X ∈ flag w) :
    M.IsBasis (B ∩ X) X := by
  apply (a.1.indep.subset inter_subset_left).isBasis_of_forall_insert inter_subset_right
  rintro e ⟨p,n⟩
  refine ⟨fun i => ?_,by rw [g];exact subset_univ _⟩
  have eB : e ∉ B := fun h => n ⟨h,p⟩
  obtain ⟨f,h,k,d⟩ := replaceOne a.1 eB i
  have c := a.2 _ d
  rw [costSwap w eB h] at c
  linarith [t e p f k]

theorem byLevels (w : α → ℝ) (B : Set α) :
    cost w B=∑ t ∈ Finset.univ.image w, ((B ∩ layer w t).ncard : ℝ)*t := by
  unfold cost
  rw [←Finset.sum_fiberwise_of_maps_to (g:=w) (t:=Finset.univ.image w)
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have eq : ((enumS B).filter fun x => w x=t)=enumS (B ∩ layer w t) := by
    ext;simp [memS,layer]
  calc
    _ = ∑ _ ∈ (enumS B).filter (fun x => w x=t), t :=
      Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2
    _ = _ := by
      rw [eq,Finset.sum_const,nsmul_eq_mul]
      have k (s : Set α) : (enumS s).card=s.ncard := by
        rw [Set.ncard_eq_toFinset_card]
        congr 1
        ext;simp [memS]
      rw [k]

omit [Fintype α] in
theorem upClass (w : α → ℝ) (t) : aboveCut w t ∈ flag w :=
  fun _ a _ b => lt_of_le_of_lt a (lt_of_not_ge b)
omit [Fintype α] in
theorem lowClass (w : α → ℝ) (t) : lowCut w t ∈ flag w :=
  fun _ a _ b => lt_of_lt_of_le a (le_of_not_gt b)

theorem levelCount (a : fits M (flag w) B) : countsRight M w B := by
  intro t
  have eq : B ∩ aboveCut w t=(B ∩ layer w t) ∪ (B ∩ lowCut w t) := by
    ext x
    simp only [mem_inter_iff,layer,aboveCut,lowCut,mem_ofPred_eq,mem_union]
    rw [le_iff_lt_or_eq]
    tauto
  have dis : Disjoint (B ∩ layer w t) (B ∩ lowCut w t) :=
    disjoint_left.mpr fun _ m h => ne_of_lt h.2 m.2
  rw [←a.2 _ (upClass _ _),eq,ncard_union_eq dis,←a.2 _ (lowClass _ _),Nat.add_sub_cancel]

theorem countsBest (b : M.IsBase B) (c : best M w C) (l : countsRight M w B)
    (k : countsRight M w C) : best M w B := by
  refine ⟨b,fun D d => le_trans ?_ (c.2 _ d)⟩
  rw [byLevels,byLevels]
  exact le_of_eq (Finset.sum_congr rfl fun t _ => by rw [l t,k t])

theorem greedyIff (g : M.E=univ) : best M w B ↔ fits M (flag w) B := by
  have di (C) (c : best M w C) : fits M (flag w) C :=
    ⟨c.1,fun _ x => congrArg ENat.toNat (greedy g c x).encard_eq_eRk⟩
  obtain ⟨D,d⟩ := optimum M w
  exact ⟨di B,fun h => countsBest h.1 d (levelCount h) (levelCount (di D d))⟩


omit [Fintype α] in
theorem gsub (g : M.E=univ) (X : Set α) : X ⊆ M.E := by rw [g];exact subset_univ _

def piece (M : Matroid α) (w : α → ℝ) (t : range w) :=
  (M ／ lowCut w t) ↾ layer w t
omit [Fintype α] in
theorem different (M : Matroid α) (w : α → ℝ) :
    Pairwise (Function.onFun Disjoint (fun i => (piece M w i).E)) := by
  intro x y n
  exact disjoint_left.mpr fun a (h : w a=x.val) (k : w a=y.val) =>
    n (Subtype.ext (h.symm.trans k))

def splitM (M : Matroid α) (w : α → ℝ) :=
  Matroid.disjointSigma (piece M w) (different M w)
abbrev FlatM (M : Matroid α) := {X : Set α // M.IsFlat X}
abbrev IntervalM (M : Matroid α) (w : α → ℝ) (t : range w) :=
  {X : Set α // M.IsFlat X ∧ lowCut w t ⊆ X ∧ X ⊆ aboveCut w t}


omit [Fintype α] in
theorem totalLayers (M : Matroid α) (w : α → ℝ) : ⋃ t, (piece M w t).E=univ := by
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨w x,x,rfl⟩,rfl⟩

omit [Fintype α] in
theorem splitGround (M : Matroid α) (w : α → ℝ) : (splitM M w).E=univ :=
  disjointSigma_ground_eq.trans (totalLayers M w)

omit [Fintype α] in
theorem splitBase : (splitM M w).IsBase B ↔ ∀ t, (piece M w t).IsBase (B ∩ layer w t) := by
  rw [splitM,disjointSigma_isBase_iff,totalLayers,and_iff_left (subset_univ _)]
  rfl

omit [Fintype α] in
theorem combine (w : α → ℝ) (t) : layer w t ∪ lowCut w t=aboveCut w t := by
  ext x
  simp only [layer,lowCut,aboveCut,mem_union,mem_ofPred_eq]
  rw [le_iff_eq_or_lt]

omit [Fintype α] in
theorem pieceTest (g : M.E=univ) {t : range w}
    (h : M.IsBasis (B ∩ lowCut w t) (lowCut w t)) :
    (piece M w t).IsBase (B ∩ layer w t) ↔ M.IsBasis (B ∩ aboveCut w t) (aboveCut w t) := by
  have d : Disjoint (lowCut w t) (layer w t) :=
    disjoint_left.mpr fun _ p u => ne_of_lt p u
  have s : layer w t ⊆ (M ／ lowCut w t).E := by
    rw [contract_ground,g]
    exact fun _ p => ⟨mem_univ _,disjoint_left.mp d.symm p⟩
  have c : M.closure ((B ∩ layer w t) ∪ lowCut w t)=M.closure (B ∩ aboveCut w t) := by
    conv_rhs => rw [←combine,inter_union_distrib_left,←M.closure_union_closure_right_eq,
      h.closure_eq_closure,M.closure_union_closure_right_eq]
  rw [piece,isBase_restrict_iff s,isBasis_iff_indep_closure,
    h.contract_indep_iff_of_disjoint (d.mono_right inter_subset_right),contract_closure_eq,c,
    ←inter_union_distrib_left,combine,isBasis_iff_indep_closure]
  refine ⟨fun ⟨i,z,_⟩ => ⟨i,?_,inter_subset_right⟩,
    fun ⟨i,z,_⟩ => ⟨i,?_,inter_subset_right⟩⟩
  · intro x a
    by_cases b : x ∈ lowCut w t
    · have hh : x ∈ M.closure ((B ∩ layer w t) ∪ lowCut w t) :=
        M.subset_closure _ (gsub g _) (mem_union_right _ b)
      rwa [c] at hh
    exact (z (le_antisymm a (le_of_not_gt b))).1
  exact fun x m => ⟨z (le_of_eq (show w x=t.val from m)),disjoint_left.mp d.symm m⟩

theorem topOfFlag (x : X ∈ flag w) (n : X.Nonempty) :
    ∃ t : range w, X=aboveCut w t ∧ lowCut w t ⊂ X := by
  obtain ⟨i,u⟩ := n
  obtain ⟨z,h,g⟩ := Finset.exists_max_image (enumS X) w ⟨i,memS.mpr u⟩
  have hz := memS.mp h
  refine ⟨⟨w z,z,rfl⟩,Subset.antisymm (fun i b => g i (memS.mpr b))
    (fun i a => by_contra fun b => not_lt.mpr a (x z hz i b)),?_,fun l => lt_irrefl (w z) (l hz)⟩
  intro i a
  exact by_contra fun b => (not_lt.mpr (le_of_lt a)) (x z hz i b)

theorem directSum (g : M.E=univ) (w : α → ℝ) : best M w=(splitM M w).IsBase := by
  funext B
  apply propext
  rw [splitBase]
  constructor
  · exact fun h t => (pieceTest g (greedy g h (lowClass _ _))).mpr (greedy g h (upClass _ _))
  intro h
  have f (X) (x : X ∈ flag w) : M.IsBasis (B ∩ X) X := by
    suffices ∀ k : ℕ, ∀ Y ∈ flag w, Y.ncard ≤ k → M.IsBasis (B ∩ Y) Y from this _ _ x le_rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Y y p
      rcases Y.eq_empty_or_nonempty with rfl|a
      · simp
      obtain ⟨t,e,l⟩ := topOfFlag y a
      have j := ih _ ((ncard_lt_ncard l).trans_le p) _ (lowClass w t) le_rfl
      rw [e]
      exact (pieceTest g j).mp (h t)
  have b : M.IsBase B := by
    rw [←isBasis_ground_iff,g]
    simpa using f univ (by simp [flag])
  exact (greedyIff g).mpr ⟨b,fun _ x => congrArg ENat.toNat (f _ x).encard_eq_eRk⟩

omit [Fintype α] in
theorem flatTest {I : Set α} (h : M.IsBasis I X) :
    M.IsFlat X ↔ ∀ e ∈ M.E, e ∉ X → M.Indep (insert e I) := by
  rw [isFlat_iff_closure_eq,←h.closure_eq_closure]
  constructor
  · intro c e p q
    exact h.indep.insert_indep_iff.mpr (Or.inl ⟨p,c.symm ▸ q⟩)
  intro test
  refine Subset.antisymm ?_ h.subset_closure
  intro e m
  by_contra n
  have a := h.indep.insert_indep_iff.mp (test e (M.closure_subset_ground _ m) n)
  exact a.elim (fun z => z.2 m) (fun z => n (h.subset z))

omit [Fintype α] in
theorem flatParts : (splitM M w).IsFlat X ↔
    ∀ t, (piece M w t).IsFlat (X ∩ layer w t) := by
  obtain ⟨I,h⟩ := (splitM M w).exists_isBasis X (gsub (splitGround _ _) _)
  have all (t) : (piece M w t).IsBasis (I ∩ layer w t) (X ∩ layer w t) :=
    (disjointSigma_isBasis_iff.mp h).1 t
  rw [flatTest h]
  constructor
  · intro p t
    rw [flatTest (all t)]
    intro e a b
    have n : e ∉ X := fun m => b ⟨m,a⟩
    have u := p e (gsub (splitGround _ _) univ (mem_univ _)) n
    have k := (disjointSigma_indep_iff.mp u).1 t
    rwa [insert_inter_of_mem a] at k
  intro p e _ n
  rw [splitM,disjointSigma_indep_iff,totalLayers]
  refine ⟨?_,subset_univ _⟩
  intro t
  by_cases b : e ∈ (piece M w t).E
  · rw [insert_inter_of_mem b]
    exact (flatTest (all t)).mp (p t) _ b (fun h => n h.1)
  rw [insert_inter_of_notMem b]
  exact (all t).indep

def projected (w : α → ℝ) (X : Set α) (t : range w) :=
  X ∩ layer w t ∪ lowCut w t
omit [Fintype α] in
theorem projectedSub (w : α → ℝ) (X : Set α) (t : range w) :
    projected w X t ⊆ aboveCut w t := by
  rw [←combine]
  exact union_subset_union inter_subset_right (Subset.refl _)

omit [Fintype α] in
theorem partInterval (g : M.E=univ) (t : range w) (a : M.IsFlat (aboveCut w t)) :
    (piece M w t).IsFlat (X ∩ layer w t) ↔ M.IsFlat (projected w X t) := by
  have s : layer w t ⊆ (M ／ lowCut w t).E := by
    rw [contract_ground,g]
    exact fun _ p => ⟨mem_univ _,fun l => ne_of_lt l p⟩
  rw [isFlat_iff_closure_eq,piece,restrict_closure_eq _ inter_subset_right s,contract_closure_eq,
    isFlat_iff_closure_eq]
  have k : M.closure (projected w X t) ⊆ aboveCut w t :=
    (M.closure_subset_closure (projectedSub _ _ _)).trans_eq a.closure
  have y := M.subset_closure (projected w X t) (gsub g _)
  rw [←combine] at k
  have d : Disjoint (lowCut w t) (layer w t) :=
    disjoint_left.mpr fun _ p u => ne_of_lt p u
  unfold projected at *
  have z : ∀ x ∈ lowCut w t, x ∉ layer w t := fun _ h => disjoint_left.mp d h
  constructor
  · intro e
    apply Subset.antisymm _ y
    intro x h
    rcases k h with h'|h'
    · by_cases b : x ∈ lowCut w t
      · exact Or.inr b
      exact Or.inl (e ▸ (show x ∈ (M.closure (X ∩ layer w t ∪ lowCut w t) \ lowCut w t) ∩
        layer w t from ⟨⟨h,b⟩,h'⟩))
    exact Or.inr h'
  intro e
  rw [e]
  ext x
  simp only [mem_sdiff,mem_inter_iff,mem_union]
  specialize z x
  tauto

omit [Fintype α] in
theorem rebuilt (w : α → ℝ) (X : Set α) (x : α) :
    x ∈ projected w X ⟨w x,x,rfl⟩ ↔ x ∈ X := by
  simp [projected,lowCut,layer]

omit [Fintype α] in
theorem restore {N : range w → Matroid α} (U : ∀ t, IntervalM (N t) w t) (t : range w) :
    projected w {x | x ∈ (U ⟨w x,x,rfl⟩).val} t=(U t).val := by
  ext x
  have j (h : w x=t.val) : (⟨w x,x,rfl⟩ : range w)=t := Subtype.ext h
  constructor
  · rintro (⟨b,h⟩|b)
    · exact j h ▸ (show x ∈ (U ⟨w x,x,rfl⟩).val from b)
    exact (U t).property.2.1 b
  intro h
  rcases (show w x ≤ t.val from (U t).property.2.2 h).eq_or_lt with e|e
  · exact Or.inl ⟨show x ∈ (U ⟨w x,x,rfl⟩).val by rw [j e];exact h,e⟩
  exact Or.inr e

noncomputable def familyProduct (N : range w → Matroid α) (h : ∀ t X,
    (piece M w t).IsFlat (X ∩ layer w t) ↔ (N t).IsFlat (projected w X t)) :
    FlatM (splitM M w) ≃o ∀ t, IntervalM (N t) w t where
  toFun X t := ⟨projected w X.val t,(h t _).mp ((flatParts.mp X.property) t),
    subset_union_right,projectedSub _ _ _⟩
  invFun U := ⟨{x | x ∈ (U ⟨w x,x,rfl⟩).val},by
    rw [flatParts]
    intro t
    rw [h t _,restore (N:=N) U t]
    exact (U t).property.1⟩
  left_inv X := Subtype.ext (Set.ext (fun x => rebuilt w X.val x))
  right_inv U := funext fun t => Subtype.ext (restore (N:=N) U t)
  map_rel_iff' := by
    intro X Y
    constructor
    · intro h e p
      exact (rebuilt _ _ _).mp (h ⟨w e,e,rfl⟩ ((rebuilt _ _ _).mpr p))
    exact fun h _ => union_subset_union (inter_subset_inter h (Subset.refl _)) (Subset.refl _)

noncomputable def flatProduct (g : M.E=univ) (a : ∀ t : range w, M.IsFlat (aboveCut w t)) :
    FlatM (splitM M w) ≃o ∀ t, IntervalM M w t :=
  familyProduct (fun _ => M) fun t _ => partInterval g t (a t)

omit [Fintype α] in
theorem originalMinor (M : Matroid α) (w : α → ℝ) (t : range w) :
    piece M w t=(M ↾ aboveCut w t) ／ lowCut w t := by
  have d : Disjoint (lowCut w t) (layer w t) :=
    disjoint_left.mpr fun _ p u => ne_of_lt p u
  rw [piece,contract_restrict_eq_restrict_contract _ d,combine]

-- For arbitrary flags take each interval in the lattice of the restriction.
noncomputable def restrictedProduct (M : Matroid α) (w : α → ℝ) :
    FlatM (splitM M w) ≃o ∀ t : range w, IntervalM (M ↾ aboveCut w t) w t := by
  refine familyProduct (fun t : range w => M ↾ aboveCut w t) ?_
  intro t X
  let N := M ↾ aboveCut w t
  let P := lowCut w t.val
  let Y := projected w X t
  have a : Y ⊆ N.E := projectedSub w X t
  have d : Disjoint P (layer w t) := disjoint_left.mpr fun _ p u => ne_of_lt p u
  rw [originalMinor,isFlat_iff_closure_eq,isFlat_iff_closure_eq,contract_closure_eq]
  change N.closure Y \ P=X ∩ layer w t ↔ N.closure Y=Y
  constructor
  · intro e
    refine Subset.antisymm (fun x h => ?_) (N.subset_closure _ a)
    by_cases b : x ∈ P
    · exact Or.inr b
    exact Or.inl (e ▸ (show x ∈ N.closure Y \ P from ⟨h,b⟩))
  intro e
  rw [e]
  ext x
  simp only [Y,projected,mem_sdiff,mem_union,mem_inter_iff,P]
  have z : x ∈ lowCut w t → x ∉ layer w t := fun h => disjoint_left.mp d h
  tauto

-- Proposition 2, L278-286. Index the layers by the distinct weights.
-- [REPAIR] IMPLICIT_GUARD: an interval of the lattice of flats requires
-- both endpoints to be flats there. This condition is used only for
-- the ambient lattice formula. The minor decomposition holds for every
-- flag, as does the displayed order isomorphism using restricted flats.
-- [REPAIR] SAFE_GENERALIZATION: the restricted version also covers cuts
-- which are not flats, by taking flats of each restriction containing the lower cut.
def claim_1 : Prop :=
  ∀ n (M : Matroid (Fin n)), M.E=univ → ∀ w : Fin n → ℝ,
    best M w=(splitM M w).IsBase ∧
    (∀ t : range w, piece M w t=(M ↾ aboveCut w t) ／ lowCut w t) ∧
    ((∀ t : range w, M.IsFlat (lowCut w t) ∧ M.IsFlat (aboveCut w t)) →
      Nonempty (FlatM (splitM M w) ≃o ∀ t, IntervalM M w t)) ∧
    Nonempty (FlatM (splitM M w) ≃o ∀ t : range w, IntervalM (M ↾ aboveCut w t) w t)

theorem prove_claim_1 : claim_1 := by
  intro n M g w
  exact ⟨directSum g w,originalMinor M w,fun a => ⟨flatProduct g (fun t => (a t).2)⟩,
    ⟨restrictedProduct M w⟩⟩

end Audit.A10308
