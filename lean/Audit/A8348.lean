import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8348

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

def claim_1 : Prop := ∀ n (M : Matroid (Fin n)), M.E=univ → ∀ w : Fin n → ℝ,
  (∀ B, M.IsBase B → (best M w B ↔ countsRight M w B)) ∧
  (∀ u, flag w=flag u → best M w=best M u)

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

theorem prove_claim_1 : claim_1 := by
  intro n M g w
  constructor
  · intro B b
    obtain ⟨D,d⟩ := optimum M w
    exact ⟨fun h => levelCount ((greedyIff g).mp h),
      fun l => countsBest b d l (levelCount ((greedyIff g).mp d))⟩
  intro u e
  funext B
  exact propext (by rw [greedyIff g,greedyIff g,e])

omit [Fintype α] in
theorem gsub (g : M.E=univ) (X : Set α) : X ⊆ M.E := by rw [g];exact subset_univ _

theorem flatCriterion (g : M.E=univ) : valid M w ↔ ∀ X ∈ flag w, M.IsFlat X := by
  constructor
  · intro v X t
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm ?_ (M.subset_closure _ (gsub g _))
    intro x h
    by_contra n
    obtain ⟨B,b,m⟩ := v x
    rw [←(greedy g b t).closure_eq_closure] at h
    have z : B ∩ X ⊆ B \ {x} :=
      fun y p => ⟨p.1,fun e => n ((show y=x from e) ▸ p.2)⟩
    exact b.1.indep.notMem_closure_sdiff_of_mem m (M.closure_subset_closure z h)
  intro h x
  obtain ⟨B,b⟩ := optimum M w
  by_cases n : x ∈ B
  · exact ⟨B,b,n⟩
  let T := lowCut w (w x)
  have a : T ∈ flag w := lowClass _ _
  have j : M.Indep (insert x (B ∩ T)) := by
    rw [(greedy g b a).indep.insert_indep_iff,(greedy g b a).closure_eq_closure,(h T a).closure]
    exact Or.inl ⟨gsub g univ (mem_univ _),lt_irrefl (w x)⟩
  obtain ⟨e,m,l,t⟩ := replaceOne b.1 n j
  have c : w x ≤ w e := le_of_not_gt l
  refine ⟨_,⟨t,fun C hC => le_trans ?_ (b.2 C hC)⟩,mem_insert _ _⟩
  rw [costSwap _ n m]
  linarith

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

def claim_2 : Prop :=
  ∀ n (M : Matroid (Fin n)), M.E=univ → ∀ w : Fin n → ℝ,
    best M w=(splitM M w).IsBase ∧
    Nonempty (FlatM (splitM M w) ≃o ∀ t, IntervalM M w t)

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

-- A loopless parallel pair. The intermediate singleton is not a flat.
def pairM : Matroid (Fin 2) := (freeOn (univ : Set Unit)).comap (fun _ => ())
theorem oneBase (i : Fin 2) : pairM.IsBase {i} := by simp [pairM,comap_isBase_iff]
theorem pairGround : pairM.E=univ := by simp [pairM]

theorem extreme {X : Set (Fin 2)} (h : pairM.IsFlat X) : X=∅ ∨ X=univ := by
  rcases X.eq_empty_or_nonempty with e|⟨x,p⟩
  · exact Or.inl e
  right
  have s := pairM.closure_subset_closure (singleton_subset_iff.mpr p)
  rw [(oneBase x).closure_eq,h.closure,pairGround] at s
  exact Subset.antisymm (subset_univ _) s

def order2 (i : Fin 2) : ℝ := i.val

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  obtain ⟨eq,⟨e⟩⟩ := h 2 pairM pairGround order2
  have unique (t : range order2) (x y : IntervalM pairM order2 t) : x=y := by
    by_cases b : order2 0 < t.val
    · have u (X : IntervalM pairM order2 t) : X.val=univ :=
        (extreme X.property.1).resolve_left fun n =>
          (notMem_empty 0) (n ▸ X.property.2.1 b)
      exact Subtype.ext ((u x).trans (u y).symm)
    have u (X : IntervalM pairM order2 t) : X.val=∅ := by
      refine (extreme X.property.1).resolve_right fun n => b ?_
      have le : order2 1 ≤ t.val := X.property.2.2 (n.symm ▸ mem_univ _)
      exact lt_of_lt_of_le (by norm_num [order2]) le
    exact Subtype.ext ((u x).trans (u y).symm)
  let N := splitM pairM order2
  have s : N.closure ∅=N.E := by
    have a : (⟨N.closure ∅,N.isFlat_closure _⟩ : FlatM N)=⟨N.E,N.ground_isFlat⟩ :=
      e.injective (funext fun t => unique t _ _)
    exact congrArg Subtype.val a
  obtain ⟨B,b⟩ := optimum pairM order2
  have non : B.Nonempty := by
    by_contra! n
    rw [n] at b
    exact singleton_ne_empty _ (b.1.eq_of_subset_isBase (oneBase 0) (empty_subset _)).symm
  obtain ⟨x,m⟩ := non
  rw [eq] at b
  exact b.indep.notMem_closure_sdiff_of_mem m
    (N.closure_subset_closure (empty_subset _) (s.symm ▸ b.subset_ground m))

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

variable {P Q : Set α}

def fullChain (M : Matroid α) (w : α → ℝ) :=
  (∀ T ∈ flag w, M.IsFlat T) ∧
  ∀ i ≤ rankOf M univ, ∃ T ∈ flag w, rankOf M T=i

def middle (M : Matroid α) (P Q X : Set α) :=
  M.IsFlat X ∧ P ⊆ X ∧ X ⊆ Q ∧ rankOf M X=rankOf M P+1

def claim_4 : Prop :=
  ∀ n (M : Matroid (Fin n)), M.E=univ → ∀ w u, fullChain M w → fullChain M u →
  ∀ P Q X Y, P ∈ flag w → Q ∈ flag w → X ∈ flag w → Y ∈ flag u →
    middle M P Q X → middle M P Q Y → rankOf M Q=rankOf M P+2 →
    X ≠ Y → flag w \ {X}=flag u \ {Y} →
    (best M w=best M u ↔ X ∪ Y=Q) ∧
    (best M w=fits M (flag w \ {X}) ↔ X ∪ Y=Q) ∧
    (X ∪ Y=Q ↔ ∀ T, M.IsFlat T → P ⊆ T → T ⊆ Q → T=P ∨ T=X ∨ T=Y ∨ T=Q)

theorem rkCast (M : Matroid α) (Z : Set α) : (rankOf M Z : ℕ∞)=M.eRk Z :=
  ENat.natCast_toNat ((M.eRk_le_encard Z).trans_lt (toFinite Z).encard_lt_top).ne

theorem rkMono (M : Matroid α) (s : X ⊆ Y) : rankOf M X ≤ rankOf M Y := by
  have k := M.eRk_mono s
  rw [←rkCast,←rkCast] at k
  exact_mod_cast k

theorem rkCross (g : M.E=univ) (a : M.IsFlat P) (t : e ∉ P) :
    rankOf M (insert e P)=rankOf M P+1 := by
  have h := Matroid.eRk_insert_eq_add_one
    (show e ∈ M.E \ M.closure P by rw [a.closure,g];exact ⟨mem_univ _,t⟩)
  rw [←rkCast,←rkCast] at h
  exact_mod_cast h

theorem rkLt (g : M.E=univ) (a : M.IsFlat P) (s : P ⊆ X) (n : P ≠ X) :
    rankOf M P < rankOf M X := by
  obtain ⟨e,t,u⟩ := not_subset.mp fun b => n (Subset.antisymm s b)
  have k := rkMono M (insert_subset t s)
  rw [rkCross g a u] at k
  exact k

theorem closes (g : M.E=univ) (a : M.IsFlat P) (h : middle M P Q X)
    (p : e ∈ X) (n : e ∉ P) : M.closure (insert e P)=X := by
  by_contra ne
  have l := rkLt g (M.isFlat_closure _) ((M.closure_subset_closure (insert_subset p h.2.1)).trans_eq
    h.1.closure) ne
  have r : rankOf M (M.closure (insert e P))=rankOf M (insert e P) := by simp [rankOf]
  rw [r,rkCross g a n,h.2.2.2] at l
  exact lt_irrefl _ l

theorem diamond (g : M.E=univ) (p : M.IsFlat P) (q : M.IsFlat Q)
    (x : middle M P Q X) (y : middle M P Q Y) (r : rankOf M Q=rankOf M P+2) :
    X ∪ Y=Q ↔ ∀ T, M.IsFlat T → P ⊆ T → T ⊆ Q → T=P ∨ T=X ∨ T=Y ∨ T=Q := by
  constructor
  · intro u T t s h
    by_cases b : T=P
    · exact Or.inl b
    by_cases c : T=Q
    · exact Or.inr (Or.inr (Or.inr c))
    have i := rkLt g p s (Ne.symm b)
    have j := rkLt g t h c
    have m : middle M P Q T := ⟨t,s,h,by omega⟩
    obtain ⟨e,k,a⟩ := not_subset.mp fun l => b (Subset.antisymm l s)
    have z := closes g p m k a
    have w := h k
    rw [←u] at w
    rcases w with v|v
    · exact Or.inr (Or.inl (z.symm.trans (closes g p x v a)))
    exact Or.inr (Or.inr (Or.inl (z.symm.trans (closes g p y v a))))
  intro d
  refine Subset.antisymm (union_subset x.2.2.1 y.2.2.1) ?_
  intro e t
  by_cases b : e ∈ P
  · exact Or.inl (x.2.1 b)
  let T := M.closure (insert e P)
  have a := M.subset_closure (insert e P) (gsub g _)
  have k : e ∈ T := a (mem_insert _ _)
  have s : T ⊆ Q := (M.closure_subset_closure
    (insert_subset t (x.2.1.trans x.2.2.1))).trans_eq q.closure
  rcases d T (M.isFlat_closure _) ((subset_insert _ _).trans a) s with z|z|z|z
  · exact (b (z ▸ k)).elim
  · exact Or.inl (z ▸ k)
  · exact Or.inr (z ▸ k)
  have l : rankOf M T=rankOf M (insert e P) := by simp [T,rankOf]
  rw [z,rkCross g p b] at l
  omega

theorem twoMiddle (g : M.E=univ) (p : M.IsFlat P) (x : middle M P Q X)
    (y : middle M P Q Y) (n : X ≠ Y) : X ∩ Y=P := by
  refine Subset.antisymm ?_ (subset_inter x.2.1 y.2.1)
  intro e h
  exact by_contra fun a => n ((closes g p x h.1 a).symm.trans (closes g p y h.2 a))

theorem cap (b : M.IsBase B) (X : Set α) : (B ∩ X).ncard ≤ rankOf M X := by
  have h := rkMono M (inter_subset_right (s:=B) (t:=X))
  rwa [rankOf,(b.indep.subset inter_subset_left).eRk_eq_encard] at h

theorem breakFit (g : M.E=univ) (t : X ∈ flag w) :
    best M w B ↔ fits M (flag w \ {X}) B ∧ (B ∩ X).ncard=rankOf M X := by
  rw [greedyIff g]
  refine ⟨fun z => ⟨⟨z.1,fun _ h => z.2 _ h.1⟩,z.2 X t⟩,fun z => ⟨z.1.1,?_⟩⟩
  intro F h
  by_cases a : F=X
  · rw [a];exact z.2
  exact z.1.2 _ ⟨h,a⟩

theorem prove_claim_4 : claim_4 := by
  intro n M g w u a b P Q X Y hw hq hx hy x y r nxy e
  let D := flag w \ {X}
  have p := a.1 P hw
  have rx := x.2.2.2
  have ry := y.2.2.2
  have jp : P ∈ D := ⟨hw,fun t => by have k : P=X := t;rw [k] at rx;omega⟩
  have jq : Q ∈ D := ⟨hq,fun t => by have k : Q=X := t;rw [k] at r;omega⟩
  have cut : X ∩ Y=P := twoMiddle g p x y nxy
  have diff (B : Set (Fin n)) : (B ∩ (X ∪ Y)).ncard + (B ∩ P).ncard =
      (B ∩ X).ncard + (B ∩ Y).ncard := by
    rw [←cut,inter_inter_distrib_left,inter_union_distrib_left,ncard_union_add_ncard_inter]
  have fitsW (B) : best M w B ↔ fits M D B ∧ (B ∩ X).ncard=rankOf M X := breakFit g hx
  have fitsU (B) : best M u B ↔ fits M D B ∧ (B ∩ Y).ncard=rankOf M Y := by
    rw [show D=flag u \ {Y} from e];exact breakFit g hy
  have both (h : X ∪ Y=Q) : best M w=fits M D ∧ best M u=fits M D := by
    have sat (B) (m : fits M D B) :
        (B ∩ X).ncard=rankOf M X ∧ (B ∩ Y).ncard=rankOf M Y := by
      have k := diff B
      rw [h,m.2 _ jq,m.2 _ jp] at k
      have := cap m.1 X
      have := cap m.1 Y
      omega
    exact ⟨funext fun B => propext ((fitsW B).trans ⟨And.left,fun m => ⟨m,(sat B m).1⟩⟩),
      funext fun B => propext ((fitsU B).trans ⟨And.left,fun m => ⟨m,(sat B m).2⟩⟩)⟩
  have rev (l : ∀ B, best M u B → best M w B) : X ∪ Y=Q := by
    refine Subset.antisymm (union_subset x.2.2.1 y.2.2.1) ?_
    intro z t
    obtain ⟨B,f,m⟩ := (flatCriterion g).mpr b.1 z
    obtain ⟨d,k⟩ := (fitsU B).mp f
    have i := ((fitsW B).mp (l B f)).2
    have j := diff B
    rw [d.2 _ jp,i,k] at j
    by_contra ne
    have strict : B ∩ (X ∪ Y) ⊂ B ∩ Q :=
      ⟨inter_subset_inter (Subset.refl _) (union_subset x.2.2.1 y.2.2.1),fun c => ne (c ⟨m,t⟩).2⟩
    have q := ncard_lt_ncard strict
    rw [d.2 _ jq] at q
    omega
  exact ⟨⟨fun h => rev (by rw [h];exact fun _ => id),fun h => (both h).1.trans (both h).2.symm⟩,
    ⟨fun h => rev (fun B m => by rw [h];exact ((fitsU B).mp m).1),fun h => (both h).1⟩,
    diamond g p (a.1 _ hq) x y r⟩

abbrev Face (α : Type) := Finset (Set α)
def chain (C : Face α) : Prop :=
  (∀ X ∈ C, X.Nonempty ∧ X ≠ univ) ∧ (∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X)
def face (M : Matroid α) (C : Face α) :=
  chain C ∧ C.Nonempty ∧ ∀ X ∈ C, M.IsFlat X ∧ X ≠ M.closure ∅
noncomputable def fine (w : α → ℝ) : Face α :=
  enumS {X ∈ flag w | X.Nonempty ∧ X ≠ univ}
def sph (w : α → ℝ) := (∑ x, w x)=0 ∧ (∑ x, (w x)^2)=1
noncomputable def vec (C : Face α) (a : Set α → ℝ) (x : α) :=
  ∑ X ∈ C, if x ∈ X then 0 else a X
def pos (C : Face α) (a : Set α → ℝ) := ∀ X ∈ C, 0 < a X
def translates (w u : α → ℝ) := ∀ x y, w y-w x=u y-u x
-- Indicator rays modulo constant vectors. The cones are simplicial,
-- their spherical interiors are the cells indexed by nonempty chains.
def realization (M : Matroid α) :=
  (∀ w, sph w → valid M w →
    face M (fine w) ∧ ∃ a, pos (fine w) a ∧ translates w (vec (fine w) a)) ∧
  ∀ C, face M C →
    (∀ a b, translates (vec C a) (vec C b) → ∀ X ∈ C, a X=b X) ∧
    ∀ a, pos C a → fine (vec C a)=C ∧ valid M (vec C a) ∧
      ∃ w, sph w ∧ valid M w ∧ fine w=C ∧ ∃ k : ℝ, 0 < k ∧
        ∀ x y, w y-w x=k*(vec C a y-vec C a x)
def claim_3 : Prop :=
  ∀ n (M : Matroid (Fin n)), M.E=univ →
    (∀ w, valid M w ↔ ∀ X ∈ flag w, M.IsFlat X) ∧ realization M

variable {D : Face α} {a : Set α → ℝ}
theorem memFine : X ∈ fine w ↔ X ∈ flag w ∧ X.Nonempty ∧ X ≠ univ := memS
theorem fineChain (w : α → ℝ) : chain (fine w) := by
  refine ⟨fun _ h => (memFine.mp h).2,?_⟩
  intro X h Y k
  by_contra! s
  obtain ⟨x,p,n⟩ := not_subset.mp s.1
  obtain ⟨y,q,m⟩ := not_subset.mp s.2
  exact lt_asymm ((memFine.mp h).1 x p y m) ((memFine.mp k).1 y q x n)

def boundary (w : α → ℝ) (X : Set α) (x y : α) :=
  x ∈ X ∧ y ∉ X ∧ (∀ z ∈ X, w z ≤ w x) ∧ (∀ z ∉ X, w y ≤ w z)

theorem haveBoundary (v : X ∈ fine w) : ∃ x y, boundary w X x y := by
  obtain ⟨_,⟨i,p⟩,n⟩ := memFine.mp v
  obtain ⟨j,t⟩ := nonempty_compl.mpr n
  obtain ⟨x,h,a⟩ := Finset.exists_max_image (enumS X) w ⟨i,memS.mpr p⟩
  obtain ⟨y,k,b⟩ := Finset.exists_min_image (enumS Xᶜ) w ⟨j,memS.mpr t⟩
  exact ⟨x,y,memS.mp h,memS.mp k,fun z m => a z (memS.mpr m),fun z m => b z (memS.mpr m)⟩

omit [Fintype α] in
theorem uniqueCut {x y : α} (b : boundary w X x y) (t : Y ∈ flag w)
    (p : x ∈ Y) (q : y ∉ Y) : X=Y := by
  exact Subset.antisymm (fun z m => by_contra fun n => (not_lt.mpr (b.2.2.1 z m)) (t _ p _ n))
    (fun z m => by_contra fun n => (not_lt.mpr (b.2.2.2 z n)) (t _ m _ q))

omit [Fintype α] in
theorem intervalGap {x y : α} (b : boundary w X x y) (v : X ∈ D)
    (sub : ∀ Y ∈ D, Y ∈ flag w) (a : Set α → ℝ) :
    vec D a y-vec D a x=a X := by
  unfold vec
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single X]
  · simp [b.1,b.2.1]
  · intro Y t n
    have u : x ∈ Y ↔ y ∈ Y := by
      constructor
      · exact fun p => by_contra fun q => n (uniqueCut b (sub _ t) p q).symm
      exact fun p => by_contra fun q => lt_asymm (sub Y t _ p _ q) (sub X v _ b.1 _ b.2.1)
    simp [u]
  exact fun n => (n v).elim

theorem coneFlag (c : chain D) (p : pos D a) : fine (vec D a)=D := by
  have sub (X) (t : X ∈ D) : X ∈ flag (vec D a) := by
    intro x hx y hy
    unfold vec
    apply Finset.sum_lt_sum
    · intro Y u
      by_cases m : y ∈ Y
      · have h : x ∈ Y := (c.2 X t Y u).elim (fun s => s hx) (fun s => (hy (s m)).elim)
        simp [h,m]
      by_cases h : x ∈ Y <;> simp [m,h,(p Y u).le]
    exact ⟨X,t,by simp [hx,hy,p _ t]⟩
  apply Finset.Subset.antisymm _ (fun X t => memFine.mpr ⟨sub _ t,c.1 _ t⟩)
  intro X t
  obtain ⟨x,y,b⟩ := haveBoundary t
  by_contra n
  refine (not_le.mpr ((memFine.mp t).1 x b.1 y b.2.1)) ?_
  apply Finset.sum_le_sum
  intro Y u
  by_cases k : x ∈ Y
  · have h : y ∈ Y := by_contra fun m => n ((uniqueCut b (sub _ u) k m).symm ▸ u)
    simp [k,h]
  by_cases h : y ∈ Y <;> simp [k,h,(p Y u).le]

theorem raysIndependent (c : chain D) (a b : Set α → ℝ)
    (eq : translates (vec D a) (vec D b)) (X) (t : X ∈ D) : a X=b X := by
  let v := vec D (fun _ => 1)
  have m : fine v=D := coneFlag c (fun _ _ => zero_lt_one)
  have sub (Y) (u : Y ∈ D) : Y ∈ flag v := (memFine.mp (m.symm ▸ u)).1
  obtain ⟨x,y,h⟩ := haveBoundary (show X ∈ fine v by rw [m];exact t)
  exact (intervalGap h t sub a).symm.trans ((eq x y).trans (intervalGap h t sub b))

omit [Fintype α] in
theorem adjacent (w : α → ℝ) (X : Set α) {x y i j : α}
    (a : boundary w X x y) (b : boundary w X i j) : w y-w x=w j-w i := by
  rw [le_antisymm (a.2.2.2 _ b.2.1) (b.2.2.2 _ a.2.1),
    le_antisymm (b.2.2.1 _ a.1) (a.2.2.1 _ b.1)]

theorem recover (w : α → ℝ) : ∃ a, pos (fine w) a ∧ translates w (vec (fine w) a) := by
  have chooseGap (X) (t : X ∈ fine w) :
      ∃ d : ℝ, 0 < d ∧ ∀ x y, boundary w X x y → w y-w x=d := by
    obtain ⟨x,y,b⟩ := haveBoundary t
    exact ⟨_,sub_pos.mpr ((memFine.mp t).1 x b.1 y b.2.1),fun _ _ b' => adjacent w X b' b⟩
  choose! a p s using chooseGap
  let u := vec (fine w) a
  have eq : fine u=fine w := coneFlag (fineChain w) p
  have mono (i j) (e : w i ≤ w j) : u i ≤ u j := by
    by_contra! h
    have t : aboveCut u (u j) ∈ fine u :=
      memFine.mpr ⟨upClass _ _,⟨j,le_refl (u j)⟩,fun z => (not_le.mpr h) (show i ∈ aboveCut u (u j) by rw [z];trivial)⟩
    rw [eq] at t
    exact not_lt.mpr e ((memFine.mp t).1 j (le_refl (u j)) i (not_le.mpr h))
  have pairs (k : ℕ) : ∀ x y, w x ≤ w y → (lowCut w (w y)).ncard ≤ k →
      w y-w x=u y-u x := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y l h
      rcases l.eq_or_lt with e|e
      · rw [le_antisymm (mono x y e.le) (mono y x e.ge),e,sub_self,sub_self]
      let T := lowCut w (w y)
      have t : T ∈ fine w := memFine.mpr ⟨lowClass _ _,⟨x,e⟩,fun z =>
        lt_irrefl (w y) (show y ∈ T by rw [z];trivial)⟩
      obtain ⟨i,m,b⟩ := Finset.exists_max_image (enumS T) w ⟨x,memS.mpr e⟩
      have d : boundary w T i y := ⟨memS.mp m,lt_irrefl (w y),fun _ r => b _ (memS.mpr r),
        fun _ r => le_of_not_gt r⟩
      have r : lowCut w (w i) ⊂ T :=
        ⟨fun j z => lt_trans (show w j < w i from z) (show w i < w y from d.1),fun v => lt_irrefl (w i) (v d.1)⟩
      have q := ih _ ((ncard_lt_ncard r).trans_le h) x i (b x (memS.mpr e)) le_rfl
      have z : u y-u i=a T := intervalGap d t (fun _ t => (memFine.mp t).1) a
      linarith [s T t i y d]
  refine ⟨a,p,fun x y => ?_⟩
  rcases le_total (w x) (w y) with l|l
  · exact pairs _ x y l le_rfl
  change w y-w x=u y-u x
  linarith [pairs _ y x l le_rfl]

theorem lowerLevels (n : (fine w).Nonempty) : ∃ x y, w x < w y := by
  obtain ⟨X,h⟩ := n
  obtain ⟨t,⟨x,xm⟩,u⟩ := memFine.mp h
  obtain ⟨y,b⟩ := nonempty_compl.mpr u
  exact ⟨x,y,t _ xm _ b⟩

theorem sphFine (s : sph w) : (fine w).Nonempty := by
  by_contra z
  have m (x y) : w x ≤ w y := by
    by_contra! h
    exact z ⟨aboveCut w (w y),memFine.mpr ⟨upClass _ _,⟨y,le_refl (w y)⟩,fun a =>
      not_le.mpr h (show x ∈ aboveCut w (w y) by rw [a];trivial)⟩⟩
  have null (x) : w x=0 := by
    let : Nonempty α := ⟨x⟩
    have eq : (∑ y, w y)=∑ _ : α, w x :=
      Finset.sum_congr rfl fun y _ => le_antisymm (m y x) (m x y)
    rw [s.1,Finset.sum_const,nsmul_eq_mul,eq_comm,mul_eq_zero] at eq
    exact eq.resolve_left (by simp)
  simpa [null] using s.2

theorem sphereScale (n : (fine w).Nonempty) :
    ∃ u, sph u ∧ fine u=fine w ∧ ∃ k : ℝ, 0 < k ∧ ∀ x y, u y-u x=k*(w y-w x) := by
  obtain ⟨x,y,l⟩ := lowerLevels n
  let : Nonempty α := ⟨x⟩
  let c := (∑ i, w i)/(Fintype.card α:ℝ)
  let b := fun i => w i-c
  have z : ∑ i, b i=0 := by
    simp only [b,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c]
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  let S := ∑ i, (b i)^2
  have p : 0 < S := by
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    by_cases h : b x=0
    · exact ⟨y,Finset.mem_univ _,sq_pos_of_ne_zero (by unfold b at *;linarith)⟩
    exact ⟨x,Finset.mem_univ _,sq_pos_of_ne_zero h⟩
  let k := (Real.sqrt S)⁻¹
  have kp : 0 < k := by unfold k;positivity
  let u := fun i => k*b i
  have e (x y) : u y-u x=k*(w y-w x) := by unfold u b;ring
  refine ⟨u,⟨by simp [u,←Finset.mul_sum,z],?_⟩,?_,k,kp,e⟩
  · simp only [u,mul_pow,←Finset.mul_sum]
    change ((Real.sqrt S)⁻¹)^2*S=1
    rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have t (i j) : u i < u j ↔ w i < w j := by
    rw [←sub_pos,e,mul_pos_iff_of_pos_left kp,sub_pos]
  ext T
  simp only [memFine,flag,mem_ofPred_eq,t]

theorem validFine (g : M.E=univ) (a : M.IsFlat ∅) (h : ∀ X ∈ fine w, M.IsFlat X) :
    valid M w := by
  rw [flatCriterion g]
  intro X x
  by_cases e : X=∅
  · exact e.symm ▸ a
  by_cases n : X=univ
  · rw [n,←g];exact M.ground_isFlat
  exact h _ (memFine.mpr ⟨x,nonempty_iff_ne_empty.mpr e,n⟩)

theorem looplessRealization (g : M.E=univ) (a : M.IsFlat ∅) : realization M := by
  constructor
  · intro w s v
    refine ⟨⟨fineChain w,sphFine s,fun X t => ?_⟩,recover w⟩
    obtain ⟨p,n,_⟩ := memFine.mp t
    exact ⟨(flatCriterion g).mp v X p,by rw [a.closure];exact n.ne_empty⟩
  intro C h
  refine ⟨raysIndependent h.1,?_⟩
  intro b t
  have k := coneFlag h.1 t
  have good (w : α → ℝ) (u : fine w=C) : valid M w :=
    validFine g a fun X m => (h.2.2 X (u ▸ m)).1
  obtain ⟨v,s,e,z⟩ := sphereScale (w:=vec C b) (by rw [k];exact h.2.1)
  exact ⟨k,good _ k,v,s,good _ (e.trans k),e.trans k,z⟩

theorem looplessPair : pairM.IsFlat ∅ := by
  rw [flatTest (by simp : pairM.IsBasis ∅ ∅)]
  exact fun e _ _ => by simpa using (oneBase e).indep

-- The equivalence about valid flags holds even with loops. Only the
-- geometric consequence needs a qualification in this example.
theorem refute_claim_3 : ¬claim_3 := by
  intro h
  let I : Set (Fin 3) := {1,2}
  let X : Set (Fin 3) := {0,1}
  let N := uniqueBaseOn I (univ : Set (Fin 3))
  have g : N.E=univ := uniqueBaseOn_ground
  have a : N.IsFlat X := by
    have i : N.IsBasis (X ∩ I) X := (uniqueBaseOn_isBasis_iff (subset_univ _)).mpr rfl
    apply (flatTest i).mpr
    intro e _ p
    rw [show N=uniqueBaseOn I univ from rfl,uniqueBaseOn_indep_iff (subset_univ _)]
    exact insert_subset (by fin_cases e <;> simp [X,I] at *) inter_subset_right
  have ne : X ≠ N.closure ∅ := by
    have u : N.Indep ({1} : Set (Fin 3)) :=
      (uniqueBaseOn_indep_iff (subset_univ _)).mpr (by simp [I])
    have t := u.notMem_closure_sdiff_of_mem (mem_singleton_iff.mpr (rfl : (1 : Fin 3)=1))
    simp only [sdiff_self] at t
    intro e
    exact t (e ▸ (by simp [X] : (1 : Fin 3) ∈ X))
  have c : face N {X} := by
    have z : X ≠ univ := fun e => (by simp [X] : (2 : Fin 3) ∉ X) (e.symm ▸ mem_univ _)
    simp [face,chain,z,a,ne,show X.Nonempty from ⟨0,by simp [X]⟩]
  have v := ((h 3 N g).2.2 _ c).2 (fun _ => 1) (fun _ _ => zero_lt_one)
  obtain ⟨B,b,t⟩ := v.2.1 0
  have sub : B ⊆ I := (uniqueBaseOn_indep_iff (subset_univ _)).mp b.1.indep
  exact (by simp [I] : (0 : Fin 3) ∉ I) (sub t)

variable {n : ℕ}
abbrev Ed (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Dist (n : ℕ) := Fin n → Fin n → ℝ
noncomputable def pole (i : Fin n) : Fin n → ℝ := Pi.single i 1
noncomputable def col (e : Ed n) := pole e.val.1-pole e.val.2
noncomputable def ew (d : Dist n) (e : Ed n) := d e.val.1 e.val.2

-- The real oriented incidence matrix represents the cycle matroid of K_n.
theorem columnRank {I : Set (Ed n)} (h : LinearIndepOn ℝ col I) :
    Module.finrank ℝ (Submodule.span ℝ (col '' I))=I.ncard := by
  rw [image_eq_range,finrank_span_eq_card h.linearIndependent,
    ←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

def graphic (n : ℕ) : Matroid (Ed n) :=
  (IndepMatroid.ofFinite finite_univ (LinearIndepOn ℝ col) (linearIndepOn_empty _ _)
    (fun _ _ h s => h.mono s) (by
      intro I J h k t
      by_contra b
      have le : Submodule.span ℝ (col '' J) ≤ Submodule.span ℝ (col '' I) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e,p,rfl⟩
        by_contra v
        exact b ⟨e,p,fun m => v (Submodule.subset_span (mem_image_of_mem col m)),h.insert v⟩
      have a := Submodule.finrank_mono le
      rw [columnRank h,columnRank k] at a
      exact not_le.mpr t a) (fun _ _ => subset_univ _)).matroid

def dissimilar (d : Dist n) := (∀ i, d i i=0) ∧ ∀ i j, d i j=d j i
def ultra (d : Dist n) := ∀ i j k, d i j ≤ max (d i k) (d j k)
def tri (d : Dist n) := ∀ i j k, i ≠ j → d i j ≤ max (d i k) (d j k)
def claim_5 : Prop := ∀ n (d : Dist n), dissimilar d →
    (ultra d ↔ valid (graphic n) (ew d))

variable {d : Dist n} {T : Set (Ed n)} {i j k : Fin n}
theorem graphicGround (n) : (graphic n).E=univ := rfl
theorem graphicIndep {I : Set (Ed n)} : (graphic n).Indep I ↔ LinearIndepOn ℝ col I := by
  rw [graphic,IndepMatroid.matroid_indep_iff]
  rfl

theorem graphicFlat : (graphic n).IsFlat T ↔
    ∀ e, col e ∈ Submodule.span ℝ (col '' T) → e ∈ T := by
  obtain ⟨I,h⟩ := (graphic n).exists_isBasis T (subset_univ _)
  have b := graphicIndep.mp h.indep
  have le : Submodule.span ℝ (col '' T) ≤ Submodule.span ℝ (col '' I) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,p,rfl⟩
    by_contra v
    have m : e ∉ I := fun t => v (Submodule.subset_span (mem_image_of_mem col t))
    exact (h.insert_dep ⟨p,m⟩).not_indep (graphicIndep.mpr (b.insert v))
  rw [flatTest h]
  constructor
  · intro a e m
    by_contra k
    have j := graphicIndep.mp (a e (mem_univ _) k)
    exact k (h.subset ((linearIndepOn_insert_iff.mp j).2 (le m)))
  intro p e _ k
  exact graphicIndep.mpr (b.insert (fun m => k (p _ (Submodule.span_mono
    (image_mono h.subset) m))))

theorem tripleCol (s : dissimilar d) (t : ℝ) (l : d i j < t) :
    pole i-pole j ∈ Submodule.span ℝ (col '' lowCut (ew d) t) := by
  rcases lt_trichotomy i j with a|a|a
  · exact Submodule.subset_span ⟨⟨(i,j),a⟩,l,rfl⟩
  · rw [a,sub_self];exact Submodule.zero_mem _
  rw [←neg_sub]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(j,i),a⟩,(s.2 j i).trans_lt l,rfl⟩)

theorem separates (C : Set (Fin n))
    (same : ∀ e ∈ T, e.val.1 ∈ C ↔ e.val.2 ∈ C)
    (iC : i ∈ C) (jC : j ∉ C) :
    pole i-pole j ∉ Submodule.span ℝ (col '' T) := by
  have eval (x) : ∑ k ∈ enumS C, pole x k=if x ∈ C then 1 else 0 := by
    simp [pole,Pi.single_apply,memS]
  intro h
  have z : ∑ k ∈ enumS C, (pole i-pole j) k=0 := by
    apply Submodule.span_induction (p:=fun u _ => ∑ k ∈ enumS C, u k=0) _ _ _ _ h
    · rintro _ ⟨x,m,rfl⟩
      simp only [col,Pi.sub_apply,Finset.sum_sub_distrib,eval,same x m,sub_self]
    · simp
    · intro a b _ _ ha hb
      simp [Finset.sum_add_distrib,ha,hb]
    intro a b _ hb
    simp [←Finset.mul_sum,hb]
  simp [Finset.sum_sub_distrib,eval,iC,jC] at z

theorem fanIff (s : dissimilar d) : valid (graphic n) (ew d) ↔ tri d := by
  rw [flatCriterion (graphicGround n)]
  constructor
  · intro a i j k ne
    by_contra! b
    let t := d i j
    have c := (graphicFlat.mp (a _ (lowClass _ t)))
    have p := tripleCol s t ((max_lt_iff.mp b).1)
    have q := tripleCol s t ((max_lt_iff.mp b).2)
    rcases lt_or_gt_of_ne ne with v|v
    · have m : d i j < t := c ⟨(i,j),v⟩ (by
        change pole i-pole j ∈ _
        simpa using Submodule.sub_mem _ p q)
      exact lt_irrefl _ m
    have m : d j i < t := c ⟨(j,i),v⟩ (by
      change pole j-pole i ∈ _
      simpa using Submodule.sub_mem _ q p)
    rw [s.2 j i] at m
    exact lt_irrefl _ m
  intro a T h
  apply graphicFlat.mpr
  intro e t
  by_contra u
  let C := {x | x=e.val.1 ∨ d e.val.1 x < ew d e}
  have close (x y) (i : x ∈ C) (l : d x y < ew d e) : y ∈ C := by
    by_cases z : y=e.val.1
    · exact Or.inl z
    right
    rcases i with rfl|p
    · exact l
    exact (a e.val.1 y x (Ne.symm z)).trans_lt (max_lt p (by rwa [s.2]))
  apply separates C _ (Or.inl rfl) _ t
  · intro b v
    have p : d b.val.1 b.val.2 < ew d e := h b v e u
    exact ⟨fun m => close _ _ m p,fun m => close _ _ m (by rw [s.2];exact p)⟩
  exact fun z => z.elim (ne_of_gt e.property) (lt_irrefl _)

-- For repeated indices the literal condition additionally requires
-- nonnegative off-diagonal entries. On triangles no sign condition is needed.
theorem repeatIff (s : dissimilar d) :
    ultra d ↔ valid (graphic n) (ew d) ∧ ∀ x y, 0 ≤ d x y := by
  rw [fanIff s]
  constructor
  · intro h
    refine ⟨fun i j k _ => h i j k,fun x y => ?_⟩
    simpa only [s.1,max_self] using h x x y
  rintro ⟨h,p⟩ x y z
  by_cases a : x=y
  · subst y
    rw [s.1,max_self]
    exact p _ _
  exact h x y z a

theorem refute_claim_5 : ¬claim_5 := by
  intro h
  let d : Dist 2 := fun x y => if x=y then 0 else -1
  have s : dissimilar d := ⟨by simp [d],by intro i j;simp [d,eq_comm]⟩
  have g : tri d := by
    intro i j k p
    apply le_max_of_le_left
    simp only [d,ite_eq_right p]
    split <;> norm_num
  have u := (h 2 d s).mpr ((fanIff s).mpr g)
  have v := ((repeatIff s).mp u).2 0 1
  norm_num [d] at v

-- Exact scope of the geometric consequence, also allowing a lattice
-- with no proper flats (the realization is then empty).
theorem realizesIff (g : M.E=univ) :
    realization M ↔ M.IsFlat ∅ ∨
      ∀ T, M.IsFlat T → T=M.closure ∅ ∨ T=univ := by
  have bottom (u : ∃ w, valid M w) : M.IsFlat ∅ := by
    obtain ⟨w,v⟩ := u
    exact (flatCriterion g).mp v _ (by simp [flag])
  constructor
  · intro r
    by_cases z : M.IsFlat ∅
    · exact Or.inl z
    right
    intro X t
    by_contra! bad
    have n : X.Nonempty := nonempty_iff_ne_empty.mpr (fun e => z (e ▸ t))
    have h : face M {X} := by simp [face,chain,t,bad.1,bad.2,n]
    exact z (bottom ⟨_,((r.2 _ h).2 (fun _ => 1) (fun _ _ => zero_lt_one)).2.1⟩)
  rintro (p|p)
  · exact looplessRealization g p
  by_cases z : M.IsFlat ∅
  · exact looplessRealization g z
  refine ⟨fun w _ v => (z (bottom ⟨w,v⟩)).elim,?_⟩
  intro C h
  obtain ⟨X,t⟩ := h.2.1
  obtain ⟨f,u⟩ := h.2.2 _ t
  exact ((h.1.1 X t).2 ((p X f).resolve_left u)).elim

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

end Audit.A8348
