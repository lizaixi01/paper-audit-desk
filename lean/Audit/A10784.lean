import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10784

open Finset Module Submodule
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {k : ℕ}

variable (C : ι → Fin k → K)

noncomputable def space (S : Finset ι) : Submodule K (Fin k → K) :=
  Submodule.span K (C '' (S : Set ι))

noncomputable def nz {α : Type} [Fintype α] (x : α → K) := univ.filter fun i => x i ≠ 0

omit [Fintype ι] [DecidableEq ι] in
theorem mem_space {S : Finset ι} {i : ι} (hi : i ∈ S) : C i ∈ space C S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem space_le {S : Finset ι} {W : Submodule K (Fin k → K)} :
    space C S ≤ W ↔ ∀ i ∈ S, C i ∈ W := by
  constructor
  · exact fun h i hi => h (mem_space C hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

omit [Fintype ι] [DecidableEq ι] in
theorem space_mono {S T : Finset ι} (h : S ⊆ T) : space C S ≤ space C T :=
  (space_le C).mpr fun _ hi => mem_space C (h hi)

omit [DecidableEq ι] in
theorem mem_nz {x : ι → K} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_mem_space (S : Finset ι) (a : ι → K) :
    ∑ i ∈ S, a i • C i ∈ space C S :=
  (space C S).sum_mem fun _ hi => (space C S).smul_mem _ (mem_space C hi)

omit [DecidableEq ι] in
theorem sum_support (a : ι → K) :
    (∑ i ∈ nz a, a i • C i) = ∑ i, a i • C i :=
  sum_filter_of_ne fun i _ hi h => hi (by simp [h])

omit [DecidableEq ι] in
theorem nz_empty {a : ι → K} : nz a = ∅ ↔ a = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem,mem_nz,funext_iff]

variable [Fintype K]

noncomputable def nbr (J : Finset ι) (I : Finset (Fin k)) : Finset ι :=
  J.filter (fun j => ∃ i ∈ I, C j i ≠ 0)

def hall (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ S ⊆ I, S.card ≤ (nbr C J S).card

def strictHall (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ S ⊆ I, S.Nonempty → S.card < (nbr C J S).card

def hasMatch (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∃ f : I → ι, Function.Injective f ∧ ∀ i, f i ∈ J ∧ C (f i) i.val ≠ 0

def perfect (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  hasMatch C I J ∧ I.card = J.card

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_mem {J : Finset ι} {I : Finset (Fin k)} {j : ι} :
    j ∈ nbr C J I ↔ j ∈ J ∧ ∃ i ∈ I, C j i ≠ 0 := mem_filter

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_mono {J : Finset ι} {S I : Finset (Fin k)} (h : S ⊆ I) :
    nbr C J S ⊆ nbr C J I := by
  intro j hj
  obtain ⟨hj,i,hi,hne⟩ := (nbr_mem C).mp hj
  exact (nbr_mem C).mpr ⟨hj,i,h hi,hne⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_subset (J : Finset ι) (I : Finset (Fin k)) : nbr C J I ⊆ J := filter_subset _ _

omit [Fintype K] [Fintype ι] in
theorem hall_match (I : Finset (Fin k)) (J : Finset ι) :
    hall C I J ↔ hasMatch C I J := by
  let T : I → Finset ι := fun i => J.filter (fun j => C j i.val ≠ 0)
  have he (S : Finset I) : S.biUnion T = nbr C J (S.image Subtype.val) := by
    ext j
    simp only [T,mem_biUnion,mem_filter,nbr_mem,mem_image]
    constructor
    · rintro ⟨i,hi,hj,hn⟩
      exact ⟨hj,i.val,⟨i,hi,rfl⟩,hn⟩
    rintro ⟨hj,_,⟨i,hi,rfl⟩,hn⟩
    exact ⟨i,hi,hj,hn⟩
  have hiff := all_card_le_biUnion_card_iff_exists_injective T
  have hm : hasMatch C I J ↔ ∃ f, Function.Injective f ∧ ∀ i, f i ∈ T i := by
    simp only [hasMatch,T,mem_filter]
  rw [hm,← hiff]
  constructor
  · intro h S
    rw [he,← card_image_of_injective S (Subtype.val_injective)]
    apply h
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  intro h S hs
  let U := I.attach.filter (fun i => i.val ∈ S)
  have hu : U.image Subtype.val = S := by
    ext i
    constructor
    · rintro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    intro hi
    exact mem_image.mpr ⟨⟨i,hs hi⟩, mem_filter.mpr ⟨mem_attach _ _,hi⟩,rfl⟩
  have hh := h U
  rw [he,← card_image_of_injective U (Subtype.val_injective),hu] at hh
  exact hh

omit [Fintype K] [Fintype ι] in
theorem matched_minor {I : Finset (Fin k)} {J : Finset ι} (h : hall C I J) :
    ∃ T ⊆ J, perfect C I T := by
  obtain ⟨f,hi,hf⟩ := (hall_match C I J).mp h
  refine ⟨univ.image f,?_,⟨f,hi,fun i => ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(hf i).2⟩⟩,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (hf i).1
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]

def submat (I : Finset (Fin k)) (J : Finset ι) : Matrix I J K :=
  Matrix.of fun i j => C j.val i.val

def graphGP : Prop :=
  ∀ I : Finset (Fin k), ∀ J : Finset ι, perfect C I J → Function.Bijective (submat C I J).mulVec

noncomputable def unionN (J : Finset ι) := J.biUnion fun j => nz (C j)

noncomputable def combine (μ : ι → K) : Fin k → K := ∑ j, μ j • C j

def eliminated (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∃ μ : ι → K, nz μ = J ∧ I = unionN C J \ nz (combine C μ)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem union_mem {J : Finset ι} {i : Fin k} :
    i ∈ unionN C J ↔ ∃ j ∈ J, C j i ≠ 0 := by simp only [unionN,mem_biUnion,mem_nz]

omit [Fintype K] [DecidableEq ι] in
theorem combo_supported (μ : ι → K) :
    nz (combine C μ) ⊆ unionN C (nz μ) := by
  intro i hi
  by_contra hn
  apply mem_nz.mp hi
  rw [combine,Finset.sum_apply i _ (fun j => μ j • C j)]
  apply sum_eq_zero
  intro j _
  by_cases h : μ j = 0
  · simp [h]
  have hz : C j i = 0 := not_ne_iff.mp (fun he => hn
    ((union_mem C).mpr ⟨j,mem_nz.mpr h,he⟩))
  simp [hz]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_inhabited {S : Finset (Fin k)} {J : Finset ι}
    (hs : S ⊆ unionN C J) (hn : S.Nonempty) : (nbr C J S).Nonempty := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,he⟩ := (union_mem C).mp (hs hi)
  exact ⟨j,(nbr_mem C).mpr ⟨hj,i,hi,he⟩⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem tight_neighborhood {I : Finset (Fin k)} {J : Finset ι}
    (hs : I ⊆ unionN C J) (hh : ¬ strictHall C I J) :
    ∃ S ⊆ I, S.Nonempty ∧ S.card = (nbr C J S).card ∧ hall C S (nbr C J S) := by
  unfold strictHall at hh
  push Not at hh
  let B := I.powerset.filter fun S => S.Nonempty ∧ (nbr C J S).card ≤ S.card
  have hb : B.Nonempty := by
    obtain ⟨S,hS,hn,hc⟩ := hh
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hS,hn,hc⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image B Finset.card hb
  obtain ⟨hsub,hn,hc⟩ := mem_filter.mp hS
  have hsi := mem_powerset.mp hsub
  have less (T) (ht : T ⊆ S) (hn : T.Nonempty) (hl : T.card < S.card) :
      T.card < (nbr C J T).card := by
    by_contra! hb
    exact hl.not_ge (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hsi),hn,hb⟩))
  have he : S.card = (nbr C J S).card := by
    have hpos := card_pos.mpr (nbr_inhabited C (hsi.trans hs) hn)
    obtain ⟨i,hi⟩ := hn
    by_cases hu : 1 < S.card
    · have h1 := card_erase_of_mem hi
      have hle := less (S.erase i) (erase_subset _ _) (card_pos.mp (by omega)) (by omega)
      have h2 := card_le_card (nbr_mono C (J := J) (erase_subset i S))
      omega
    omega
  refine ⟨S,hsi,hn,he,?_⟩
  intro T ht
  have heq : nbr C (nbr C J S) T = nbr C J T := by
    ext j
    rw [nbr_mem,nbr_mem,nbr_mem]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨(nbr_mem C).mp (nbr_mono C ht ((nbr_mem C).mpr h)),h.2⟩⟩
  rw [heq]
  by_cases h0 : T.Nonempty
  · rcases lt_or_eq_of_le (card_le_card ht) with hl|he'
    · exact (less T ht h0 hl).le
    rw [eq_of_subset_of_card_le ht he'.ge]
    exact he.le
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty]
  exact Nat.zero_le _

omit [Fintype K] [DecidableEq ι] in
theorem neighbor_eq {μ : ι → K} (S : Finset (Fin k)) :
    (submat C S (nbr C (nz μ) S)).mulVec (fun j => μ j.val) =
      fun i => combine C μ i.val := by
  funext i
  let T := nbr C (nz μ) S
  change (∑ j : T, C j.val i.val * μ j.val) = (∑ j, μ j • C j) i.val
  rw [sum_coe_sort T (fun j => C j i.val * μ j),Finset.sum_apply _ _ (fun j => μ j • C j)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_comm (μ _)]
  apply sum_subset (subset_univ _)
  intro j _ hj
  by_cases h : μ j = 0
  · rw [h,mul_zero]
  have hz : C j i.val = 0 := not_ne_iff.mp fun he => hj ((nbr_mem C).mpr
    ⟨mem_nz.mpr h,i.val,i.property,he⟩)
  rw [hz,zero_mul]

omit [Fintype K] in
theorem eliminations_strict (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (he : eliminated C I J) : strictHall C I J := by
  obtain ⟨μ,rfl,rfl⟩ := he
  by_contra hn
  obtain ⟨S,hS,hN,hc,hH⟩ := tight_neighborhood C sdiff_subset hn
  have hm := (hall_match C _ _).mp hH
  have h := (hg _ _ ⟨hm,hc⟩).1
  have hz : (fun j : nbr C (nz μ) S => μ j.val) = 0 := by
    apply h
    rw [neighbor_eq,Matrix.mulVec_zero]
    funext i
    exact not_ne_iff.mp (mt mem_nz.mpr (mem_sdiff.mp (hS i.property)).2)
  obtain ⟨j,hj⟩ := nbr_inhabited C (hS.trans sdiff_subset) hN
  exact mem_nz.mp (nbr_subset C _ _ hj) (congrFun hz ⟨j,hj⟩)

omit [Fintype K] in
theorem eliminated_lt (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (he : eliminated C I J) (hj : J.Nonempty) : I.card < J.card := by
  by_cases h : I.Nonempty
  · exact (eliminations_strict C hg he _ Subset.rfl h).trans_le (card_le_card (nbr_subset C J I))
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact card_pos.mpr hj

theorem avoid_intersection (s t : Finset ι) (hs : ¬s ⊆ t) (ht : ¬t ⊆ s)
    (f : ι → K) (hq : Fintype.card ι ≤ Fintype.card K) :
    ∃ c : K, c ≠ 0 ∧ ∀ i ∈ s ∩ t, c ≠ f i := by
  have ha : (s ∩ t).card < s.card :=
    card_lt_card ⟨inter_subset_left,fun h => hs (h.trans inter_subset_right)⟩
  have hb : s.card < Fintype.card ι := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => ht ((subset_univ _).trans h)⟩
  let D := insert 0 ((s ∩ t).image f)
  have hd : D.card < (univ : Finset K).card := by
    rw [card_univ]
    have hl : D.card ≤ ((s ∩ t).image f).card + 1 := card_insert_le _ _
    have he : ((s ∩ t).image f).card ≤ (s ∩ t).card := card_image_le
    omega
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hd
  refine ⟨c,fun h => hc (mem_insert.mpr (.inl h)),fun i hi h => ?_⟩
  exact hc (mem_insert_of_mem (mem_image.mpr ⟨i,hi,h.symm⟩))

theorem closed_support (V : Submodule K (ι → K)) (hq : Fintype.card ι ≤ Fintype.card K)
    {x y : ι → K} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ z ∈ V, nz z = nz x ∪ nz y := by
  by_cases hs : nz x ⊆ nz y
  · exact ⟨y,hy,(union_eq_right.mpr hs).symm⟩
  by_cases ht : nz y ⊆ nz x
  · exact ⟨x,hx,(union_eq_left.mpr ht).symm⟩
  obtain ⟨c,h0,hc⟩ := avoid_intersection (nz x) (nz y) hs ht (fun i => -x i/y i) hq
  refine ⟨x+c • y,V.add_mem hx (V.smul_mem c hy),?_⟩
  ext i
  rw [mem_nz,mem_union,mem_nz,mem_nz,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hb : y i = 0
  · simp [hb]
  by_cases ha : x i = 0
  · simp [ha,h0,hb]
  refine iff_of_true (fun he => ?_) (.inl ha)
  apply hc i (mem_inter.mpr ⟨mem_nz.mpr ha,mem_nz.mpr hb⟩)
  exact (eq_div_iff hb).mpr (eq_neg_of_add_eq_zero_right he)

theorem assemble_support (V : Submodule K (ι → K)) (hq : Fintype.card ι ≤ Fintype.card K)
    (S : Finset ι) (h : ∀ i ∈ S, ∃ x ∈ V, i ∈ nz x ∧ nz x ⊆ S) : ∃ x ∈ V, nz x = S := by
  have aux (T : Finset ι) (ht : T ⊆ S) : ∃ x ∈ V, T ⊆ nz x ∧ nz x ⊆ S := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,V.zero_mem,empty_subset _,by rw [nz_empty.mpr rfl];exact empty_subset _⟩
    | @insert i U _ ih =>
      obtain ⟨x,hx,hu,hx'⟩ := ih (Subset.trans (subset_insert _ _) ht)
      obtain ⟨y,hy,hi,hy'⟩ := h i (ht (mem_insert_self _ _))
      obtain ⟨z,hz,he⟩ := closed_support V hq hx hy
      refine ⟨z,hz,?_⟩
      rw [he]
      exact ⟨insert_subset (mem_union_right _ hi) (hu.trans subset_union_left),union_subset hx' hy'⟩
  obtain ⟨x,hx,h1,h2⟩ := aux S Subset.rfl
  exact ⟨x,hx,Subset.antisymm h2 h1⟩

omit [Fintype K] [Fintype ι] in
theorem delete_from_strict {I : Finset (Fin k)} {J : Finset ι}
    (hs : strictHall C I J) (j : ι) : hall C I (J.erase j) := by
  intro S hS
  have he : nbr C (J.erase j) S = (nbr C J S).erase j := by
    ext l
    simp only [nbr_mem,Finset.mem_erase,and_assoc]
  rw [he]
  by_cases hn : S.Nonempty
  · have hh := hs S hS hn
    have hle : (nbr C J S).card-1 ≤ ((nbr C J S).erase j).card := pred_card_le_card_erase
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

-- [REPAIR] L714 defines the matrix with coordinates as rows. Definition 19
-- (L717) places the column set first. Use its matching direction literally
-- and evaluate that order on the transposed minor. Both conventions are
-- proved equivalent, including the empty square minor.
def columnMatch (T : Finset ι) (I : Finset (Fin k)) : Prop :=
  ∃ e : T ≃ I, ∀ l, C l.val (e l).val ≠ 0

def columnMinor (T : Finset ι) (I : Finset (Fin k)) : Matrix T I K :=
  Matrix.of fun l i => C l.val i.val

def definitionGP : Prop :=
  ∀ T : Finset ι, ∀ I : Finset (Fin k), columnMatch C T I →
    Function.Bijective (columnMinor C T I).mulVec

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem matching_order (I : Finset (Fin k)) (T : Finset ι) :
    perfect C I T ↔ columnMatch C T I := by
  constructor
  · rintro ⟨⟨f,hf,hm⟩,hc⟩
    let f' : I → T := fun i => ⟨f i,(hm i).1⟩
    have hbij : Function.Bijective f' := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hf (congrArg Subtype.val h),by simpa using hc⟩
    let e := Equiv.ofBijective f' hbij
    refine ⟨e.symm,fun l => ?_⟩
    have hh : f (e.symm l) = l.val := congrArg Subtype.val (e.apply_symm_apply l)
    exact hh ▸ (hm (e.symm l)).2
  rintro ⟨e,he⟩
  refine ⟨⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h),
    fun i => ⟨(e.symm i).property,?_⟩⟩,?_⟩
  · simpa using he (e.symm i)
  simpa using Fintype.card_congr e.symm

omit [Fintype K] in
theorem matrix_both {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β K) :
    Function.Bijective M.mulVec ↔
      M.rank = Fintype.card β ∧ M.rank = Fintype.card α := by
  rw [Function.Bijective,Matrix.mulVec_injective_iff,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols,Matrix.mulVec_surjective_iff_rank_eq_card]
  exact and_congr eq_comm Iff.rfl

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem minor_order (I : Finset (Fin k)) (T : Finset ι) :
    Function.Bijective (columnMinor C T I).mulVec ↔
      Function.Bijective (submat C I T).mulVec := by
  change Function.Bijective (submat C I T).transpose.mulVec ↔ _
  rw [matrix_both,matrix_both,Matrix.rank_transpose,and_comm]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem gp_order : definitionGP C ↔ graphGP C := by
  constructor
  · intro h I T hp
    exact (minor_order C I T).mp (h T I ((matching_order C I T).mp hp))
  intro h T I hp
  exact (minor_order C I T).mpr (h I T ((matching_order C I T).mpr hp))

def projectionEq (I : Finset (Fin k)) (j : ι) (T : Finset ι) (μ : ι → K) : Prop :=
  (submat C I T).mulVec (fun l => μ l.val) = (fun i => C j i.val)

noncomputable def residual (j : ι) (T : Finset ι) (μ : ι → K) : Fin k → K :=
  C j - ∑ l ∈ T, μ l • C l

noncomputable def active (j : ι) (T : Finset ι) (μ : ι → K) : Finset ι :=
  insert j (T.filter fun l => μ l ≠ 0)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem projection_zero {I : Finset (Fin k)} {j : ι} {T : Finset ι} {μ : ι → K}
    (he : projectionEq C I j T μ) : ∀ i ∈ I, residual C j T μ i = 0 := by
  intro i hi
  have hh := congrFun he ⟨i,hi⟩
  change (∑ l : T, C l.val i * μ l.val) = C j i at hh
  rw [sum_coe_sort T (fun l => C l i * μ l)] at hh
  rw [residual,Pi.sub_apply,sub_eq_zero,Finset.sum_apply i T (fun l => μ l • C l)]
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (μ _)] using hh.symm

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem projection_exists (hg : graphGP C) {I : Finset (Fin k)} {T : Finset ι}
    (hp : perfect C I T) (j : ι) : ∃ μ : ι → K, projectionEq C I j T μ := by
  obtain ⟨x,hx⟩ := (hg I T hp).2 (fun i => C j i.val)
  let μ := fun l => if h : l ∈ T then x ⟨l,h⟩ else 0
  have hm : (fun l : T => μ l.val) = x := by funext l;simp [μ,l.property]
  exact ⟨μ,by rw [projectionEq,hm];exact hx⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem projection_unique (hg : graphGP C) {I : Finset (Fin k)} {T : Finset ι}
    (hp : perfect C I T) {j : ι} {μ ν : ι → K}
    (he : projectionEq C I j T μ) (he' : projectionEq C I j T ν) :
    ∀ l ∈ T, μ l = ν l := by
  intro l hl
  exact congrFun ((hg I T hp).1 (he.trans he'.symm)) ⟨l,hl⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem some_coefficient {I : Finset (Fin k)} {j : ι} {T : Finset ι} {μ : ι → K}
    (hj : ∃ i ∈ I, C j i ≠ 0) (he : projectionEq C I j T μ) :
    ∃ l ∈ T, μ l ≠ 0 := by
  obtain ⟨i,hi,hne⟩ := hj
  by_contra! hh
  have h0 : (fun l : T => μ l.val) = 0 := funext fun l => hh l l.property
  rw [projectionEq,h0,Matrix.mulVec_zero] at he
  exact hne (congrFun he.symm ⟨i,hi⟩)

-- The active columns have distinct matched coordinates in their own union.
omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem active_rows {I : Finset (Fin k)} {T A B : Finset ι} (hp : perfect C I T)
    (ha : A ⊆ T) (hb : A ⊆ B) :
    A.card ≤ (I ∩ unionN C B).card := by
  obtain ⟨e,he⟩ := (matching_order C I T).mp hp
  let g : A → T := fun a => ⟨a.val,ha a.property⟩
  let U := I ∩ unionN C B
  let h : A → U := fun a =>
    ⟨(e (g a)).val,mem_inter.mpr ⟨(e (g a)).property,
      (union_mem C).mpr ⟨a.val,hb a.property,he (g a)⟩⟩⟩
  have hi : Function.Injective h := by
    intro a b heq
    have hval : (h a).val = (h b).val := congrArg Subtype.val heq
    have hab : e (g a) = e (g b) := Subtype.ext hval
    have hval' : (g a).val = (g b).val := congrArg Subtype.val (e.injective hab)
    exact Subtype.ext hval'
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective h hi

omit [Fintype K] in
theorem active_combination {j : ι} {T : Finset ι} (hnot : j ∉ T) (μ : ι → K) :
    ∃ a : ι → K, nz a = active j T μ ∧ combine C a = residual C j T μ := by
  let A := T.filter (fun l => μ l ≠ 0)
  have haT : A ⊆ T := filter_subset _ _
  have hnotA : j ∉ A := fun h => hnot (haT h)
  let a := fun l => if l = j then (1:K) else if l ∈ T then -μ l else 0
  have ha : nz a = insert j A := by
    ext l
    rw [mem_nz,mem_insert]
    by_cases hj : l = j
    · simp [a,hj]
    by_cases hl : l ∈ T <;> simp [a,A,hj,hl]
  have hsum : ∑ l ∈ A, μ l • C l = ∑ l ∈ T, μ l • C l := by
    apply sum_subset haT
    intro l hl hn
    have he : μ l = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hl,h⟩)
    rw [he,zero_smul]
  refine ⟨a,ha,?_⟩
  rw [combine,← sum_support,ha,sum_insert hnotA]
  have he : a j = 1 := by simp [a]
  rw [he,one_smul,residual,← hsum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  simp [a,show l ≠ j from fun h => hnot (h ▸ haT hl),haT hl]

-- [REPAIR] L778 and L870: only columns with nonzero coefficients count.
-- Let W be the actual column set, U its support union, E the eliminated
-- coordinates. A zero projection gives I ∩ U ⊆ E, not necessarily I ⊆ E.
-- We derive the exact set and count, and recover the untrimmed equation
-- (21) whenever the stated elimination of every coordinate in I holds.
def trimFacts (I : Finset (Fin k)) (j : ι) (T : Finset ι) (μ : ι → K) : Prop :=
  let z := residual C j T μ
  let W := active j T μ
  let U := unionN C W
  let E := U \ nz z
  eliminated C E W ∧ E = I ∩ U ∧ E.card + 1 = W.card ∧ nz z = U \ I ∧
    (I ⊆ E ↔ ∀ l ∈ T, μ l ≠ 0) ∧
    (I ⊆ E → I.card+1 ≤ W.card ∧ (∀ l ∈ T, μ l ≠ 0) ∧ nz z = unionN C (insert j T) \ I)

omit [Fintype K] in
theorem exact_elimination (hg : graphGP C) {I : Finset (Fin k)} {j : ι} {T : Finset ι}
    {μ : ι → K} (hnot : j ∉ T) (hp : perfect C I T) (he : projectionEq C I j T μ) :
    trimFacts C I j T μ := by
  unfold trimFacts
  intro z W U E
  let A := T.filter fun l => μ l ≠ 0
  have haT : A ⊆ T := filter_subset _ _
  have haW : A ⊆ W := subset_insert _ _
  have hcard : W.card = A.card+1 := card_insert_of_notMem (fun h => hnot (haT h))
  obtain ⟨a,ha,hz⟩ := active_combination C hnot μ
  have hel : eliminated C E W := ⟨a,ha,by rw [hz]⟩
  have hlt := eliminated_lt C hg hel (insert_nonempty j A)
  have hsu : nz z ⊆ U := by
    have h := combo_supported C a
    rw [hz,ha] at h
    exact h
  have hsub : I ∩ U ⊆ E := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hu,fun h => mem_nz.mp h (projection_zero C he i hi)⟩
  have hlo : A.card ≤ (I ∩ U).card := active_rows C hp haT haW
  have hle := card_le_card hsub
  have hset : E = I ∩ U := (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcnt : E.card+1 = W.card := by omega
  have hzU : nz z = U \ I := by
    ext i
    have h := @hsu i
    have h' : i ∈ U \ nz z ↔ i ∈ I ∩ U := Finset.ext_iff.mp hset i
    simp only [mem_sdiff,mem_inter] at h' ⊢
    tauto
  have hiff : I ⊆ E ↔ ∀ l ∈ T, μ l ≠ 0 := by
    constructor
    · intro h
      have heq : A = T := eq_of_subset_of_card_le haT (by
        have := card_le_card h
        have := hp.2
        omega)
      intro l hl
      exact (mem_filter.mp (show l ∈ A by rw [heq];exact hl)).2
    intro h i hi
    obtain ⟨f,_,hf⟩ := hp.1
    obtain ⟨hl,hne⟩ := hf ⟨i,hi⟩
    exact hsub (mem_inter.mpr ⟨hi,(union_mem C).mpr
      ⟨f ⟨i,hi⟩,haW (mem_filter.mpr ⟨hl,h _ hl⟩),hne⟩⟩)
  refine ⟨hel,hset,hcnt,hzU,hiff,fun h => ⟨(card_le_card h).trans_lt hlt,hiff.mp h,?_⟩⟩
  have hall : W = insert j T := by
    change active j T μ = insert j T
    rw [active,filter_true_of_mem (hiff.mp h)]
  rw [hzU,show U = unionN C W from rfl,hall]

omit [Fintype K] in
theorem support_witness (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (hh : strictHall C I J) {x : Fin k} (hx : x ∈ unionN C J \ I) :
    ∃ z ∈ space C J, x ∈ nz z ∧ nz z ⊆ unionN C J \ I := by
  obtain ⟨hu,hi⟩ := mem_sdiff.mp hx
  obtain ⟨j,hj,hxj⟩ := (union_mem C).mp hu
  obtain ⟨T,ht,hp⟩ := matched_minor C (delete_from_strict C hh j)
  obtain ⟨μ,he⟩ := projection_exists C hg hp j
  have hn : j ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  obtain ⟨_,_,_,hs,_⟩ := exact_elimination C hg hn hp he
  have hw : active j T μ ⊆ J := insert_subset hj
    ((filter_subset _ _).trans (ht.trans (erase_subset _ _)))
  refine ⟨residual C j T μ,Submodule.sub_mem _ (mem_space C hj)
    (space_mono C (ht.trans (erase_subset _ _)) (sum_mem_space C T μ)),?_,?_⟩
  · rw [hs]
    exact mem_sdiff.mpr ⟨(union_mem C).mpr ⟨j,mem_insert_self _ _,hxj⟩,hi⟩
  rw [hs]
  intro y hy
  obtain ⟨hm,hny⟩ := mem_sdiff.mp hy
  obtain ⟨l,hl,hy'⟩ := (union_mem C).mp hm
  exact mem_sdiff.mpr ⟨(union_mem C).mpr ⟨l,hw hl,hy'⟩,hny⟩

-- [REPAIR] L854,L862: strict surplus is for nonempty S. We retain the
-- empty set and prove exactly which subsets have strict surplus. At the
-- empty set both sides are zero and ordinary Hall after deletion still holds.
-- [REPAIR] L844,L854: n is the number of coordinates of the vectors.
-- L861 is used for nonzero projections. The support conclusion itself
-- also holds before the reduction to J contained in the neighbors of I.
-- [REPAIR] L867-873: prove uniqueness on T, the exact count and condition
-- for the untrimmed assertion, and derive the final union even when a
-- projected solution omits matched columns. No coverage premise is added.
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (n : ℕ) (C : ι → Fin n → K), n ≤ Fintype.card K →
    (definitionGP C ↔ graphGP C) ∧
    (definitionGP C → ∀ I J, strictHall C I J →
      (∀ S ⊆ I, S.card < (nbr C J S).card ↔ S.Nonempty) ∧
      (∃ z ∈ space C J, nz z = unionN C J \ I) ∧
      (J ⊆ nbr C J I → ∀ j ∈ J,
        hall C I (J.erase j) ∧
        (∃ T ⊆ J.erase j, perfect C I T ∧ Function.Bijective (submat C I T).mulVec) ∧
        ∀ T ⊆ J.erase j, perfect C I T →
          Function.Bijective (submat C I T).mulVec ∧
          (∃ μ : ι → K, projectionEq C I j T μ) ∧
          ∀ μ : ι → K, projectionEq C I j T μ →
            (∃ l ∈ T, μ l ≠ 0) ∧
            (∀ ν, projectionEq C I j T ν → ∀ l ∈ T, μ l = ν l) ∧
            (∀ i ∈ I, residual C j T μ i = 0) ∧ trimFacts C I j T μ))

theorem prove_claim_1 : claim_1 := by
  intro K f fk ι fi di n C hq
  refine ⟨gp_order C,fun hgp I J hh => ?_⟩
  have hg := (gp_order C).mp hgp
  refine ⟨?_,assemble_support _ (by rwa [Fintype.card_fin]) _
    (fun _ => support_witness C hg hh),?_⟩
  · intro S hs
    refine ⟨fun h => ?_,hh _ hs⟩
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at h
    simp [nbr] at h
  intro hJ j hj
  have hdel := delete_from_strict C hh j
  obtain ⟨T,ht,hp⟩ := matched_minor C hdel
  refine ⟨hdel,⟨T,ht,hp,hg I T hp⟩,?_⟩
  intro U hu hperf
  refine ⟨hg I U hperf,projection_exists C hg hperf j,?_⟩
  intro μ hμ
  exact ⟨some_coefficient C ((nbr_mem C).mp (hJ hj)).2 hμ,
    fun _ hν => projection_unique C hg hperf hμ hν,projection_zero C hμ,
    exact_elimination C hg (fun h => (mem_erase.mp (hu h)).1 rfl) hperf hμ⟩

end Audit.A10784
