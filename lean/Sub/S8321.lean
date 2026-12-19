import Mathlib
import Audit.A5879

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8321

open Audit.A5879

open Finset
open scoped Classical

private abbrev Faces (V : Type) := Finset (Finset V)
private abbrev Cgroup (V : Type) := Finset V →₀ ℤ

variable {V : Type} [LinearOrder V] [DecidableEq V]
variable {X Y D : Faces V} {n : ℕ} {s : Finset V}

-- All complexes on V can be compared in the same free abelian group.
private def carried (X : Faces V) (n : ℕ) (z : Cgroup V) : Prop :=
  ∀ A, z A ≠ 0 → A ∈ X ∧ A.card = n

private noncomputable def liftC (X : Faces V) (n : ℕ) : ChainNat X n →ₗ[ℤ] Cgroup V :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val

private lemma lift_one (X : Faces V) (n : ℕ)
    (a : {A : Finset V // A ∈ X ∧ A.card = n}) (c : ℤ) :
    liftC X n (Finsupp.single a c) = Finsupp.single a.val c :=
  Finsupp.mapDomain_single

private lemma inject_lift (X : Faces V) (n : ℕ) : Function.Injective (liftC X n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

private lemma lift_carried (z : ChainNat X n) : carried X n (liftC X n z) := by
  intro A h
  by_contra he
  apply h
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,rfl⟩
  exact he a.property

private lemma realize {z : Cgroup V} (hz : carried X n z) :
    ∃ w : ChainNat X n, liftC X n w = z := by
  let p (A : Finset V) := A ∈ X ∧ A.card=n
  refine ⟨Finsupp.subtypeDomain p z,?_⟩
  ext A
  by_cases h : p A
  · exact (Finsupp.mapDomain_apply_of_injective
      (Subtype.val_injective (p := p)) (Finsupp.subtypeDomain p z) ⟨A,h⟩)
  have he : z A = 0 := by by_contra he; exact h (hz A he)
  rw [he]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,rfl⟩
  exact h a.property

private def signAt (A : Finset V) (v : V) : ℤ := (-1)^(A.filter (· < v)).card

private noncomputable def faceDiff (A : Finset V) : Cgroup V :=
  ∑ v ∈ A, signAt A v • Finsupp.single (A.erase v) 1

private noncomputable def diff : Cgroup V →ₗ[ℤ] Cgroup V :=
  Finsupp.linearCombination ℤ faceDiff

private lemma diff_atom (A : Finset V) (c : ℤ) :
    diff (Finsupp.single A c) = c • faceDiff A :=
  Finsupp.linearCombination_single _ _ _

private noncomputable def localDiff (X : Faces V) (n : ℕ) :
    ChainNat X (n+1) →ₗ[ℤ] ChainNat X n :=
  Finsupp.linearCombination ℤ fun a =>
    ∑ v ∈ a.val, if h : a.val.erase v ∈ X ∧ (a.val.erase v).card = n then
      signAt a.val v • Finsupp.single ⟨a.val.erase v,h⟩ (1 : ℤ) else 0

private lemma diff_lift (hX : IsComplex X) (z : ChainNat X (n+1)) :
    diff (liftC X (n+1) z) = liftC X n (boundaryChain X n z) := by
  change diff (liftC X (n+1) z) = liftC X n (localDiff X n z)
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a c =>
    rw [lift_one,diff_atom,localDiff,Finsupp.linearCombination_single,map_smul,map_sum,faceDiff]
    congr 1
    apply sum_congr rfl
    intro v hv
    have hw : a.val.erase v ∈ X ∧ (a.val.erase v).card = n :=
      ⟨hX _ a.property.1 _ (erase_subset _ _),by rw [card_erase_of_mem hv,a.property.2]; omega⟩
    rw [dite_eq_left hw,map_smul,lift_one]

private lemma carried_diff {z : Cgroup V} (hX : IsComplex X)
    (hz : carried X (n+1) z) : carried X n (diff z) := by
  obtain ⟨c,rfl⟩ := realize hz
  rw [diff_lift hX]
  exact lift_carried _

private def coefficient (A : Finset V) (u v : V) :=
  signAt A u * signAt (A.erase u) v

private lemma sign_swap {A : Finset V} {u v : V} (hu : u ∈ A) (hlt : u < v) :
    coefficient A u v = -coefficient A v u := by
  have h1 : signAt A v = -signAt (A.erase u) v := by
    have h : u ∈ A.filter (· < v) := mem_filter.mpr ⟨hu,hlt⟩
    unfold signAt
    rw [filter_erase,←card_erase_add_one h,pow_succ,mul_neg_one]
  have h2 : signAt (A.erase v) u = signAt A u := by
    have h : v ∉ A.filter (· < u) := fun h => hlt.not_gt (mem_filter.mp h).2
    unfold signAt
    rw [filter_erase,erase_eq_of_notMem h]
  rw [coefficient,coefficient,h1,h2]
  ring

private noncomputable def paired (A : Finset V) (u v : V) : Cgroup V :=
  if v ≠ u then coefficient A u v • Finsupp.single ((A.erase u).erase v) 1 else 0

private lemma paired_anti {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    paired A u v = -paired A v u := by
  by_cases he : u = v
  · subst v; simp [paired]
  have hc : coefficient A u v = -coefficient A v u := by
    rcases lt_or_gt_of_ne he with h | h
    · exact sign_swap hu h
    rw [sign_swap hv h,neg_neg]
  rw [paired,paired,ite_eq_left (Ne.symm he),ite_eq_left he,hc,erase_right_comm,neg_smul]

private lemma face_twice (A : Finset V) : diff (faceDiff A) = 0 := by
  have he : diff (faceDiff A) = ∑ u ∈ A, ∑ v ∈ A, paired A u v := by
    rw [faceDiff,map_sum]
    apply sum_congr rfl
    intro u _
    rw [map_smul,diff_atom,one_smul,faceDiff,Finset.smul_sum]
    have hs : A.erase u = A.filter (fun v => v ≠ u) := by
      ext v
      simp only [mem_erase,mem_filter,and_comm]
    conv_lhs =>
      arg 1
      rw [hs]
    rw [sum_filter]
    exact sum_congr rfl fun v _ => by simp only [paired,coefficient,mul_smul]
  have hn : diff (faceDiff A) = -diff (faceDiff A) := by
    rw [he]
    nth_rw 1 [sum_comm]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro v hv
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun u hu => paired_anti hu hv
  ext i
  have := congrArg (fun z : Cgroup V => z i) hn
  simp only [Finsupp.neg_apply,Finsupp.zero_apply] at *
  omega

private lemma diff_twice (z : Cgroup V) : diff (diff z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single a c => rw [diff_atom,map_smul,face_twice,smul_zero]

private lemma fill_positive {z : Cgroup V} (hX : IsComplex X)
    (hv : RedVanishNat X (n+1)) (hz : carried X (n+1) z) (hd : diff z = 0) :
    ∃ y, carried X (n+2) y ∧ diff y = z := by
  obtain ⟨w,rfl⟩ := realize hz
  rw [diff_lift hX] at hd
  have he : boundaryChain X n w = 0 := inject_lift X n (hd.trans (map_zero _).symm)
  obtain ⟨v,hv⟩ := hv w he
  exact ⟨_,lift_carried v,by rw [diff_lift hX,hv]⟩

private lemma fill_overlap {z : Cgroup V} (hX : IsComplex X) (hv : RedVanishNat X n)
    (ha : ∃ v, {v} ∈ X) (hz : carried X n z) (hd : diff z = 0) :
    ∃ y, carried X (n+1) y ∧ diff y = z := by
  cases n with
  | succ n => exact fill_positive hX hv hz hd
  | zero =>
    obtain ⟨v,hv⟩ := ha
    refine ⟨Finsupp.single {v} (z ∅),?_,?_⟩
    · intro A h
      by_cases he : {v} = A
      · subst A; exact ⟨hv,card_singleton _⟩
      exact (h (by simp [he])).elim
    have h : faceDiff ({v} : Finset V) = Finsupp.single ∅ 1 := by
      have he : ({v} : Finset V).filter (· < v) = ∅ := by ext x; simp; grind
      simp [faceDiff,signAt,he]
    rw [diff_atom,h]
    ext A
    by_cases he : A = ∅
    · subst A; simp
    have hzero : z A = 0 := by
      by_contra h'
      exact he (card_eq_zero.mp (hz A h').2)
    simp [hzero,Ne.symm he]

omit [LinearOrder V] [DecidableEq V] in
private lemma carry_sub {z w : Cgroup V}
    (hz : carried X n z) (hw : carried X n w) : carried X n (z-w) := by
  intro A h
  by_cases he : z A = 0
  · exact hw A (by intro h'; simp [he,h'] at h)
  exact hz A he

omit [LinearOrder V] [DecidableEq V] in
private lemma carry_add {z w : Cgroup V}
    (hz : carried X n z) (hw : carried X n w) : carried X n (z+w) := by
  intro A h
  by_cases he : z A = 0
  · exact hw A (by intro h'; simp [he,h'] at h)
  exact hz A he

omit [LinearOrder V] [DecidableEq V] in
private lemma carry_mono {z : Cgroup V} (hz : carried X n z) (h : X ⊆ Y) :
    carried Y n z := fun A ha => ⟨h (hz A ha).1,(hz A ha).2⟩

-- The chain-level Mayer--Vietoris argument. Split a cycle into two
-- pieces. Their opposite boundaries are carried by the intersection.
private lemma join_vanish (hX : IsComplex X) (hY : IsComplex Y)
    (hi : IsComplex (X ∩ Y)) (hu : IsComplex (X ∪ Y))
    (hx : RedVanishNat X (n+1)) (hy : RedVanishNat Y (n+1))
    (hv : RedVanishNat (X ∩ Y) n) (ha : ∃ v, {v} ∈ X ∩ Y) :
    RedVanishNat (X ∪ Y) (n+1) := by
  intro z hz
  let c := liftC (X ∪ Y) (n+1) z
  let a := c.filter (· ∈ X)
  let b := c-a
  have dc : diff c = 0 := by unfold c; rw [diff_lift hu,hz,map_zero]
  have ca : carried X (n+1) a := by
    intro A h
    by_cases hm : A ∈ X
    · exact ⟨hm,(lift_carried z A (by simpa [a,c,Finsupp.filter_apply,hm] using h)).2⟩
    exact (h (by simp [a,hm])).elim
  have cb : carried Y (n+1) b := by
    intro A h
    by_cases hm : A ∈ X
    · exact (h (by simp [b,a,hm])).elim
    obtain ⟨he,hc⟩ := lift_carried z A (by simpa [b,a,c,Finsupp.filter_apply,hm] using h)
    exact ⟨(mem_union.mp he).resolve_left hm,hc⟩
  have db : diff b = -diff a := by simp [b,dc]
  have dxy : carried (X ∩ Y) n (diff a) := by
    intro A h
    obtain ⟨h1,h2⟩ := carried_diff hX ca A h
    have h3 := (carried_diff hY cb A (by simp [db,h])).1
    exact ⟨mem_inter.mpr ⟨h1,h3⟩,h2⟩
  obtain ⟨u,cu,du⟩ := fill_overlap hi hv ha dxy (diff_twice a)
  obtain ⟨p,cp,dp⟩ := fill_positive hX hx (carry_sub ca (carry_mono cu inter_subset_left))
    (by rw [map_sub,du,sub_self])
  obtain ⟨q,cq,dq⟩ := fill_positive hY hy (carry_add cb (carry_mono cu inter_subset_right))
    (by rw [map_add,du,db,neg_add_cancel])
  obtain ⟨w,hw⟩ := realize (carry_add (carry_mono cp (show X ⊆ X ∪ Y from subset_union_left))
    (carry_mono cq subset_union_right))
  refine ⟨w,inject_lift (X ∪ Y) (n+1) ?_⟩
  rw [←diff_lift hu,hw,map_add,dp,dq]
  change (a-u)+(b+u) = c
  unfold b
  abel

omit [LinearOrder V] in
private lemma union_complex (hX : IsComplex X) (hY : IsComplex Y) : IsComplex (X ∪ Y) := by
  intro A ha B hb
  exact mem_union.mpr ((mem_union.mp ha).imp (fun h => hX _ h _ hb) (fun h => hY _ h _ hb))

omit [LinearOrder V] in
private lemma link_complex (hX : IsComplex X) (s : Finset V) : IsComplex (linkOf X s) := by
  intro A ha B hb
  obtain ⟨ha,hd,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hX _ ha _ hb,hd.mono_left hb,
    hX _ he _ (union_subset_union hb (Subset.refl _))⟩

omit [LinearOrder V] in
private lemma link_size {d : ℤ} (hX : IsComplex X) (hp : IsPureZ X d)
    (hs : s ∈ X) : d - s.card ≤ cdim (linkOf X s) := by
  obtain ⟨F,hF,hsub⟩ := exists_facet_ge X hX s hs
  have hm : F \ s ∈ linkOf X s := mem_filter.mpr
    ⟨hX F hF.1 _ sdiff_subset,sdiff_disjoint,by rw [sdiff_union_of_subset hsub]; exact hF.1⟩
  have hc := hp _ hF
  have hc' := card_sdiff_add_card_eq_card hsub
  unfold cdim
  have := le_sup (f := fun s => s.card) hm
  omega

omit [LinearOrder V] in
private lemma has_vertex (hX : IsComplex X) (h : 0 ≤ cdim X) : ∃ v, {v} ∈ X := by
  by_contra! hn
  have he : X.sup (fun s => s.card) ≤ 0 := by
    apply Finset.sup_le
    intro T ht
    by_contra! hp
    obtain ⟨v,hv⟩ := card_pos.mp hp
    exact hn v (hX T ht _ (singleton_subset_iff.mpr hv))
  unfold cdim at h
  omega

omit [LinearOrder V] in
private lemma pureZ {d : ℕ} (hp : IsPureD X d) : IsPureZ X d := by
  intro F hF
  rw [hp F hF]
  omega

theorem prove_claim_14 : Audit.A5879.claim_14 := by
  intro V _ _ X Y G d s hx hy he hpx hpy hcx hcy hcg hpg hsg n hn
  cases n with
  | zero => exact RedVanishNat_zero _
  | succ r =>
    have hs := hsg
    rw [he,mem_inter] at hs
    have hg : IsComplex G := by
      rw [he]
      intro A ha B hb
      obtain ⟨h1,h2⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨hx _ h1 _ hb,hy _ h2 _ hb⟩
    have hsize : (r:ℤ) ≤ cdim (linkOf G s) := by
      rcases hpg with h | h <;> have := link_size hg h hsg <;> omega
    obtain ⟨hu,hi⟩ := linkOf_union_inter X Y G hx hy he s
    rw [hu]
    apply join_vanish (link_complex hx s) (link_complex hy s)
    · rw [←hi]
      exact link_complex hg s
    · rw [←hu]
      exact link_complex (union_complex hx hy) s
    · exact hcx s hs.1 _ (hn.trans (link_size hx (pureZ hpx) hs.1))
    · exact hcy s hs.2 _ (hn.trans (link_size hy (pureZ hpy) hs.2))
    · rw [←hi]
      exact hcg s hsg r hsize
    · rw [←hi]
      exact has_vertex (link_complex hg s) (by omega)

omit [LinearOrder V] in
private lemma pure_union {d : ℕ} (hx : IsPureD X d) (hy : IsPureD Y d) :
    IsPureD (X ∪ Y) d := by
  rintro F ⟨hm,hF⟩
  rcases mem_union.mp hm with h | h
  · exact hx _ ⟨h,fun A ha => hF A (mem_union_left _ ha)⟩
  exact hy _ ⟨h,fun A ha => hF A (mem_union_right _ ha)⟩

private lemma glue {G : Faces V} {d : ℕ}
    (hx : IsComplex X) (hy : IsComplex Y) (hpx : IsPureD X d) (hpy : IsPureD Y d)
    (cx : IsCM X) (cy : IsCM Y) (cg : IsCM G)
    (pg : IsPureZ G (d : ℤ) ∨ IsPureZ G ((d:ℤ)-1)) (he : G = X ∩ Y) :
    IsCM (X ∪ Y) := by
  intro s hs n hn
  by_cases h1 : s ∈ X
  · by_cases h2 : s ∈ Y
    · have hb : (linkOf (X ∪ Y) s).sup (fun t => t.card) ≤ d+1-s.card := by
        apply Finset.sup_le
        intro t ht
        have := prove_claim_15 (X ∪ Y) d s (union_complex hx hy) (pure_union hpx hpy)
          hs t ht
        omega
      have hd' := prove_claim_15 (X ∪ Y) d s (union_complex hx hy) (pure_union hpx hpy)
        hs ∅ (mem_filter.mpr ⟨union_complex hx hy _ hs _ (empty_subset _),by simp,by simpa only [empty_union] using hs⟩)
      apply prove_claim_14 X Y G d s hx hy he hpx hpy cx cy cg pg.symm
        (by rw [he]; exact mem_inter.mpr ⟨h1,h2⟩) n
      unfold cdim at hn
      omega
    rw [linkOf_union_of_not_mem X Y hx hy s h2] at hn ⊢
    exact cx _ h1 _ hn
  rw [union_comm,linkOf_union_of_not_mem Y X hy hx s h1] at hn ⊢
  exact cy _ ((mem_union.mp hs).resolve_left h1) _ hn

theorem prove_claim_3 : Audit.A5879.claim_3 := by
  intro V _ _ X Y G d hx hy _ hpx hpy cx cy cg pg _ _ he
  exact glue hx hy hpx hpy cx cy cg pg he

theorem prove_claim_4 : Audit.A5879.claim_4 := by
  intro V _ _ n D G d hD hp hcm _ cg pg _ hmeet
  have h (I : Finset (Fin n)) :
      IsComplex (I.biUnion D) ∧ IsPureD (I.biUnion D) d ∧ IsCM (I.biUnion D) := by
    induction I using Finset.induction_on with
    | empty => simp [IsComplex,IsPureD,IsFacet,IsCM]
    | @insert i I hi ih =>
      rw [biUnion_insert]
      refine ⟨union_complex (hD i) ih.1,pure_union (hp i) ih.2.1,?_⟩
      rcases eq_empty_or_nonempty I with rfl | ⟨j,hj⟩
      · simpa using hcm i
      apply glue (hD i) ih.1 (hp i) ih.2.1 (hcm i) ih.2.2 cg pg
      ext t
      rw [mem_inter,mem_biUnion]
      constructor
      · have he := hmeet i j (by rintro rfl; contradiction)
        rw [←he,mem_inter]
        exact fun h => ⟨h.1,j,hj,h.2⟩
      rintro ⟨h₁,k,hk,h₂⟩
      rw [←hmeet i k (by rintro rfl; contradiction),mem_inter]
      exact ⟨h₁,h₂⟩
  exact (h univ).2.2

private noncomputable def labelSum (P : V → Prop) : Cgroup V →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun A => if ∃ v ∈ A, P v then 1 else 0

omit [LinearOrder V] [DecidableEq V] in
private lemma label_vertex (P : V → Prop) (v : V) :
    labelSum P (Finsupp.single {v} 1) = if P v then 1 else 0 := by
  simp [labelSum,Finsupp.linearCombination_single]

private lemma label_edge {u v : V} (P : V → Prop) (huv : u < v) (h : P u ↔ P v) :
    labelSum P (faceDiff {u,v}) = 0 := by
  have h1 : ({u,v} : Finset V).filter (· < u) = ∅ := by
    ext w
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty]
    grind
  have h2 : ({u,v} : Finset V).filter (· < v) = {u} := by
    ext w
    simp only [mem_filter,mem_insert,mem_singleton]
    grind
  rw [faceDiff,sum_pair huv.ne,map_add,map_smul,map_smul]
  have he : ({u,v} : Finset V).erase v = {u} := by ext w; simp; grind
  rw [he,erase_insert (by simpa using huv.ne),label_vertex,label_vertex]
  simp [signAt,h1,h2,h]
  split <;> simp

private lemma vertex_diff (u : V) : diff (Finsupp.single {u} 1) = Finsupp.single ∅ 1 := by
  have he : ({u} : Finset V).filter (· < u) = ∅ := by ext x; simp; grind
  simp [diff_atom,faceDiff,signAt,he]

omit [LinearOrder V] [DecidableEq V] in
private lemma carries_vertex {u : V} (hu : {u} ∈ X) :
    carried X 1 (Finsupp.single {u} 1) := by
  intro A ha
  by_cases e : {u} = A
  · subst A; exact ⟨hu,card_singleton _⟩
  exact (ha (by simp [e])).elim

-- A locally constant vertex label is constant across the whole complex
-- when its reduced H_0 vanishes.
private lemma connected_labels (hX : IsComplex X) (h : RedVanishNat X 1)
    (P : V → Prop) (he : ∀ u v, {u,v} ∈ X → (P u ↔ P v))
    {u v : V} (hu : {u} ∈ X) (hv : {v} ∈ X) (hp : P u) : P v := by
  have hz := carry_sub (carries_vertex hu) (carries_vertex hv)
  obtain ⟨w,hw,hd⟩ := fill_positive (n := 0) hX h hz (by rw [map_sub,vertex_diff,vertex_diff,sub_self])
  have hl : labelSum P (diff w) = 0 := by
    rw [diff,Finsupp.linearCombination_apply,map_finsuppSum]
    unfold Finsupp.sum
    apply sum_eq_zero
    intro A ha
    obtain ⟨hm,hc⟩ := hw A (Finsupp.mem_support_iff.mp ha)
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    dsimp only
    rw [map_smul]
    rcases lt_or_gt_of_ne hxy with h' | h'
    · rw [label_edge P h' (he x y hm),smul_zero]
    rw [pair_comm] at hm ⊢
    rw [label_edge P h' (he y x hm),smul_zero]
  rw [hd,map_sub,label_vertex,label_vertex,ite_eq_left hp] at hl
  by_contra hn
  rw [ite_eq_right hn] at hl
  norm_num at hl

-- If two facets of different sizes exist, maximize their intersection.
-- In its link, the sizes of the containing facets give a locally constant
-- label taking two distinct values.
private lemma same_card (hX : IsComplex X) (hc : IsCM X)
    {A B : Finset V} (ha : IsFacet X A) (hb : IsFacet X B) : A.card = B.card := by
  by_contra hn
  let P := (X ×ˢ X).filter (fun p =>
    IsFacet X p.1 ∧ IsFacet X p.2 ∧ p.1.card ≠ p.2.card)
  have hne : P.Nonempty :=
    ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨ha.1,hb.1⟩,ha,hb,hn⟩⟩
  obtain ⟨⟨F,G⟩,hp,hm⟩ := exists_max_image P (fun p => (p.1 ∩ p.2).card) hne
  obtain ⟨_,hF,hG,hfg⟩ := mem_filter.mp hp
  let S := F ∩ G
  have sf : S ⊆ F := inter_subset_left
  have sg : S ⊆ G := inter_subset_right
  have hs : S ∈ X := hX _ hF.1 _ sf
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ F ⊆ G from
    fun h => hfg (congrArg Finset.card (hF.2 _ hG.1 h).symm))
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ G ⊆ F from
    fun h => hfg (congrArg Finset.card (hG.2 _ hF.1 h)))
  obtain ⟨hxf,hxg⟩ := mem_sdiff.mp hx
  obtain ⟨hyg,hyf⟩ := mem_sdiff.mp hy
  have hxS : x ∉ S := fun h => hxg (sg h)
  have hyS : y ∉ S := fun h => hyf (sf h)
  have equal {D E : Finset V} (hd : IsFacet X D) (he : IsFacet X E)
      (sd : S ⊆ D) (se : S ⊆ E) {v : V} (hv : v ∉ S)
      (hdv : v ∈ D) (hev : v ∈ E) : D.card = E.card := by
    by_contra h'
    have hle : (D ∩ E).card ≤ S.card :=
      hm (D,E) (mem_filter.mpr ⟨mem_product.mpr ⟨hd.1,he.1⟩,hd,he,h'⟩)
    have ht := card_le_card (show insert v S ⊆ D ∩ E from
      insert_subset (mem_inter.mpr ⟨hdv,hev⟩) (subset_inter sd se))
    rw [card_insert_of_notMem hv] at ht
    omega
  have hdim (D : Finset V) (hd : D ∈ X) (sd : S ⊆ D) :
      (D \ S).card ≤ (linkOf X S).sup (fun t => t.card) := by
    refine Finset.le_sup (f := fun t : Finset V => t.card) (b := D \ S) ?_
    exact mem_filter.mpr ⟨hX D hd _ sdiff_subset,sdiff_disjoint,
      by rw [sdiff_union_of_subset sd]; exact hd⟩
  have hv : RedVanishNat (linkOf X S) 1 := by
    apply hc _ hs
    have h1 := hdim F hF.1 sf
    have h2 := hdim G hG.1 sg
    have h3 := card_sdiff_add_card_eq_card sf
    have h4 := card_sdiff_add_card_eq_card sg
    have h5 : 0 < (F \ S).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxf,hxS⟩⟩
    have h6 : 0 < (G \ S).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hyg,hyS⟩⟩
    unfold cdim
    dsimp only at hfg
    omega
  let Q := fun v => ∃ T, IsFacet X T ∧ S ⊆ T ∧ v ∈ T ∧ T.card = F.card
  have trans (u v : V) (huv : {u,v} ∈ linkOf X S) (h : Q u) : Q v := by
    obtain ⟨T,hT,hST,huT,ht⟩ := h
    obtain ⟨_,hdis,hmem⟩ := mem_filter.mp huv
    obtain ⟨D,hD,hd⟩ := exists_facet_ge X hX _ hmem
    have hsd : S ⊆ D := subset_union_right.trans hd
    have hnu : u ∉ S := disjoint_left.mp hdis (by simp)
    exact ⟨D,hD,hsd,hd (by simp),(equal hD hT hsd hST hnu (hd (by simp)) huT).trans ht⟩
  have hlabel (u v : V) (huv : {u,v} ∈ linkOf X S) : Q u ↔ Q v :=
    ⟨trans u v huv,trans v u (by rwa [pair_comm])⟩
  have hxL : {x} ∈ linkOf X S :=
    mem_filter.mpr ⟨hX F hF.1 _ (singleton_subset_iff.mpr hxf),by simpa using hxS,
      hX F hF.1 _ (union_subset (singleton_subset_iff.mpr hxf) sf)⟩
  have hyL : {y} ∈ linkOf X S :=
    mem_filter.mpr ⟨hX G hG.1 _ (singleton_subset_iff.mpr hyg),by simpa using hyS,
      hX G hG.1 _ (union_subset (singleton_subset_iff.mpr hyg) sg)⟩
  obtain ⟨T,hT,hST,hyT,hcT⟩ := connected_labels (link_complex hX S) hv Q hlabel hxL hyL
    ⟨F,hF,sf,hxf,rfl⟩
  exact hfg (hcT.symm.trans (equal hT hG hST sg hyS hyT hyg))

private lemma cm_pure (hX : IsComplex X) (hc : IsCM X) : IsPureZ X (cdim X) := by
  intro F hF
  have h1 : X.sup (fun t => t.card) ≤ F.card := by
    apply Finset.sup_le
    intro T ht
    obtain ⟨G,hG,hs⟩ := exists_facet_ge X hX T ht
    exact (card_le_card hs).trans (same_card hX hc hG hF).le
  have h2 := Finset.le_sup (f := fun t => t.card) hF.1
  unfold cdim
  omega

omit [LinearOrder V] in
private lemma from_intervals (S : Finset (Finset V × Finset V))
    (ht : ∀ p ∈ S, IsFacet X p.2 ∧ p.1 ⊆ p.2)
    (hc : ∀ s, s ∈ X ↔ ∃ p ∈ S, p.1 ⊆ s ∧ s ⊆ p.2)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ s, p.1 ⊆ s → s ⊆ p.2 →
      ¬(q.1 ⊆ s ∧ s ⊆ q.2)) : IsPartitionable X := by
  refine ⟨S,ht,?_,hc,hd⟩
  intro G hG
  obtain ⟨p,hp,_,he⟩ := (hc G).mp hG.1
  exact ⟨p,hp,hG.2 p.2 (ht _ hp).1.1 he⟩

omit [LinearOrder V] in
private lemma tiny (h : ∀ s ∈ X, s = ∅) : IsPartitionable X := by
  rcases eq_empty_or_nonempty X with rfl | ⟨s,hs⟩
  · exact from_intervals ∅ (by simp) (by simp) (by simp)
  have he : X = {∅} := by
    ext t
    exact ⟨fun ht => mem_singleton.mpr (h t ht),fun ht => by
      rw [mem_singleton.mp ht,←h s hs]; exact hs⟩
  rw [he]
  apply from_intervals {(∅,∅)}
  · simp [IsFacet]
  · simp
  · simp

omit [LinearOrder V] in
private lemma back_subset (e : V ≃ V) (A B : Finset V) :
    A.image e.symm ⊆ B ↔ A ⊆ B.image e := by
  rw [←image_subset_image_iff e.injective (s := A.image e.symm) (t := B),image_image]
  simp [Function.comp_def]

omit [LinearOrder V] in
private lemma partition_pull (e : V ≃ V)
    (he : ∀ s, s ∈ X ↔ s.image e ∈ Y) (hp : IsPartitionable Y) : IsPartitionable X := by
  obtain ⟨S,ht,_,hc,hd⟩ := hp
  let g (p : Finset V × Finset V) := (p.1.image e.symm,p.2.image e.symm)
  have front (A B : Finset V) : A ⊆ B.image e.symm ↔ A.image e ⊆ B :=
    (back_subset e.symm A B).symm
  have undo (A : Finset V) : (A.image e.symm).image e = A := by
    simp [image_image,Function.comp_def]
  apply from_intervals (S.image g)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨hF,hm⟩,hsub⟩ := ht _ hq
    refine ⟨⟨(he _).mpr ?_,?_⟩,image_mono _ hsub⟩
    · exact (undo q.2).symm ▸ hF
    intro A ha hs
    have heq := hm _ ((he _).mp ha) ((back_subset _ _ _).mp hs)
    apply image_injective e.injective
    exact heq.trans (undo q.2).symm
  · intro A
    rw [he,hc]
    constructor
    · rintro ⟨p,hp,h1,h2⟩
      exact ⟨g p,mem_image_of_mem _ hp,(back_subset _ _ _).mpr h1,(front _ _).mpr h2⟩
    rintro ⟨p,hp,h1,h2⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨q,hq,(back_subset _ _ _).mp h1,(front _ _).mp h2⟩
  · intro p hp q hq hne A h1 h2 h3
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    exact hd a ha b hb (fun e => hne (congrArg g e)) _ ((back_subset _ _ _).mp h1)
      ((front _ _).mp h2) ⟨(back_subset _ _ _).mp h3.1,(front _ _).mp h3.2⟩

omit [LinearOrder V] in
private lemma relative_copy {A : Faces V} (h : IsCopyOf D X A) :
    IsPartitionable (D \ A) → IsPartitionable (X \ A) := by
  obtain ⟨e,he,hf⟩ := h
  have same (s : Finset V) (hs : s ∈ A) : s.image e = s := by
    have hw : s.image e = s.image id := image_congr fun v hv =>
      hf _ (mem_biUnion.mpr ⟨s,hs,hv⟩)
    simpa using hw
  apply partition_pull e
  intro s
  have hm : s.image e ∈ A ↔ s ∈ A := by
    constructor
    · intro h'
      have eq := image_injective e.injective (same _ h')
      exact eq ▸ h'
    exact fun h' => (same _ h').symm ▸ h'
  rw [mem_sdiff,mem_sdiff,hm,←he,complexImage]
  have hx : s.image e ∈ X.image (fun t => t.image e) ↔ s ∈ X := by
    rw [mem_image]
    exact ⟨fun ⟨t,h,e'⟩ => (image_injective e.injective e') ▸ h,
      fun h => ⟨s,h,rfl⟩⟩
  rw [hx]

omit [LinearOrder V] in
private lemma copied_dim {A : Faces V} (h : IsCopyOf D X A) : cdim D = cdim X := by
  obtain ⟨e,rfl,_⟩ := h
  have eq : (complexImage e X).sup (fun t => t.card) = X.sup (fun t => t.card) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro F hF
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hF
      rw [card_image_of_injective _ e.injective]
      exact Finset.le_sup (f := fun t => t.card) hT
    · apply Finset.sup_le
      intro F hF
      have h : F.image e ∈ complexImage e X := mem_image_of_mem _ hF
      have he := Finset.le_sup (f := fun t => t.card) h
      rwa [card_image_of_injective _ e.injective] at he
  rw [cdim,cdim,eq]

omit [LinearOrder V] in
private lemma unpartitioned {N : ℕ} {A C : Faces V} (D : Fin N → Faces V)
    (hA : IsComplex A) (hN : A.card < N) (hD : ∀ i, IsComplex (D i))
    (hm : ∀ i j, i ≠ j → D i ∩ D j = A) (hu : C = univ.biUnion D)
    (hbad : ∀ i, ¬ IsPartitionable (D i \ A)) : ¬ IsPartitionable C := by
  rintro ⟨S,ht,_,hc,hd⟩
  have unique (i j : Fin N) (s : Finset V) (hs : s ∈ D i \ A) (hj : s ∈ D j) : i = j := by
    by_contra h
    exact (mem_sdiff.mp hs).2 (by rw [←hm i j h]; exact mem_inter.mpr ⟨(mem_sdiff.mp hs).1,hj⟩)
  have inC (i : Fin N) (s : Finset V) (hs : s ∈ D i) : s ∈ C :=
    by rw [hu]; exact mem_biUnion.mpr ⟨i,mem_univ _,hs⟩
  have contains (i : Fin N) (s : Finset V) (hs : s ∈ D i \ A)
      (t : Finset V) (ht : t ∈ C) (hst : s ⊆ t) : t ∈ D i \ A := by
    rw [hu] at ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    have h := unique i j s hs (hD j _ hj _ hst)
    exact mem_sdiff.mpr ⟨h.symm ▸ hj,fun h' => (mem_sdiff.mp hs).2 (hA _ h' _ hst)⟩
  -- Each interval whose bottom is in A consumes a different face of A.
  obtain ⟨i,hi⟩ : ∃ i, ∀ p ∈ S, p.2 ∈ D i \ A → p.1 ∉ A := by
    by_contra! he
    choose f hf hmem hbottom using he
    have hi : Function.Injective (fun j => (f j).1) := by
      intro i j h
      change (f i).1 = (f j).1 at h
      have eq : f i = f j := by
        by_contra hne
        apply hd _ (hf i) _ (hf j) hne (f i).1 (Subset.refl _) (ht _ (hf i)).2
        rw [h]
        exact ⟨Subset.refl _,(ht _ (hf j)).2⟩
      exact unique i j _ (hmem i) (by rw [eq]; exact (mem_sdiff.mp (hmem j)).1)
    have hsub : univ.image (fun j => (f j).1) ⊆ A := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact hbottom j
    have hb := card_le_card hsub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hb
    omega
  apply hbad i
  apply from_intervals (S.filter (fun p => p.2 ∈ D i \ A))
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨⟨h2,fun T hT => (ht _ h1).1.2 T (inC i T (mem_sdiff.mp hT).1)⟩,(ht _ h1).2⟩
  · intro s
    constructor
    · intro hs
      obtain ⟨p,hp,h1,h2⟩ := (hc s).mp (inC i s (mem_sdiff.mp hs).1)
      exact ⟨p,mem_filter.mpr ⟨hp,contains i _ hs _ (ht _ hp).1.1 h2⟩,h1,h2⟩
    rintro ⟨p,hp,h1,h2⟩
    obtain ⟨hp',hm⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hD i _ (mem_sdiff.mp hm).1 _ h2,
      fun h => hi p hp' hm (hA _ h _ h1)⟩
  exact fun _ hp _ hq => hd _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1

theorem prove_claim_5 : Audit.A5879.claim_5 := by
  intro V _ _ X A C N k D hx ha _ _ cx ca hdim hq hak hkn hD _ cD hi hc hm hu
  have hpos : 0 ≤ cdim X := by
    by_contra! h
    apply hq
    apply tiny
    intro s hs
    have h' := Finset.le_sup (f := fun t => t.card) (mem_sdiff.mp hs).1
    unfold cdim at h
    exact card_eq_zero.mp (by omega)
  let d := (cdim X).toNat
  have hd : (d : ℤ) = cdim X := Int.toNat_of_nonneg hpos
  have hp (i : Fin N) : IsPureD (D i) d := by
    intro T ht
    have he := cm_pure (hD i) (cD i) T ht
    rw [copied_dim (hc i),←hd] at he
    omega
  have hpA : IsPureZ A (d:ℤ) ∨ IsPureZ A ((d:ℤ)-1) := by
    have h := cm_pure ha ca
    rcases hdim with he | he
    · left; rwa [hd,←he]
    right
    rwa [hd,←he,add_sub_cancel_right]
  exact ⟨hu.symm ▸ prove_claim_4 N D A d hD hp cD ha ca hpA hi hm,
    unpartitioned D ha (hak.symm ▸ hkn) hD hm hu
      (fun i h => hq (relative_copy (hc i) h))⟩

private noncomputable def cone (v : V) : Cgroup V →ₗ[ℤ] Cgroup V :=
  Finsupp.linearCombination ℤ fun A =>
    if v ∈ A then 0 else Finsupp.single (insert v A) 1

private lemma cone_face (v : V) (A : Finset V) (h : ∀ t ∈ A, v ≤ t) :
    diff (cone v (Finsupp.single A 1)) + cone v (faceDiff A) = Finsupp.single A 1 := by
  have hl (B : Finset V) (hb : B ⊆ A) : signAt B v = 1 := by
    have he : B.filter (· < v) = ∅ :=
      filter_eq_empty_iff.mpr fun a ha => (h a (hb ha)).not_gt
    simp [signAt,he]
  have cv (B : Finset V) : cone v (Finsupp.single B 1) =
      if v ∈ B then 0 else Finsupp.single (insert v B) 1 := by
    rw [cone,Finsupp.linearCombination_single,one_smul]
  rw [cv]
  split
  next hv =>
    rw [map_zero,zero_add,faceDiff,map_sum,sum_eq_single_of_mem v hv]
    · rw [map_smul,hl A (Subset.refl _),one_smul,cv,ite_eq_right (notMem_erase _ _),
        insert_erase hv]
    intro u _ hu
    rw [map_smul,cv,ite_eq_left (mem_erase.mpr ⟨hu.symm,hv⟩),smul_zero]
  next hv =>
    rw [diff_atom,one_smul,faceDiff,sum_insert hv,erase_insert hv]
    have he : signAt (insert v A) v = 1 := by
      unfold signAt
      rw [filter_insert,ite_eq_right (lt_irrefl _)]
      exact hl A (Subset.refl _)
    rw [he,one_smul,add_assoc,faceDiff,map_sum,←sum_add_distrib,add_eq_left]
    apply sum_eq_zero
    intro u hu
    have hu' : v < u := lt_of_le_of_ne (h _ hu) (by rintro rfl; contradiction)
    have hs : signAt (insert v A) u = - signAt A u := by
      rw [signAt,signAt,filter_insert,ite_eq_left hu',
        card_insert_of_notMem (fun h' => hv (mem_filter.mp h').1),pow_succ,mul_neg_one]
    rw [map_smul,cv,ite_eq_right (fun h' => hv (mem_erase.mp h').2),hs,
      erase_insert_of_ne hu'.ne,neg_smul,neg_add_cancel]

private lemma simplex_fill {F : Finset V} (hf : F.Nonempty) {z : Cgroup V}
    (hc : carried F.powerset n z) (hz : diff z = 0) :
    ∃ w, carried F.powerset (n+1) w ∧ diff w = z := by
  let v := F.min' hf
  have hv : v ∈ F := F.min'_mem hf
  refine ⟨cone v z,?_,?_⟩
  · intro B hB
    by_contra hn
    apply hB
    rw [cone,Finsupp.linearCombination_apply,Finsupp.sum, Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro A ha
    obtain ⟨hm,he⟩ := hc _ (Finsupp.mem_support_iff.mp ha)
    have hs := mem_powerset.mp hm
    by_cases ht : v ∈ A
    · simp [ht]
    have hne : insert v A ≠ B := by
      rintro rfl
      exact hn ⟨mem_powerset.mpr (insert_subset hv hs),by rw [card_insert_of_notMem ht,he]⟩
    simp [ht,hne]
  · have hid : diff (cone v z) + cone v (diff z) = z := by
      conv_rhs => rw [←Finsupp.sum_single z]
      have h1 : cone v z = z.sum (fun a b => b •
          (if v ∈ a then 0 else Finsupp.single (insert v a) 1 : Cgroup V)) := rfl
      have h2 : diff z = z.sum (fun a b => b • faceDiff a) := rfl
      rw [h1,h2,map_finsuppSum,map_finsuppSum]
      unfold Finsupp.sum
      rw [←sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have hle : ∀ t ∈ A, v ≤ t := fun t ht =>
        F.min'_le _ ((mem_powerset.mp (hc A (Finsupp.mem_support_iff.mp hA)).1) ht)
      have he := congrArg (fun w : Cgroup V => z A • w) (cone_face v A hle)
      rw [show cone v (Finsupp.single A 1) =
        (if v ∈ A then 0 else Finsupp.single (insert v A) 1) by
          rw [cone,Finsupp.linearCombination_single,one_smul]] at he
      dsimp only
      simpa only [smul_add,map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using he
    rwa [hz,map_zero,add_zero] at hid

omit [LinearOrder V] in
private lemma simplex_closed (F : Finset V) : IsComplex F.powerset :=
  fun _ h _ ht => mem_powerset.mpr (ht.trans (mem_powerset.mp h))

private lemma simplex_cm (F : Finset V) : IsCM F.powerset := by
  intro s hs n hn
  have he : linkOf F.powerset s = (F \ s).powerset := by
    ext t
    rw [linkOf,mem_filter,mem_powerset,mem_powerset,mem_powerset]
    constructor
    · rintro ⟨ht,hd,_⟩
      exact fun v hv => mem_sdiff.mpr ⟨ht hv,disjoint_left.mp hd hv⟩
    intro h
    exact ⟨h.trans sdiff_subset,sdiff_disjoint.mono_left h,
      union_subset (h.trans sdiff_subset) (mem_powerset.mp hs)⟩
  rw [he] at hn ⊢
  cases n with
  | zero => exact RedVanishNat_zero _
  | succ n =>
    obtain ⟨v,hv⟩ := has_vertex (simplex_closed (F \ s)) (by omega)
    have hf : (F \ s).Nonempty := ⟨v,singleton_subset_iff.mp (mem_powerset.mp hv)⟩
    intro z hz
    have hd := diff_lift (simplex_closed _) z
    rw [hz,map_zero] at hd
    obtain ⟨w,hw,he⟩ := simplex_fill hf (lift_carried z) hd
    obtain ⟨u,hu⟩ := realize hw
    refine ⟨u,inject_lift _ _ ?_⟩
    rw [←diff_lift (simplex_closed _),hu,he]

private def generated (T : Faces V) : Faces V := T.biUnion powerset

omit [LinearOrder V] in
private lemma gen_mem {T : Faces V} :
    s ∈ generated T ↔ ∃ F ∈ T, s ⊆ F := by simp [generated]

omit [LinearOrder V] in
private lemma gen_closed (T : Faces V) : IsComplex (generated T) := by
  intro A ha B hb
  obtain ⟨F,hF,he⟩ := gen_mem.mp ha
  exact gen_mem.mpr ⟨F,hF,hb.trans he⟩

omit [LinearOrder V] in
private lemma gen_pure {T : Faces V} {d : ℤ} (h : ∀ F ∈ T, (F.card : ℤ) = d+1) :
    IsPureZ (generated T) d := by
  rintro B ⟨hb,hm⟩
  obtain ⟨F,hF,hb⟩ := gen_mem.mp hb
  have he := hm F (gen_mem.mpr ⟨_,hF,Subset.refl _⟩) hb
  exact he ▸ h F hF

private lemma gen_step {T R : Faces V} {F : Finset V}
    (ht : IsCM (generated T)) (hr : IsCM (generated R))
    (hsize : ∀ A ∈ T, A.card = F.card)
    (hridge : ∀ A ∈ R, A.card+1 = F.card)
    (he : generated R = generated T ∩ F.powerset) :
    IsCM (generated (insert F T)) := by
  have hu : generated (insert F T) = generated T ∪ F.powerset := by
    simp [generated,union_comm]
  rw [hu]
  by_cases hf : F.card = 0
  · intro s hs n hn
    have hz : (linkOf (generated T ∪ F.powerset) s).sup (fun t => t.card) ≤ 0 := by
      refine Finset.sup_le fun t h => ?_
      rcases mem_union.mp (mem_filter.mp h).1 with hg | hg
      · obtain ⟨A,ha,hl⟩ := gen_mem.mp hg
        exact (card_le_card hl).trans (by rw [hsize A ha,hf])
      exact (card_le_card (mem_powerset.mp hg)).trans hf.le
    unfold cdim at hn
    omega
  let d := F.card-1
  have h1 : IsPureD (generated T) d := by
    intro A ha
    have := gen_pure (T := T) (d := d) (fun G hg => by rw [hsize G hg]; unfold d; omega) A ha
    omega
  have h2 : IsPureD F.powerset d := by
    intro A ha
    have heq := ha.2 F (mem_powerset.mpr (Subset.refl _)) (mem_powerset.mp ha.1)
    rw [←heq]
    unfold d
    omega
  have h3 : IsPureZ (generated R) ((d:ℤ)-1) :=
    gen_pure fun A ha => by have := hridge A ha; unfold d; omega
  exact glue (gen_closed T) (simplex_closed F) h1 h2 ht (simplex_cm F) hr (Or.inr h3) he

-- Every union of ridges of one simplex is Cohen--Macaulay. Upon adding
-- a ridge, the intersection is another such union in a smaller simplex.
private lemma ridge_cm (F : Finset V) (T : Faces V)
    (h : ∀ G ∈ T, G ⊆ F ∧ G.card+1 = F.card) : IsCM (generated T) := by
  rcases eq_empty_or_nonempty T with rfl | ⟨G,hg⟩
  · simp [generated,IsCM]
  let U := T.erase G
  let R := U.image (fun H => H ∩ G)
  have hsub : U ⊆ T := erase_subset _ _
  have hu : U.card < T.card := card_erase_lt_of_mem hg
  have hr : R.card < T.card := card_image_le.trans_lt hu
  obtain ⟨hG,hGc⟩ := h _ hg
  have hU (H : Finset V) (hh : H ∈ U) : H.card = G.card := by
    have := (h H (hsub hh)).2
    omega
  have hR (H : Finset V) (hh : H ∈ R) : H ⊆ G ∧ H.card + 1 = G.card := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hh
    have ht := hU A ha
    have hne := (mem_erase.mp ha).1
    have hle := card_le_card (union_subset (h A (hsub ha)).1 hG)
    have hlt : (A ∩ G).card < G.card := by
      by_contra! hle'
      have ha' : A ⊆ G := by
        rw [←eq_of_subset_of_card_le (s := A ∩ G) inter_subset_left (by omega : A.card ≤ (A ∩ G).card)]
        exact inter_subset_right
      exact hne (eq_of_subset_of_card_le ha' ht.ge)
    have := card_union_add_card_inter A G
    exact ⟨inter_subset_right,by omega⟩
  rw [←insert_erase hg]
  apply gen_step (ridge_cm F U (fun A ha => h _ (hsub ha))) (ridge_cm G R hR) hU
    (fun A ha => (hR A ha).2)
  ext A
  rw [gen_mem,mem_inter,gen_mem,mem_powerset]
  constructor
  · rintro ⟨H,hH,hAH⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hH
    exact ⟨⟨B,hb,hAH.trans inter_subset_left⟩,hAH.trans inter_subset_right⟩
  rintro ⟨⟨B,hb,hs⟩,ht⟩
  exact ⟨_,mem_image_of_mem _ hb,subset_inter hs ht⟩
termination_by T.card

private abbrev Piece := Finset (Fin 10)

-- Read each shelling in reverse. Each old facet meets the new facet
-- in a subset of one of the shared ridges.
private def shell : List Piece → Bool
  | [] => true
  | F::L => shell L && L.all (fun A => L.any fun B =>
      decide (A ∩ F ⊆ B ∩ F ∧ (B ∩ F).card + 1 = F.card))

private lemma shell_cm (e : Fin 10 → V) (hi : Function.Injective e)
    (d : ℕ) (L : List Piece) (hc : ∀ A ∈ L, A.card = d+1) (hs : shell L = true) :
    IsCM (generated (L.toFinset.image (Finset.image e))) := by
  induction L with
  | nil => simp [generated,IsCM]
  | cons F L ih =>
    rw [shell,Bool.and_eq_true,List.all_eq_true] at hs
    rw [List.toFinset_cons,image_insert]
    let T := L.toFinset.image (Finset.image e)
    let G := F.image e
    let R := (T.image (· ∩ G)).filter (fun B => B.card+1=G.card)
    have hr (A) (ha : A ∈ R) : A ⊆ G ∧ A.card+1 = G.card := by
      obtain ⟨hm,hh⟩ := mem_filter.mp ha
      obtain ⟨B,_,rfl⟩ := mem_image.mp hm
      exact ⟨inter_subset_right,hh⟩
    apply gen_step (ih (fun A h => hc A (by simp [h])) hs.1) (ridge_cm G R hr)
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      rw [card_image_of_injective _ hi,card_image_of_injective _ hi,
        hc B (List.mem_cons_of_mem _ (List.mem_toFinset.mp hb)),hc F (by simp)]
    · exact fun A ha => (hr A ha).2
    ext S
    rw [mem_inter,gen_mem,gen_mem,mem_powerset]
    constructor
    · rintro ⟨A,hA,hsa⟩
      obtain ⟨B,hb,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      exact ⟨⟨B,hb,hsa.trans inter_subset_left⟩,hsa.trans inter_subset_right⟩
    rintro ⟨⟨A,hA,ha⟩,hf⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
    obtain ⟨C,hC,he⟩ := List.any_eq_true.mp (hs.2 B (List.mem_toFinset.mp hb))
    obtain ⟨hBC,hsize⟩ := of_decide_eq_true he
    refine ⟨C.image e ∩ G,mem_filter.mpr ⟨mem_image_of_mem (· ∩ G)
      (mem_image_of_mem (Finset.image e) (List.mem_toFinset.mpr hC)),?_⟩,?_⟩
    · unfold G
      rw [←image_inter _ _ hi,card_image_of_injective _ hi,card_image_of_injective _ hi]
      exact hsize
    have hsub := image_mono e hBC
    rw [image_inter _ _ hi,image_inter _ _ hi] at hsub
    exact (subset_inter ha hf).trans hsub

private lemma certified (e : Fin 10 → V) (hi : Function.Injective e)
    (T : Faces (Fin 10)) (d : ℕ) (L : List Piece) (hl : L.toFinset = T)
    (hc : ∀ A ∈ T, A.card = d+1) (hs : shell L = true) :
    IsComplex (complexImage e (generated T)) ∧ IsPureD (complexImage e (generated T)) d ∧
      IsCM (complexImage e (generated T)) := by
  subst T
  have he : complexImage e (generated L.toFinset) =
      generated (L.toFinset.image (Finset.image e)) := by
    simp only [complexImage,generated,biUnion_image,image_biUnion,powerset_image]
  rw [he]
  refine ⟨gen_closed _,?_,shell_cm e hi d L
    (fun A ha => hc A (List.mem_toFinset.mpr ha)) hs⟩
  intro F hf
  have h (A) (ha : A ∈ L.toFinset.image (Finset.image e)) : (A.card:ℤ) = (d:ℤ)+1 := by
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [card_image_of_injective _ hi,hc _ hb]
    omega
  have := gen_pure h F hf
  omega

private def shellsX : List Piece :=
  [{1,3,4,7},{1,2,3,4},{0,1,2,3},{0,2,5,6},{0,1,2,5},{1,2,5,6},{4,5,7,8},
   {1,4,5,7},{1,4,5,8},{1,4,8,9},{1,5,8,9},{1,5,6,9},{1,2,6,9},{1,2,4,9}]

private def shellsA : List Piece := [{4,7,8},{3,4,7},{2,3,4},{0,2,3},{0,2,6}]

private lemma shell_X : shellsX.toFinset = Qlist ∧ shell shellsX = true := by
  unfold shellsX Qlist
  decide +kernel

private lemma shell_A : shellsA.toFinset = Alist ∧ shell shellsA = true := by
  unfold shellsA Alist
  decide +kernel

variable {N : ℕ}
private abbrev Tile (N : ℕ) := Finset (gluedVertex N)
private def proj : gluedVertex N → Fin 10
  | .inl x => x.val
  | .inr (_,x) => x.val

private lemma left_proj (i : Fin N) (v : Fin 10) : proj (glueMap N i v) = v := by
  unfold glueMap
  split <;> rfl

private lemma map_inj (i : Fin N) : Function.Injective (glueMap N i) :=
  (show Function.LeftInverse proj (glueMap N i) from left_proj i).injective

private def tile (i : Fin N) (A : Piece) : Tile N := A.image (glueMap N i)

private lemma tile_le {i : Fin N} {A B : Piece} : tile i A ⊆ tile i B ↔ A ⊆ B :=
  image_subset_image_iff (map_inj i)

private lemma shared (i j : Fin N) {A : Piece} (ha : A ⊆ Averts) :
    tile i A = tile j A := image_congr fun x hx => by simp [glueMap,ha hx]

private lemma different {i j : Fin N} {A B : Piece} (h : tile i A ⊆ tile j B)
    (hn : i ≠ j) : A ⊆ Averts := by
  intro v hv
  obtain ⟨w,_,he⟩ := mem_image.mp (h (mem_image_of_mem (glueMap N i) hv))
  have h' := congrArg proj he
  rw [left_proj,left_proj] at h'
  subst w
  by_contra hm
  simp [glueMap,hm,hn.symm] at he

private lemma image_X (i : Fin N) :
    IsComplex (gluedCopy N i) ∧ IsPureD (gluedCopy N i) 3 ∧ IsCM (gluedCopy N i) :=
  certified _ (map_inj i) Qlist 3 shellsX shell_X.1 cardQlist shell_X.2

private lemma overlap_data :
    (∀ A ∈ Alist, A ⊆ Averts) ∧ (∀ F ∈ Qlist, F ∩ Averts ∈ Afaces) := by
  unfold Afaces Alist Qlist Averts
  decide +kernel

private lemma in_common {A : Piece} (ha : A ∈ ClQ) : A ∈ Afaces ↔ A ⊆ Averts := by
  constructor
  · intro h
    obtain ⟨F,hf,hs⟩ := gen_mem.mp (show A ∈ generated Alist from h)
    exact hs.trans (overlap_data.1 F hf)
  intro hs
  obtain ⟨F,hf,hF⟩ := gen_mem.mp (show A ∈ generated Qlist from ha)
  exact gen_closed Alist _ (overlap_data.2 F hf) _ (subset_inter hF hs)

private def seam (i : Fin N) := complexImage (glueMap N i) Afaces

private lemma seam_spec (i j : Fin N) (A : Tile N) :
    A ∈ seam i ↔ A ∈ gluedCopy N j ∧ ∀ v ∈ A, proj v ∈ Averts := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    have hx := afaces_subset_clq hB
    have hs := (in_common hx).mp hB
    refine ⟨mem_image.mpr ⟨B,hx,shared j i hs⟩,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [left_proj]
    exact hs hw
  rintro ⟨h,hv⟩
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  have hs : B ⊆ Averts := by
    intro v h
    rw [←left_proj j v]
    exact hv _ (mem_image_of_mem _ h)
  exact mem_image.mpr ⟨B,(in_common hB).mpr hs,shared i j hs⟩

private lemma glued_cm (i : Fin N) :
    IsComplex (gluedComplex N) ∧ IsCM (gluedComplex N) := by
  have hs : IsComplex (seam i) ∧ IsPureD (seam i) 2 ∧ IsCM (seam i) :=
    certified _ (map_inj i) Alist 2 shellsA shell_A.1 cardAlist shell_A.2
  constructor
  · intro s hs t ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨j,mem_univ _,(image_X j).1 _ hj _ ht⟩
  refine prove_claim_4 N (gluedCopy N) (seam i) 3 (fun j => (image_X j).1)
    (fun j => (image_X j).2.1) (fun j => (image_X j).2.2) hs.1 hs.2.2
    (.inr (by norm_num; exact pureZ hs.2.1)) (fun j => ⟨{v | proj v ∈ Averts},seam_spec i j⟩) ?_
  intro j k hne
  ext A
  rw [mem_inter]
  constructor
  · rintro ⟨hj,hk⟩
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hj
    obtain ⟨G,_,he⟩ := mem_image.mp hk
    have hu := different (show tile j F ⊆ tile k G from he.symm.subset) hne
    exact mem_image.mpr ⟨F,(in_common hF).mpr hu,shared i j hu⟩
  exact fun h => ⟨((seam_spec i j A).mp h).1,((seam_spec i k A).mp h).1⟩

-- Record the facet assigned by a partition. Faces assigned to one
-- facet stay there under intersection and under taking intermediate faces.
private structure Owners {W : Type} [DecidableEq W] (D : Faces W)
    (f : Finset W → Finset W) : Prop where
  top : ∀ A ∈ D, IsFacet D (f A) ∧ A ⊆ f A
  up : ∀ A ∈ D, ∀ B, A ⊆ B → B ⊆ f A → f B = f A
  meet : ∀ A ∈ D, ∀ B ∈ D, f A = f B → f (A ∩ B) = f A

omit [LinearOrder V] in
private lemma owners_exist (h : IsPartitionable X) : ∃ f, Owners X f := by
  obtain ⟨S,ht,_,hc,hd⟩ := h
  choose! g hg h1 h2 using fun A ha => (hc A).mp ha
  have eq (p) (hp : p ∈ S) (A) (ha : p.1 ⊆ A) (hb : A ⊆ p.2) : g A = p := by
    have hm := (hc A).mpr ⟨p,hp,ha,hb⟩
    by_contra hn
    exact hd _ (hg A hm) _ hp hn _ (h1 A hm) (h2 A hm) ⟨ha,hb⟩
  refine ⟨fun A => (g A).2,fun A ha => ⟨(ht _ (hg A ha)).1,h2 A ha⟩,?_,?_⟩
  · intro A ha B hA hB
    exact congrArg Prod.snd (eq _ (hg A ha) B ((h1 A ha).trans hA) hB)
  intro A ha B hb he
  have same : g A = g B := by
    by_contra hn
    exact hd _ (hg A ha) _ (hg B hb) hn _ (ht _ (hg A ha)).2 (Subset.refl _)
      ⟨(ht _ (hg B hb)).2.trans (le_of_eq (Eq.symm he)),le_of_eq he⟩
  exact congrArg Prod.snd (eq _ (hg A ha) _ (subset_inter (h1 A ha) (same.symm ▸ h1 B hb))
    (inter_subset_left.trans (h2 A ha)))

private lemma tile_in {i : Fin N} {A : Piece} (ha : A ∈ ClQ) :
    tile i A ∈ gluedComplex N :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨A,ha,rfl⟩⟩

private lemma facet_repr {T : Tile N} (h : IsFacet (gluedComplex N) T) :
    ∃ i : Fin N, ∃ F ∈ Qlist, T = tile i F := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h.1
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hi
  obtain ⟨F,hF,hAF⟩ := gen_mem.mp (show A ∈ generated Qlist from hA)
  exact ⟨i,F,hF,(h.2 _ (tile_in (i := i) (gen_mem.mpr ⟨F,hF,Subset.refl _⟩))
    (tile_le.mpr hAF)).symm⟩

private lemma own_copy {f : Tile N → Tile N} (h : Owners (gluedComplex N) f) (i : Fin N)
    (A : Piece) (ha : A ∈ Qfaces) : ∃ F ∈ Qlist, A ⊆ F ∧ f (tile i A) = tile i F := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp ha
  obtain ⟨ht,hs⟩ := h.top _ (tile_in (i := i) hx)
  obtain ⟨j,F,hF,hf⟩ := facet_repr ht
  rw [hf] at hs
  have hij : i = j := by
    by_contra he
    exact hn ((in_common hx).mpr (different hs he))
  subst j
  exact ⟨F,hF,tile_le.mp hs,hf⟩

private lemma force_pair {f : Tile N → Tile N} (h : Owners (gluedComplex N) f)
    (i : Fin N) {a b c u v t H A B C D : Piece}
    (ha : a ∈ Qfaces) (hb : b ∈ Qfaces) (hc : c ∈ Qfaces) (hu : u ∈ Qfaces) (hv : v ∈ Qfaces)
    (hab : a ∩ b = H) (hbc : b ∩ c = H) (huv : u ∩ v = {5})
    (hblock : ∀ F ∈ Qlist, f (tile i H) ≠ tile i F)
    (huc : u ⊆ c) (hcb : c ⊆ B) (hut : u ⊆ t) (hvt : v ⊆ t) (htc : t ⊆ C) (htd : t ⊆ D)
    (h1 : ∀ F ∈ Qlist, a ⊆ F → F = A)
    (h2 : ∀ F ∈ Qlist, b ⊆ F → F = A ∨ F = B)
    (h3 : ∀ F ∈ Qlist, u ⊆ F → F = B ∨ F = C ∨ F = D)
    (h4 : ∀ F ∈ Qlist, v ⊆ F → F = C ∨ F = D) :
    f (tile i {5}) = tile i C ∨ f (tile i {5}) = tile i D := by
  let g (U) := f (tile i U)
  have up {X Y T : Piece} (hx : X ∈ Qfaces) (hxy : X ⊆ Y) (hyt : Y ⊆ T)
      (he : g X = tile i T) : g Y = g X :=
    h.up _ (tile_in (mem_sdiff.mp hx).1) _ (tile_le.mpr hxy) ((tile_le.mpr hyt).trans he.ge)
  have meet {X Y : Piece} (hx : X ∈ Qfaces) (hy : Y ∈ Qfaces) (he : g X = g Y) :
      g (X ∩ Y) = g X := by
    unfold g tile
    rw [image_inter _ _ (map_inj i)]
    exact h.meet _ (tile_in (mem_sdiff.mp hx).1) _ (tile_in (mem_sdiff.mp hy).1) he
  obtain ⟨F,hF,hs,he⟩ := own_copy h i a ha
  have ea := h1 F hF hs
  subst F
  obtain ⟨F,hF,hs,eb⟩ := own_copy h i b hb
  have eb' : F = B := by
    rcases h2 F hF hs with h' | h'
    · subst F
      rw [←hab] at hblock
      exact (hblock _ hF ((meet ha hb (he.trans eb.symm)).trans he)).elim
    exact h'
  subst F
  obtain ⟨F,hF,hs,eu⟩ := own_copy h i u hu
  have hf : F=C ∨ F=D := by
    rcases h3 F hF hs with h' | h'
    · subst F
      have ec := (up hu huc hcb eu).trans eu
      rw [←hbc] at hblock
      exact (hblock _ hF ((meet hb hc (eb.trans ec.symm)).trans eb)).elim
    exact h'
  obtain ⟨G,hG,hvG,ev⟩ := own_copy h i v hv
  have sub (K : Piece) (hk : K=C ∨ K=D) : t ⊆ K := hk.elim (fun e => e.symm ▸ htc)
    (fun e => e.symm ▸ htd)
  have ht := (up hu hut (sub F hf) eu).symm.trans (up hv hvt (sub G (h4 _ hG hvG)) ev)
  have h5 := (meet hu hv ht).trans eu
  rw [huv] at h5
  rcases hf with rfl | rfl
  · exact .inl h5
  exact .inr h5

private lemma private_facet : ∀ F ∈ Qlist, ¬ F ⊆ Averts := by
  unfold Qlist Averts
  decide +kernel

private lemma exceptional_copy {f : Tile N → Tile N} (h : Owners (gluedComplex N) f)
    (i₀ : Fin N) {H : Piece} (hh : H ∈ ClQ) (hs : H ⊆ Averts) :
    ∃ j : Fin N, ∀ i, i ≠ j → ∀ F ∈ Qlist, f (tile i H) ≠ tile i F := by
  obtain ⟨j,G,_,he⟩ := facet_repr (h.top _ (tile_in (i := i₀) hh)).1
  refine ⟨j,?_⟩
  intro i hij F hF eq
  rw [shared i i₀ hs,he] at eq
  exact private_facet F hF (different eq.symm.subset hij)

private lemma three_copies (hn : 3 ≤ N) : ¬ IsPartitionable (gluedComplex N) := by
  intro h
  obtain ⟨f,hf⟩ := owners_exist h
  let i₀ : Fin N := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := exceptional_copy hf i₀ (H := {4,8}) (by unfold ClQ Qlist; decide +kernel)
    (by unfold Averts; decide)
  obtain ⟨k,hk⟩ := exceptional_copy hf i₀ (H := {2,6}) (by unfold ClQ Qlist; decide +kernel)
    (by unfold Averts; decide)
  have hlt : ({j,k} : Finset (Fin N)).card < (univ : Finset (Fin N)).card := by
    have hle := card_insert_le j ({k} : Finset (Fin N))
    rw [card_singleton] at hle
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hi
  have first := force_pair hf i (t := {4,5,7})
    qmem489 qmem148 qmem458 qmem45 qmem57 (by decide) (by decide) (by decide) (hj i hi.1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    qfact1 qfact2 qfact3 qfact4
  have second := force_pair hf i (t := {0,2,5})
    qmem269 qmem126 qmem256 qmem25 qmem05 (by decide) (by decide) (by decide) (hk i hi.2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    qfact6 qfact7 qfact8 qfact9
  rcases first with h1 | h1 <;> rcases second with h2 | h2
  all_goals
    have e := image_injective (map_inj i) (h1.symm.trans h2)
    exact absurd e (by decide)

theorem prove_claim_7 : Audit.A5879.claim_7 :=
  ⟨(glued_cm (0 : Fin 25)).2,three_copies (by decide)⟩

theorem prove_claim_8 : Audit.A5879.claim_8 :=
  ⟨(glued_cm (0 : Fin 3)).2,three_copies (by decide)⟩

theorem refute_claim_1 : ¬ Audit.A5879.claim_1 := by
  intro h
  exact prove_claim_8.2 (h _ (glued_cm (0 : Fin 3)).1 prove_claim_8.1)

end Sub.S8321
