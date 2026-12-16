import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313

open Set Filter Topology
open scoped Classical

abbrev U := ↥unitInterval
abbrev Op := U → U → U

def Rise (C : Op) : Prop := (∀ y, Monotone fun x => C x y) ∧ (∀ x, Monotone (C x))

def ConjF (C : Op) : Prop := Rise C ∧ C 1 1 = 1 ∧ C 0 0 = 0 ∧ C 1 0 = 0 ∧ C 0 1 = 0

def DisjF (D : Op) : Prop := Rise D ∧ D 0 0 = 0 ∧ D 1 1 = 1 ∧ D 1 0 = 1 ∧ D 0 1 = 1

def NegF (N : U → U) : Prop := N 0 = 1 ∧ N 1 = 0 ∧ Antitone N

noncomputable def NC (C : Op) (x : U) : U := sSup {t | C x t = 0}
noncomputable def ND (D : Op) (x : U) : U := sInf {t | D x t = 1}

noncomputable def lowN (x : U) : U := if x = 0 then 1 else 0
noncomputable def highN (x : U) : U := if x = 1 then 0 else 1
noncomputable def stdN (x : U) : U := ⟨1 - x.val, by constructor <;> linarith [x.property.1, x.property.2]⟩

theorem ulo (x : U) : 0 ≤ x := x.property.1
theorem uhi (x : U) : x ≤ 1 := x.property.2

def ImpF (I : Op) : Prop :=
  (∀ y, Antitone fun x => I x y) ∧ (∀ x, Monotone (I x)) ∧
  I 0 0 = 1 ∧ I 1 1 = 1 ∧ I 1 0 = 0

def IP (I : Op) : Prop := ∀ x, I x x = 1
def OP (I : Op) : Prop := ∀ x y, I x y = 1 ↔ x ≤ y
def NP (I : Op) : Prop := ∀ y, I 1 y = y
def EP (I : Op) : Prop := ∀ x y z, I x (I y z) = I y (I x z)
def CP (I : Op) (N : U → U) : Prop := ∀ x y, I x y = I (N y) (N x)
def LCP (I : Op) (N : U → U) : Prop := ∀ x y, I (N x) y = I (N y) x
def RCP (I : Op) (N : U → U) : Prop := ∀ x y, I x (N y) = I y (N x)
def StrongN (N : U → U) : Prop := NegF N ∧ Function.Involutive N
def StrictN (N : U → U) : Prop := NegF N ∧ StrictAnti N ∧ Continuous N
def CommOp (D : Op) : Prop := ∀ x y, D x y = D y x
def AssocOp (D : Op) : Prop := ∀ x y z, D (D x y) z = D x (D y z)
def LeftF (f : U → U) : Prop := ∀ x, ContinuousWithinAt f (Iic x) x
def RightF (f : U → U) : Prop := ∀ x, ContinuousWithinAt f (Ici x) x
def LeftOp (C : Op) : Prop := (∀ y, LeftF fun x => C x y) ∧ (∀ x, LeftF (C x))
def RightOp (D : Op) : Prop := (∀ y, RightF fun x => D x y) ∧ (∀ x, RightF (D x))

variable {M N : U → U} {C D I : Op} {x y z : U}

theorem neg_cont_iff_onto (hN : NegF N) : Continuous N ↔ Function.Surjective N := by
  constructor
  · intro h y
    exact intermediate_value_univ 1 0 h (show y ∈ Icc (N 1) (N 0) by
      rw [hN.1,hN.2.1]; exact ⟨ulo _,uhi _⟩)
  · intro hs
    have hm : Monotone (fun x : U => OrderDual.toDual (N x)) := fun _ _ h => hN.2.2 h
    exact hm.continuous_of_surjective (show Function.Surjective (fun x : U => OrderDual.toDual (N x)) from
      fun y => hs (OrderDual.ofDual y))

theorem left_pair (hM : NegF M) (hN : NegF N) (h : Function.LeftInverse M N) :
    Continuous M ∧ StrictAnti N :=
  ⟨(neg_cont_iff_onto hM).mpr h.surjective,
    fun _ _ hxy => lt_of_le_of_ne (hN.2.2 hxy.le) (fun e => hxy.ne (h.injective e.symm))⟩

theorem strong_strict (h : StrongN N) : StrictN N :=
  let p := left_pair h.1 h.1 h.2
  ⟨h.1,p.2,p.1⟩

def claim_1 : Prop := ∀ N : U → U, StrongN N → StrictN N

theorem prove_claim_1 : claim_1 := fun _ h => strong_strict h

def claim_2 : Prop := ∀ M N : U → U, NegF M → NegF N → M ∘ N = id →
    (NegF M ∧ Continuous M) ∧ (NegF N ∧ StrictAnti N)

theorem prove_claim_2 : claim_2 := by
  intro M N hM hN h
  have p := left_pair hM hN (fun x => congrFun h x)
  exact ⟨⟨hM,p.1⟩,hN,p.2⟩

def claim_3 : Prop := ∀ I : Op, ImpF I → OP I → IP I

theorem prove_claim_3 : claim_3 := fun _ _ h x => (h x x).mpr le_rfl

theorem conj_absorb (hc : ConjF C) (x : U) : C 0 x = 0 ∧ C x 0 = 0 :=
  ⟨le_antisymm ((hc.1.2 0 (uhi x)).trans_eq hc.2.2.2.2) (ulo _),
   le_antisymm ((hc.1.1 0 (uhi x)).trans_eq hc.2.2.2.1) (ulo _)⟩

theorem disj_absorb (hd : DisjF D) (x : U) : D 1 x = 1 ∧ D x 1 = 1 :=
  ⟨le_antisymm (uhi _) (hd.2.2.2.1.symm.trans_le (hd.1.2 1 (ulo x))),
   le_antisymm (uhi _) (hd.2.2.2.2.symm.trans_le (hd.1.1 1 (ulo x)))⟩

def claim_4 : Prop :=
  (∀ C : Op, ConjF C → ∀ x, C 0 x = 0 ∧ C x 0 = 0) ∧
  (∀ D : Op, DisjF D → ∀ x, D 1 x = 1 ∧ D x 1 = 1)

theorem prove_claim_4 : claim_4 := ⟨fun _ h => conj_absorb h, fun _ h => disj_absorb h⟩

theorem NC_of_zero (h : C x y = 0) : y ≤ NC C x :=
  le_sSup (s := {t | C x t = 0}) h

theorem ND_of_one (h : D x y = 1) : ND D x ≤ y :=
  sInf_le (s := {t | D x t = 1}) h

theorem zero_of_lt_NC (hc : ConjF C) (h : y < NC C x) : C x y = 0 := by
  obtain ⟨z,hz,hyz⟩ := lt_sSup_iff.mp h
  exact le_antisymm ((hc.1.2 x hyz.le).trans_eq hz) (ulo _)

theorem one_of_ND_lt (hd : DisjF D) (h : ND D x < y) : D x y = 1 := by
  obtain ⟨z,hz,hzy⟩ := sInf_lt_iff.mp h
  exact le_antisymm (uhi _) (le_trans (le_of_eq (Eq.symm hz)) (hd.1.2 x hzy.le))

theorem anti_NC (hc : ConjF C) : Antitone (NC C) := by
  intro x z hxz
  apply sSup_le
  intro y hy
  exact NC_of_zero (le_antisymm ((hc.1.1 y hxz).trans_eq hy) (ulo _))

theorem anti_ND (hd : DisjF D) : Antitone (ND D) := by
  intro x z hxz
  apply le_sInf
  intro y hy
  exact ND_of_one (le_antisymm (uhi _) (le_trans (le_of_eq (Eq.symm hy)) (hd.1.1 y hxz)))

theorem left_pass {f : U → U} (hf : LeftF f) (h : ∀ z < x, f z ≤ y) (h0 : f 0 ≤ y) :
    f x ≤ y := by
  rcases (ulo x).eq_or_lt with e|e
  · exact e ▸ h0
  have : NeBot (𝓝[<] x) := nhdsLT_neBot_of_exists_lt ⟨0,e⟩
  apply le_of_tendsto ((hf x).mono (Iio_subset_Iic_self))
  filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

theorem right_pass {f : U → U} (hf : RightF f) (h : ∀ z > x, y ≤ f z) (h1 : y ≤ f 1) :
    y ≤ f x := by
  rcases (uhi x).eq_or_lt with e|e
  · exact e.symm ▸ h1
  have : NeBot (𝓝[>] x) := nhdsGT_neBot_of_exists_gt ⟨1,e⟩
  apply ge_of_tendsto ((hf x).mono (Ioi_subset_Ici_self))
  filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

theorem s3zero (hc : ConjF C) (hl : LeftOp C) (x y : U) : C x y = 0 ↔ y ≤ NC C x := by
  refine ⟨fun e => NC_of_zero e,fun e => ?_⟩
  apply le_antisymm _ (ulo _)
  exact left_pass (hl.2 x) (fun _ h => le_of_eq (zero_of_lt_NC hc (h.trans_le e)))
    (conj_absorb hc x).2.le

theorem s3one (hd : DisjF D) (hr : RightOp D) (x y : U) : D x y = 1 ↔ ND D x ≤ y := by
  refine ⟨fun e => ND_of_one e,fun e => ?_⟩
  apply le_antisymm (uhi _)
  exact right_pass (hr.2 x) (fun _ h => (one_of_ND_lt hd (e.trans_lt h)).ge)
    (disj_absorb hd x).2.ge

theorem nc_left (hc : ConjF C) (hl : LeftOp C) : LeftF (NC C) := by
  intro x
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz using hb.trans_le (anti_NC hc hz)
  · intro b hb
    have p : ∃ u < x, NC C u < b := by
      by_contra! h
      apply hb.not_ge
      apply (s3zero hc hl _ _).mp
      exact le_antisymm (left_pass (f := fun z => C z b) (x := x) (hl.1 b)
        (fun z hz => ((s3zero hc hl z b).mpr (h z hz)).le)
        (conj_absorb hc b).1.le) (ulo _)
    obtain ⟨u,hu,hb'⟩ := p
    filter_upwards [Ioc_mem_nhdsLE hu] with z hz using (anti_NC hc hz.1.le).trans_lt hb'

theorem nd_right (hd : DisjF D) (hr : RightOp D) : RightF (ND D) := by
  intro x
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have p : ∃ u > x, b < ND D u := by
      by_contra! h
      apply hb.not_ge
      apply (s3one hd hr _ _).mp
      exact le_antisymm (uhi _) (right_pass (f := fun z => D z b) (x := x) (hr.1 b)
        (fun z hz => ((s3one hd hr z b).mpr (h z hz)).ge)
        (disj_absorb hd b).1.ge)
    obtain ⟨u,hu,hb'⟩ := p
    filter_upwards [Ico_mem_nhdsGE hu] with z hz using hb'.trans_le (anti_ND hd hz.2.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz using (anti_ND hd hz).trans_lt hb

def claim_5 : Prop := ∀ C : Op, ConjF C → LeftOp C →
  (∀ x y, C x y = 0 ↔ y ≤ NC C x) ∧
  (∀ x, IsGreatest {t | C x t = 0} (NC C x)) ∧ LeftF (NC C)

theorem prove_claim_5 : claim_5 := by
  intro C hc hl
  exact ⟨s3zero hc hl,fun x => ⟨(s3zero hc hl _ _).mpr le_rfl,
    fun _ hy => NC_of_zero hy⟩,nc_left hc hl⟩

def claim_8 : Prop := ∀ D : Op, DisjF D → RightOp D →
  (∀ x y, D x y = 1 ↔ ND D x ≤ y) ∧
  (∀ x, ND D x = sInf {t | D x t = 1}) ∧ RightF (ND D)

theorem prove_claim_8 : claim_8 := fun _ hd hr =>
  ⟨s3one hd hr,fun _ => rfl,nd_right hd hr⟩

def Reflects (N : U → U) : Prop :=
  (∀ x y, y < N x → x ≤ N y) ∧ (∀ x y, N x < y → N y ≤ x)

theorem reflect_nc (hc : ConjF C) (hs : CommOp C) : Reflects (NC C) := by
  constructor
  · intro x y h
    exact NC_of_zero ((hs y x).trans (zero_of_lt_NC hc h))
  · intro x y h
    exact le_of_not_gt fun h' =>
      h.not_ge (NC_of_zero ((hs x y).trans (zero_of_lt_NC hc h')))

theorem reflect_nd (hd : DisjF D) (hs : CommOp D) : Reflects (ND D) := by
  constructor
  · intro x y h
    exact le_of_not_gt fun h' =>
      h.not_ge (ND_of_one ((hs x y).trans (one_of_ND_lt hd h')))
  · intro x y h
    exact ND_of_one ((hs y x).trans (one_of_ND_lt hd h))

theorem invol_of_strict (hr : Reflects N) (h : StrictAnti N) : Function.Involutive N := by
  intro x
  apply le_antisymm
  · by_contra! e
    obtain ⟨w,hw,h'⟩ := exists_between e
    exact (h hw).not_ge (hr.1 (N x) w h')
  · by_contra! e
    obtain ⟨w,hw,h'⟩ := exists_between e
    exact (h h').not_ge (hr.2 (N x) w hw)

theorem invol_of_cont (hr : Reflects N) (hn : NegF N) (h : Continuous N) :
    Function.Involutive N := by
  have hs := (neg_cont_iff_onto hn).mp h
  intro x
  apply le_antisymm
  · by_contra! e
    obtain ⟨w,hw,h'⟩ := exists_between e
    obtain ⟨z,rfl⟩ := hs w
    have g : N x < z := lt_of_not_ge fun le => h'.not_ge (hn.2.2 le)
    exact hw.not_ge (hr.2 x z g)
  · by_contra! e
    obtain ⟨w,hw,h'⟩ := exists_between e
    obtain ⟨z,rfl⟩ := hs w
    have g : z < N x := lt_of_not_ge fun le => hw.not_ge (hn.2.2 le)
    exact h'.not_ge (hr.1 x z g)

theorem reflect_results (hr : Reflects N) (hn : NegF N) :
    (Continuous N → StrongN N) ∧ (¬ Continuous N → ¬ StrictAnti N) :=
  ⟨fun h => ⟨hn,invol_of_cont hr hn h⟩,fun h e =>
    h (strong_strict ⟨hn,invol_of_strict hr e⟩).2.2⟩

def fourEquiv (N : U → U) : Prop :=
  (StrictAnti N ↔ Continuous N) ∧ (Continuous N ↔ StrictN N) ∧ (StrictN N ↔ StrongN N)

theorem reflect_equiv (hr : Reflects N) (hn : NegF N) : fourEquiv N := by
  have p := (reflect_results hr hn).1
  have q : StrictAnti N → StrongN N := fun h => ⟨hn,invol_of_strict hr h⟩
  exact ⟨⟨fun h => (strong_strict (q h)).2.2,fun h => (strong_strict (p h)).2.1⟩,
    ⟨fun h => strong_strict (p h),fun h => h.2.2⟩,⟨fun h => q h.2.1,strong_strict⟩⟩

def claim_6 : Prop := ∀ C : Op, ConjF C → CommOp C → NegF (NC C) →
  (Continuous (NC C) → StrongN (NC C)) ∧ (¬ Continuous (NC C) → ¬ StrictAnti (NC C))

theorem prove_claim_6 : claim_6 := fun _ hc hs => reflect_results (reflect_nc hc hs)

def claim_7 : Prop := ∀ C : Op, ConjF C → CommOp C → NegF (NC C) → fourEquiv (NC C)

theorem prove_claim_7 : claim_7 := fun _ hc hs => reflect_equiv (reflect_nc hc hs)

def claim_9 : Prop := ∀ D : Op, DisjF D → CommOp D → NegF (ND D) →
  (Continuous (ND D) → StrongN (ND D)) ∧ (¬ Continuous (ND D) → ¬ StrictAnti (ND D))

theorem prove_claim_9 : claim_9 := fun _ hd hs => reflect_results (reflect_nd hd hs)

def claim_10 : Prop := ∀ D : Op, DisjF D → CommOp D → NegF (ND D) → fourEquiv (ND D)

theorem prove_claim_10 : claim_10 := fun _ hd hs => reflect_equiv (reflect_nd hd hs)

def LEM1 (D : Op) (N : U → U) : Prop := ∀ x, D (N x) x = 1
def LEM2 (D : Op) (N : U → U) : Prop := ∀ x, D x (N x) = 1
def Excl (D : Op) (N : U → U) : Prop := LEM1 D N ∧ LEM2 D N
def Noncontr (C : Op) (N : U → U) : Prop :=
  (∀ x, C (N x) x = 0) ∧ (∀ x, C x (N x) = 0)

def claim_11 : Prop := ∀ (D : Op) (N : U → U), DisjF D → NegF N → Excl D N →
  (∀ x, ND D (N x) ≤ x) ∧ (∀ x, ND D x ≤ N x)

theorem prove_claim_11 : claim_11 :=
  fun _ _ _ _ h => ⟨fun x => ND_of_one (h.1 x),fun x => ND_of_one (h.2 x)⟩

def claim_12 : Prop := ∀ (D : Op) (N : U → U), DisjF D → RightOp D → NegF N →
  (Excl D N ↔ ∀ x, ND D (N x) ≤ x ∧ ND D x ≤ N x)

theorem prove_claim_12 : claim_12 := by
  intro D N hd hr hn
  constructor
  · intro h x
    obtain ⟨f,g⟩ := prove_claim_11 D N hd hn h
    exact ⟨f x,g x⟩
  · intro h
    exact ⟨fun x => (s3one hd hr _ _).mpr (h x).1,fun x => (s3one hd hr _ _).mpr (h x).2⟩

def claim_13 : Prop := ∀ (C : Op) (N : U → U), ConjF C → NegF N → Noncontr C N →
  (∀ x, x ≤ NC C (N x)) ∧ (∀ x, N x ≤ NC C x)

theorem prove_claim_13 : claim_13 :=
  fun _ _ _ _ h => ⟨fun x => NC_of_zero (h.1 x),fun x => NC_of_zero (h.2 x)⟩

def claim_14 : Prop := ∀ (C : Op) (N : U → U), ConjF C → LeftOp C → NegF N →
  (Noncontr C N ↔ ∀ x, x ≤ NC C (N x) ∧ N x ≤ NC C x)

theorem prove_claim_14 : claim_14 := by
  intro C N hc hl hn
  constructor
  · intro h x
    obtain ⟨f,g⟩ := prove_claim_13 C N hc hn h
    exact ⟨f x,g x⟩
  · intro h
    exact ⟨fun x => (s3zero hc hl _ _).mpr (h x).1,fun x => (s3zero hc hl _ _).mpr (h x).2⟩

def makeI (D : Op) (N : U → U) : Op := fun x y => D (N x) y
def LeftZero (D : Op) : Prop := ∀ x, D 0 x = x
def RightZero (D : Op) : Prop := ∀ x, D x 0 = x

def claim_15 : Prop := ∀ (D : Op) (N : U → U), DisjF D → NegF N →
  ImpF (makeI D N) ∧ (NP (makeI D N) ↔ LeftZero D) ∧
  (CommOp D → AssocOp D → EP (makeI D N))

theorem prove_claim_15 : claim_15 := by
  intro D N hd hn
  refine ⟨⟨fun y _ _ hx => hd.1.1 y (hn.2.2 hx),fun x => hd.1.2 (N x),?_,?_,?_⟩,?_,?_⟩
  · rw [makeI,hn.1,hd.2.2.2.1]
  · rw [makeI,hn.2.1,hd.2.2.2.2]
  · rw [makeI,hn.2.1,hd.2.1]
  · simp only [NP,makeI,hn.2.1,LeftZero]
  · intro hc ha x y z
    change D (N x) (D (N y) z) = D (N y) (D (N x) z)
    rw [← ha, hc (N x) (N y), ha]

theorem ofOP (h : OP (makeI D N)) : Function.LeftInverse (ND D) N := by
  intro x
  apply le_antisymm
  · exact ND_of_one ((h x x).mpr le_rfl)
  · exact le_sInf fun y hy => (h x y).mp hy

theorem opRule (hd : DisjF D) (h : Function.LeftInverse (ND D) N)
    (he : LEM1 D N) : OP (makeI D N) := by
  intro x y
  constructor
  · intro a
    exact (h x).symm.trans_le (ND_of_one a)
  · intro l
    exact le_antisymm (uhi _) ((he x).symm.trans_le (hd.1.2 (N x) l))

def claim_16 : Prop := ∀ (D : Op) (N : U → U), DisjF D → NegF N → NegF (ND D) →
  (IP (makeI D N) ↔ LEM1 D N) ∧
  (CommOp D → (OP (makeI D N) ↔
    LEM1 D N ∧ N = ND D ∧ StrongN N ∧ StrongN (ND D)))

theorem prove_claim_16 : claim_16 := by
  intro D N hd hn hi
  refine ⟨Iff.rfl,fun hc => ⟨fun h => ?_,?_⟩⟩
  · have l := ofOP h
    have g := (prove_claim_9 D hd hc hi).1 (left_pair hi hn l).1
    have e : N = ND D := funext fun x => (g.2 (N x)).symm.trans (congrArg (ND D) (l x))
    exact ⟨fun x => (h x x).mpr le_rfl,e,e.symm ▸ g,g⟩
  · rintro ⟨he,rfl,_,hs⟩
    exact opRule hd hs.2 he

def claim_17 : Prop := ∀ D : Op, DisjF D → NegF (ND D) →
  let I := makeI D (ND D)
  (NP I ↔ LeftZero D) ∧
  (CommOp D → AssocOp D → EP I) ∧
  (IP I ↔ LEM1 D (ND D)) ∧
  (OP I ↔ LEM1 D (ND D) ∧ StrongN (ND D)) ∧
  (CommOp D → RCP I (ND D) ∧ (Continuous (ND D) → LCP I (ND D) ∧ CP I (ND D)))

theorem prove_claim_17 : claim_17 := by
  intro D hd hn
  have p := prove_claim_15 D (ND D) hd hn
  refine ⟨p.2.1,p.2.2,Iff.rfl,⟨fun h => ⟨fun x => (h x x).mpr le_rfl,hn,ofOP h⟩,
    fun h => opRule hd h.2.2 h.1⟩,?_⟩
  intro hc
  refine ⟨fun x y => hc _ _,?_⟩
  intro h
  have g := ((prove_claim_9 D hd hc hn).1 h).2
  constructor
  · intro x y
    change D (ND D (ND D x)) y = D (ND D (ND D y)) x
    rw [g x,g y,hc]
  · intro x y
    change D (ND D x) y = D (ND D (ND D y)) (ND D x)
    rw [g y,hc]

noncomputable def pinv (N : U → U) (x : U) : U := sSup {t | x < N t}

noncomputable def selectN (N : U → U) (x : U) : U := if x = 0 then 1 else pinv N x

theorem pgap (h : NegF N) (hc : Continuous N) (x : U) : N (pinv N x) = x := by
  have hs := (neg_cont_iff_onto h).mp hc
  apply le_antisymm
  · by_contra! e
    obtain ⟨v,hv,e'⟩ := exists_between e
    obtain ⟨t,rfl⟩ := hs v
    have ht : t ≤ pinv N x := le_sSup (s := {t | x < N t}) hv
    exact e'.not_ge (h.2.2 ht)
  · by_contra! e
    obtain ⟨v,hv,e'⟩ := exists_between e
    obtain ⟨t,rfl⟩ := hs v
    have ht : pinv N x ≤ t := by
      apply sSup_le
      intro u hu
      exact le_of_not_gt fun y => (e'.trans hu).not_ge (h.2.2 y.le)
    exact hv.not_ge (h.2.2 ht)

theorem selNeg (_h : NegF N) : NegF (selectN N) := by
  refine ⟨ite_eq_left rfl,?_,?_⟩
  · rw [selectN,ite_eq_right one_ne_zero]
    apply le_antisymm _ (ulo _)
    apply sSup_le
    intro b hb
    exact False.elim ((uhi (N b)).not_gt hb)
  · intro x y e
    by_cases hx : x = 0
    · rw [hx,show selectN N 0 = 1 from ite_eq_left rfl]
      exact uhi _
    have hy : y ≠ 0 := fun hy => hx (le_antisymm (e.trans_eq hy) (ulo _))
    simp only [selectN,ite_eq_right hx,ite_eq_right hy]
    exact sSup_le_sSup fun _ hz => e.trans_lt hz

theorem selInv (h : NegF N) (hc : Continuous N) : Function.LeftInverse N (selectN N) := by
  intro x
  by_cases hx : x = 0
  · rw [hx,selectN,ite_eq_left rfl,h.2.1]
  · rw [selectN,ite_eq_right hx,pgap h hc]

theorem pinv_eq_left (hm : NegF M) (h : Function.LeftInverse M N) : pinv N = M := by
  funext y
  apply le_antisymm
  · apply sSup_le
    intro x hx
    exact (h x).symm.trans_le (hm.2.2 (show y < N x from hx).le)
  · by_contra! e
    obtain ⟨x,hx,h'⟩ := exists_between e
    have p : y < N x := lt_of_not_ge fun g => h'.not_ge ((hm.2.2 g).trans_eq (h x))
    exact hx.not_ge (le_sSup (s := {t | y < N t}) p)

def claim_18 : Prop := ∀ N : U → U, NegF N → Continuous N →
  NegF (selectN N) ∧ StrictAnti (selectN N) ∧ pinv (selectN N) = N ∧
  N ∘ selectN N = id ∧ Set.EqOn (selectN N ∘ N) id (Set.range (selectN N))

theorem prove_claim_18 : claim_18 := by
  intro N hn hc
  have g := selInv hn hc
  refine ⟨selNeg hn,(left_pair hn (selNeg hn) g).2,pinv_eq_left hn g,funext g,?_⟩
  rintro _ ⟨x,rfl⟩
  exact congrArg (selectN N) (g x)

noncomputable def NI (I : Op) (x : U) : U := I x 0

noncomputable def recoverD (I : Op) : Op := fun x y => I (selectN (NI I) x) y

def SameRows (I : Op) : Prop := ∀ x z, NI I x = NI I z → ∀ y, I x y = I z y

def claim_19 : Prop := ∀ I : Op, (∀ y, Antitone fun x => I x y) → I 0 0 = 1 →
  I 1 0 = 0 → NegF (NI I)

theorem prove_claim_19 : claim_19 := fun _ m h0 h1 => ⟨h0,h1,m 0⟩

theorem imp_neg (h : ImpF I) : NegF (NI I) :=
  prove_claim_19 _ h.1 h.2.2.1 h.2.2.2.2

theorem imp_top (h : ImpF I) (y : U) : I 0 y = 1 :=
  le_antisymm (uhi _) (h.2.2.1.symm.trans_le (h.2.1 0 (ulo y)))

def claim_20 : Prop := ∀ I : Op, ImpF I → NegF (NI I) → Continuous (NI I) →
  DisjF (recoverD I)

theorem prove_claim_20 : claim_20 := by
  intro I h hn _
  have p := selNeg hn
  refine ⟨⟨fun y _ _ l => h.1 y (p.2.2 l),fun _ => h.2.1 _⟩,?_,?_,?_,?_⟩
  · rw [recoverD,p.1,h.2.2.2.2]
  · rw [recoverD,p.2.1,imp_top h]
  · rw [recoverD,p.2.1,h.2.2.1]
  · rw [recoverD,p.1,h.2.2.2.1]

theorem selRight (hn : StrictN N) : Function.RightInverse N (selectN N) := by
  intro x
  exact hn.2.1.injective (selInv hn.1 hn.2.2 (N x))

theorem selStrict (hn : StrictN N) : StrictN (selectN N) :=
  ⟨selNeg hn.1,(prove_claim_18 N hn.1 hn.2.2).2.1,
    (neg_cont_iff_onto (selNeg hn.1)).mpr (selRight hn).surjective⟩

theorem selStrong (hn : StrongN N) : selectN N = N := by
  have g := strong_strict hn
  exact funext fun x => g.2.1.injective ((selInv hn.1 g.2.2 x).trans (hn.2 x).symm)

def Represents (I D : Op) (N : U → U) : Prop :=
  DisjF D ∧ RightZero D ∧ NegF N ∧ Continuous N ∧ I = makeI D N

def UniqueRep (I : Op) : Prop :=
  ∀ (D E : Op) (M N : U → U), Represents I D M → Represents I E N → D = E ∧ M = N

theorem repNI (h : Represents I D N) : NI I = N := by
  funext x
  change I x 0 = _
  rw [h.2.2.2.2,makeI,h.2.1]

theorem repDI (h : Represents I D N) : recoverD I = D := by
  funext x y
  rw [recoverD,repNI h,h.2.2.2.2,makeI,selInv h.2.2.1 h.2.2.2.1 x]

theorem repRows (h : Represents I D N) : SameRows I := by
  intro x z e y
  rw [repNI h] at e
  rw [h.2.2.2.2,makeI,makeI,e]

theorem uniqueRep (I : Op) : UniqueRep I := by
  intro D E M N h g
  exact ⟨(repDI h).symm.trans (repDI g),(repNI h).symm.trans (repNI g)⟩

theorem constructRep (h : ImpF I) (hc : Continuous (NI I)) (hs : SameRows I) :
    Represents I (recoverD I) (NI I) := by
  have hn := imp_neg h
  have e := selInv hn hc
  refine ⟨prove_claim_20 I h hn hc,fun x => e x,hn,hc,?_⟩
  exact funext fun x => funext fun y => hs x _ (e (NI I x)).symm y

def claim_21 : Prop := ∀ I : Op,
  ((∃ D N, Represents I D N) ↔ ImpF I ∧ NegF (NI I) ∧ Continuous (NI I) ∧ SameRows I) ∧
  UniqueRep I

theorem prove_claim_21 : claim_21 := by
  intro I
  refine ⟨?_,uniqueRep I⟩
  constructor
  · rintro ⟨D,N,h⟩
    refine ⟨?_,?_,?_,repRows h⟩
    · rw [h.2.2.2.2]
      exact (prove_claim_15 D N h.1 h.2.2.1).1
    · rw [repNI h]; exact h.2.2.1
    · rw [repNI h]; exact h.2.2.2.1
  · rintro ⟨hi,_,hc,hs⟩
    exact ⟨_,_,constructRep hi hc hs⟩

theorem rowsStrict (hs : StrictN (NI I)) : SameRows I := by
  intro x z e y
  exact congrArg (fun t => I t y) (hs.2.1.injective e)

theorem strictRep (h : ImpF I) (hn : StrictN (NI I)) : Represents I (recoverD I) (NI I) :=
  constructRep h hn.2.2 (rowsStrict hn)

def claim_22 : Prop := ∀ I : Op,
  (∃ (D : Op) (N : U → U), DisjF D ∧ RightZero D ∧ StrictN N ∧ I = makeI D N) ↔
  ImpF I ∧ StrictN (NI I)

theorem prove_claim_22 : claim_22 := by
  intro I
  constructor
  · rintro ⟨D,N,hd,hz,hn,rfl⟩
    refine ⟨(prove_claim_15 D N hd hn.1).1,?_⟩
    rw [repNI (I := makeI D N) (D := D) (N := N) ⟨hd,hz,hn.1,hn.2.2,rfl⟩]
    exact hn
  · rintro ⟨hi,hn⟩
    have h := strictRep hi hn
    exact ⟨_,_,h.1,h.2.1,hn,h.2.2.2.2⟩

def claim_23 : Prop := ∀ I : Op,
  (∃ (D : Op) (N : U → U), DisjF D ∧ RightZero D ∧ StrongN N ∧ I = makeI D N) ↔
  ImpF I ∧ StrongN (NI I)

theorem prove_claim_23 : claim_23 := by
  intro I
  constructor
  · rintro ⟨D,N,hd,hz,hn,rfl⟩
    refine ⟨(prove_claim_15 D N hd hn.1).1,?_⟩
    rw [repNI (I := makeI D N) (D := D) (N := N) ⟨hd,hz,hn.1,(strong_strict hn).2.2,rfl⟩]
    exact hn
  · rintro ⟨hi,hn⟩
    have h := strictRep hi (strong_strict hn)
    exact ⟨_,_,h.1,h.2.1,hn,h.2.2.2.2⟩

def ContOp (I : Op) := Continuous (fun p : U × U => I p.1 p.2)

theorem composeC (hd : ContOp D) (hn : Continuous N) : ContOp (makeI D N) :=
  Continuous.comp hd ((hn.comp continuous_fst).prodMk continuous_snd)

def claim_24 : Prop := ∀ I : Op,
  (ContOp I ∧ ∃ (D : Op) (N : U → U), DisjF D ∧ RightZero D ∧ StrictN N ∧ I = makeI D N) ↔
  ∃ D : Op, DisjF D ∧ ContOp D ∧ StrictN (NI I) ∧ I = makeI D (NI I)

theorem prove_claim_24 : claim_24 := by
  intro I
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨hi,hn⟩ := (prove_claim_22 I).mp h
    have a := strictRep hi hn
    exact ⟨_,a.1,composeC hc (selStrict hn).2.2,hn,a.2.2.2.2⟩
  · rintro ⟨D,hd,hc,hn,e⟩
    have hi : ImpF I := e.symm ▸ (prove_claim_15 D (NI I) hd hn.1).1
    exact ⟨e.symm ▸ composeC hc hn.2.2,(prove_claim_22 I).mpr ⟨hi,hn⟩⟩

def MonSecond (I : Op) := ∀ x, Monotone (I x)
def BiZero (D : Op) := LeftZero D ∧ RightZero D

theorem contra_fiber (hc : Continuous (NI I)) (hn : NegF (NI I)) (hr : RCP I (NI I)) :
    SameRows I := by
  intro x z e y
  obtain ⟨t,rfl⟩ := (neg_cont_iff_onto hn).mp hc y
  exact (hr x t).trans ((congrArg (I t) e).trans (hr z t).symm)

theorem contra_imp (hm : MonSecond I) (hc : Continuous (NI I)) (hn : NegF (NI I))
    (hr : RCP I (NI I)) : ImpF I := by
  refine ⟨?_,hm,hn.1,?_,hn.2.1⟩
  · intro y
    obtain ⟨t,rfl⟩ := (neg_cont_iff_onto hn).mp hc y
    intro x z h
    change I z (NI I t) ≤ I x (NI I t)
    rw [hr z t,hr x t]
    exact hm t (hn.2.2 h)
  · have p : I 1 (NI I 0) = I 0 (NI I 1) := hr 1 0
    rw [hn.1,hn.2.1] at p
    exact p.trans hn.1

theorem recover_comm (hn : NegF (NI I)) (hc : Continuous (NI I)) (hr : RCP I (NI I)) :
    CommOp (recoverD I) := by
  intro x y
  have e := selInv hn hc
  have p := hr (selectN (NI I) x) (selectN (NI I) y)
  rw [e x,e y] at p
  exact p

def CommRep (I : Op) (P : (U → U) → Prop) := ∃ (D : Op) (N : U → U),
  DisjF D ∧ CommOp D ∧ BiZero D ∧ P N ∧ I = makeI D N

def SymTest (I : Op) (P : (U → U) → Prop) :=
  MonSecond I ∧ RCP I (NI I) ∧ P (NI I)

def ContN (N : U → U) : Prop := NegF N ∧ Continuous N

theorem comm_character (I : Op) (P : (U → U) → Prop) (hp : ∀ N, P N → ContN N) :
    CommRep I P ↔ SymTest I P := by
  constructor
  · rintro ⟨D,N,hd,hs,h0,hn,rfl⟩
    have hi : NI (makeI D N) = N := funext fun x => h0.2 (N x)
    unfold SymTest
    rw [hi]
    exact ⟨fun x => hd.1.2 _,fun _ _ => hs _ _,hn⟩
  · rintro ⟨hm,hr,hp'⟩
    obtain ⟨hn,hc⟩ := hp _ hp'
    have hi := contra_imp hm hc hn hr
    have m := constructRep hi hc (contra_fiber hc hn hr)
    have c := recover_comm hn hc hr
    exact ⟨recoverD I,NI I,m.1,c,⟨fun x => (c 0 x).trans (m.2.1 x),m.2.1⟩,hp',m.2.2.2.2⟩

def claim_25 : Prop := ∀ I : Op,
  (CommRep I ContN ↔ SymTest I ContN) ∧ (CommRep I StrictN ↔ SymTest I StrictN) ∧
  (CommRep I StrongN ↔ SymTest I StrongN)

theorem prove_claim_25 : claim_25 := fun I =>
  ⟨comm_character I _ (fun _ h => h),comm_character I _ (fun _ h => ⟨h.1,h.2.2⟩),
   comm_character I _ (fun _ h => ⟨h.1,(strong_strict h).2.2⟩)⟩

def Induced (I : Op) : Prop := ∃ D : Op,
  DisjF D ∧ CommOp D ∧ BiZero D ∧ ContN (ND D) ∧ I = makeI D (ND D)

theorem stdInv : Function.Involutive stdN := by
  intro x
  apply Subtype.ext
  change 1 - (1 - x.val) = x.val
  ring

theorem stdNeg : StrongN stdN := by
  refine ⟨⟨?_,?_,?_⟩,stdInv⟩
  · exact Subtype.ext (sub_zero (1:ℝ))
  · exact Subtype.ext (sub_self (1:ℝ))
  · intro x y h
    exact sub_le_sub_left (show x.val ≤ y.val from h) (1:ℝ)

noncomputable def maxD : Op := fun x y => max x y

noncomputable def kdOp : Op := makeI maxD stdN

theorem maxDisj : DisjF maxD :=
  ⟨⟨fun _ _ _ h => max_le_max h le_rfl,fun _ _ _ h => max_le_max le_rfl h⟩,
   max_self _,max_self _,max_eq_left zero_le_one,max_eq_right zero_le_one⟩

theorem maxZeros : BiZero maxD := ⟨fun x => max_eq_right (ulo x), fun x => max_eq_left (ulo x)⟩

theorem kdTest : SymTest kdOp StrongN :=
  (prove_claim_25 kdOp).2.2.mp
    ⟨maxD,stdN,maxDisj,fun x y => max_comm x y,maxZeros,stdNeg,rfl⟩

theorem kdFails : ¬ Induced kdOp := by
  rintro ⟨D,hd,_,hz,hc,e⟩
  have a : Represents kdOp D (ND D) := ⟨hd,hz.2,hc.1,hc.2,e⟩
  have b : Represents kdOp maxD stdN :=
    ⟨maxDisj,maxZeros.2,stdNeg.1,(strong_strict stdNeg).2.2,rfl⟩
  obtain ⟨rfl,v⟩ := uniqueRep kdOp D maxD _ _ a b
  let m : U := ⟨1/2, by constructor <;> norm_num⟩
  have hm : m < 1 := by change (1:ℝ)/2 < 1; norm_num
  have high : (1:U) ≤ ND maxD m := by
    apply le_sInf
    intro y hy
    change max m y = 1 at hy
    exact le_of_not_gt fun h => (max_lt hm h).ne hy
  rw [v] at high
  change (1:ℝ) ≤ 1 - 1/2 at high
  norm_num at high

def claim_26 : Prop := ∀ I : Op,
  (Induced I ↔ SymTest I ContN) ∧ (Induced I ↔ SymTest I StrictN) ∧
  (Induced I ↔ SymTest I StrongN)

theorem Induced.continuous_test (h : Induced I) : SymTest I ContN := by
  obtain ⟨D,hd,hs,hz,hn,he⟩ := h
  exact (prove_claim_25 I).1.mp ⟨D,ND D,hd,hs,hz,hn,he⟩

theorem kdThree :
    SymTest kdOp ContN ∧ SymTest kdOp StrictN ∧ SymTest kdOp StrongN ∧ ¬ Induced kdOp := by
  obtain ⟨hm,hr,hs⟩ := kdTest
  exact ⟨⟨hm,hr,hs.1,(strong_strict hs).2.2⟩,⟨hm,hr,strong_strict hs⟩,kdTest,kdFails⟩

theorem kdThreeFailures :
    (¬ ∀ I, Induced I ↔ SymTest I ContN) ∧
    (¬ ∀ I, Induced I ↔ SymTest I StrictN) ∧
    (¬ ∀ I, Induced I ↔ SymTest I StrongN) :=
  ⟨fun h => kdFails ((h kdOp).mpr kdThree.1),
   fun h => kdFails ((h kdOp).mpr kdThree.2.1),
   fun h => kdFails ((h kdOp).mpr kdTest)⟩

theorem refute_claim_26 : ¬ claim_26 := fun h => kdFails ((h kdOp).2.2.mpr kdTest)

lemma t1_val_zero : (0 : U).val = 0 := rfl

lemma t1_val_one : (1 : U).val = 1 := rfl

lemma t1_val_stdN (x : U) : (stdN x).val = 1 - x.val := rfl

lemma t1_zero_le (x : U) : 0 ≤ x := x.property.1

lemma t1_le_one (x : U) : x ≤ 1 := x.property.2

lemma t1_zero_ne_one : (0 : U) ≠ 1 := by
  intro h
  have h' : (0 : ℝ) = 1 := t1_val_zero.symm.trans ((congrArg Subtype.val h).trans t1_val_one)
  norm_num at h'

lemma t1_lt_iff (x y : U) : x < y ↔ x.val < y.val := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (Subtype.ext h)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (congrArg Subtype.val h)⟩⟩

lemma t1_lt_one_of_ne_one {x : U} (hx : x ≠ 1) : x < 1 :=
  lt_of_le_of_ne (t1_le_one x) hx

lemma t1_eq_one_of_one_le {x : U} (hx : 1 ≤ x) : x = 1 :=
  le_antisymm (t1_le_one x) hx

lemma t1_eq_zero_of_le_zero {x : U} (hx : x ≤ 0) : x = 0 :=
  le_antisymm hx (t1_zero_le x)

lemma t1_bddAbove (S : Set U) : BddAbove S :=
  ⟨1, by intro x _; exact t1_le_one x⟩

lemma t1_min_eq_zero_iff (x y : U) : min x y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    rcases le_total x y with hxy | hyx
    · left; rw [min_eq_left hxy] at h; exact h
    · right; rw [min_eq_right hyx] at h; exact h
  · rintro (rfl | rfl)
    · exact min_eq_left (t1_zero_le y)
    · exact min_eq_right (t1_zero_le x)

lemma t1_sSup_eq_of_mem_of_le {S : Set U} {a : U}
    (ha : a ∈ S) (hle : ∀ t ∈ S, t ≤ a) : sSup S = a :=
  le_antisymm (csSup_le ⟨a, ha⟩ (by intro t ht; exact hle t ht))
    (le_csSup (t1_bddAbove S) ha)

lemma t1_sSup_eq_one_of_Ico {S : Set U} (h : ∀ t : U, t < 1 → t ∈ S) : sSup S = 1 := by
  apply le_antisymm (t1_le_one (sSup S))
  by_contra hlt
  have h1 : sSup S < 1 := lt_of_not_ge hlt
  have h1'' : (sSup S).val < (1 : U).val := (t1_lt_iff (sSup S) 1).mp h1
  have h1' : (sSup S).val < 1 := by rw [t1_val_one] at h1''; exact h1''
  let m : U := ⟨((sSup S).val + 1) / 2, by
    constructor <;> linarith [(sSup S).property.1, h1']⟩
  have hm_lt : m < 1 := (t1_lt_iff m 1).mpr (by
    rw [t1_val_one]
    change ((sSup S).val + 1) / 2 < 1
    linarith)
  have hm_le : m ≤ sSup S := le_csSup (t1_bddAbove S) (h m hm_lt)
  have hm_le' : ((sSup S).val + 1) / 2 ≤ (sSup S).val := hm_le
  linarith

lemma t1_NC_eq_const_one {C : Op} (h : ∀ x t : U, t < 1 → C x t = 0) :
    NC C = fun _ => 1 := by
  funext x
  unfold NC
  exact t1_sSup_eq_one_of_Ico (fun t ht => h x t ht)

lemma t1_not_negF_of_NC_one_eq_one {C : Op} (h : NC C 1 = 1) : ¬ NegF (NC C) := by
  intro hneg
  exact t1_zero_ne_one (hneg.2.1.symm.trans h)

lemma t1_NC_eq_lowN {C : Op}
    (h0 : C 0 1 = 0)
    (hpos : ∀ x t : U, x ≠ 0 → (C x t = 0 ↔ t = 0)) :
    NC C = lowN := by
  funext x
  unfold NC lowN
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl]
    exact t1_sSup_eq_of_mem_of_le h0 (fun t _ => t1_le_one t)
  · rw [ite_eq_right hx]
    exact t1_sSup_eq_of_mem_of_le ((hpos x 0 hx).mpr rfl)
      (fun t ht => le_of_eq ((hpos x t hx).mp ht))

lemma t1_NC_eq_highN {C : Op}
    (h1 : ∀ t : U, C 1 t = 0 ↔ t = 0)
    (hlt : ∀ x t : U, x < 1 → t < 1 → C x t = 0) :
    NC C = highN := by
  funext x
  unfold NC highN
  by_cases hx : x = 1
  · subst hx
    rw [ite_eq_left rfl]
    exact t1_sSup_eq_of_mem_of_le ((h1 0).mpr rfl)
      (fun t ht => le_of_eq ((h1 t).mp ht))
  · rw [ite_eq_right hx]
    exact t1_sSup_eq_one_of_Ico (fun t ht => hlt x t (t1_lt_one_of_ne_one hx) ht)

lemma t1_NC_eq_stdN {C : Op}
    (h : ∀ x t : U, C x t = 0 ↔ x.val + t.val ≤ 1) :
    NC C = stdN := by
  funext x
  unfold NC
  apply t1_sSup_eq_of_mem_of_le
  · exact (h x (stdN x)).mpr (by rw [t1_val_stdN]; linarith)
  · intro t ht
    have hle : x.val + t.val ≤ 1 := (h x t).mp ht
    change t.val ≤ (stdN x).val
    rw [t1_val_stdN]
    linarith

lemma t1_negF_lowN : NegF lowN := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lowN; exact ite_eq_left rfl
  · unfold lowN; exact ite_eq_right t1_zero_ne_one.symm
  · intro x y hxy
    unfold lowN
    by_cases hy : y = 0
    · have hx : x = 0 := t1_eq_zero_of_le_zero (hxy.trans (le_of_eq hy))
      rw [ite_eq_left hy, ite_eq_left hx]
    · rw [ite_eq_right hy]
      exact t1_zero_le _

lemma t1_negF_highN : NegF highN := by
  refine ⟨?_, ?_, ?_⟩
  · unfold highN; exact ite_eq_right t1_zero_ne_one
  · unfold highN; exact ite_eq_left rfl
  · intro x y hxy
    unfold highN
    by_cases hx : x = 1
    · have hy : y = 1 := t1_eq_one_of_one_le ((le_of_eq hx.symm).trans hxy)
      rw [ite_eq_left hx, ite_eq_left hy]
    · rw [ite_eq_right hx]
      exact t1_le_one _

lemma t1_negF_stdN : NegF stdN := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext; rw [t1_val_stdN, t1_val_zero, t1_val_one]; norm_num
  · apply Subtype.ext; rw [t1_val_stdN, t1_val_one, t1_val_zero]; norm_num
  · intro x y hxy
    change (stdN y).val ≤ (stdN x).val
    rw [t1_val_stdN, t1_val_stdN]
    have hxy' : x.val ≤ y.val := hxy
    linarith

lemma t1_negF_NC_iff {C : Op} (hC : ConjF C) : NegF (NC C) ↔ NC C 1 = 0 := by
  constructor
  · intro h; exact h.2.1
  · intro h1
    refine ⟨?_, h1, ?_⟩
    · unfold NC
      exact t1_sSup_eq_of_mem_of_le hC.2.2.2.2 (fun t _ => t1_le_one t)
    · intro x y hxy
      unfold NC
      have h0 : C y 0 = 0 :=
        t1_eq_zero_of_le_zero ((hC.1.1 0 (t1_le_one y)).trans (le_of_eq hC.2.2.2.1))
      apply csSup_le ⟨0, h0⟩
      intro t ht
      have hyt : C y t = 0 := ht
      have hxt : C x t = 0 :=
        t1_eq_zero_of_le_zero ((hC.1.1 t hxy).trans (le_of_eq hyt))
      exact le_csSup (t1_bddAbove {u | C x u = 0}) hxt

lemma t1_conjF_of_rise {C : Op} (hRise : Rise C)
    (h11 : C 1 1 = 1) (h10 : C 1 0 = 0) (h01 : C 0 1 = 0) : ConjF C := by
  refine ⟨hRise, h11, ?_, h10, h01⟩
  exact t1_eq_zero_of_le_zero ((hRise.1 0 (t1_zero_le 1)).trans (le_of_eq h10))

lemma t1_conjF_of_comm {C : Op} (hcomm : ∀ x y, C x y = C y x)
    (hmono : ∀ y, Monotone fun x => C x y)
    (h11 : C 1 1 = 1) (h10 : C 1 0 = 0) : ConjF C := by
  apply t1_conjF_of_rise
  · constructor
    · exact hmono
    · intro x y₁ y₂ hy
      rw [hcomm x y₁, hcomm x y₂]
      exact hmono x hy
  · exact h11
  · exact h10
  · rw [hcomm 0 1]; exact h10

lemma t1_conjF_swap {C : Op} (hC : ConjF C) : ConjF (fun x y => C y x) :=
  ⟨⟨fun y => hC.1.2 y, fun x => hC.1.1 x⟩, hC.2.1, hC.2.2.1, hC.2.2.2.2, hC.2.2.2.1⟩

lemma t1_rise_of_sum_le_one {f : Op} (hf : Rise f) :
    Rise (fun x y => if x.val + y.val ≤ 1 then 0 else f x y) := by
  constructor
  · intro y x₁ x₂ hx
    by_cases h1 : x₁.val + y.val ≤ 1
    · dsimp only
      rw [ite_eq_left h1]; exact t1_zero_le _
    · have h2 : ¬ x₂.val + y.val ≤ 1 := by
        have hx' : x₁.val ≤ x₂.val := hx
        have hgt : 1 < x₁.val + y.val := lt_of_not_ge h1
        linarith
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
      exact hf.1 y hx
  · intro x y₁ y₂ hy
    by_cases h1 : x.val + y₁.val ≤ 1
    · dsimp only
      rw [ite_eq_left h1]; exact t1_zero_le _
    · have h2 : ¬ x.val + y₂.val ≤ 1 := by
        have hy' : y₁.val ≤ y₂.val := hy
        have hgt : 1 < x.val + y₁.val := lt_of_not_ge h1
        linarith
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
      exact hf.2 x hy

noncomputable def t1_C0 (x y : U) : U := if x = 1 ∧ y = 1 then 1 else 0

lemma t1_C0_comm (x y : U) : t1_C0 x y = t1_C0 y x := by
  unfold t1_C0
  by_cases h : x = 1 ∧ y = 1
  · have h' : y = 1 ∧ x = 1 := ⟨h.2, h.1⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (y = 1 ∧ x = 1) := fun hxy => h ⟨hxy.2, hxy.1⟩
    rw [ite_eq_right h, ite_eq_right h']

theorem t1_C0_conjF : ConjF t1_C0 := by
  apply t1_conjF_of_comm t1_C0_comm
  · intro y x₁ x₂ hx
    unfold t1_C0
    by_cases h1 : x₁ = 1 ∧ y = 1
    · have hx2 : x₂ = 1 := t1_eq_one_of_one_le ((le_of_eq h1.1.symm).trans hx)
      have h2 : x₂ = 1 ∧ y = 1 := ⟨hx2, h1.2⟩
      dsimp only
      rw [ite_eq_left h1, ite_eq_left h2]
    · dsimp only
      rw [ite_eq_right h1]
      exact t1_zero_le _
  · unfold t1_C0
    exact ite_eq_left ⟨rfl, rfl⟩
  · unfold t1_C0
    have h : ¬ ((1 : U) = 1 ∧ (0 : U) = 1) := fun h => t1_zero_ne_one h.2
    exact ite_eq_right h

theorem t1_C0_NC : NC t1_C0 = fun _ => 1 := by
  apply t1_NC_eq_const_one
  intro x t ht
  unfold t1_C0
  have h : ¬ (x = 1 ∧ t = 1) := fun h => ne_of_lt ht h.2
  exact ite_eq_right h

theorem t1_C0_not_negF : ¬ NegF (NC t1_C0) :=
  t1_not_negF_of_NC_one_eq_one (congrFun t1_C0_NC 1)

noncomputable def t1_C1 (x y : U) : U := if x = 0 ∨ y = 0 then 0 else 1

lemma t1_C1_comm (x y : U) : t1_C1 x y = t1_C1 y x := by
  unfold t1_C1
  by_cases h : x = 0 ∨ y = 0
  · have h' : y = 0 ∨ x = 0 := h.symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (y = 0 ∨ x = 0) := fun hxy => h hxy.symm
    rw [ite_eq_right h, ite_eq_right h']

theorem t1_C1_conjF : ConjF t1_C1 := by
  apply t1_conjF_of_comm t1_C1_comm
  · intro y x₁ x₂ hx
    unfold t1_C1
    by_cases h1 : x₁ = 0 ∨ y = 0
    · dsimp only
      rw [ite_eq_left h1]; exact t1_zero_le _
    · have h2 : ¬ (x₂ = 0 ∨ y = 0) := by
        rintro (hx2 | hy)
        · exact h1 (Or.inl (t1_eq_zero_of_le_zero (hx.trans (le_of_eq hx2))))
        · exact h1 (Or.inr hy)
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
  · unfold t1_C1
    have h : ¬ ((1 : U) = 0 ∨ (1 : U) = 0) := fun h => h.elim t1_zero_ne_one.symm t1_zero_ne_one.symm
    exact ite_eq_right h
  · unfold t1_C1
    exact ite_eq_left (Or.inr rfl)

theorem t1_C1_NC : NC t1_C1 = lowN := by
  apply t1_NC_eq_lowN
  · unfold t1_C1; exact ite_eq_left (Or.inl rfl)
  · intro x t hx
    unfold t1_C1
    constructor
    · intro h
      by_contra ht
      have h' : ¬ (x = 0 ∨ t = 0) := fun ho => ho.elim hx ht
      rw [ite_eq_right h'] at h
      exact t1_zero_ne_one h.symm
    · intro ht
      exact ite_eq_left (Or.inr ht)

theorem t1_C1_negF : NegF (NC t1_C1) := by
  rw [t1_C1_NC]; exact t1_negF_lowN

noncomputable def t1_C2 (x y : U) : U := if x = 1 then y else 0

theorem t1_C2_conjF : ConjF t1_C2 := by
  apply t1_conjF_of_rise
  · constructor
    · intro y x₁ x₂ hx
      unfold t1_C2
      by_cases h1 : x₁ = 1
      · have h2 : x₂ = 1 := t1_eq_one_of_one_le ((le_of_eq h1.symm).trans hx)
        dsimp only
        rw [ite_eq_left h1, ite_eq_left h2]
      · dsimp only
        rw [ite_eq_right h1]
        exact t1_zero_le _
    · intro x y₁ y₂ hy
      unfold t1_C2
      by_cases hx : x = 1
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact hy
      · rw [ite_eq_right hx, ite_eq_right hx]
  · unfold t1_C2; exact ite_eq_left rfl
  · unfold t1_C2; exact ite_eq_left rfl
  · unfold t1_C2; exact ite_eq_right t1_zero_ne_one

theorem t1_C2_NC : NC t1_C2 = highN := by
  apply t1_NC_eq_highN
  · intro t
    have h : t1_C2 1 t = t := ite_eq_left rfl
    exact ⟨fun ht => h.symm.trans ht, fun ht => h.trans ht⟩
  · intro x t hx _
    unfold t1_C2
    exact ite_eq_right (ne_of_lt hx)

theorem t1_C2_negF : NegF (NC t1_C2) := by
  rw [t1_C2_NC]; exact t1_negF_highN

noncomputable def t1_C3 (x y : U) : U := if y = 1 then x else 0

theorem t1_C3_conjF : ConjF t1_C3 := t1_conjF_swap t1_C2_conjF

theorem t1_C3_NC : NC t1_C3 = fun _ => 1 := by
  apply t1_NC_eq_const_one
  intro x t ht
  unfold t1_C3
  exact ite_eq_right (ne_of_lt ht)

theorem t1_C3_not_negF : ¬ NegF (NC t1_C3) :=
  t1_not_negF_of_NC_one_eq_one (congrFun t1_C3_NC 1)

noncomputable def t1_C4 (x y : U) : U := if x.val + y.val ≤ 1 then 0 else y

theorem t1_C4_conjF : ConjF t1_C4 := by
  have hRise : Rise (fun _ y : U => y) :=
    ⟨by intro y _ _ _; exact le_rfl, by intro _ y₁ y₂ hy; exact hy⟩
  apply t1_conjF_of_rise (t1_rise_of_sum_le_one hRise)
  · have h : ¬ ((1 : U).val + (1 : U).val ≤ 1) := by rw [t1_val_one]; norm_num
    exact ite_eq_right h
  · have h : (1 : U).val + (0 : U).val ≤ 1 := by rw [t1_val_one, t1_val_zero]; norm_num
    exact ite_eq_left h
  · have h : (0 : U).val + (1 : U).val ≤ 1 := by rw [t1_val_zero, t1_val_one]; norm_num
    exact ite_eq_left h

theorem t1_C4_NC : NC t1_C4 = stdN := by
  apply t1_NC_eq_stdN
  intro x t
  unfold t1_C4
  by_cases h : x.val + t.val ≤ 1
  · exact ⟨fun _ => h, fun _ => ite_eq_left h⟩
  · refine ⟨fun ht0 => False.elim ?_, fun hle => (h hle).elim⟩
    rw [ite_eq_right h] at ht0
    have ht0' : t.val = 0 := (congrArg Subtype.val ht0).trans t1_val_zero
    have hgt : 1 < x.val + t.val := lt_of_not_ge h
    linarith [x.property.2]

theorem t1_C4_negF : NegF (NC t1_C4) := by
  rw [t1_C4_NC]; exact t1_negF_stdN

noncomputable def t1_C5 (x y : U) : U := if y = 0 then 0 else x

theorem t1_C5_conjF : ConjF t1_C5 := by
  apply t1_conjF_of_rise
  · constructor
    · intro y x₁ x₂ hx
      unfold t1_C5
      by_cases hy : y = 0
      · dsimp only
        rw [ite_eq_left hy, ite_eq_left hy]
      · dsimp only
        rw [ite_eq_right hy, ite_eq_right hy]
        exact hx
    · intro x y₁ y₂ hy
      unfold t1_C5
      by_cases h1 : y₁ = 0
      · rw [ite_eq_left h1]
        exact t1_zero_le _
      · have h2 : y₂ ≠ 0 := fun hy2 =>
          h1 (t1_eq_zero_of_le_zero (hy.trans (le_of_eq hy2)))
        rw [ite_eq_right h1, ite_eq_right h2]
  · unfold t1_C5; exact ite_eq_right t1_zero_ne_one.symm
  · unfold t1_C5; exact ite_eq_left rfl
  · unfold t1_C5; exact ite_eq_right t1_zero_ne_one.symm

theorem t1_C5_NC : NC t1_C5 = lowN := by
  apply t1_NC_eq_lowN
  · unfold t1_C5; exact ite_eq_right t1_zero_ne_one.symm
  · intro x t hx
    unfold t1_C5
    by_cases ht : t = 0
    · exact ⟨fun _ => ht, fun _ => ite_eq_left ht⟩
    · refine ⟨fun h => False.elim ?_, fun h => (ht h).elim⟩
      rw [ite_eq_right ht] at h
      exact hx h

theorem t1_C5_negF : NegF (NC t1_C5) := by
  rw [t1_C5_NC]; exact t1_negF_lowN

noncomputable def t1_TM (x y : U) : U := min x y

theorem t1_TM_conjF : ConjF t1_TM := by
  apply t1_conjF_of_comm (fun x y => min_comm x y)
  · intro y x₁ x₂ hx
    exact le_min ((min_le_left x₁ y).trans hx) (min_le_right x₁ y)
  · exact min_self 1
  · exact min_eq_right (t1_zero_le 1)

theorem t1_TM_NC : NC t1_TM = lowN := by
  apply t1_NC_eq_lowN
  · exact min_eq_left (t1_zero_le 1)
  · intro x t hx
    exact ⟨fun h => ((t1_min_eq_zero_iff x t).mp h).elim (fun h0 => (hx h0).elim) id,
           fun ht => (t1_min_eq_zero_iff x t).mpr (Or.inr ht)⟩

theorem t1_TM_negF : NegF (NC t1_TM) := by
  rw [t1_TM_NC]; exact t1_negF_lowN

noncomputable def t1_TP (x y : U) : U :=
  ⟨x.val * y.val, by
    constructor
    · exact mul_nonneg x.property.1 y.property.1
    · calc
        x.val * y.val ≤ 1 * y.val := mul_le_mul_of_nonneg_right x.property.2 y.property.1
        _ = y.val := one_mul y.val
        _ ≤ 1 := y.property.2⟩

theorem t1_TP_conjF : ConjF t1_TP := by
  apply t1_conjF_of_comm (fun x y => Subtype.ext (mul_comm x.val y.val))
  · intro y x₁ x₂ hx
    exact mul_le_mul_of_nonneg_right hx y.property.1
  · apply Subtype.ext
    change (1 : U).val * (1 : U).val = (1 : U).val
    rw [t1_val_one]; norm_num
  · apply Subtype.ext
    change (1 : U).val * (0 : U).val = (0 : U).val
    rw [t1_val_one, t1_val_zero]; norm_num

theorem t1_TP_NC : NC t1_TP = lowN := by
  apply t1_NC_eq_lowN
  · apply Subtype.ext
    change (0 : U).val * (1 : U).val = (0 : U).val
    rw [t1_val_zero, t1_val_one]; norm_num
  · intro x t hx
    have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext (h.trans t1_val_zero.symm))
    constructor
    · intro h
      have h' : x.val * t.val = 0 := (congrArg Subtype.val h).trans t1_val_zero
      have ht' : t.val = 0 := (mul_eq_zero.mp h').resolve_left hx'
      exact Subtype.ext (ht'.trans t1_val_zero.symm)
    · intro ht
      apply Subtype.ext
      change x.val * t.val = (0 : U).val
      rw [ht, t1_val_zero, mul_zero]

theorem t1_TP_negF : NegF (NC t1_TP) := by
  rw [t1_TP_NC]; exact t1_negF_lowN

noncomputable def t1_TL (x y : U) : U :=
  ⟨max (x.val + y.val - 1) 0, by
    constructor
    · exact le_max_right _ _
    · exact max_le (by linarith [x.property.2, y.property.2]) (by norm_num)⟩

lemma t1_TL_comm (x y : U) : t1_TL x y = t1_TL y x := by
  apply Subtype.ext
  change max (x.val + y.val - 1) 0 = max (y.val + x.val - 1) 0
  rw [add_comm x.val y.val]

theorem t1_TL_conjF : ConjF t1_TL := by
  apply t1_conjF_of_comm t1_TL_comm
  · intro y x₁ x₂ hx
    change max (x₁.val + y.val - 1) 0 ≤ max (x₂.val + y.val - 1) 0
    have hx' : x₁.val ≤ x₂.val := hx
    have h1 : x₁.val + y.val - 1 ≤ x₂.val + y.val - 1 := by linarith
    exact max_le (h1.trans (le_max_left _ _)) (le_max_right _ _)
  · apply Subtype.ext
    change max ((1 : U).val + (1 : U).val - 1) 0 = (1 : U).val
    rw [t1_val_one]
    have h : (0 : ℝ) ≤ 1 + 1 - 1 := by norm_num
    rw [max_eq_left h]
    norm_num
  · apply Subtype.ext
    change max ((1 : U).val + (0 : U).val - 1) 0 = (0 : U).val
    rw [t1_val_one, t1_val_zero]
    have h : (1 : ℝ) + 0 - 1 ≤ 0 := by norm_num
    exact max_eq_right h

theorem t1_TL_NC : NC t1_TL = stdN := by
  apply t1_NC_eq_stdN
  intro x t
  constructor
  · intro h
    have h' : max (x.val + t.val - 1) 0 = 0 := (congrArg Subtype.val h).trans t1_val_zero
    have hle : x.val + t.val - 1 ≤ 0 := (le_max_left _ _).trans (le_of_eq h')
    linarith
  · intro h
    apply Subtype.ext
    change max (x.val + t.val - 1) 0 = (0 : U).val
    rw [t1_val_zero]
    have h' : x.val + t.val - 1 ≤ 0 := by linarith
    exact max_eq_right h'

theorem t1_TL_negF : NegF (NC t1_TL) := by
  rw [t1_TL_NC]; exact t1_negF_stdN

noncomputable def t1_TD (x y : U) : U := if x < 1 ∧ y < 1 then 0 else min x y

lemma t1_TD_comm (x y : U) : t1_TD x y = t1_TD y x := by
  unfold t1_TD
  by_cases h : x < 1 ∧ y < 1
  · have h' : y < 1 ∧ x < 1 := ⟨h.2, h.1⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (y < 1 ∧ x < 1) := fun hxy => h ⟨hxy.2, hxy.1⟩
    rw [ite_eq_right h, ite_eq_right h', min_comm]

theorem t1_TD_conjF : ConjF t1_TD := by
  apply t1_conjF_of_comm t1_TD_comm
  · intro y x₁ x₂ hx
    unfold t1_TD
    by_cases h1 : x₁ < 1 ∧ y < 1
    · dsimp only
      rw [ite_eq_left h1]; exact t1_zero_le _
    · have h2 : ¬ (x₂ < 1 ∧ y < 1) := fun h => h1 ⟨lt_of_le_of_lt hx h.1, h.2⟩
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
      exact le_min ((min_le_left x₁ y).trans hx) (min_le_right x₁ y)
  · unfold t1_TD
    have h : ¬ ((1 : U) < 1 ∧ (1 : U) < 1) := fun h => lt_irrefl (1 : U) h.1
    rw [ite_eq_right h]
    exact min_self 1
  · unfold t1_TD
    have h : ¬ ((1 : U) < 1 ∧ (0 : U) < 1) := fun h => lt_irrefl (1 : U) h.1
    rw [ite_eq_right h]
    exact min_eq_right (t1_zero_le 1)

theorem t1_TD_NC : NC t1_TD = highN := by
  apply t1_NC_eq_highN
  · intro t
    have h : t1_TD 1 t = t := by
      unfold t1_TD
      have hlt : ¬ ((1 : U) < 1 ∧ t < 1) := fun h => lt_irrefl (1 : U) h.1
      rw [ite_eq_right hlt]
      exact min_eq_right (t1_le_one t)
    exact ⟨fun ht => h.symm.trans ht, fun ht => h.trans ht⟩
  · intro x t hx ht
    unfold t1_TD
    exact ite_eq_left ⟨hx, ht⟩

theorem t1_TD_negF : NegF (NC t1_TD) := by
  rw [t1_TD_NC]; exact t1_negF_highN

noncomputable def t1_TnM (x y : U) : U := if x.val + y.val ≤ 1 then 0 else min x y

theorem t1_TnM_conjF : ConjF t1_TnM := by
  apply t1_conjF_of_rise (t1_rise_of_sum_le_one t1_TM_conjF.1)
  · have h : ¬ ((1 : U).val + (1 : U).val ≤ 1) := by rw [t1_val_one]; norm_num
    rw [ite_eq_right h]
    exact min_self 1
  · have h : (1 : U).val + (0 : U).val ≤ 1 := by rw [t1_val_one, t1_val_zero]; norm_num
    exact ite_eq_left h
  · have h : (0 : U).val + (1 : U).val ≤ 1 := by rw [t1_val_zero, t1_val_one]; norm_num
    exact ite_eq_left h

theorem t1_TnM_NC : NC t1_TnM = stdN := by
  apply t1_NC_eq_stdN
  intro x t
  unfold t1_TnM
  by_cases h : x.val + t.val ≤ 1
  · exact ⟨fun _ => h, fun _ => ite_eq_left h⟩
  · refine ⟨fun ht0 => False.elim ?_, fun hle => (h hle).elim⟩
    rw [ite_eq_right h] at ht0
    have hgt : 1 < x.val + t.val := lt_of_not_ge h
    rcases (t1_min_eq_zero_iff x t).mp ht0 with hx0 | ht0'
    · have hx' : x.val = 0 := (congrArg Subtype.val hx0).trans t1_val_zero
      linarith [t.property.2]
    · have ht' : t.val = 0 := (congrArg Subtype.val ht0').trans t1_val_zero
      linarith [x.property.2]

theorem t1_TnM_negF : NegF (NC t1_TnM) := by
  rw [t1_TnM_NC]; exact t1_negF_stdN

def claim_27 : Prop := (ConjF t1_C0 ∧ NC t1_C0 = (fun _ => 1) ∧ ¬ NegF (NC t1_C0))

theorem prove_claim_27 : claim_27 := ⟨t1_C0_conjF, t1_C0_NC, t1_C0_not_negF⟩

def claim_28 : Prop := (ConjF t1_C1 ∧ NC t1_C1 = lowN ∧ NegF (NC t1_C1))

theorem prove_claim_28 : claim_28 := ⟨t1_C1_conjF, t1_C1_NC, t1_C1_negF⟩

def claim_29 : Prop := (ConjF t1_C2 ∧ NC t1_C2 = highN ∧ NegF (NC t1_C2))

theorem prove_claim_29 : claim_29 := ⟨t1_C2_conjF, t1_C2_NC, t1_C2_negF⟩

def claim_30 : Prop := (ConjF t1_C3 ∧ NC t1_C3 = (fun _ => 1) ∧ ¬ NegF (NC t1_C3))

theorem prove_claim_30 : claim_30 := ⟨t1_C3_conjF, t1_C3_NC, t1_C3_not_negF⟩

def claim_31 : Prop := (ConjF t1_C4 ∧ NC t1_C4 = stdN ∧ NegF (NC t1_C4))

theorem prove_claim_31 : claim_31 := ⟨t1_C4_conjF, t1_C4_NC, t1_C4_negF⟩

def claim_32 : Prop := (ConjF t1_C5 ∧ NC t1_C5 = lowN ∧ NegF (NC t1_C5))

theorem prove_claim_32 : claim_32 := ⟨t1_C5_conjF, t1_C5_NC, t1_C5_negF⟩

def claim_33 : Prop := (ConjF t1_TM ∧ NC t1_TM = lowN ∧ NegF (NC t1_TM))

theorem prove_claim_33 : claim_33 := ⟨t1_TM_conjF, t1_TM_NC, t1_TM_negF⟩

def claim_34 : Prop := (ConjF t1_TP ∧ NC t1_TP = lowN ∧ NegF (NC t1_TP))

theorem prove_claim_34 : claim_34 := ⟨t1_TP_conjF, t1_TP_NC, t1_TP_negF⟩

def claim_35 : Prop := (ConjF t1_TL ∧ NC t1_TL = stdN ∧ NegF (NC t1_TL))

theorem prove_claim_35 : claim_35 := ⟨t1_TL_conjF, t1_TL_NC, t1_TL_negF⟩

def claim_36 : Prop := (ConjF t1_TD ∧ NC t1_TD = highN ∧ NegF (NC t1_TD))

theorem prove_claim_36 : claim_36 := ⟨t1_TD_conjF, t1_TD_NC, t1_TD_negF⟩

def claim_37 : Prop := (ConjF t1_TnM ∧ NC t1_TnM = stdN ∧ NegF (NC t1_TnM))

theorem prove_claim_37 : claim_37 := ⟨t1_TnM_conjF, t1_TnM_NC, t1_TnM_negF⟩

lemma t2_val_zero : (0 : U).val = 0 := by
  simp

lemma t2_val_one : (1 : U).val = 1 := by
  simp

lemma t2_le_iff (x y : U) : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

lemma t2_zero_le (x : U) : (0 : U) ≤ x :=
  (t2_le_iff 0 x).mpr (by rw [t2_val_zero]; exact x.property.1)

lemma t2_le_one (x : U) : x ≤ (1 : U) :=
  (t2_le_iff x 1).mpr (by rw [t2_val_one]; exact x.property.2)

lemma t2_eq_zero_iff (x : U) : x = 0 ↔ x.val = 0 := by
  constructor
  · intro h
    rw [h, t2_val_zero]
  · intro h
    exact Subtype.ext (by rw [t2_val_zero]; exact h)

lemma t2_eq_one_iff (x : U) : x = 1 ↔ x.val = 1 := by
  constructor
  · intro h
    rw [h, t2_val_one]
  · intro h
    exact Subtype.ext (by rw [t2_val_one]; exact h)

lemma t2_zero_ne_one : (0 : U) ≠ (1 : U) := by
  intro h
  have hv : (0 : U).val = (1 : U).val := congrArg Subtype.val h
  rw [t2_val_zero, t2_val_one] at hv
  linarith

lemma t2_eq_zero_of_le_zero {x : U} (hx : x ≤ 0) : x = 0 :=
  le_antisymm hx (t2_zero_le x)

lemma t2_eq_one_of_one_le {x : U} (hx : 1 ≤ x) : x = 1 :=
  le_antisymm (t2_le_one x) hx

lemma t2_lt_one_iff_ne_one (x : U) : x < 1 ↔ x ≠ 1 :=
  ⟨ne_of_lt, fun h => lt_of_le_of_ne (t2_le_one x) h⟩

lemma t2_ND_eq (D : Op) (x a : U)
    (ha : D x a = 1) (hle : ∀ t : U, D x t = 1 → a ≤ t) :
    ND D x = a := by
  unfold ND
  apply le_antisymm
  · refine csInf_le ?_ ha
    refine ⟨(0 : U), ?_⟩
    intro t _
    exact t2_zero_le t
  · refine le_csInf ⟨a, ha⟩ ?_
    intro t ht
    exact hle t ht

lemma t2_ND_eq_of_iff (D : Op) (x a : U)
    (h : ∀ t : U, D x t = 1 ↔ a ≤ t) :
    ND D x = a :=
  t2_ND_eq D x a ((h a).mpr le_rfl) fun t ht => (h t).mp ht

lemma t2_disjF_swap (D : Op) (hD : DisjF D) : DisjF (fun x y => D y x) := by
  rcases hD with ⟨⟨h1, h2⟩, h00, h11, h10, h01⟩
  exact ⟨⟨fun y => h2 y, fun x => h1 x⟩, h00, h11, h01, h10⟩

noncomputable def t2_mkMin1 (f : U → U → ℝ) (hf : ∀ x y, 0 ≤ f x y) : Op :=
  fun x y => ⟨min 1 (f x y), ⟨le_min (zero_le_one : (0 : ℝ) ≤ 1) (hf x y), min_le_left 1 (f x y)⟩⟩

lemma t2_mkMin1_eq_one_iff (f : U → U → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y : U) :
    t2_mkMin1 f hf x y = 1 ↔ 1 ≤ f x y := by
  rw [t2_eq_one_iff]
  change min 1 (f x y) = 1 ↔ 1 ≤ f x y
  constructor
  · intro h
    have hle : min 1 (f x y) ≤ f x y := min_le_right 1 (f x y)
    linarith
  · intro h
    exact le_antisymm (min_le_left 1 (f x y)) (le_min le_rfl h)

lemma t2_disjF_mkMin1 (f : U → U → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hf1 : ∀ y, Monotone fun x => f x y)
    (hf2 : ∀ x, Monotone fun y => f x y)
    (h00 : f 0 0 = 0)
    (h10 : 1 ≤ f 1 0)
    (h01 : 1 ≤ f 0 1) :
    DisjF (t2_mkMin1 f hf) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    rw [t2_le_iff]
    change min 1 (f x₁ y) ≤ min 1 (f x₂ y)
    exact le_min (min_le_left 1 (f x₁ y)) (le_trans (min_le_right 1 (f x₁ y)) (hf1 y hx))
  · intro x y₁ y₂ hy
    rw [t2_le_iff]
    change min 1 (f x y₁) ≤ min 1 (f x y₂)
    exact le_min (min_le_left 1 (f x y₁)) (le_trans (min_le_right 1 (f x y₁)) (hf2 x hy))
  · rw [t2_eq_zero_iff]
    change min 1 (f 0 0) = 0
    rw [h00]
    exact le_antisymm (min_le_right (1 : ℝ) 0) (le_min (zero_le_one : (0 : ℝ) ≤ 1) le_rfl)
  · exact (t2_mkMin1_eq_one_iff f hf 1 1).mpr (le_trans h10 (hf2 1 (t2_zero_le 1)))
  · exact (t2_mkMin1_eq_one_iff f hf 1 0).mpr h10
  · exact (t2_mkMin1_eq_one_iff f hf 0 1).mpr h01

lemma t2_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : 0 ≤ (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
  have h2 : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
  linarith

lemma t2_sq_le_one (x : U) : x.val ^ 2 ≤ 1 := by
  have h := t2_sq_le_sq_of_nonneg x.property.1 x.property.2
  have hone : (1 : ℝ) ^ 2 = 1 := by ring
  linarith

lemma t2_le_sqrt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ Real.sqrt b ↔ a ^ 2 ≤ b := by
  constructor
  · intro h
    have hsq : a ^ 2 ≤ Real.sqrt b ^ 2 := t2_sq_le_sq_of_nonneg ha h
    rwa [Real.sq_sqrt hb] at hsq
  · intro h
    have h1 : Real.sqrt (a ^ 2) ≤ Real.sqrt b := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha] at h1

lemma t2_sqrt_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a ≤ b ↔ a ≤ b ^ 2 := by
  constructor
  · intro h
    have hsq : Real.sqrt a ^ 2 ≤ b ^ 2 := t2_sq_le_sq_of_nonneg (Real.sqrt_nonneg a) h
    rwa [Real.sq_sqrt ha] at hsq
  · intro h
    have h1 : Real.sqrt a ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hb] at h1

lemma t2_negF_lowN : NegF lowN := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lowN
    rw [ite_eq_left rfl]
  · unfold lowN
    rw [ite_eq_right t2_zero_ne_one.symm]
  · intro x y hxy
    unfold lowN
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      exact t2_le_one _
    · rw [ite_eq_right hx]
      have hy : y ≠ 0 := by
        intro hy
        rw [hy] at hxy
        exact hx (t2_eq_zero_of_le_zero hxy)
      rw [ite_eq_right hy]

lemma t2_negF_highN : NegF highN := by
  refine ⟨?_, ?_, ?_⟩
  · unfold highN
    rw [ite_eq_right t2_zero_ne_one]
  · unfold highN
    rw [ite_eq_left rfl]
  · intro x y hxy
    unfold highN
    by_cases hy : y = 1
    · rw [ite_eq_left hy]
      exact t2_zero_le _
    · rw [ite_eq_right hy]
      have hx : x ≠ 1 := by
        intro hx
        rw [hx] at hxy
        exact hy (t2_eq_one_of_one_le hxy)
      rw [ite_eq_right hx]

lemma t2_negF_stdN : NegF stdN := by
  refine ⟨?_, ?_, ?_⟩
  · rw [t2_eq_one_iff]
    change 1 - (0 : U).val = 1
    rw [t2_val_zero]
    ring
  · rw [t2_eq_zero_iff]
    change 1 - (1 : U).val = 0
    rw [t2_val_one]
    ring
  · intro x y hxy
    rw [t2_le_iff]
    change 1 - y.val ≤ 1 - x.val
    have h : x.val ≤ y.val := (t2_le_iff x y).mp hxy
    linarith

lemma t2_stdN_le_iff (x t : U) : stdN x ≤ t ↔ stdN t ≤ x := by
  rw [t2_le_iff, t2_le_iff]
  change 1 - x.val ≤ t.val ↔ 1 - t.val ≤ x.val
  constructor <;> intro h <;> linarith

lemma t2_one_le_stdN_add_iff (x y : U) : 1 ≤ (stdN x).val + y.val ↔ x ≤ y := by
  rw [t2_le_iff]
  change 1 ≤ (1 - x.val) + y.val ↔ x.val ≤ y.val
  constructor <;> intro h <;> linarith

lemma t2_highN_le_iff (x t : U) : highN x ≤ t ↔ x = 1 ∨ t = 1 := by
  unfold highN
  by_cases hx : x = 1
  · rw [ite_eq_left hx]
    exact ⟨fun _ => Or.inl hx, fun _ => t2_zero_le t⟩
  · rw [ite_eq_right hx]
    constructor
    · intro h
      exact Or.inr (t2_eq_one_of_one_le h)
    · rintro (h | h)
      · exact False.elim (hx h)
      · rw [h]

noncomputable def t2_D4 : Op :=
  t2_mkMin1 (fun x y => x.val ^ 2 + y.val ^ 2)
    (fun x y => add_nonneg (sq_nonneg x.val) (sq_nonneg y.val))

noncomputable def t2_N4 (x : U) : U :=
  ⟨Real.sqrt (1 - x.val ^ 2), by
    constructor
    · exact Real.sqrt_nonneg _
    · calc
        Real.sqrt (1 - x.val ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by have := sq_nonneg x.val; linarith)
        _ = 1 := Real.sqrt_one⟩

noncomputable def t2_I4 : Op :=
  t2_mkMin1 (fun x y => 1 - x.val ^ 2 + y.val ^ 2)
    (fun x y => by
      have hx : x.val ^ 2 ≤ 1 := t2_sq_le_one x
      have hy : 0 ≤ y.val ^ 2 := sq_nonneg y.val
      linarith)

lemma t2_disjF_D4 : DisjF t2_D4 := by
  unfold t2_D4
  refine t2_disjF_mkMin1 _ _ ?_ ?_ ?_ ?_ ?_
  · intro y x₁ x₂ hx
    dsimp only
    have hsq : x₁.val ^ 2 ≤ x₂.val ^ 2 :=
      t2_sq_le_sq_of_nonneg x₁.property.1 ((t2_le_iff x₁ x₂).mp hx)
    linarith
  · intro x y₁ y₂ hy
    dsimp only
    have hsq : y₁.val ^ 2 ≤ y₂.val ^ 2 :=
      t2_sq_le_sq_of_nonneg y₁.property.1 ((t2_le_iff y₁ y₂).mp hy)
    linarith
  · rw [t2_val_zero]
    ring
  · rw [t2_val_one, t2_val_zero]
    norm_num
  · rw [t2_val_zero, t2_val_one]
    norm_num

lemma t2_negF_N4 : NegF t2_N4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [t2_eq_one_iff]
    change Real.sqrt (1 - (0 : U).val ^ 2) = 1
    rw [t2_val_zero]
    have h1 : (1 : ℝ) - 0 ^ 2 = 1 := by ring
    rw [h1, Real.sqrt_one]
  · rw [t2_eq_zero_iff]
    change Real.sqrt (1 - (1 : U).val ^ 2) = 0
    rw [t2_val_one]
    have h0 : (1 : ℝ) - 1 ^ 2 = 0 := by ring
    rw [h0, Real.sqrt_zero]
  · intro x y hxy
    rw [t2_le_iff]
    change Real.sqrt (1 - y.val ^ 2) ≤ Real.sqrt (1 - x.val ^ 2)
    have hsq : x.val ^ 2 ≤ y.val ^ 2 :=
      t2_sq_le_sq_of_nonneg x.property.1 ((t2_le_iff x y).mp hxy)
    exact Real.sqrt_le_sqrt (by linarith)

lemma t2_ND_D4 (x : U) : ND t2_D4 x = t2_N4 x := by
  refine t2_ND_eq_of_iff t2_D4 x (t2_N4 x) fun t => ?_
  unfold t2_D4
  rw [t2_mkMin1_eq_one_iff, t2_le_iff]
  change 1 ≤ x.val ^ 2 + t.val ^ 2 ↔ Real.sqrt (1 - x.val ^ 2) ≤ t.val
  have hx : 0 ≤ 1 - x.val ^ 2 := by
    have := t2_sq_le_one x
    linarith
  rw [t2_sqrt_le_iff hx t.property.1]
  constructor <;> intro h <;> linarith

lemma t2_imp_D4 (x y : U) : t2_D4 (ND t2_D4 x) y = t2_I4 x y := by
  rw [t2_ND_D4 x]
  apply Subtype.ext
  change min 1 (Real.sqrt (1 - x.val ^ 2) ^ 2 + y.val ^ 2) = min 1 (1 - x.val ^ 2 + y.val ^ 2)
  have hx : 0 ≤ 1 - x.val ^ 2 := by
    have := t2_sq_le_one x
    linarith
  rw [Real.sq_sqrt hx]

noncomputable def t2_D5 : Op :=
  t2_mkMin1 (fun x y => x.val + Real.sqrt y.val)
    (fun x y => add_nonneg x.property.1 (Real.sqrt_nonneg y.val))

noncomputable def t2_N5 (x : U) : U :=
  ⟨(1 - x.val) ^ 2, by
    constructor
    · exact sq_nonneg (1 - x.val)
    · have h1 : 0 ≤ 1 - x.val := by linarith [x.property.2]
      have h2 : 1 - x.val ≤ 1 := by linarith [x.property.1]
      have hsq := t2_sq_le_sq_of_nonneg h1 h2
      have hone : (1 : ℝ) ^ 2 = 1 := by ring
      linarith⟩

noncomputable def t2_I5 : Op :=
  t2_mkMin1 (fun x y => (1 - x.val) ^ 2 + Real.sqrt y.val)
    (fun x y => add_nonneg (sq_nonneg (1 - x.val)) (Real.sqrt_nonneg y.val))

lemma t2_disjF_D5 : DisjF t2_D5 := by
  unfold t2_D5
  refine t2_disjF_mkMin1 _ _ ?_ ?_ ?_ ?_ ?_
  · intro y x₁ x₂ hx
    dsimp only
    have hxv : x₁.val ≤ x₂.val := (t2_le_iff x₁ x₂).mp hx
    linarith
  · intro x y₁ y₂ hy
    dsimp only
    have hsq : Real.sqrt y₁.val ≤ Real.sqrt y₂.val :=
      Real.sqrt_le_sqrt ((t2_le_iff y₁ y₂).mp hy)
    linarith
  · rw [t2_val_zero, Real.sqrt_zero]
    ring
  · rw [t2_val_one, t2_val_zero, Real.sqrt_zero]
    linarith
  · rw [t2_val_zero, t2_val_one, Real.sqrt_one]
    linarith

lemma t2_negF_N5 : NegF t2_N5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [t2_eq_one_iff]
    change (1 - (0 : U).val) ^ 2 = 1
    rw [t2_val_zero]
    ring
  · rw [t2_eq_zero_iff]
    change (1 - (1 : U).val) ^ 2 = 0
    rw [t2_val_one]
    ring
  · intro x y hxy
    rw [t2_le_iff]
    change (1 - y.val) ^ 2 ≤ (1 - x.val) ^ 2
    have h1 : 0 ≤ 1 - y.val := by linarith [y.property.2]
    have h2 : 1 - y.val ≤ 1 - x.val := by
      have hxv : x.val ≤ y.val := (t2_le_iff x y).mp hxy
      linarith
    exact t2_sq_le_sq_of_nonneg h1 h2

lemma t2_ND_D5 (x : U) : ND t2_D5 x = t2_N5 x := by
  refine t2_ND_eq_of_iff t2_D5 x (t2_N5 x) fun t => ?_
  unfold t2_D5
  rw [t2_mkMin1_eq_one_iff, t2_le_iff]
  change 1 ≤ x.val + Real.sqrt t.val ↔ (1 - x.val) ^ 2 ≤ t.val
  have hx : 0 ≤ 1 - x.val := by linarith [x.property.2]
  rw [← t2_le_sqrt_iff hx t.property.1]
  constructor <;> intro h <;> linarith

lemma t2_imp_D5 (x y : U) : t2_D5 (ND t2_D5 x) y = t2_I5 x y := by
  rw [t2_ND_D5 x]
  apply Subtype.ext
  change min 1 ((1 - x.val) ^ 2 + Real.sqrt y.val) = min 1 ((1 - x.val) ^ 2 + Real.sqrt y.val)
  rfl

noncomputable def t2_D1 : Op := fun x y => if x = 0 then y else 1

noncomputable def t2_I1 : Op := fun x y => if x = 0 then 1 else y

lemma t2_disjF_D1 : DisjF t2_D1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    unfold t2_D1
    by_cases h1 : x₁ = 0
    · dsimp only
      rw [ite_eq_left h1]
      by_cases h2 : x₂ = 0
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        exact t2_le_one y
    · dsimp only
      rw [ite_eq_right h1]
      have h2 : x₂ ≠ 0 := by
        intro h2
        rw [h2] at hx
        exact h1 (t2_eq_zero_of_le_zero hx)
      rw [ite_eq_right h2]
  · intro x y₁ y₂ hy
    unfold t2_D1
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact hy
    · rw [ite_eq_right hx, ite_eq_right hx]
  · unfold t2_D1
    rw [ite_eq_left rfl]
  · unfold t2_D1
    rw [ite_eq_right t2_zero_ne_one.symm]
  · unfold t2_D1
    rw [ite_eq_right t2_zero_ne_one.symm]
  · unfold t2_D1
    rw [ite_eq_left rfl]

lemma t2_ND_D1 (x : U) : ND t2_D1 x = lowN x := by
  refine t2_ND_eq_of_iff t2_D1 x (lowN x) fun t => ?_
  unfold t2_D1 lowN
  by_cases hx : x = 0
  · rw [ite_eq_left hx, ite_eq_left hx]
    constructor
    · intro ht
      rw [ht]
    · exact t2_eq_one_of_one_le
  · rw [ite_eq_right hx, ite_eq_right hx]
    exact ⟨fun _ => t2_zero_le t, fun _ => rfl⟩

lemma t2_imp_D1 (x y : U) : t2_D1 (ND t2_D1 x) y = t2_I1 x y := by
  rw [t2_ND_D1 x]
  by_cases hx : x = 0
  · have hl : lowN x = 1 := by
      unfold lowN
      rw [ite_eq_left hx]
    rw [hl]
    unfold t2_D1 t2_I1
    rw [ite_eq_right t2_zero_ne_one.symm, ite_eq_left hx]
  · have hl : lowN x = 0 := by
      unfold lowN
      rw [ite_eq_right hx]
    rw [hl]
    unfold t2_D1 t2_I1
    rw [ite_eq_left rfl, ite_eq_right hx]

noncomputable def t2_D2 : Op := fun x y => if 1 ≤ x.val + y.val then 1 else y

noncomputable def t2_IGD : Op := fun x y => if x ≤ y then 1 else y

lemma t2_disjF_D2 : DisjF t2_D2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    unfold t2_D2
    have hxv : x₁.val ≤ x₂.val := (t2_le_iff x₁ x₂).mp hx
    by_cases h1 : 1 ≤ x₁.val + y.val
    · dsimp only
      rw [ite_eq_left h1, ite_eq_left (by linarith)]
    · dsimp only
      rw [ite_eq_right h1]
      by_cases h2 : 1 ≤ x₂.val + y.val
      · rw [ite_eq_left h2]
        exact t2_le_one y
      · rw [ite_eq_right h2]
  · intro x y₁ y₂ hy
    unfold t2_D2
    have hyv : y₁.val ≤ y₂.val := (t2_le_iff y₁ y₂).mp hy
    by_cases h1 : 1 ≤ x.val + y₁.val
    · rw [ite_eq_left h1, ite_eq_left (by linarith)]
    · rw [ite_eq_right h1]
      by_cases h2 : 1 ≤ x.val + y₂.val
      · rw [ite_eq_left h2]
        exact t2_le_one y₁
      · rw [ite_eq_right h2]
        exact hy
  · unfold t2_D2
    rw [ite_eq_right (by intro h; rw [t2_val_zero] at h; linarith)]
  · unfold t2_D2
    rw [ite_eq_left (by rw [t2_val_one]; linarith)]
  · unfold t2_D2
    rw [ite_eq_left (by rw [t2_val_one, t2_val_zero]; linarith)]
  · unfold t2_D2
    rw [ite_eq_left (by rw [t2_val_zero, t2_val_one]; linarith)]

lemma t2_D2_eq_one_iff (x t : U) : t2_D2 x t = 1 ↔ stdN x ≤ t := by
  unfold t2_D2
  have hsum : 1 ≤ x.val + t.val ↔ stdN x ≤ t := by
    rw [t2_le_iff]
    change 1 ≤ x.val + t.val ↔ 1 - x.val ≤ t.val
    constructor <;> intro h <;> linarith
  by_cases h : 1 ≤ x.val + t.val
  · rw [ite_eq_left h]
    exact ⟨fun _ => hsum.mp h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro ht
      have htv : t.val = 1 := (t2_eq_one_iff t).mp ht
      have hx0 : 0 ≤ x.val := x.property.1
      exfalso
      apply h
      linarith
    · intro hle
      exact False.elim (h (hsum.mpr hle))

lemma t2_ND_D2 (x : U) : ND t2_D2 x = stdN x :=
  t2_ND_eq_of_iff t2_D2 x (stdN x) (t2_D2_eq_one_iff x)

lemma t2_imp_D2 (x y : U) : t2_D2 (ND t2_D2 x) y = t2_IGD x y := by
  rw [t2_ND_D2 x]
  unfold t2_D2 t2_IGD
  by_cases h : x ≤ y
  · rw [ite_eq_left ((t2_one_le_stdN_add_iff x y).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((t2_one_le_stdN_add_iff x y).mp h')), ite_eq_right h]

noncomputable def t2_D3 : Op := fun x y => if 1 ≤ x.val + y.val then 1 else x

noncomputable def t2_I3 : Op := fun x y => if x ≤ y then 1 else stdN x

lemma t2_D3_eq_swap_D2 (x y : U) : t2_D3 x y = t2_D2 y x := by
  unfold t2_D3 t2_D2
  by_cases h : 1 ≤ x.val + y.val
  · rw [ite_eq_left h, ite_eq_left (by linarith)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by linarith))]

lemma t2_disjF_D3 : DisjF t2_D3 := by
  have heq : t2_D3 = fun x y => t2_D2 y x := by
    funext x y
    exact t2_D3_eq_swap_D2 x y
  rw [heq]
  exact t2_disjF_swap t2_D2 t2_disjF_D2

lemma t2_ND_D3 (x : U) : ND t2_D3 x = stdN x := by
  refine t2_ND_eq_of_iff t2_D3 x (stdN x) fun t => ?_
  rw [t2_D3_eq_swap_D2, t2_D2_eq_one_iff, t2_stdN_le_iff t x]

lemma t2_imp_D3 (x y : U) : t2_D3 (ND t2_D3 x) y = t2_I3 x y := by
  rw [t2_ND_D3 x]
  unfold t2_D3 t2_I3
  by_cases h : x ≤ y
  · rw [ite_eq_left ((t2_one_le_stdN_add_iff x y).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((t2_one_le_stdN_add_iff x y).mp h')), ite_eq_right h]

noncomputable def t2_D6 : Op :=
  fun x y =>
    if x = 0 ∧ y = 0 then 0
    else if x = 1 ∨ y = 1 then 1
    else x

noncomputable def t2_I6 : Op :=
  fun x y => if x = 1 ∧ y < 1 then 0 else 1

lemma t2_D6_eq (x y : U) : t2_D6 x y = if x = 1 ∨ y = 1 then 1 else x := by
  unfold t2_D6
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨hx0, hy0⟩
    rw [ite_eq_left ⟨hx0, hy0⟩]
    have h1 : ¬ (x = 1 ∨ y = 1) := by
      rintro (hx1 | hy1)
      · exact t2_zero_ne_one (hx0.symm.trans hx1)
      · exact t2_zero_ne_one (hy0.symm.trans hy1)
    rw [ite_eq_right h1, hx0]
  · rw [ite_eq_right h0]

lemma t2_disjF_D6 : DisjF t2_D6 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    dsimp only
    rw [t2_D6_eq, t2_D6_eq]
    by_cases h1 : x₁ = 1 ∨ y = 1
    · have h2 : x₂ = 1 ∨ y = 1 := by
        rcases h1 with hx1 | hy1
        · left
          rw [hx1] at hx
          exact t2_eq_one_of_one_le hx
        · exact Or.inr hy1
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      by_cases h2 : x₂ = 1 ∨ y = 1
      · rw [ite_eq_left h2]
        exact t2_le_one x₁
      · rw [ite_eq_right h2]
        exact hx
  · intro x y₁ y₂ hy
    rw [t2_D6_eq, t2_D6_eq]
    by_cases h1 : x = 1 ∨ y₁ = 1
    · have h2 : x = 1 ∨ y₂ = 1 := by
        rcases h1 with hx1 | hy1
        · exact Or.inl hx1
        · right
          rw [hy1] at hy
          exact t2_eq_one_of_one_le hy
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      by_cases h2 : x = 1 ∨ y₂ = 1
      · rw [ite_eq_left h2]
        exact t2_le_one x
      · rw [ite_eq_right h2]
  · rw [t2_D6_eq, ite_eq_right (by rintro (h | h) <;> exact t2_zero_ne_one h)]
  · rw [t2_D6_eq, ite_eq_left (Or.inl rfl)]
  · rw [t2_D6_eq, ite_eq_left (Or.inl rfl)]
  · rw [t2_D6_eq, ite_eq_left (Or.inr rfl)]

lemma t2_D6_eq_one_iff (x t : U) : t2_D6 x t = 1 ↔ highN x ≤ t := by
  rw [t2_D6_eq]
  unfold highN
  by_cases hx : x = 1
  · rw [ite_eq_left (Or.inl hx), ite_eq_left hx]
    exact ⟨fun _ => t2_zero_le t, fun _ => rfl⟩
  · rw [ite_eq_right hx]
    by_cases ht : t = 1
    · rw [ite_eq_left (Or.inr ht), ht]
      exact ⟨fun _ => le_rfl, fun _ => rfl⟩
    · have hnot : ¬ (x = 1 ∨ t = 1) := by
        rintro (h | h)
        · exact hx h
        · exact ht h
      rw [ite_eq_right hnot]
      constructor
      · intro hx1
        exact False.elim (hx hx1)
      · intro ht1
        exact False.elim (ht (t2_eq_one_of_one_le ht1))

lemma t2_ND_D6 (x : U) : ND t2_D6 x = highN x :=
  t2_ND_eq_of_iff t2_D6 x (highN x) (t2_D6_eq_one_iff x)

lemma t2_imp_D6 (x y : U) : t2_D6 (ND t2_D6 x) y = t2_I6 x y := by
  rw [t2_ND_D6 x, t2_D6_eq]
  by_cases hx : x = 1
  · have hh : highN x = 0 := by
      unfold highN
      rw [ite_eq_left hx]
    rw [hh]
    unfold t2_I6
    by_cases hy : y = 1
    · rw [ite_eq_left (Or.inr hy)]
      have hnot : ¬ (x = 1 ∧ y < 1) := fun h => (t2_lt_one_iff_ne_one y).mp h.2 hy
      rw [ite_eq_right hnot]
    · have hnot : ¬ ((0 : U) = 1 ∨ y = 1) := by
        rintro (h | h)
        · exact t2_zero_ne_one h
        · exact hy h
      have hcond : x = 1 ∧ y < 1 := ⟨hx, (t2_lt_one_iff_ne_one y).mpr hy⟩
      rw [ite_eq_right hnot, ite_eq_left hcond]
  · have hh : highN x = 1 := by
      unfold highN
      rw [ite_eq_right hx]
    rw [hh]
    unfold t2_I6
    have hnot : ¬ (x = 1 ∧ y < 1) := fun h => hx h.1
    rw [ite_eq_left (Or.inl rfl), ite_eq_right hnot]

noncomputable def t2_D7 : Op :=
  fun x y =>
    if x = 0 ∧ y = 0 then 0
    else if x = 1 ∨ y = 1 then 1
    else y

noncomputable def t2_IWB : Op := fun x y => if x = 1 then y else 1

lemma t2_D7_eq_swap_D6 (x y : U) : t2_D7 x y = t2_D6 y x := by
  unfold t2_D7 t2_D6
  by_cases ha : x = 0 ∧ y = 0
  · rw [ite_eq_left ha, ite_eq_left ⟨ha.2, ha.1⟩]
  · have ha' : ¬ (y = 0 ∧ x = 0) := fun h => ha ⟨h.2, h.1⟩
    rw [ite_eq_right ha, ite_eq_right ha']
    by_cases hc : x = 1 ∨ y = 1
    · rw [ite_eq_left hc, ite_eq_left (hc.elim Or.inr Or.inl)]
    · have hc' : ¬ (y = 1 ∨ x = 1) := fun h => hc (h.elim Or.inr Or.inl)
      rw [ite_eq_right hc, ite_eq_right hc']

lemma t2_D7_eq (x y : U) : t2_D7 x y = if x = 1 ∨ y = 1 then 1 else y := by
  rw [t2_D7_eq_swap_D6, t2_D6_eq]
  by_cases h : x = 1 ∨ y = 1
  · rw [ite_eq_left (h.elim Or.inr Or.inl), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (h'.elim Or.inr Or.inl)), ite_eq_right h]

lemma t2_disjF_D7 : DisjF t2_D7 := by
  have heq : t2_D7 = fun x y => t2_D6 y x := by
    funext x y
    exact t2_D7_eq_swap_D6 x y
  rw [heq]
  exact t2_disjF_swap t2_D6 t2_disjF_D6

lemma t2_ND_D7 (x : U) : ND t2_D7 x = highN x := by
  refine t2_ND_eq_of_iff t2_D7 x (highN x) fun t => ?_
  rw [t2_D7_eq_swap_D6, t2_D6_eq_one_iff, t2_highN_le_iff, t2_highN_le_iff]
  exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

lemma t2_imp_D7 (x y : U) : t2_D7 (ND t2_D7 x) y = t2_IWB x y := by
  rw [t2_ND_D7 x, t2_D7_eq]
  by_cases hx : x = 1
  · have hh : highN x = 0 := by
      unfold highN
      rw [ite_eq_left hx]
    rw [hh]
    unfold t2_IWB
    rw [ite_eq_left hx]
    by_cases hy : y = 1
    · rw [ite_eq_left (Or.inr hy), hy]
    · have hnot : ¬ ((0 : U) = 1 ∨ y = 1) := by
        rintro (h | h)
        · exact t2_zero_ne_one h
        · exact hy h
      rw [ite_eq_right hnot]
  · have hh : highN x = 1 := by
      unfold highN
      rw [ite_eq_right hx]
    rw [hh]
    unfold t2_IWB
    rw [ite_eq_left (Or.inl rfl), ite_eq_right hx]

def claim_38 : Prop := (DisjF t2_D1 ∧ ND t2_D1 = lowN ∧ NegF lowN ∧ ∀ x y, t2_D1 (ND t2_D1 x) y = t2_I1 x y)

theorem prove_claim_38 : claim_38 := ⟨t2_disjF_D1, funext t2_ND_D1, t2_negF_lowN, t2_imp_D1⟩

def claim_39 : Prop := (DisjF t2_D2 ∧ ND t2_D2 = stdN ∧ NegF stdN ∧ ∀ x y, t2_D2 (ND t2_D2 x) y = t2_IGD x y)

theorem prove_claim_39 : claim_39 := ⟨t2_disjF_D2, funext t2_ND_D2, t2_negF_stdN, t2_imp_D2⟩

def claim_40 : Prop := (DisjF t2_D3 ∧ ND t2_D3 = stdN ∧ NegF stdN ∧ ∀ x y, t2_D3 (ND t2_D3 x) y = t2_I3 x y)

theorem prove_claim_40 : claim_40 := ⟨t2_disjF_D3, funext t2_ND_D3, t2_negF_stdN, t2_imp_D3⟩

def claim_41 : Prop := (DisjF t2_D4 ∧ ND t2_D4 = t2_N4 ∧ NegF t2_N4 ∧ ∀ x y, t2_D4 (ND t2_D4 x) y = t2_I4 x y)

theorem prove_claim_41 : claim_41 := ⟨t2_disjF_D4, funext t2_ND_D4, t2_negF_N4, t2_imp_D4⟩

def claim_42 : Prop := (DisjF t2_D5 ∧ ND t2_D5 = t2_N5 ∧ NegF t2_N5 ∧ ∀ x y, t2_D5 (ND t2_D5 x) y = t2_I5 x y)

theorem prove_claim_42 : claim_42 := ⟨t2_disjF_D5, funext t2_ND_D5, t2_negF_N5, t2_imp_D5⟩

def claim_43 : Prop := (DisjF t2_D6 ∧ ND t2_D6 = highN ∧ NegF highN ∧ ∀ x y, t2_D6 (ND t2_D6 x) y = t2_I6 x y)

theorem prove_claim_43 : claim_43 := ⟨t2_disjF_D6, funext t2_ND_D6, t2_negF_highN, t2_imp_D6⟩

def claim_44 : Prop := (DisjF t2_D7 ∧ ND t2_D7 = highN ∧ NegF highN ∧ ∀ x y, t2_D7 (ND t2_D7 x) y = t2_IWB x y)

theorem prove_claim_44 : claim_44 := ⟨t2_disjF_D7, funext t2_ND_D7, t2_negF_highN, t2_imp_D7⟩

noncomputable def tb3_half : U :=
  ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩

noncomputable def tb3_quarter : U :=
  ⟨(1 : ℝ) / 4, by constructor <;> norm_num⟩

theorem tb3_val_nonneg (x : U) : (0 : ℝ) ≤ x.val := ulo x

theorem tb3_val_le_one (x : U) : x.val ≤ 1 := uhi x

theorem tb3_one_ne_zero : (1 : U) ≠ 0 := by
  intro h
  have h' : (1 : ℝ) = 0 := congrArg Subtype.val h
  linarith

theorem tb3_zero_ne_one : (0 : U) ≠ 1 :=
  Ne.symm tb3_one_ne_zero

theorem tb3_half_ne_one : tb3_half ≠ 1 := by
  intro h
  have h' : (1 : ℝ) / 2 = 1 := congrArg Subtype.val h
  linarith

theorem tb3_quarter_ne_zero : tb3_quarter ≠ 0 := by
  intro h
  have h' : (1 : ℝ) / 4 = 0 := congrArg Subtype.val h
  linarith

theorem tb3_one_not_le_half : ¬ ((1 : U).val ≤ 1 / 2) := by
  intro h
  have h' : (1 : ℝ) ≤ 1 / 2 := h
  linarith

theorem tb3_one_not_lt_half : ¬ ((1 : U).val < 1 / 2) := by
  intro h
  have h' : (1 : ℝ) < 1 / 2 := h
  linarith

theorem tb3_negF_of_impF {F : Op} (hF : ImpF F) : NegF (NI F) :=
  ⟨hF.2.2.1, hF.2.2.2.2, hF.1 0⟩

theorem tb3_not_continuous_of_not_range {N : U → U} (hN : NegF N)
    (v : U) (hv : ∀ x : U, N x ≠ v) : ¬ Continuous N := by
  intro hc
  obtain ⟨x, hx⟩ := (neg_cont_iff_onto hN).mp hc v
  exact hv x hx

theorem tb3_not_sameRows_of_witness {F : Op} (x z y : U)
    (hN : NI F x = NI F z) (hne : F x y ≠ F z y) : ¬ SameRows F :=
  fun h => hne (h x z hN y)

theorem tb3_not_impF_of_not_antitone {F : Op} (x₁ x₂ y : U)
    (hle : x₁ ≤ x₂) (hlt : (F x₁ y).val < (F x₂ y).val) : ¬ ImpF F := by
  intro hF
  have hge : (F x₂ y).val ≤ (F x₁ y).val := hF.1 y hle
  linarith

theorem tb3_not_impF_of_one_one_ne_one {F : Op} (h : F 1 1 ≠ 1) : ¬ ImpF F :=
  fun hF => h hF.2.2.2.1

theorem tb3_sameRows_of_injective_NI {F : Op} (hinj : Function.Injective (NI F)) :
    SameRows F := by
  intro x z h y
  rw [hinj h]

theorem tb3_sameRows_three_branches {F : Op} {P : U → Prop} {g : U → U}
    (h0 : ∀ y, F 0 y = 1)
    (hP : ∀ x y, x ≠ 0 → P x → F x y = g y)
    (hnP : ∀ x y, x ≠ 0 → ¬ P x → F x y = y)
    (hg0 : g 0 = tb3_half) : SameRows F := by
  intro x z hN y
  have hval : (NI F x).val = (NI F z).val := congrArg Subtype.val hN
  dsimp only [NI] at hval
  by_cases hx0 : x = 0 <;> by_cases hz0 : z = 0
  · rw [hx0, hz0]
  · rw [hx0, h0] at hval
    by_cases hPz : P z
    · rw [hP z 0 hz0 hPz, hg0] at hval
      have h1 : (1 : ℝ) = 1 / 2 := hval
      linarith
    · rw [hnP z 0 hz0 hPz] at hval
      have h1 : (1 : ℝ) = 0 := hval
      linarith
  · rw [hz0, h0] at hval
    by_cases hPx : P x
    · rw [hP x 0 hx0 hPx, hg0] at hval
      have h1 : (1 : ℝ) / 2 = 1 := hval
      linarith
    · rw [hnP x 0 hx0 hPx] at hval
      have h1 : (0 : ℝ) = 1 := hval
      linarith
  · by_cases hPx : P x <;> by_cases hPz : P z
    · rw [hP x y hx0 hPx, hP z y hz0 hPz]
    · rw [hP x 0 hx0 hPx, hg0, hnP z 0 hz0 hPz] at hval
      have h1 : (1 : ℝ) / 2 = 0 := hval
      linarith
    · rw [hnP x 0 hx0 hPx, hP z 0 hz0 hPz, hg0] at hval
      have h1 : (0 : ℝ) = 1 / 2 := hval
      linarith
    · rw [hnP x y hx0 hPx, hnP z y hz0 hPz]

theorem tb3_not_cont_three_step {N : U → U} {P : U → Prop}
    (hNeg : NegF N)
    (hP : ∀ x, x ≠ 0 → P x → N x = tb3_half)
    (hnP : ∀ x, x ≠ 0 → ¬ P x → N x = 0) : ¬ Continuous N := by
  refine tb3_not_continuous_of_not_range hNeg tb3_quarter ?_
  intro x hx
  have hval : (N x).val = 1 / 4 := congrArg Subtype.val hx
  by_cases hx0 : x = 0
  · rw [hx0, hNeg.1] at hval
    have h1 : (1 : ℝ) = 1 / 4 := hval
    linarith
  · by_cases hPx : P x
    · rw [hP x hx0 hPx] at hval
      have h1 : (1 : ℝ) / 2 = 1 / 4 := hval
      linarith
    · rw [hnP x hx0 hPx] at hval
      have h1 : (0 : ℝ) = 1 / 4 := hval
      linarith

noncomputable def tb3_halfNeg (x : U) : U :=
  ⟨max (1 - 2 * x.val) 0, by
    constructor
    · exact le_max_right _ _
    · apply max_le
      · linarith [tb3_val_nonneg x]
      · norm_num⟩

theorem tb3_negF_halfNeg : NegF tb3_halfNeg := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change max (1 - 2 * (0 : ℝ)) 0 = 1
    have h0 : (0 : ℝ) ≤ 1 - 2 * (0 : ℝ) := by norm_num
    rw [max_eq_left h0]
    norm_num
  · apply Subtype.ext
    change max (1 - 2 * (1 : ℝ)) 0 = 0
    have h1 : 1 - 2 * (1 : ℝ) ≤ 0 := by norm_num
    rw [max_eq_right h1]
  · intro x z hxz
    have hval : x.val ≤ z.val := hxz
    change max (1 - 2 * z.val) 0 ≤ max (1 - 2 * x.val) 0
    have hlin : 1 - 2 * z.val ≤ 1 - 2 * x.val := by linarith
    exact max_le (le_trans hlin (le_max_left _ _)) (le_max_right _ _)

theorem tb3_halfNeg_half_eq_zero : tb3_halfNeg tb3_half = 0 := by
  apply Subtype.ext
  change max (1 - 2 * ((1 : ℝ) / 2)) 0 = 0
  have h0 : (0 : ℝ) ≤ 1 - 2 * ((1 : ℝ) / 2) := by norm_num
  rw [max_eq_left h0]
  norm_num

theorem tb3_cont_halfNeg : Continuous tb3_halfNeg := by
  refine (neg_cont_iff_onto tb3_negF_halfNeg).mpr ?_
  intro y
  refine ⟨⟨(1 - y.val) / 2, by constructor <;> linarith [tb3_val_nonneg y, tb3_val_le_one y]⟩, ?_⟩
  apply Subtype.ext
  change max (1 - 2 * ((1 - y.val) / 2)) 0 = y.val
  have h1 : 1 - 2 * ((1 - y.val) / 2) = y.val := by linarith
  rw [h1, max_eq_left (tb3_val_nonneg y)]

theorem tb3_negF_stdN : NegF stdN := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change (1 : ℝ) - 0 = 1
    norm_num
  · apply Subtype.ext
    change (1 : ℝ) - 1 = 0
    norm_num
  · intro x z hxz
    have hval : x.val ≤ z.val := hxz
    change 1 - z.val ≤ 1 - x.val
    linarith

theorem tb3_stdN_involutive (x : U) : stdN (stdN x) = x := by
  apply Subtype.ext
  change 1 - (1 - x.val) = x.val
  linarith

theorem tb3_stdN_injective : Function.Injective stdN := by
  intro x z h
  have hx := congrArg stdN h
  rw [tb3_stdN_involutive, tb3_stdN_involutive] at hx
  exact hx

theorem tb3_cont_stdN : Continuous stdN := by
  refine (neg_cont_iff_onto tb3_negF_stdN).mpr ?_
  intro y
  exact ⟨stdN y, tb3_stdN_involutive y⟩

noncomputable def tb3_f1 : Op := fun x y =>
  if x ≤ y then 1 else 0

theorem tb3_f1_impF : ImpF tb3_f1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ h
    dsimp only [tb3_f1]
    by_cases h2 : x₂ ≤ y
    · have h1 : x₁ ≤ y := le_trans h h2
      rw [ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_right h2]
      exact ulo _
  · intro x y₁ y₂ h
    dsimp only [tb3_f1]
    by_cases h1 : x ≤ y₁
    · have h2 : x ≤ y₂ := le_trans h1 h
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      exact ulo _
  · dsimp only [tb3_f1]
    rw [ite_eq_left (le_refl (0 : U))]
  · dsimp only [tb3_f1]
    rw [ite_eq_left (le_refl (1 : U))]
  · dsimp only [tb3_f1]
    have hnot : ¬ ((1 : U) ≤ (0 : U)) := by
      intro h
      have h' : (1 : ℝ) ≤ 0 := h
      linarith
    rw [ite_eq_right hnot]

theorem tb3_f1_not_sameRows : ¬ SameRows tb3_f1 := by
  refine tb3_not_sameRows_of_witness tb3_half 1 tb3_half ?_ ?_
  · have h1 : ¬ (tb3_half ≤ (0 : U)) := by
      intro h
      have h' : (1 : ℝ) / 2 ≤ 0 := h
      linarith
    have h2 : ¬ ((1 : U) ≤ (0 : U)) := by
      intro h
      have h' : (1 : ℝ) ≤ 0 := h
      linarith
    dsimp only [NI, tb3_f1]
    rw [ite_eq_right h1, ite_eq_right h2]
  · have h3 : ¬ ((1 : U) ≤ tb3_half) := by
      intro h
      have h' : (1 : ℝ) ≤ 1 / 2 := h
      linarith
    dsimp only [tb3_f1]
    rw [ite_eq_left (le_refl tb3_half), ite_eq_right h3]
    exact tb3_one_ne_zero

theorem tb3_f1_not_cont_NI : ¬ Continuous (NI tb3_f1) := by
  refine tb3_not_continuous_of_not_range (tb3_negF_of_impF tb3_f1_impF) tb3_half ?_
  intro x hx
  have hval : (NI tb3_f1 x).val = 1 / 2 := congrArg Subtype.val hx
  dsimp only [NI, tb3_f1] at hval
  by_cases h0 : x ≤ 0
  · rw [ite_eq_left h0] at hval
    have h1 : (1 : ℝ) = 1 / 2 := hval
    linarith
  · rw [ite_eq_right h0] at hval
    have h1 : (0 : ℝ) = 1 / 2 := hval
    linarith

def claim_45 : Prop := ImpF tb3_f1 ∧ ¬ SameRows tb3_f1 ∧ ¬ Continuous (NI tb3_f1)

theorem prove_claim_45 : claim_45 :=
  ⟨tb3_f1_impF, tb3_f1_not_sameRows, tb3_f1_not_cont_NI⟩

noncomputable def tb3_f2 : Op := fun x y =>
  if x = 0 then 1 else if x.val < 1 / 2 then tb3_half else y

theorem tb3_f2_not_impF : ¬ ImpF tb3_f2 := by
  refine tb3_not_impF_of_not_antitone tb3_quarter 1 1 (uhi tb3_quarter) ?_
  have hqlt : tb3_quarter.val < 1 / 2 := by
    change (1 : ℝ) / 4 < 1 / 2
    norm_num
  dsimp only [tb3_f2]
  rw [ite_eq_right tb3_quarter_ne_zero, ite_eq_left hqlt, ite_eq_right tb3_one_ne_zero, ite_eq_right tb3_one_not_lt_half]
  change (1 : ℝ) / 2 < 1
  norm_num

theorem tb3_f2_sameRows : SameRows tb3_f2 := by
  refine tb3_sameRows_three_branches (P := fun x => x.val < 1 / 2) (g := fun _ => tb3_half)
    ?_ ?_ ?_ rfl
  · intro y
    dsimp only [tb3_f2]
    rw [ite_eq_left (rfl : (0 : U) = 0)]
  · intro x y hx0 hxlt
    dsimp only [tb3_f2]
    rw [ite_eq_right hx0, ite_eq_left hxlt]
  · intro x y hx0 hxnlt
    dsimp only [tb3_f2]
    rw [ite_eq_right hx0, ite_eq_right hxnlt]

theorem tb3_f2_negF_NI : NegF (NI tb3_f2) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [NI, tb3_f2]
    rw [ite_eq_left (rfl : (0 : U) = 0)]
  · dsimp only [NI, tb3_f2]
    rw [ite_eq_right tb3_one_ne_zero, ite_eq_right tb3_one_not_lt_half]
  · intro x z hxz
    have hval : x.val ≤ z.val := hxz
    dsimp only [NI, tb3_f2]
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0]
      exact uhi _
    · rw [ite_eq_right hx0]
      have hz0 : z ≠ 0 := by
        intro hz
        apply hx0
        apply Subtype.ext
        have hzval : z.val = 0 := congrArg Subtype.val hz
        change x.val = 0
        linarith [tb3_val_nonneg x]
      rw [ite_eq_right hz0]
      by_cases hxlt : x.val < 1 / 2
      · rw [ite_eq_left hxlt]
        by_cases hzlt : z.val < 1 / 2
        · rw [ite_eq_left hzlt]
        · rw [ite_eq_right hzlt]
          exact ulo _
      · rw [ite_eq_right hxlt]
        have hznlt : ¬ (z.val < 1 / 2) := fun h => hxlt (lt_of_le_of_lt hval h)
        rw [ite_eq_right hznlt]

theorem tb3_f2_not_cont_NI : ¬ Continuous (NI tb3_f2) := by
  refine tb3_not_cont_three_step (P := fun x => x.val < 1 / 2) tb3_f2_negF_NI ?_ ?_
  · intro x hx0 hxlt
    dsimp only [NI, tb3_f2]
    rw [ite_eq_right hx0, ite_eq_left hxlt]
  · intro x hx0 hxnlt
    dsimp only [NI, tb3_f2]
    rw [ite_eq_right hx0, ite_eq_right hxnlt]

def claim_46 : Prop := ¬ ImpF tb3_f2 ∧ SameRows tb3_f2 ∧ ¬ Continuous (NI tb3_f2)

theorem prove_claim_46 : claim_46 :=
  ⟨tb3_f2_not_impF, tb3_f2_sameRows, tb3_f2_not_cont_NI⟩

noncomputable def tb3_f3_raw (x y : U) : ℝ :=
  if x.val ≤ 1 / 2 then max (-2 * x.val + y.val + 1) 0 else 0

theorem tb3_f3_raw_zero_one : tb3_f3_raw 0 1 = 2 := by
  dsimp only [tb3_f3_raw]
  have hle : (0 : U).val ≤ 1 / 2 := by
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  rw [ite_eq_left hle]
  change max (-2 * (0 : ℝ) + 1 + 1) 0 = 2
  have h0 : (0 : ℝ) ≤ -2 * (0 : ℝ) + 1 + 1 := by norm_num
  rw [max_eq_left h0]
  norm_num

theorem tb3_f3_raw_not_mem_unitInterval : tb3_f3_raw 0 1 ∉ unitInterval := by
  rw [tb3_f3_raw_zero_one]
  intro h
  have hhi : (2 : ℝ) ≤ 1 := h.2
  linarith

theorem tb3_f3_raw_gt_one_of_two_mul_lt {x y : U} (hx : x.val ≤ 1 / 2)
    (hxy : 2 * x.val < y.val) : 1 < tb3_f3_raw x y := by
  dsimp only [tb3_f3_raw]
  rw [ite_eq_left hx]
  have h1 : 1 < -2 * x.val + y.val + 1 := by linarith
  exact lt_of_lt_of_le h1 (le_max_left _ _)

def claim_47 : Prop :=
    (¬ ∃ F : Op, ImpF F ∧ ∀ x y, (F x y).val = tb3_f3_raw x y) ∧
    (¬ ∀ x z, tb3_f3_raw x 0 = tb3_f3_raw z 0 → ∀ y, tb3_f3_raw x y = tb3_f3_raw z y) ∧
    Continuous (fun x => tb3_f3_raw x 0)

theorem prove_claim_47 : claim_47 := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨F,_,h⟩
    exact tb3_f3_raw_not_mem_unitInterval (h 0 1 ▸ (F 0 1).property)
  · intro h
    have e : tb3_f3_raw tb3_half 0 = tb3_f3_raw 1 0 := by
      norm_num [tb3_f3_raw,tb3_half]
    have g := h tb3_half 1 e 1
    norm_num [tb3_f3_raw,tb3_half] at g
  · have r : (fun x => tb3_f3_raw x 0) = (fun x => (tb3_halfNeg x).val) := by
      funext x
      change (if x.val ≤ 1/2 then max (-2*x.val+0+1) 0 else 0) = max (1-2*x.val) 0
      split
      · ring_nf
      · rw [max_eq_right (by linarith : 1-2*x.val ≤ 0)]
    rw [r]
    exact continuous_subtype_val.comp tb3_cont_halfNeg

noncomputable def tb3_f4 : Op := fun x y =>
  if x = 0 then 1
  else if x.val ≤ 1 / 2 then max tb3_half y
  else y

theorem tb3_f4_impF : ImpF tb3_f4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ h
    have hval : x₁.val ≤ x₂.val := h
    dsimp only [tb3_f4]
    by_cases h10 : x₁ = 0
    · rw [ite_eq_left h10]
      exact uhi _
    · rw [ite_eq_right h10]
      have h20 : x₂ ≠ 0 := by
        intro h2
        apply h10
        apply Subtype.ext
        have h2v : x₂.val = 0 := congrArg Subtype.val h2
        change x₁.val = 0
        linarith [tb3_val_nonneg x₁]
      rw [ite_eq_right h20]
      by_cases h1le : x₁.val ≤ 1 / 2
      · rw [ite_eq_left h1le]
        by_cases h2le : x₂.val ≤ 1 / 2
        · rw [ite_eq_left h2le]
        · rw [ite_eq_right h2le]
          exact le_max_right _ _
      · rw [ite_eq_right h1le]
        have h2nle : ¬ (x₂.val ≤ 1 / 2) := fun h2 => h1le (le_trans hval h2)
        rw [ite_eq_right h2nle]
  · intro x y₁ y₂ h
    dsimp only [tb3_f4]
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0, ite_eq_left hx0]
    · rw [ite_eq_right hx0, ite_eq_right hx0]
      by_cases hxle : x.val ≤ 1 / 2
      · rw [ite_eq_left hxle, ite_eq_left hxle]
        exact max_le (le_max_left _ _) (le_trans h (le_max_right _ _))
      · rw [ite_eq_right hxle, ite_eq_right hxle]
        exact h
  · dsimp only [tb3_f4]
    rw [ite_eq_left (rfl : (0 : U) = 0)]
  · dsimp only [tb3_f4]
    rw [ite_eq_right tb3_one_ne_zero, ite_eq_right tb3_one_not_le_half]
  · dsimp only [tb3_f4]
    rw [ite_eq_right tb3_one_ne_zero, ite_eq_right tb3_one_not_le_half]

theorem tb3_f4_sameRows : SameRows tb3_f4 := by
  refine tb3_sameRows_three_branches (P := fun x => x.val ≤ 1 / 2)
    (g := fun y => max tb3_half y) ?_ ?_ ?_ (max_eq_left (ulo tb3_half))
  · intro y
    dsimp only [tb3_f4]
    rw [ite_eq_left (rfl : (0 : U) = 0)]
  · intro x y hx0 hxle
    dsimp only [tb3_f4]
    rw [ite_eq_right hx0, ite_eq_left hxle]
  · intro x y hx0 hxnle
    dsimp only [tb3_f4]
    rw [ite_eq_right hx0, ite_eq_right hxnle]

theorem tb3_f4_not_cont_NI : ¬ Continuous (NI tb3_f4) := by
  refine tb3_not_cont_three_step (P := fun x => x.val ≤ 1 / 2)
    (tb3_negF_of_impF tb3_f4_impF) ?_ ?_
  · intro x hx0 hxle
    dsimp only [NI, tb3_f4]
    rw [ite_eq_right hx0, ite_eq_left hxle, max_eq_left (ulo tb3_half)]
  · intro x hx0 hxnle
    dsimp only [NI, tb3_f4]
    rw [ite_eq_right hx0, ite_eq_right hxnle]

def claim_48 : Prop := ImpF tb3_f4 ∧ SameRows tb3_f4 ∧ ¬ Continuous (NI tb3_f4)

theorem prove_claim_48 : claim_48 :=
  ⟨tb3_f4_impF, tb3_f4_sameRows, tb3_f4_not_cont_NI⟩

noncomputable def tb3_f5 : Op := fun x y =>
  if y < x then tb3_halfNeg x else 1

theorem tb3_f5_impF : ImpF tb3_f5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ h
    dsimp only [tb3_f5]
    by_cases h1 : y < x₁
    · have h2 : y < x₂ := lt_of_lt_of_le h1 h
      rw [ite_eq_left h2, ite_eq_left h1]
      exact tb3_negF_halfNeg.2.2 h
    · rw [ite_eq_right h1]
      exact uhi _
  · intro x y₁ y₂ h
    dsimp only [tb3_f5]
    by_cases h2 : y₂ < x
    · have h1 : y₁ < x := lt_of_le_of_lt h h2
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h2]
      exact uhi _
  · dsimp only [tb3_f5]
    rw [ite_eq_right (lt_irrefl (0 : U))]
  · dsimp only [tb3_f5]
    rw [ite_eq_right (lt_irrefl (1 : U))]
  · dsimp only [tb3_f5]
    have h01 : (0 : U) < (1 : U) := lt_of_le_of_ne (ulo (1 : U)) tb3_zero_ne_one
    rw [ite_eq_left h01]
    exact tb3_negF_halfNeg.2.1

theorem tb3_f5_NI_eq_halfNeg : NI tb3_f5 = tb3_halfNeg := by
  funext x
  dsimp only [NI, tb3_f5]
  by_cases h0 : (0 : U) < x
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    have hx0 : x = 0 := le_antisymm (not_lt.mp h0) (ulo x)
    rw [hx0]
    exact tb3_negF_halfNeg.1.symm

theorem tb3_f5_not_sameRows : ¬ SameRows tb3_f5 := by
  refine tb3_not_sameRows_of_witness tb3_half 1 tb3_half ?_ ?_
  · rw [tb3_f5_NI_eq_halfNeg, tb3_halfNeg_half_eq_zero, tb3_negF_halfNeg.2.1]
  · have hlt : tb3_half < (1 : U) := lt_of_le_of_ne (uhi tb3_half) tb3_half_ne_one
    dsimp only [tb3_f5]
    rw [ite_eq_right (lt_irrefl tb3_half), ite_eq_left hlt, tb3_negF_halfNeg.2.1]
    exact tb3_one_ne_zero

theorem tb3_f5_cont_NI : Continuous (NI tb3_f5) := by
  rw [tb3_f5_NI_eq_halfNeg]
  exact tb3_cont_halfNeg

def claim_49 : Prop := ImpF tb3_f5 ∧ ¬ SameRows tb3_f5 ∧ Continuous (NI tb3_f5)

theorem prove_claim_49 : claim_49 :=
  ⟨tb3_f5_impF, tb3_f5_not_sameRows, tb3_f5_cont_NI⟩

noncomputable def tb3_f6 : Op := fun x y =>
  if y = 0 then stdN x else if x.val < 1 / 2 then 0 else 1

theorem tb3_f6_not_impF : ¬ ImpF tb3_f6 := by
  refine tb3_not_impF_of_not_antitone 0 1 1 (ulo 1) ?_
  have h0lt : (0 : U).val < 1 / 2 := by
    change (0 : ℝ) < 1 / 2
    norm_num
  dsimp only [tb3_f6]
  rw [ite_eq_right tb3_one_ne_zero, ite_eq_right tb3_one_ne_zero, ite_eq_left h0lt, ite_eq_right tb3_one_not_lt_half]
  change (0 : ℝ) < 1
  norm_num

theorem tb3_f6_NI_eq_stdN : NI tb3_f6 = stdN := by
  funext x
  dsimp only [NI, tb3_f6]
  rw [ite_eq_left (rfl : (0 : U) = 0)]

theorem tb3_f6_sameRows : SameRows tb3_f6 := by
  apply tb3_sameRows_of_injective_NI
  rw [tb3_f6_NI_eq_stdN]
  exact tb3_stdN_injective

theorem tb3_f6_cont_NI : Continuous (NI tb3_f6) := by
  rw [tb3_f6_NI_eq_stdN]
  exact tb3_cont_stdN

def claim_50 : Prop := ¬ ImpF tb3_f6 ∧ SameRows tb3_f6 ∧ Continuous (NI tb3_f6)

theorem prove_claim_50 : claim_50 :=
  ⟨tb3_f6_not_impF, tb3_f6_sameRows, tb3_f6_cont_NI⟩

def claim_51 : Prop := ∀ x y : U, tb3_f3_raw x y ∈ unitInterval

theorem refute_claim_51 : ¬ claim_51 := fun h => tb3_f3_raw_not_mem_unitInterval (h 0 1)

def claim_52 : Prop :=
  (∃ I : Op, ImpF I ∧ SameRows I ∧ ¬ Continuous (NI I)) ∧
  (∃ I : Op, ImpF I ∧ ¬ SameRows I ∧ ContN (NI I)) ∧
  (∃ I : Op, ¬ ImpF I ∧ SameRows I ∧ ContN (NI I))

theorem prove_claim_52 : claim_52 := by
  refine ⟨⟨tb3_f4,prove_claim_48⟩,⟨tb3_f5,prove_claim_49.1,prove_claim_49.2.1,
    imp_neg prove_claim_49.1,prove_claim_49.2.2⟩,
    ⟨tb3_f6,prove_claim_50.1,prove_claim_50.2.1,?_,prove_claim_50.2.2⟩⟩
  rw [tb3_f6_NI_eq_stdN]
  exact stdNeg.1

theorem exn_le_iff {a b : U} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

theorem exn_lt_iff {a b : U} : a < b ↔ a.val < b.val := by
  rw [← not_le, ← not_le]
  rfl

noncomputable def exnHalf : U := ⟨1 / 2, by constructor <;> norm_num⟩

theorem exnHalf_ne_one : exnHalf ≠ 1 := by
  intro h
  have hv : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hv

noncomputable def exnC1 (x y : U) : U :=
  ⟨max (x.val + Real.sqrt y.val - 1) 0, by
    have hy : Real.sqrt y.val ≤ 1 := (Real.sqrt_le_sqrt y.property.2).trans_eq Real.sqrt_one
    exact ⟨le_max_right _ _, max_le (by linarith [x.property.2, hy]) zero_le_one⟩⟩

theorem exnC1_conjF : ConjF exnC1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    apply exn_le_iff.mpr
    change max (x₁.val + Real.sqrt y.val - 1) 0 ≤ max (x₂.val + Real.sqrt y.val - 1) 0
    exact max_le_max (by linarith [exn_le_iff.mp hx]) le_rfl
  · intro x y₁ y₂ hy
    have hsq : Real.sqrt y₁.val ≤ Real.sqrt y₂.val :=
      Real.sqrt_le_sqrt (exn_le_iff.mp hy)
    apply exn_le_iff.mpr
    change max (x.val + Real.sqrt y₁.val - 1) 0 ≤ max (x.val + Real.sqrt y₂.val - 1) 0
    exact max_le_max (by linarith) le_rfl
  · apply Subtype.ext
    change max ((1 : ℝ) + Real.sqrt 1 - 1) 0 = 1
    rw [Real.sqrt_one, max_eq_left (show (0 : ℝ) ≤ (1 : ℝ) + 1 - 1 by norm_num)]
    norm_num
  · apply Subtype.ext
    change max ((0 : ℝ) + Real.sqrt 0 - 1) 0 = 0
    rw [Real.sqrt_zero]
    exact max_eq_right (by norm_num)
  · apply Subtype.ext
    change max ((1 : ℝ) + Real.sqrt 0 - 1) 0 = 0
    rw [Real.sqrt_zero]
    exact max_eq_right (by norm_num)
  · apply Subtype.ext
    change max ((0 : ℝ) + Real.sqrt 1 - 1) 0 = 0
    rw [Real.sqrt_one]
    exact max_eq_right (by norm_num)

theorem exnC1_not_comm : ¬ CommOp exnC1 := by
  intro hc
  have h : max ((1 / 4 : ℝ) + Real.sqrt 1 - 1) 0 = max ((1 : ℝ) + Real.sqrt (1 / 4) - 1) 0 :=
    congrArg Subtype.val (hc ⟨1 / 4, by constructor <;> norm_num⟩ 1)
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  rw [Real.sqrt_one, hsq,
    max_eq_left (show (0 : ℝ) ≤ (1 / 4 : ℝ) + 1 - 1 by norm_num),
    max_eq_left (show (0 : ℝ) ≤ (1 : ℝ) + 1 / 2 - 1 by norm_num)] at h
  norm_num at h

noncomputable def exnN1 (x : U) : U :=
  ⟨(1 - x.val) ^ 2, ⟨sq_nonneg _, by nlinarith [x.property.1, x.property.2]⟩⟩

theorem exnC1_NC_apply (x : U) : NC exnC1 x = exnN1 x := by
  have hmem : exnN1 x ∈ {t : U | exnC1 x t = 0} := by
    apply Subtype.ext
    change max (x.val + Real.sqrt ((1 - x.val) ^ 2) - 1) 0 = 0
    rw [Real.sqrt_sq (show (0 : ℝ) ≤ 1 - x.val by linarith [x.property.2])]
    exact max_eq_right (by linarith)
  have hle : ∀ t : U, exnC1 x t = 0 → t ≤ exnN1 x := by
    intro t ht
    have h0 : max (x.val + Real.sqrt t.val - 1) 0 = 0 := congrArg Subtype.val ht
    have h1 : x.val + Real.sqrt t.val - 1 ≤ 0 := by
      linarith [le_max_left (x.val + Real.sqrt t.val - 1) 0]
    apply exn_le_iff.mpr
    change t.val ≤ (1 - x.val) ^ 2
    nlinarith [Real.sq_sqrt t.property.1, Real.sqrt_nonneg t.val, h1]
  unfold NC
  exact le_antisymm
    (csSup_le ⟨exnN1 x, hmem⟩ fun t ht => hle t ht)
    (le_csSup ⟨1, fun t _ => uhi t⟩ hmem)

theorem exnC1_NC : NC exnC1 = exnN1 := funext exnC1_NC_apply

theorem exnN1_strictAnti : StrictAnti exnN1 := by
  intro a b h
  apply exn_lt_iff.mpr
  change (1 - b.val) ^ 2 < (1 - a.val) ^ 2
  nlinarith [a.property.2, b.property.2, exn_lt_iff.mp h]

theorem exnN1_negF : NegF exnN1 := by
  refine ⟨?_, ?_, exnN1_strictAnti.antitone⟩
  · apply Subtype.ext
    change (1 - (0 : ℝ)) ^ 2 = 1
    norm_num
  · apply Subtype.ext
    change (1 - (1 : ℝ)) ^ 2 = 0
    norm_num

theorem exnN1_continuous : Continuous exnN1 := by
  refine (neg_cont_iff_onto exnN1_negF).mpr fun y => ?_
  have hy1 : Real.sqrt y.val ≤ 1 := (Real.sqrt_le_sqrt y.property.2).trans_eq Real.sqrt_one
  refine ⟨⟨1 - Real.sqrt y.val, by constructor <;> linarith [Real.sqrt_nonneg y.val, hy1]⟩, ?_⟩
  apply Subtype.ext
  change (1 - (1 - Real.sqrt y.val)) ^ 2 = y.val
  have h : (1 - (1 - Real.sqrt y.val)) ^ 2 = Real.sqrt y.val ^ 2 := by ring
  rw [h, Real.sq_sqrt y.property.1]

theorem exnC1_NC_negF : NegF (NC exnC1) := by
  rw [exnC1_NC]
  exact exnN1_negF

theorem exnC1_NC_strictAnti : StrictAnti (NC exnC1) := by
  rw [exnC1_NC]
  exact exnN1_strictAnti

theorem exnC1_NC_continuous : Continuous (NC exnC1) := by
  rw [exnC1_NC]
  exact exnN1_continuous

theorem exnC1_NC_strictN : StrictN (NC exnC1) :=
  ⟨exnC1_NC_negF, exnC1_NC_strictAnti, exnC1_NC_continuous⟩

theorem exnC1_NC_not_involutive : ¬ Function.Involutive (NC exnC1) := by
  rw [exnC1_NC]
  intro hinv
  have h : (1 - (1 - (1 / 2 : ℝ)) ^ 2) ^ 2 = 1 / 2 :=
    congrArg Subtype.val (hinv exnHalf)
  norm_num at h

theorem exnC1_NC_not_strongN : ¬ StrongN (NC exnC1) :=
  fun h => exnC1_NC_not_involutive h.2

noncomputable def exnC2 (x y : U) : U :=
  ⟨if x.val < 1 / 2 then max ((1 / 2) * x.val + y.val - 1) 0 else max (x.val + y.val - 1) 0, by
    by_cases h : x.val < 1 / 2
    · rw [ite_eq_left h]
      exact ⟨le_max_right _ _, max_le (by linarith [x.property.2, y.property.2]) zero_le_one⟩
    · rw [ite_eq_right h]
      exact ⟨le_max_right _ _, max_le (by linarith [x.property.2, y.property.2]) zero_le_one⟩⟩

theorem exnC2_conjF : ConjF exnC2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    have hle : x₁.val ≤ x₂.val := exn_le_iff.mp hx
    apply exn_le_iff.mpr
    change (if x₁.val < 1 / 2 then max ((1 / 2) * x₁.val + y.val - 1) 0
        else max (x₁.val + y.val - 1) 0) ≤
      (if x₂.val < 1 / 2 then max ((1 / 2) * x₂.val + y.val - 1) 0
        else max (x₂.val + y.val - 1) 0)
    by_cases h1 : x₁.val < 1 / 2 <;> by_cases h2 : x₂.val < 1 / 2
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact max_le_max (by linarith) le_rfl
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact max_le_max (by linarith [x₁.property.1]) le_rfl
    · exfalso
      exact h1 (lt_of_le_of_lt hle h2)
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact max_le_max (by linarith) le_rfl
  · intro x y₁ y₂ hy
    have hle : y₁.val ≤ y₂.val := exn_le_iff.mp hy
    apply exn_le_iff.mpr
    change (if x.val < 1 / 2 then max ((1 / 2) * x.val + y₁.val - 1) 0
        else max (x.val + y₁.val - 1) 0) ≤
      (if x.val < 1 / 2 then max ((1 / 2) * x.val + y₂.val - 1) 0
        else max (x.val + y₂.val - 1) 0)
    by_cases h : x.val < 1 / 2
    · simp only [ite_eq_left h]
      exact max_le_max (by linarith) le_rfl
    · simp only [ite_eq_right h]
      exact max_le_max (by linarith) le_rfl
  · apply Subtype.ext
    change (if (1 : ℝ) < 1 / 2 then max ((1 / 2) * 1 + 1 - 1) 0 else max ((1 : ℝ) + 1 - 1) 0) = 1
    rw [ite_eq_right (show ¬ (1 : ℝ) < 1 / 2 by norm_num),
      max_eq_left (show (0 : ℝ) ≤ (1 : ℝ) + 1 - 1 by norm_num)]
    norm_num
  · apply Subtype.ext
    change (if (0 : ℝ) < 1 / 2 then max ((1 / 2) * 0 + 0 - 1) 0 else max ((0 : ℝ) + 0 - 1) 0) = 0
    rw [ite_eq_left (show (0 : ℝ) < 1 / 2 by norm_num)]
    exact max_eq_right (by norm_num)
  · apply Subtype.ext
    change (if (1 : ℝ) < 1 / 2 then max ((1 / 2) * 1 + 0 - 1) 0 else max ((1 : ℝ) + 0 - 1) 0) = 0
    rw [ite_eq_right (show ¬ (1 : ℝ) < 1 / 2 by norm_num)]
    exact max_eq_right (by norm_num)
  · apply Subtype.ext
    change (if (0 : ℝ) < 1 / 2 then max ((1 / 2) * 0 + 1 - 1) 0 else max ((0 : ℝ) + 1 - 1) 0) = 0
    rw [ite_eq_left (show (0 : ℝ) < 1 / 2 by norm_num)]
    exact max_eq_right (by norm_num)

theorem exnC2_not_comm : ¬ CommOp exnC2 := by
  intro hc
  have h :
      (if (1 / 4 : ℝ) < 1 / 2 then max ((1 / 2) * (1 / 4) + 1 - 1) 0
        else max ((1 / 4 : ℝ) + 1 - 1) 0) =
      (if (1 : ℝ) < 1 / 2 then max ((1 / 2) * 1 + 1 / 4 - 1) 0
        else max ((1 : ℝ) + 1 / 4 - 1) 0) :=
    congrArg Subtype.val (hc ⟨1 / 4, by constructor <;> norm_num⟩ 1)
  rw [ite_eq_left (show (1 / 4 : ℝ) < 1 / 2 by norm_num),
    ite_eq_right (show ¬ (1 : ℝ) < 1 / 2 by norm_num),
    max_eq_left (show (0 : ℝ) ≤ (1 / 2) * (1 / 4) + 1 - 1 by norm_num),
    max_eq_left (show (0 : ℝ) ≤ (1 : ℝ) + 1 / 4 - 1 by norm_num)] at h
  norm_num at h

noncomputable def exnN2 (x : U) : U :=
  ⟨if x.val < 1 / 2 then 1 - (1 / 2) * x.val else 1 - x.val, by
    by_cases h : x.val < 1 / 2
    · rw [ite_eq_left h]
      constructor <;> linarith [x.property.1, x.property.2]
    · rw [ite_eq_right h]
      constructor <;> linarith [x.property.1, x.property.2]⟩

theorem exnC2_NC_apply (x : U) : NC exnC2 x = exnN2 x := by
  have hmem : exnN2 x ∈ {t : U | exnC2 x t = 0} := by
    apply Subtype.ext
    change (if x.val < 1 / 2 then
      max ((1 / 2) * x.val + (if x.val < 1 / 2 then 1 - (1 / 2) * x.val else 1 - x.val) - 1) 0
    else
      max (x.val + (if x.val < 1 / 2 then 1 - (1 / 2) * x.val else 1 - x.val) - 1) 0) = 0
    by_cases hx : x.val < 1 / 2
    · simp only [ite_eq_left hx]
      exact max_eq_right (by linarith)
    · simp only [ite_eq_right hx]
      exact max_eq_right (by linarith)
  have hle : ∀ t : U, exnC2 x t = 0 → t ≤ exnN2 x := by
    intro t ht
    have h0 : (if x.val < 1 / 2 then max ((1 / 2) * x.val + t.val - 1) 0
        else max (x.val + t.val - 1) 0) = 0 := congrArg Subtype.val ht
    apply exn_le_iff.mpr
    change t.val ≤ (if x.val < 1 / 2 then 1 - (1 / 2) * x.val else 1 - x.val)
    by_cases hx : x.val < 1 / 2
    · rw [ite_eq_left hx] at h0 ⊢
      linarith [le_max_left ((1 / 2) * x.val + t.val - 1) 0]
    · rw [ite_eq_right hx] at h0 ⊢
      linarith [le_max_left (x.val + t.val - 1) 0]
  unfold NC
  exact le_antisymm
    (csSup_le ⟨exnN2 x, hmem⟩ fun t ht => hle t ht)
    (le_csSup ⟨1, fun t _ => uhi t⟩ hmem)

theorem exnC2_NC : NC exnC2 = exnN2 := funext exnC2_NC_apply

theorem exnN2_strictAnti : StrictAnti exnN2 := by
  intro a b h
  have hab : a.val < b.val := exn_lt_iff.mp h
  apply exn_lt_iff.mpr
  change (if b.val < 1 / 2 then 1 - (1 / 2) * b.val else 1 - b.val) <
    (if a.val < 1 / 2 then 1 - (1 / 2) * a.val else 1 - a.val)
  by_cases hb : b.val < 1 / 2 <;> by_cases ha : a.val < 1 / 2
  · rw [ite_eq_left hb, ite_eq_left ha]
    linarith
  · exfalso
    exact ha (lt_trans hab hb)
  · rw [ite_eq_right hb, ite_eq_left ha]
    have hb' : 1 / 2 ≤ b.val := not_lt.mp hb
    linarith
  · rw [ite_eq_right hb, ite_eq_right ha]
    linarith

theorem exnN2_negF : NegF exnN2 := by
  refine ⟨?_, ?_, exnN2_strictAnti.antitone⟩
  · apply Subtype.ext
    change (if (0 : ℝ) < 1 / 2 then 1 - (1 / 2) * 0 else 1 - (0 : ℝ)) = 1
    rw [ite_eq_left (show (0 : ℝ) < 1 / 2 by norm_num)]
    norm_num
  · apply Subtype.ext
    change (if (1 : ℝ) < 1 / 2 then 1 - (1 / 2) * 1 else 1 - (1 : ℝ)) = 0
    rw [ite_eq_right (show ¬ (1 : ℝ) < 1 / 2 by norm_num)]
    norm_num

theorem exnN2_not_continuous : ¬ Continuous exnN2 := by
  intro hc
  obtain ⟨x, hx⟩ := (neg_cont_iff_onto exnN2_negF).mp hc ⟨5 / 8, by constructor <;> norm_num⟩
  have h : (if x.val < 1 / 2 then 1 - (1 / 2) * x.val else 1 - x.val) = 5 / 8 :=
    congrArg Subtype.val hx
  by_cases hlt : x.val < 1 / 2
  · rw [ite_eq_left hlt] at h
    linarith
  · rw [ite_eq_right hlt] at h
    have hge : 1 / 2 ≤ x.val := not_lt.mp hlt
    linarith

theorem exnC2_NC_strictAnti : StrictAnti (NC exnC2) := by
  rw [exnC2_NC]
  exact exnN2_strictAnti

theorem exnC2_NC_negF : NegF (NC exnC2) := by
  rw [exnC2_NC]
  exact exnN2_negF

theorem exnC2_NC_not_continuous : ¬ Continuous (NC exnC2) := by
  rw [exnC2_NC]
  exact exnN2_not_continuous

theorem exnC2_NC_not_strictN : ¬ StrictN (NC exnC2) :=
  fun h => exnC2_NC_not_continuous h.2.2

theorem exnC2_NC_not_strongN : ¬ StrongN (NC exnC2) :=
  fun h => exnC2_NC_not_continuous ((neg_cont_iff_onto h.1).mpr fun y => ⟨NC exnC2 y, h.2 y⟩)

theorem exnC2_NC_not_involutive : ¬ Function.Involutive (NC exnC2) :=
  fun h => exnC2_NC_not_strongN ⟨exnC2_NC_negF, h⟩

noncomputable def exnD (x y : U) : U :=
  ⟨if 1 < x.val + y.val then 1 else x.val ^ 2 + y.val ^ 2, by
    by_cases h : 1 < x.val + y.val
    · rw [ite_eq_left h]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [ite_eq_right h]
      have hle : x.val + y.val ≤ 1 := not_lt.mp h
      exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),
        by nlinarith [x.property.1, y.property.1, hle]⟩⟩

theorem exnD_comm : CommOp exnD := by
  intro x y
  apply Subtype.ext
  change (if 1 < x.val + y.val then (1 : ℝ) else x.val ^ 2 + y.val ^ 2) =
    (if 1 < y.val + x.val then (1 : ℝ) else y.val ^ 2 + x.val ^ 2)
  by_cases h : 1 < x.val + y.val
  · have h' : 1 < y.val + x.val := by linarith
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ 1 < y.val + x.val := by linarith
    rw [ite_eq_right h, ite_eq_right h']
    ring

theorem exnD_disjF : DisjF exnD := by
  have hmono : ∀ y : U, Monotone fun x => exnD x y := by
    intro y x₁ x₂ hx
    have hle : x₁.val ≤ x₂.val := exn_le_iff.mp hx
    apply exn_le_iff.mpr
    change (if 1 < x₁.val + y.val then (1 : ℝ) else x₁.val ^ 2 + y.val ^ 2) ≤
      (if 1 < x₂.val + y.val then (1 : ℝ) else x₂.val ^ 2 + y.val ^ 2)
    by_cases h1 : 1 < x₁.val + y.val <;> by_cases h2 : 1 < x₂.val + y.val
    · rw [ite_eq_left h1, ite_eq_left h2]
    · exfalso
      exact h2 (by linarith)
    · rw [ite_eq_right h1, ite_eq_left h2]
      have h1' : x₁.val + y.val ≤ 1 := not_lt.mp h1
      nlinarith [x₁.property.1, y.property.1, h1']
    · rw [ite_eq_right h1, ite_eq_right h2]
      nlinarith [x₁.property.1, x₂.property.1, hle]
  have h10 : exnD 1 0 = 1 := by
    apply Subtype.ext
    change (if 1 < (1 : ℝ) + 0 then (1 : ℝ) else (1 : ℝ) ^ 2 + 0 ^ 2) = 1
    rw [ite_eq_right (show ¬ 1 < (1 : ℝ) + 0 by norm_num)]
    norm_num
  refine ⟨⟨hmono, ?_⟩, ?_, ?_, h10, ?_⟩
  · intro x y₁ y₂ hy
    rw [exnD_comm x y₁, exnD_comm x y₂]
    exact hmono x hy
  · apply Subtype.ext
    change (if 1 < (0 : ℝ) + 0 then (1 : ℝ) else (0 : ℝ) ^ 2 + 0 ^ 2) = 0
    rw [ite_eq_right (show ¬ 1 < (0 : ℝ) + 0 by norm_num)]
    norm_num
  · apply Subtype.ext
    change (if 1 < (1 : ℝ) + 1 then (1 : ℝ) else (1 : ℝ) ^ 2 + 1 ^ 2) = 1
    exact ite_eq_left (show 1 < (1 : ℝ) + 1 by norm_num)
  · rw [exnD_comm]
    exact h10

theorem exnD_ND_apply (x : U) : ND exnD x = stdN x := by
  have h1 : (1 : U) ∈ {t : U | exnD x t = 1} := by
    apply le_antisymm (uhi _)
    have h01 : exnD 0 1 ≤ exnD x 1 := exnD_disjF.1.1 1 (ulo x)
    rwa [exnD_disjF.2.2.2.2] at h01
  refine le_antisymm ?_ ?_
  · by_contra hgt
    let d : U := ND exnD x
    have hlt : 1 - x.val < d.val := exn_lt_iff.mp (not_le.mp hgt)
    let m : U := ⟨(1 - x.val + d.val) / 2, by
      constructor <;> linarith [x.property.1, x.property.2, d.property.1, d.property.2]⟩
    have hm : m ∈ {t : U | exnD x t = 1} := by
      apply Subtype.ext
      change (if 1 < x.val + (1 - x.val + d.val) / 2 then (1 : ℝ)
        else x.val ^ 2 + ((1 - x.val + d.val) / 2) ^ 2) = 1
      exact ite_eq_left (show 1 < x.val + (1 - x.val + d.val) / 2 by linarith)
    have hle : d.val ≤ (1 - x.val + d.val) / 2 :=
      exn_le_iff.mp (csInf_le ⟨0, fun t _ => ulo t⟩ hm)
    linarith
  · refine le_csInf ⟨1, h1⟩ fun t ht => ?_
    by_contra hlt
    have hlt' : t.val < 1 - x.val := exn_lt_iff.mp (not_le.mp hlt)
    have htv : (if 1 < x.val + t.val then (1 : ℝ) else x.val ^ 2 + t.val ^ 2) = 1 :=
      congrArg Subtype.val ht
    rw [ite_eq_right (show ¬ 1 < x.val + t.val by linarith)] at htv
    nlinarith [x.property.1, t.property.1, hlt', htv]

theorem exnD_ND : ND exnD = stdN := funext exnD_ND_apply

theorem exnD_ND_stdN (x : U) : ND exnD (stdN x) = x := by
  rw [exnD_ND]
  apply Subtype.ext
  change 1 - (1 - x.val) = x.val
  ring

theorem exnD_stdN_half_eq : stdN exnHalf = exnHalf := by
  apply Subtype.ext
  change 1 - (1 / 2 : ℝ) = 1 / 2
  norm_num

theorem exnD_half_half : exnD exnHalf exnHalf = exnHalf := by
  apply Subtype.ext
  change (if 1 < (1 / 2 : ℝ) + 1 / 2 then (1 : ℝ) else (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 1 / 2
  rw [ite_eq_right (show ¬ 1 < (1 / 2 : ℝ) + 1 / 2 by norm_num)]
  norm_num

theorem exnD_stdN_half : exnD (stdN exnHalf) exnHalf = exnHalf := by
  rw [exnD_stdN_half_eq, exnD_half_half]

theorem exnD_half_stdN : exnD exnHalf (stdN exnHalf) = exnHalf := by
  rw [exnD_stdN_half_eq, exnD_half_half]

theorem exnD_stdN_half_ne_one : exnD (stdN exnHalf) exnHalf ≠ 1 := by
  rw [exnD_stdN_half]
  exact exnHalf_ne_one

theorem exnD_half_stdN_ne_one : exnD exnHalf (stdN exnHalf) ≠ 1 := by
  rw [exnD_half_stdN]
  exact exnHalf_ne_one

theorem exnD_not_lem_left : ¬ ∀ x : U, exnD (stdN x) x = 1 :=
  fun h => exnD_stdN_half_ne_one (h exnHalf)

theorem exnD_not_lem_right : ¬ ∀ x : U, exnD x (stdN x) = 1 :=
  fun h => exnD_half_stdN_ne_one (h exnHalf)



noncomputable def exnN4 (x : U) : U :=
  ⟨if x.val ≤ 1 / 2 then -2 * x.val + 1 else 0, by
    by_cases h : x.val ≤ 1 / 2
    · rw [ite_eq_left h]
      constructor <;> linarith [x.property.1]
    · rw [ite_eq_right h]
      exact ⟨le_rfl, zero_le_one⟩⟩

theorem exnN4_val_eq_max (x : U) : (exnN4 x).val = max (-2 * x.val + 1) 0 := by
  change (if x.val ≤ 1 / 2 then -2 * x.val + 1 else (0 : ℝ)) = max (-2 * x.val + 1) 0
  by_cases h : x.val ≤ 1 / 2
  · rw [ite_eq_left h]
    symm
    exact max_eq_left (by linarith)
  · rw [ite_eq_right h]
    have h' : 1 / 2 < x.val := not_le.mp h
    symm
    exact max_eq_right (by linarith)

theorem exnN4_negF : NegF exnN4 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change (if (0 : ℝ) ≤ 1 / 2 then -2 * (0 : ℝ) + 1 else 0) = 1
    rw [ite_eq_left (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num
  · apply Subtype.ext
    change (if (1 : ℝ) ≤ 1 / 2 then -2 * (1 : ℝ) + 1 else 0) = 0
    exact ite_eq_right (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)
  · intro a b hab
    apply exn_le_iff.mpr
    rw [exnN4_val_eq_max, exnN4_val_eq_max]
    exact max_le_max (by linarith [exn_le_iff.mp hab]) le_rfl

theorem exnN4_continuous : Continuous exnN4 := by
  refine (neg_cont_iff_onto exnN4_negF).mpr fun y => ?_
  refine ⟨⟨(1 - y.val) / 2, by constructor <;> linarith [y.property.1, y.property.2]⟩, ?_⟩
  apply Subtype.ext
  change (if (1 - y.val) / 2 ≤ 1 / 2 then -2 * ((1 - y.val) / 2) + 1 else 0) = y.val
  rw [ite_eq_left (show (1 - y.val) / 2 ≤ 1 / 2 by linarith [y.property.1])]
  ring

noncomputable def exnPinv4 (x : U) : U :=
  ⟨-(1 / 2) * x.val + 1 / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩

theorem exnN4_pinv_apply (x : U) : pinv exnN4 x = exnPinv4 x := by
  by_cases hx : x.val < 1
  · have h0 : (0 : U) ∈ {t : U | x < exnN4 t} := by
      apply exn_lt_iff.mpr
      rw [exnN4_negF.1]
      exact hx
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, h0⟩ fun t ht => ?_
      have htv : x.val < (if t.val ≤ 1 / 2 then -2 * t.val + 1 else (0 : ℝ)) :=
        exn_lt_iff.mp ht
      apply exn_le_iff.mpr
      change t.val ≤ -(1 / 2) * x.val + 1 / 2
      by_cases ht1 : t.val ≤ 1 / 2
      · rw [ite_eq_left ht1] at htv
        linarith
      · rw [ite_eq_right ht1] at htv
        linarith [x.property.1]
    · by_contra hlt
      let p : U := pinv exnN4 x
      have hlt' : p.val < -(1 / 2) * x.val + 1 / 2 :=
        exn_lt_iff.mp (not_le.mp hlt)
      let m : U := ⟨(p.val + (-(1 / 2) * x.val + 1 / 2)) / 2, by
        constructor <;> linarith [p.property.1, p.property.2, x.property.1, x.property.2]⟩
      have hm : m ∈ {t : U | x < exnN4 t} := by
        apply exn_lt_iff.mpr
        change x.val < (if (p.val + (-(1 / 2) * x.val + 1 / 2)) / 2 ≤ 1 / 2
          then -2 * ((p.val + (-(1 / 2) * x.val + 1 / 2)) / 2) + 1 else (0 : ℝ))
        rw [ite_eq_left (show (p.val + (-(1 / 2) * x.val + 1 / 2)) / 2 ≤ 1 / 2 by
          linarith [hlt', x.property.1])]
        linarith
      have hle : (p.val + (-(1 / 2) * x.val + 1 / 2)) / 2 ≤ p.val :=
        exn_le_iff.mp (le_csSup ⟨1, fun t _ => uhi t⟩ hm)
      linarith
  · have hx1 : x.val = 1 := le_antisymm x.property.2 (not_lt.mp hx)
    have hempty : {t : U | x < exnN4 t} = ∅ := by
      ext t
      constructor
      · intro ht
        have htv : x.val < (exnN4 t).val := exn_lt_iff.mp ht
        exfalso
        linarith [(exnN4 t).property.2]
      · intro ht
        exact False.elim ht
    have hbot : (⊥ : U) = 0 := le_antisymm bot_le (ulo ⊥)
    change sSup {t : U | x < exnN4 t} = exnPinv4 x
    rw [hempty, csSup_empty, hbot]
    apply Subtype.ext
    change (0 : ℝ) = -(1 / 2) * x.val + 1 / 2
    linarith

theorem exnN4_pinv : pinv exnN4 = exnPinv4 := funext exnN4_pinv_apply

theorem exnN4_pinv_zero : pinv exnN4 0 = exnHalf := by
  rw [exnN4_pinv]
  apply Subtype.ext
  change -(1 / 2) * (0 : ℝ) + 1 / 2 = 1 / 2
  norm_num

theorem exnN4_pinv_zero_ne_one : pinv exnN4 0 ≠ 1 := by
  rw [exnN4_pinv_zero]
  exact exnHalf_ne_one

theorem exnN4_pinv_not_negF : ¬ NegF (pinv exnN4) :=
  fun h => exnN4_pinv_zero_ne_one h.1

def claim_53 : Prop :=
  NegF lowN ∧ NegF highN ∧ StrongN stdN ∧
  ∀ N : U → U, NegF N → lowN ≤ N ∧ N ≤ highN

theorem prove_claim_53 : claim_53 := by
  refine ⟨t1_negF_lowN,t1_negF_highN,stdNeg,?_⟩
  intro N hn
  constructor
  · intro x
    by_cases h : x = 0
    · subst x
      exact le_of_eq (t1_negF_lowN.1.trans hn.1.symm)
    · rw [lowN,ite_eq_right h]
      exact ulo _
  · intro x
    by_cases h : x = 1
    · subst x
      exact le_of_eq (hn.2.1.trans t1_negF_highN.2.1.symm)
    · rw [highN,ite_eq_right h]
      exact uhi _

def claim_54 : Prop := ∀ C : Op, ConjF C → ∀ x y,
  (C x y = 0 → y ≤ NC C x) ∧ (y < NC C x → C x y = 0) ∧
  (NC C x < y → 0 < C x y) ∧ (0 < C x y → NC C x ≤ y)

theorem prove_claim_54 : claim_54 := by
  intro C hc x y
  exact ⟨fun h => NC_of_zero h,zero_of_lt_NC hc,
    fun h => lt_of_le_of_ne (ulo _) fun e => h.not_ge (NC_of_zero e.symm),
    fun h => le_of_not_gt fun l => h.ne' (zero_of_lt_NC hc l)⟩

def claim_55 : Prop := ∀ D : Op, DisjF D → ∀ x y,
  (D x y = 1 → ND D x ≤ y) ∧ (ND D x < y → D x y = 1)

theorem prove_claim_55 : claim_55 := fun _ hd _ _ => ⟨fun h => ND_of_one h,one_of_ND_lt hd⟩

def claim_56 : Prop :=
  ConjF exnC1 ∧ ¬ CommOp exnC1 ∧ NC exnC1 = exnN1 ∧
  StrictN (NC exnC1) ∧ ¬ StrongN (NC exnC1)

theorem prove_claim_56 : claim_56 :=
  ⟨exnC1_conjF,exnC1_not_comm,exnC1_NC,exnC1_NC_strictN,exnC1_NC_not_strongN⟩

def claim_57 : Prop :=
  ConjF exnC2 ∧ ¬ CommOp exnC2 ∧ NC exnC2 = exnN2 ∧
  NegF (NC exnC2) ∧ StrictAnti (NC exnC2) ∧ ¬ Continuous (NC exnC2)

theorem prove_claim_57 : claim_57 :=
  ⟨exnC2_conjF,exnC2_not_comm,exnC2_NC,exnC2_NC_negF,exnC2_NC_strictAnti,exnC2_NC_not_continuous⟩

def PositiveTriangle (C : Op) : Prop := Rise C ∧ C 1 1 = 1 ∧
  (∀ x y : U, x.val + y.val ≤ 1 → C x y = 0) ∧
  (∀ x y : U, 1 < x.val + y.val → 0 < C x y)

def claim_58 : Prop :=
  StrongN (NC t1_TnM) ∧ (∀ C : Op, PositiveTriangle C →
    ConjF C ∧ NC C = stdN ∧ StrongN (NC C)) ∧ PositiveTriangle t1_C4 ∧ ¬ CommOp t1_C4

theorem prove_claim_58 : claim_58 := by
  refine ⟨by rw [t1_TnM_NC]; exact stdNeg,?_,?_,?_⟩
  · rintro C ⟨hm,h11,hz,hp⟩
    have q : NC C = stdN := by
      apply t1_NC_eq_stdN
      intro x t
      exact ⟨fun e => le_of_not_gt fun l => (hp _ _ l).ne' e,hz x t⟩
    exact ⟨t1_conjF_of_rise hm h11 (hz 1 0 (by norm_num)) (hz 0 1 (by norm_num)),q,
      q.symm ▸ stdNeg⟩
  · refine ⟨t1_C4_conjF.1,t1_C4_conjF.2.1,fun _ _ h => ite_eq_left h,?_⟩
    intro x y h
    rw [t1_C4,ite_eq_right h.not_ge]
    change (0:ℝ) < y.val
    linarith [x.property.2]
  · intro h
    have e := h 1 exnHalf
    have h1 : ¬ ((1:U).val + exnHalf.val ≤ 1) := by
      change ¬ ((1:ℝ) + 1/2 ≤ 1)
      norm_num
    have h2 : ¬ (exnHalf.val + (1:U).val ≤ 1) := by rwa [add_comm]
    unfold t1_C4 at e
    rw [ite_eq_right h1,ite_eq_right h2] at e
    exact exnHalf_ne_one e

def claim_59 : Prop :=
  DisjF exnD ∧ CommOp exnD ∧ ND exnD = stdN ∧
  (∀ x, ND exnD (stdN x) ≤ x ∧ ND exnD x ≤ stdN x) ∧
  exnD (stdN exnHalf) exnHalf = exnHalf ∧ exnD exnHalf (stdN exnHalf) = exnHalf ∧
  exnHalf ≠ 1 ∧ ¬ LEM1 exnD stdN ∧ ¬ LEM2 exnD stdN

theorem prove_claim_59 : claim_59 :=
  ⟨exnD_disjF,exnD_comm,exnD_ND,
    fun x => ⟨(exnD_ND_stdN x).le,(congrFun exnD_ND x).le⟩,exnD_stdN_half,exnD_half_stdN,
    exnHalf_ne_one,exnD_not_lem_left,exnD_not_lem_right⟩

def claim_60 : Prop :=
  NegF exnN4 ∧ Continuous exnN4 ∧ pinv exnN4 = exnPinv4 ∧
  pinv exnN4 0 = exnHalf ∧ pinv exnN4 0 ≠ 1 ∧ ¬ NegF (pinv exnN4)

theorem prove_claim_60 : claim_60 :=
  ⟨exnN4_negF,exnN4_continuous,exnN4_pinv,exnN4_pinv_zero,exnN4_pinv_zero_ne_one,exnN4_pinv_not_negF⟩

def claim_61 : Prop := ∀ I : Op, ImpF I → StrictN (NI I) →
  Function.LeftInverse (selectN (NI I)) (NI I) ∧
  Function.RightInverse (selectN (NI I)) (NI I) ∧
  selectN (NI I) = Function.invFun (NI I) ∧
  ∀ x y, recoverD I x y = I (Function.invFun (NI I) x) y

theorem prove_claim_61 : claim_61 := by
  intro I _ hn
  have e : selectN (NI I) = Function.invFun (NI I) := by
    funext x
    apply hn.2.1.injective
    exact (selInv hn.1 hn.2.2 x).trans
      (Function.invFun_eq ((neg_cont_iff_onto hn.1).mp hn.2.2 x)).symm
  refine ⟨selRight hn,selInv hn.1 hn.2.2,e,?_⟩
  intro x y
  rw [recoverD,e]

def claim_62 : Prop := ∀ I : Op, ImpF I → StrongN (NI I) →
  selectN (NI I) = NI I ∧ ∀ x y, recoverD I x y = I (NI I x) y

theorem prove_claim_62 : claim_62 := by
  intro I _ hn
  refine ⟨selStrong hn,?_⟩
  intro x y
  rw [recoverD,selStrong hn]

def TripleEq (N : U → U) : Prop := ∀ x : U, N (N (N x)) = N (N x)

def claim_63 : Prop := ∀ C : Op, ConjF C → CommOp C → NegF (NC C) →
  Continuous (NC C) → TripleEq (NC C)

theorem refute_claim_63 : ¬ claim_63 := by
  intro h
  have hs : CommOp t1_TnM := by
    intro x y
    unfold t1_TnM
    rw [add_comm,min_comm]
  have a := h _ t1_TnM_conjF hs prove_claim_37.2.2 (by
    rw [t1_TnM_NC]
    exact (strong_strict stdNeg).2.2)
  rw [t1_TnM_NC] at a
  have v := a 0
  rw [stdInv,stdInv,stdNeg.1.1] at v
  exact t1_zero_ne_one v.symm

def claim_64 : Prop := ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ¬ (1 - ε ≥ 1)

theorem refute_claim_64 : ¬ claim_64 := fun h => h 0 le_rfl zero_lt_one (sub_zero _).ge

def claim_65 : Prop := ∀ C : Op, ConjF C → CommOp C → NegF (NC C) →
  Continuous (NC C) → ∀ x, NC C (NC C (NC C x)) = NC C x

theorem prove_claim_65 : claim_65 := fun _ hc hs hn ht x =>
  congrArg (NC _) (((prove_claim_6 _ hc hs hn).1 ht).2 x)

noncomputable def jumpLo (N : U → U) (p : U) : U := sSup {N t | t > p}
noncomputable def jumpHi (N : U → U) (p : U) : U := sInf {N t | t < p}

theorem le_jumpLo {N : U → U} {p t : U} (hpt : p < t) : N t ≤ jumpLo N p := by
  unfold jumpLo
  apply le_sSup
  exact ⟨t, hpt, rfl⟩

theorem jumpHi_le {N : U → U} {p t : U} (htp : t < p) : jumpHi N p ≤ N t := by
  unfold jumpHi
  apply sInf_le
  exact ⟨t, htp, rfl⟩

theorem jumpLo_le_self {N : U → U} (hanti : Antitone N) (p : U) : jumpLo N p ≤ N p := by
  unfold jumpLo
  refine sSup_le ?_
  intro y hy
  rcases hy with ⟨t, hpt, rfl⟩
  exact hanti (le_of_lt hpt)

theorem self_le_jumpHi {N : U → U} (hanti : Antitone N) (p : U) : N p ≤ jumpHi N p := by
  unfold jumpHi
  refine le_sInf ?_
  intro y hy
  rcases hy with ⟨t, htp, rfl⟩
  exact hanti (le_of_lt htp)

theorem jumpLo_one (N : U → U) : jumpLo N 1 = 0 := by
  refine le_antisymm ?_ (ulo _)
  unfold jumpLo
  refine sSup_le ?_
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  exact False.elim (lt_irrefl (1 : U) (lt_of_lt_of_le ht (uhi t)))

theorem jumpHi_zero (N : U → U) : jumpHi N 0 = 1 := by
  refine le_antisymm (uhi _) ?_
  unfold jumpHi
  refine le_sInf ?_
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  exact False.elim (lt_irrefl (0 : U) (lt_of_le_of_lt (ulo t) ht))

theorem exists_gt_of_lt_jumpLo {N : U → U} {p a : U} (ha : a < jumpLo N p) :
    ∃ t : U, p < t ∧ a < N t := by
  by_contra h
  have hle : jumpLo N p ≤ a := by
    unfold jumpLo
    refine sSup_le ?_
    intro y hy
    rcases hy with ⟨t, hpt, rfl⟩
    exact not_lt.mp fun hat => h ⟨t, hpt, hat⟩
  exact lt_irrefl a (lt_of_lt_of_le ha hle)

theorem exists_lt_of_jumpHi_lt {N : U → U} {p b : U} (hb : jumpHi N p < b) :
    ∃ t : U, t < p ∧ N t < b := by
  by_contra h
  have hle : b ≤ jumpHi N p := by
    unfold jumpHi
    refine le_sInf ?_
    intro y hy
    rcases hy with ⟨t, htp, rfl⟩
    exact not_lt.mp fun htb => h ⟨t, htp, htb⟩
  exact lt_irrefl b (lt_of_le_of_lt hle hb)

theorem tendsto_jumpLo (N : U → U) (hanti : Antitone N) (p : U) :
    Tendsto N (𝓝[>] p) (𝓝 (jumpLo N p)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    rcases exists_gt_of_lt_jumpLo ha with ⟨t, hpt, hat⟩
    have hmem : Iio t ∈ 𝓝[>] p := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpt)
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_lt_of_le hat (hanti (le_of_lt (mem_Iio.mp hx)))
  · intro b hb
    have hmem : Ioi p ∈ 𝓝[>] p := self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_le_of_lt (le_jumpLo (mem_Ioi.mp hx)) hb

theorem tendsto_jumpHi (N : U → U) (hanti : Antitone N) (p : U) :
    Tendsto N (𝓝[<] p) (𝓝 (jumpHi N p)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hmem : Iio p ∈ 𝓝[<] p := self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_lt_of_le ha (jumpHi_le (mem_Iio.mp hx))
  · intro b hb
    rcases exists_lt_of_jumpHi_lt hb with ⟨t, htp, htb⟩
    have hmem : Ioi t ∈ 𝓝[<] p := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htp)
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_le_of_lt (hanti (le_of_lt (mem_Ioi.mp hx))) htb

theorem continuousAt_of_jumpLo_eq_jumpHi {N : U → U} (hanti : Antitone N) {p : U}
    (heq : jumpLo N p = jumpHi N p) : ContinuousAt N p := by
  have hlo : jumpLo N p = N p := by
    refine le_antisymm (jumpLo_le_self hanti p) ?_
    rw [heq]
    exact self_le_jumpHi hanti p
  have hhi : jumpHi N p = N p := heq.symm.trans hlo
  unfold ContinuousAt
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    rw [← hlo] at ha
    rcases exists_gt_of_lt_jumpLo ha with ⟨t, hpt, hat⟩
    have hmem : Iio t ∈ 𝓝 p := Iio_mem_nhds hpt
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_lt_of_le hat (hanti (le_of_lt (mem_Iio.mp hx)))
  · intro b hb
    rw [← hhi] at hb
    rcases exists_lt_of_jumpHi_lt hb with ⟨t, htp, htb⟩
    have hmem : Ioi t ∈ 𝓝 p := Ioi_mem_nhds htp
    refine Filter.mem_of_superset hmem ?_
    intro x hx
    exact lt_of_le_of_lt (hanti (le_of_lt (mem_Ioi.mp hx))) htb

theorem eq_of_jumpLo_lt_of_lt_jumpHi {N : U → U} (hr : Reflects N) {p z : U}
    (hz1 : jumpLo N p < z) (hz2 : z < jumpHi N p) : N z = p := by
  refine le_antisymm ?_ ?_
  · refine not_lt.mp ?_
    intro hlt
    rcases exists_between hlt with ⟨t, hpt, htz⟩
    have hzt : z ≤ N t := hr.1 z t htz
    have hle : z ≤ jumpLo N p := le_trans hzt (le_jumpLo hpt)
    exact lt_irrefl z (lt_of_le_of_lt hle hz1)
  · refine not_lt.mp ?_
    intro hlt
    rcases exists_between hlt with ⟨t, hzt, htp⟩
    have htz : N t ≤ z := hr.2 z t hzt
    have hle : jumpHi N p ≤ z := le_trans (jumpHi_le htp) htz
    exact lt_irrefl z (lt_of_lt_of_le hz2 hle)

theorem jumpNeg (N : U → U) (hn : NegF N) (hr : Reflects N) (p : U)
    (hp : ¬ ContinuousAt N p) :
    jumpLo N p ≤ N p ∧ N p ≤ jumpHi N p ∧ jumpLo N p < jumpHi N p ∧
    (∀ z, jumpLo N p < z → z < jumpHi N p → N z = p) := by
  have hlo : jumpLo N p ≤ N p := jumpLo_le_self hn.2.2 p
  have hhi : N p ≤ jumpHi N p := self_le_jumpHi hn.2.2 p
  have hlt : jumpLo N p < jumpHi N p := by
    refine lt_of_le_of_ne (le_trans hlo hhi) ?_
    intro heq
    exact hp (continuousAt_of_jumpLo_eq_jumpHi hn.2.2 heq)
  refine ⟨hlo, hhi, hlt, ?_⟩
  intro z hz1 hz2
  exact eq_of_jumpLo_lt_of_lt_jumpHi hr hz1 hz2

def claim_66 : Prop := ∀ C : Op, ConjF C → CommOp C → NegF (NC C) → ∀ p : U,
  ¬ ContinuousAt (NC C) p →
  let N := NC C
  (p < 1 → Tendsto N (𝓝[>] p) (𝓝 (jumpLo N p))) ∧
  (0 < p → Tendsto N (𝓝[<] p) (𝓝 (jumpHi N p))) ∧
  (p = 1 → jumpLo N p = 0) ∧ (p = 0 → jumpHi N p = 1) ∧
  jumpLo N p ≤ N p ∧ N p ≤ jumpHi N p ∧ jumpLo N p < jumpHi N p ∧
  (∀ z, jumpLo N p < z → z < jumpHi N p → N z = p)

theorem prove_claim_66 : claim_66 := by
  intro C hc hs hn p hp
  exact ⟨fun _ => tendsto_jumpLo _ hn.2.2 p,fun _ => tendsto_jumpHi _ hn.2.2 p,
    fun e => e.symm ▸ jumpLo_one _,fun e => e.symm ▸ jumpHi_zero _,
    jumpNeg _ hn (reflect_nc hc hs) p hp⟩

theorem rm42_val_nonneg (x : U) : (0 : ℝ) ≤ x.val := ulo x

theorem rm42_val_le_one (x : U) : x.val ≤ 1 := uhi x

noncomputable def rm42_half : U := ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

theorem rm42_half_ne_zero : rm42_half ≠ 0 := by
  intro h
  have hval : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hval

theorem rm42_half_lt_one : rm42_half < 1 := by
  show (1 / 2 : ℝ) < 1
  norm_num

theorem rm42_zero_lt_one : (0 : U) < 1 := by
  show (0 : ℝ) < 1
  norm_num

theorem rm42_continuous_val : Continuous fun x : U => x.val := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx
  rw [Subtype.dist_eq] at hx
  exact hx

theorem rm42_continuous_toU {α : Type*} [PseudoMetricSpace α] {f : α → U}
    (hf : Continuous fun x => (f x).val) : Continuous f := by
  rw [Metric.continuous_iff] at hf ⊢
  intro a ε hε
  rcases hf a ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  rw [Subtype.dist_eq]
  exact @h x hx

theorem rm42_continuous_prod {α β γ : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {f : α → β} {g : α → γ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x, g x) := by
  rw [Metric.continuous_iff] at hf hg ⊢
  intro a ε hε
  rcases hf a ε hε with ⟨δ₁, hδ₁, h₁⟩
  rcases hg a ε hε with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx
  rw [Prod.dist_eq]
  exact max_lt (@h₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
    (@h₂ x (lt_of_lt_of_le hx (min_le_right _ _)))

noncomputable def rm42_IRC : Op := fun x y =>
  ⟨1 - x.val + x.val * y.val, by
    constructor
    · have hmul : 0 ≤ x.val * y.val := mul_nonneg (rm42_val_nonneg x) (rm42_val_nonneg y)
      linarith [rm42_val_le_one x]
    · have hmul : 0 ≤ x.val * (1 - y.val) :=
        mul_nonneg (rm42_val_nonneg x) (by linarith [rm42_val_le_one y])
      have hfac : x.val - x.val * y.val = x.val * (1 - y.val) := by ring
      linarith⟩

theorem rm42_IRC_imp : ImpF rm42_IRC := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    change 1 - x₂.val + x₂.val * y.val ≤ 1 - x₁.val + x₁.val * y.val
    have hx' : x₁.val ≤ x₂.val := hx
    have hprod : 0 ≤ (x₂.val - x₁.val) * (1 - y.val) :=
      mul_nonneg (by linarith) (by linarith [rm42_val_le_one y])
    have hfac : (1 - x₁.val + x₁.val * y.val) - (1 - x₂.val + x₂.val * y.val) =
        (x₂.val - x₁.val) * (1 - y.val) := by ring
    linarith
  · intro x y₁ y₂ hy
    change 1 - x.val + x.val * y₁.val ≤ 1 - x.val + x.val * y₂.val
    have hy' : y₁.val ≤ y₂.val := hy
    have hprod : 0 ≤ x.val * (y₂.val - y₁.val) :=
      mul_nonneg (rm42_val_nonneg x) (by linarith)
    have hfac : (1 - x.val + x.val * y₂.val) - (1 - x.val + x.val * y₁.val) =
        x.val * (y₂.val - y₁.val) := by ring
    linarith
  · apply Subtype.ext
    change (1 : ℝ) - 0 + 0 * 0 = 1
    norm_num
  · apply Subtype.ext
    change (1 : ℝ) - 1 + 1 * 1 = 1
    norm_num
  · apply Subtype.ext
    change (1 : ℝ) - 1 + 1 * 0 = 0
    norm_num

theorem rm42_IRC_cont : ContOp rm42_IRC := by
  apply rm42_continuous_toU
  have h1 : Continuous fun p : U × U => p.1.val := rm42_continuous_val.comp continuous_fst
  have h2 : Continuous fun p : U × U => p.2.val := rm42_continuous_val.comp continuous_snd
  exact (continuous_const.sub h1).add (h1.mul h2)

theorem rm42_IRC_NI : NI rm42_IRC = stdN := by
  funext x
  apply Subtype.ext
  change 1 - x.val + x.val * 0 = 1 - x.val
  ring

noncomputable def rm42_N (x : U) : U :=
  ⟨max (1 - 2 * x.val) 0, by
    constructor
    · exact le_max_right _ _
    · exact max_le (by linarith [rm42_val_nonneg x]) (by norm_num)⟩

theorem rm42_N_neg : NegF rm42_N := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change max ((1 : ℝ) - 2 * 0) 0 = 1
    rw [max_eq_left (by norm_num)]
    norm_num
  · apply Subtype.ext
    change max ((1 : ℝ) - 2 * 1) 0 = 0
    exact max_eq_right (by norm_num)
  · intro x₁ x₂ hx
    change max (1 - 2 * x₂.val) 0 ≤ max (1 - 2 * x₁.val) 0
    have hx' : x₁.val ≤ x₂.val := hx
    exact max_le_max (by linarith) le_rfl

theorem rm42_N_half : rm42_N rm42_half = 0 := by
  apply Subtype.ext
  change max ((1 : ℝ) - 2 * (1 / 2)) 0 = 0
  exact max_eq_right (by norm_num)

theorem rm42_N_cont : Continuous rm42_N := by
  apply rm42_continuous_toU
  have hmul : Continuous fun x : U => (2 : ℝ) * x.val :=
    continuous_const.mul rm42_continuous_val
  have hsub : Continuous fun x : U => (1 : ℝ) - 2 * x.val :=
    continuous_const.sub hmul
  exact hsub.max continuous_const

theorem rm42_N_not_strict : ¬ StrictN rm42_N := by
  intro h
  have hlt : rm42_N 1 < rm42_N rm42_half := h.2.1 rm42_half_lt_one
  rw [rm42_N_neg.2.1, rm42_N_half] at hlt
  exact lt_irrefl _ hlt

theorem rm42_IRC_NI_ne_N : NI rm42_IRC ≠ rm42_N := by
  intro h
  have hhalf : (NI rm42_IRC rm42_half).val = (rm42_N rm42_half).val :=
    congrArg (fun f => (f rm42_half).val) h
  rw [rm42_IRC_NI, rm42_N_half] at hhalf
  change (1 : ℝ) - 1 / 2 = 0 at hhalf
  norm_num at hhalf

noncomputable def rm42_aleph (x : U) : U :=
  if x = 0 then 1
  else ⟨(1 - x.val) / 2, by constructor <;> linarith [rm42_val_nonneg x, rm42_val_le_one x]⟩

theorem rm42_aleph_zero : rm42_aleph 0 = 1 := ite_eq_left rfl

theorem rm42_aleph_pos_val {x : U} (hx : x ≠ 0) :
    (rm42_aleph x).val = -(1 / 2 : ℝ) * x.val + 1 / 2 := by
  have h : rm42_aleph x = ⟨(1 - x.val) / 2, by
      constructor <;> linarith [rm42_val_nonneg x, rm42_val_le_one x]⟩ := ite_eq_right hx
  rw [h]
  ring

theorem rm42_aleph_antitone : Antitone rm42_aleph := by
  intro x₁ x₂ hx
  by_cases h1 : x₁ = 0
  · subst h1
    rw [rm42_aleph_zero]
    exact uhi _
  · have h2 : x₂ ≠ 0 := by
      intro hx2
      subst hx2
      exact h1 (le_antisymm hx (ulo x₁))
    change (rm42_aleph x₂).val ≤ (rm42_aleph x₁).val
    rw [rm42_aleph_pos_val h1, rm42_aleph_pos_val h2]
    have hx' : x₁.val ≤ x₂.val := hx
    linarith

noncomputable def rm42_D : Op := fun x y => rm42_IRC (rm42_aleph x) y

theorem rm42_D_zero (y : U) : rm42_D 0 y = y := by
  apply Subtype.ext
  unfold rm42_D
  rw [rm42_aleph_zero]
  change 1 - (1 : ℝ) + 1 * y.val = y.val
  ring

theorem rm42_D_pos_val {x : U} (hx : x ≠ 0) (y : U) :
    (rm42_D x y).val = (x.val + y.val - x.val * y.val + 1) / 2 := by
  change 1 - (rm42_aleph x).val + (rm42_aleph x).val * y.val =
    (x.val + y.val - x.val * y.val + 1) / 2
  rw [rm42_aleph_pos_val hx]
  ring

theorem rm42_D_disj : DisjF rm42_D := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y x₁ x₂ hx
    exact rm42_IRC_imp.1 y (rm42_aleph_antitone hx)
  · intro x y₁ y₂ hy
    exact rm42_IRC_imp.2.1 (rm42_aleph x) hy
  · exact rm42_D_zero 0
  · apply Subtype.ext
    rw [rm42_D_pos_val (ne_of_gt rm42_zero_lt_one)]
    change ((1 : ℝ) + 1 - 1 * 1 + 1) / 2 = 1
    norm_num
  · apply Subtype.ext
    rw [rm42_D_pos_val (ne_of_gt rm42_zero_lt_one)]
    change ((1 : ℝ) + 0 - 1 * 0 + 1) / 2 = 1
    norm_num
  · exact rm42_D_zero 1

noncomputable def rm42_D_printed : Op := fun x y =>
  if x = 0 then rm42_IRC x y
  else
    ⟨(x.val + y.val - x.val * y.val + 1) / 2, by
      constructor
      · have hprod : 0 ≤ x.val * (1 - y.val) :=
          mul_nonneg (rm42_val_nonneg x) (by linarith [rm42_val_le_one y])
        have hfac : x.val - x.val * y.val = x.val * (1 - y.val) := by ring
        linarith [rm42_val_nonneg y]
      · have hprod : 0 ≤ (1 - x.val) * (1 - y.val) :=
          mul_nonneg (by linarith [rm42_val_le_one x]) (by linarith [rm42_val_le_one y])
        have hfac : 1 - x.val - y.val + x.val * y.val = (1 - x.val) * (1 - y.val) := by ring
        linarith⟩

theorem rm42_D_printed_zero (y : U) : rm42_D_printed 0 y = 1 := by
  apply Subtype.ext
  have h : rm42_D_printed 0 y = rm42_IRC 0 y := ite_eq_left rfl
  rw [h]
  change (1 : ℝ) - 0 + 0 * y.val = 1
  ring

theorem rm42_D_ne_printed_at_zero (y : U) (hy : y < 1) :
    rm42_D 0 y ≠ rm42_D_printed 0 y := by
  rw [rm42_D_zero, rm42_D_printed_zero]
  exact ne_of_lt hy

theorem rm42_D_ne_printed : rm42_D ≠ rm42_D_printed := by
  intro h
  have h00 : rm42_D 0 0 = rm42_D_printed 0 0 := congrArg (fun f => f 0 0) h
  exact rm42_D_ne_printed_at_zero 0 rm42_zero_lt_one h00

theorem rm42_D_printed_not_disj : ¬ DisjF rm42_D_printed := by
  intro h
  have h00 : rm42_D_printed 0 0 = 0 := h.2.1
  rw [rm42_D_printed_zero] at h00
  exact ne_of_gt rm42_zero_lt_one h00

theorem rm42_D_not_rightCont_at_zero (y : U) (hy : y < 1) :
    ¬ ContinuousWithinAt (fun x => rm42_D x y) (Ici 0) 0 := by
  intro hc
  have hy' : y.val < 1 := hy
  have hε : (0 : ℝ) < (1 - y.val) / 2 := by linarith
  rcases Metric.continuousWithinAt_iff.mp hc ((1 - y.val) / 2) hε with ⟨δ, hδ, h⟩
  let xv : ℝ := min (δ / 2) (1 / 2)
  have hxv_pos : (0 : ℝ) < xv := lt_min (by linarith) (by norm_num)
  have hxv_le : xv ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  let x : U := ⟨xv, ⟨le_of_lt hxv_pos, hxv_le⟩⟩
  have hx_ne : x ≠ 0 := fun hx0 => by
    have : xv = 0 := congrArg Subtype.val hx0
    linarith
  have hx_mem : x ∈ Ici (0 : U) := ulo x
  have hx_dist : dist x 0 < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hxv_lt : xv < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    change |xv - (0 : ℝ)| < δ
    rw [sub_zero, abs_of_pos hxv_pos]
    exact hxv_lt
  have hdist : dist (rm42_D x y) (rm42_D 0 y) < (1 - y.val) / 2 :=
    @h x hx_mem hx_dist
  rw [Subtype.dist_eq, Real.dist_eq, rm42_D_pos_val hx_ne y, rm42_D_zero] at hdist
  have hprod : 0 ≤ x.val - x.val * y.val := by
    have hfac : x.val - x.val * y.val = x.val * (1 - y.val) := by ring
    rw [hfac]
    exact mul_nonneg (rm42_val_nonneg x) (by linarith)
  have hdiff : (1 - y.val) / 2 ≤ (x.val + y.val - x.val * y.val + 1) / 2 - y.val := by
    linarith
  have hle : (1 - y.val) / 2 ≤ |(x.val + y.val - x.val * y.val + 1) / 2 - y.val| :=
    le_trans hdiff (le_abs_self _)
  linarith

theorem rm42_D_not_contAt_zero (y : U) (hy : y < 1) :
    ¬ ContinuousAt (fun x => rm42_D x y) 0 := fun hc =>
  rm42_D_not_rightCont_at_zero y hy hc.continuousWithinAt

theorem rm42_D_not_rightCont_at_zero_zero :
    ¬ ContinuousWithinAt (fun x => rm42_D x 0) (Ici 0) 0 :=
  rm42_D_not_rightCont_at_zero 0 rm42_zero_lt_one

theorem rm42_D_not_rightOp : ¬ RightOp rm42_D := fun h =>
  rm42_D_not_rightCont_at_zero_zero (h.1 0 0)

theorem rm42_D_not_contOp : ¬ ContOp rm42_D := by
  intro h
  have h0 : Continuous fun x : U => rm42_D x 0 :=
    h.comp (rm42_continuous_prod continuous_id continuous_const)
  exact rm42_D_not_rightCont_at_zero_zero h0.continuousWithinAt

theorem rm42_D_at_one (x : U) : rm42_D x 1 = 1 := by
  by_cases hx : x = 0
  · subst hx
    exact rm42_D_zero 1
  · apply Subtype.ext
    rw [rm42_D_pos_val hx 1]
    change (x.val + 1 - x.val * 1 + 1) / 2 = 1
    ring

theorem rm42_D_cont_at_one : Continuous fun x => rm42_D x 1 := by
  have heq : (fun x : U => rm42_D x 1) = fun _ => (1 : U) := funext rm42_D_at_one
  rw [heq]
  exact continuous_const

theorem rm42_D_rightCont_at_zero_one :
    ContinuousWithinAt (fun x => rm42_D x 1) (Ici 0) 0 :=
  rm42_D_cont_at_one.continuousWithinAt

theorem rm42_D_not_rightZero : ¬ RightZero rm42_D := by
  intro h
  have hhalf : (rm42_D rm42_half 0).val = rm42_half.val := congrArg Subtype.val (h rm42_half)
  rw [rm42_D_pos_val rm42_half_ne_zero 0] at hhalf
  change ((1 / 2 : ℝ) + 0 - (1 / 2) * 0 + 1) / 2 = 1 / 2 at hhalf
  norm_num at hhalf

theorem rm42_makeI_D_N_ne_IRC : makeI rm42_D rm42_N ≠ rm42_IRC := by
  intro h
  have hval : (makeI rm42_D rm42_N rm42_half 0).val = (rm42_IRC rm42_half 0).val :=
    congrArg (fun f => (f rm42_half 0).val) h
  change (rm42_D (rm42_N rm42_half) 0).val = 1 - (1 / 2 : ℝ) + (1 / 2) * 0 at hval
  rw [rm42_N_half, rm42_D_zero] at hval
  change (0 : ℝ) = 1 - 1 / 2 + 1 / 2 * 0 at hval
  norm_num at hval

theorem rm42_no_op_represents_IRC_with_N (D' : Op) : makeI D' rm42_N ≠ rm42_IRC := by
  intro h
  have h1 : makeI D' rm42_N rm42_half 0 = makeI D' rm42_N 1 0 := by
    change D' (rm42_N rm42_half) 0 = D' (rm42_N 1) 0
    rw [rm42_N_half, rm42_N_neg.2.1]
  rw [h] at h1
  have hval : (rm42_IRC rm42_half 0).val = (rm42_IRC 1 0).val := congrArg Subtype.val h1
  change (1 : ℝ) - 1 / 2 + 1 / 2 * 0 = 1 - 1 + 1 * 0 at hval
  norm_num at hval

theorem rm42_same : rm42_N = exnN4 := by
  funext x
  apply Subtype.ext
  rw [exnN4_val_eq_max]
  change max ((1:ℝ) - 2*x.val) 0 = max (-2*x.val+1) 0
  congr 1
  ring

def claim_67 : Prop :=
  selectN exnN4 = rm42_aleph ∧ rm42_aleph 0 = 1 ∧
  ∀ x, x ≠ 0 → (rm42_aleph x).val = -(1/2) * x.val + 1/2

theorem prove_claim_67 : claim_67 := by
  refine ⟨?_,rm42_aleph_zero,fun _ h => rm42_aleph_pos_val h⟩
  funext x
  by_cases h : x = 0
  · subst x
    exact (selNeg exnN4_negF).1.trans rm42_aleph_zero.symm
  · rw [selectN,ite_eq_right h,exnN4_pinv]
    exact Subtype.ext (rm42_aleph_pos_val h).symm

def claim_68 : Prop :=
  ImpF rm42_IRC ∧ ContOp rm42_IRC ∧ NI rm42_IRC = stdN ∧
  NI rm42_IRC ≠ exnN4 ∧ (∀ D, makeI D exnN4 ≠ rm42_IRC)

theorem prove_claim_68 : claim_68 := by
  rw [claim_68,← rm42_same]
  exact ⟨rm42_IRC_imp,rm42_IRC_cont,rm42_IRC_NI,rm42_IRC_NI_ne_N,rm42_no_op_represents_IRC_with_N⟩

def claim_69 : Prop := recoverD rm42_IRC = rm42_D

theorem refute_claim_69 : ¬ claim_69 := by
  intro h
  have q := strictRep rm42_IRC_imp (by rw [rm42_IRC_NI]; exact strong_strict stdNeg)
  exact rm42_D_not_rightZero (h ▸ q.2.1)

def claim_70 : Prop := ∀ x y, rm42_IRC (rm42_aleph x) y = rm42_D_printed x y

theorem refute_claim_70 : ¬ claim_70 :=
  fun h => rm42_D_ne_printed (funext fun x => funext (h x))

def claim_71 : Prop :=
  (∀ x : U, x ≠ 0 → ∀ y : U,
    (rm42_D x y).val = (x.val + y.val - x.val*y.val + 1)/2) ∧
  (∀ y, rm42_D 0 y = y) ∧ (∀ y, rm42_D_printed 0 y = 1) ∧
  DisjF rm42_D ∧ ¬ DisjF rm42_D_printed ∧ ¬ RightZero rm42_D

theorem prove_claim_71 : claim_71 :=
  ⟨fun _ h y => rm42_D_pos_val h y,rm42_D_zero,rm42_D_printed_zero,
    rm42_D_disj,rm42_D_printed_not_disj,rm42_D_not_rightZero⟩

def claim_72 : Prop :=
  ¬ ContOp rm42_D ∧ ¬ RightOp rm42_D ∧
  (∀ y, y < 1 → ¬ ContinuousAt (fun x => rm42_D x y) 0) ∧
  Continuous (fun x => rm42_D x 1)

theorem prove_claim_72 : claim_72 :=
  ⟨rm42_D_not_contOp,rm42_D_not_rightOp,rm42_D_not_contAt_zero,rm42_D_cont_at_one⟩

def claim_73 : Prop := ∃ I : Op,
  (ContOp I ∧ ∃ (D : Op) (N : U → U), DisjF D ∧ RightZero D ∧ NegF N ∧ I = makeI D N) ∧
  ¬ (∃ D : Op, DisjF D ∧ ContOp D ∧ StrictN (NI I) ∧ I = makeI D (NI I))

theorem prove_claim_73 : claim_73 := by
  have hm : ContOp maxD := continuous_fst.max continuous_snd
  refine ⟨makeI maxD rm42_N,⟨composeC hm rm42_N_cont,maxD,rm42_N,maxDisj,maxZeros.2,
    rm42_N_neg,rfl⟩,?_⟩
  rintro ⟨D,_,_,h,_⟩
  have e : NI (makeI maxD rm42_N) = rm42_N := funext fun x => maxZeros.2 (rm42_N x)
  exact rm42_N_not_strict (e ▸ h)

end Audit.A5313
