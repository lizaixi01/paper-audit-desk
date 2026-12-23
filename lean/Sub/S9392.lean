import Audit.A5546
import Audit.A5546s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9392

open Set Audit.A5546 Audit.A5546s3
def LinkF (f : MapU) (g : ℝ → ℝ) : Prop := ∀ x : U, g x.val = (f x).val
def LinkT (S : Op) (T : ℝ → ℝ → ℝ) : Prop := ∀ x y : U, T x.val y.val = (S x y).val
def LinkG (G : GroupU) (K : Set ℕ) (b c d : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → Triple, InjOn p K ∧ p '' K = G ∧ ∀ i ∈ K,
    b i = (p i).1.val ∧ c i = (p i).2.1.val ∧ d i = (p i).2.2.val
variable {S : Op} {f : MapU} {g : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
  {G : GroupU} {K : Set ℕ} {b c d : ℕ → ℝ}

theorem ran23 (hf : LinkF f g) (x : ℝ) : x ∈ ranF g ↔ ∃ y : U, x = (f y).val := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,hf ⟨a,ha⟩⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,hf y⟩


def lift23 (A : Set U) : Set ℝ := (fun x : U => x.val) '' A

theorem mem23 {A : Set U} {x : U} : x.val ∈ lift23 A ↔ x ∈ A := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact (show a = x from Subtype.ext h) ▸ ha
  · exact fun h => ⟨x,h,rfl⟩

theorem ranLift23 (hf : LinkF f g) : ranF g = lift23 (range f) := by
  ext x
  rw [ran23 hf]
  exact ⟨fun ⟨y,e⟩ => ⟨f y,⟨y,rfl⟩,e.symm⟩, by
    rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,rfl⟩⟩

theorem midLift23 (hg : LinkG G K b c d) : marked K c = lift23 (middle G) := by
  obtain ⟨p,_,rfl,h⟩ := hg
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,(h i hi).2.1.symm⟩
  · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩
    exact ⟨i,hi,(h i hi).2.1⟩

theorem diff23 (A B : Set U) : lift23 A \ lift23 B = lift23 (A \ B) := by
  ext x
  constructor
  · rintro ⟨⟨a,h,rfl⟩,k⟩
    exact ⟨a,⟨h,fun z => k (mem23.mpr z)⟩,rfl⟩
  · rintro ⟨a,⟨h,k⟩,rfl⟩
    exact ⟨mem23.mpr h,fun z => k (mem23.mp z)⟩

theorem skip23 (A : Set U) (x : U) : lift23 A \ {x.val} = lift23 (A \ {x}) := by
  rw [← diff23]
  simp only [lift23, image_singleton]

theorem exclude23 (hs : LinkT S T) (A B C : Set U) :
    (∀ x ∈ A, ∀ y ∈ B, S x y ∉ C) ↔
    (∀ x ∈ lift23 A, ∀ y ∈ lift23 B, T x y ∉ lift23 C) := by
  constructor
  · rintro H _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hs, mem23]
    exact H x hx y hy
  · intro H x hx y hy
    have h := H _ (mem23.mpr hx) _ (mem23.mpr hy)
    rwa [hs, mem23] at h

theorem dOne23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d) :
    Audit.A5546.D1 S f G ↔ Audit.A5546s3.D1 g T K b c d := by
  have z : g 0 = (f ⊥).val := hf ⊥
  unfold Audit.A5546.D1 Audit.A5546s3.D1
  rw [exclude23 hs, ← skip23, ← skip23, ← diff23, ranLift23 hf, midLift23 hg, z]
  simp only [mem_sdiff, mem_singleton_iff, and_imp]
  rfl




noncomputable def asUnit23 (x : ℝ) : U :=
  if h : x ∈ Icc (0 : ℝ) 1 then ⟨x,h⟩ else ⊥

theorem asUnitVal23 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (asUnit23 x).val = x := by
  simp [asUnit23, hx]

theorem asUnitId23 (x : U) : asUnit23 x.val = x := Subtype.ext (asUnitVal23 x.property)

theorem realize23 (hp : Prem g T K b c d) :
    ∃ (S : Op) (f : MapU) (G : GroupU), LinkF f g ∧ LinkT S T ∧ LinkG G K b c d := by
  obtain ⟨hm,_,ha,_,_,hc,_⟩ := hp
  have bounds (i : ℕ) (hi : i ∈ K) :
      b i ∈ Icc (0 : ℝ) 1 ∧ c i ∈ Icc (0 : ℝ) 1 ∧ d i ∈ Icc (0 : ℝ) 1 := by
    rcases ha.2.2 with ⟨_,u⟩|⟨_,v,_⟩
    · obtain ⟨h1,h2,h3⟩ := u i hi
      simp [h1,h2,h3]
    · obtain ⟨h1,h2,h3,h4,h5⟩ := v i hi
      exact ⟨⟨h1,h2.le.trans h3⟩,⟨h1.trans h4,h5.trans h3⟩,⟨h1.trans h2.le,h3⟩⟩
  let p : ℕ → Triple := fun i => (asUnit23 (b i),asUnit23 (c i),asUnit23 (d i))
  have ep (i : ℕ) (hi : i ∈ K) :
      b i = (p i).1.val ∧ c i = (p i).2.1.val ∧ d i = (p i).2.2.val := by
    obtain ⟨hb,hc',hd⟩ := bounds i hi
    exact ⟨(asUnitVal23 hb).symm,(asUnitVal23 hc').symm,(asUnitVal23 hd).symm⟩
  refine ⟨(fun x y => ⟨T x.val y.val,hc.1.1 _ x.property _ y.property⟩),
    (fun x => ⟨g x.val,hm x.property⟩),p '' K,fun _ => rfl,fun _ _ => rfl,
    p,?_,rfl,ep⟩
  intro i hi j hj he
  by_contra ne
  have cm (k : ℕ) (hk : k ∈ K) : c k ∈ Icc (b k) (d k) := by
    rcases ha.2.2 with ⟨_,u⟩|⟨_,v,_⟩
    · obtain ⟨h1,h2,h3⟩ := u k hk
      simp [h1,h2,h3]
    · exact (v k hk).2.2.2
  have e : c i = c j := by rw [(ep i hi).2.1, (ep j hj).2.1, he]
  exact disjoint_left.mp (ha.2.1 i hi j hj ne) (cm i hi) (e.symm ▸ cm j hj)


private theorem continuous23 (hs : LinkT S T) :
    Audit.A5546.Cont S ↔ ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  constructor
  · intro h
    rw [continuousOn_iff_continuous_domRestrict]
    let D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    let j : D → U × U := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
    have hj : Continuous j :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk (continuous_subtype_val.snd.subtype_mk _)
    unfold Audit.A5546.Cont at h
    exact (continuous_subtype_val.comp (h.comp hj)).congr (fun z => (hs (j z).1 (j z).2).symm)
  · intro h
    let i : U × U → ℝ × ℝ := fun p => (p.1.val,p.2.val)
    have hi : Continuous i :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have ht := h.comp_continuous hi (fun z => ⟨z.1.property,z.2.property⟩)
    have hv : Continuous (fun z : U × U => (S z.1 z.2).val) :=
      ht.congr (fun z => hs z.1 z.2)
    exact hv.subtype_mk (fun z => (S z.1 z.2).property)

theorem conormIff23 (hs : LinkT S T) : Conorm S ∧ Audit.A5546.Cont S ↔ conorm23 T := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨⟨?_,?_⟩,?_,?_,?_,(continuous23 hs).mp hc⟩
    · intro x hx y hy
      exact (hs ⟨x,hx⟩ ⟨y,hy⟩).symm ▸ (S ⟨x,hx⟩ ⟨y,hy⟩).property
    · intro x hx y hy z hz
      let a : U := ⟨x,hx⟩
      let b : U := ⟨y,hy⟩
      let w : U := ⟨z,hz⟩
      change T (T a.val b.val) w.val = T a.val (T b.val w.val)
      rw [hs a b, hs b w, hs, hs, h.assoc]
    · intro x hx
      exact (hs ⟨x,hx⟩ ⊥).trans (congrArg Subtype.val (h.iden ⟨x,hx⟩).2)
    · intro x hx y hy
      exact (hs ⟨x,hx⟩ ⟨y,hy⟩).trans
        ((congrArg Subtype.val (h.comm _ _)).trans (hs ⟨y,hy⟩ ⟨x,hx⟩).symm)
    · intro x hx y hy z hz hyz
      let a : U := ⟨x,hx⟩
      let b : U := ⟨y,hy⟩
      let w : U := ⟨z,hz⟩
      exact le_trans (hs a b).le (le_trans (show (S a b).val ≤ (S a w).val from h.mono le_rfl hyz)
        (hs a w).ge)
  · rintro ⟨⟨_,assoc⟩,idn,comm,mono,hc⟩
    have cm (a b : U) : S a b = S b a := Subtype.ext
      ((hs a b).symm.trans ((comm _ a.property _ b.property).trans (hs b a)))
    have mon (a b w : U) (h : b ≤ w) : S a b ≤ S a w := by
      change (S a b).val ≤ (S a w).val
      rw [← hs, ← hs]
      exact mono _ a.property b.property w.property h
    refine ⟨⟨?_,?_,cm,?_⟩,(continuous23 hs).mpr hc⟩
    · intro x y z w h k
      exact (mon x y w k).trans (by rw [cm x w, cm z w]; exact mon _ _ _ h)
    · intro x
      have h : S x ⊥ = x := Subtype.ext ((hs x ⊥).symm.trans (idn _ x.property))
      exact ⟨(cm _ _).trans h,h⟩
    · intro x y z
      apply Subtype.ext
      have ha := assoc _ x.property _ y.property _ z.property
      rw [hs x y, hs y z, hs, hs] at ha
      exact ha

theorem singleIff23 (hs : LinkT S T) (hf : LinkF f g) (hc : Conorm S) (ht : Audit.A5546.Cont S) :
    Single S f ↔ summand23 T g := by
  constructor
  · rintro ⟨a,b,k,m⟩
    refine ⟨a.val,b.val,a.property.1,k.lt,b.property.2,
      (hs a a).trans (congrArg Subtype.val k.lid),
      (hs b b).trans (congrArg Subtype.val k.rid),?_,?_⟩
    · intro x hx h
      let y : U := ⟨x,a.property.1.trans hx.1.le,hx.2.le.trans b.property.2⟩
      exact k.gap y hx.1 hx.2 (Subtype.ext ((hs y y).symm.trans h))
    · intro x hx
      let y : U := ⟨x,hx.1.le,hx.2.le⟩
      change g y.val ∈ _
      rw [hf]
      exact m y hx
  · rintro ⟨a,b,ha,hab,hb,ea,eb,gap,m⟩
    let x : U := ⟨a,ha,hab.le.trans hb⟩
    let y : U := ⟨b,ha.trans hab.le,hb⟩
    refine ⟨x,y,⟨hc,ht,hab,Subtype.ext ((hs x x).symm.trans ea),
      Subtype.ext ((hs y y).symm.trans eb),?_⟩,?_⟩
    · intro z hl hr e
      exact gap z.val ⟨hl,hr⟩ ((hs z z).trans (congrArg Subtype.val e))
    · intro z hz
      have h : g z.val ∈ Ioo a b := m hz
      rw [hf] at h
      exact h

theorem assocIff23 (hf : LinkF f g) (hg : LinkG G K b c d) :
    Associated (range f) G ↔ assoc23 (ranF g) K b c d := by
  classical
  obtain ⟨p, pinj, rfl, hp⟩ := hg
  have hr (x : U) : x.val ∈ ranF g ↔ x ∈ range f := by
    rw [ran23 hf]
    exact ⟨fun ⟨y,h⟩ => ⟨y,Subtype.ext h.symm⟩,
      fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h.symm⟩⟩
  have sub : ranF g ⊆ Icc 0 1 := by
    intro x hx
    obtain ⟨y,rfl⟩ := (ran23 hf x).mp hx
    exact (f y).property
  have full : ranF g = Icc 0 1 ↔ range f = univ := by
    constructor
    · intro h
      exact eq_univ_of_forall fun x => (hr x).mp (h.symm ▸ x.property)
    · intro h
      exact Subset.antisymm sub fun x hx => (hr ⟨x,hx⟩).mpr (h.symm ▸ mem_univ _)
  have win (i) (hi : i ∈ K) (x : U) :
      x.val ∈ Icc (b i) (d i) ↔ x ∈ window (p i) := by
    rw [(hp i hi).1, (hp i hi).2.2]
    rfl
  have inU (i) (hi : i ∈ K) (x) (hx : x ∈ Icc (b i) (d i)) : x ∈ Icc (0:ℝ) 1 := by
    rw [(hp i hi).1, (hp i hi).2.2] at hx
    exact ⟨(p i).1.property.1.trans hx.1,hx.2.trans (p i).2.2.property.2⟩
  have sep (h : (p '' K).PairwiseDisjoint window) :
      ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (Icc (b i) (d i)) (Icc (b j) (d j)) := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    let y : U := ⟨x,inU i hi x hx⟩
    exact Set.disjoint_left.mp (h (mem_image_of_mem p hi) (mem_image_of_mem p hj)
      (fun e => hn (pinj hi hj e))) ((win i hi y).mp hx) ((win j hj y).mp hy)
  constructor
  · rintro (⟨all,one⟩ | ⟨ne,h⟩)
    · have non : (p '' K).Nonempty := one.symm ▸ singleton_nonempty _
      refine ⟨non.of_image,sep ?_, Or.inl ⟨full.mpr all,?_⟩⟩
      · rw [one]
        exact Set.pairwise_singleton _ _
      · intro i hi
        have v : p i = (⊤,⊤,⊤) := mem_singleton_iff.mp (one ▸ mem_image_of_mem p hi)
        rw [(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2,v]
        exact ⟨rfl,rfl,rfl⟩
    · refine ⟨h.ne.of_image,sep h.sep,Or.inr ⟨mt full.mp ne,?_,?_⟩⟩
      · intro i hi
        obtain ⟨lt,eq⟩ := h.good _ (mem_image_of_mem p hi)
        have m : (p i).2.1 ∈ range f ∩ window (p i) := eq.symm ▸ mem_singleton _
        rw [(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2]
        exact ⟨(p i).1.property.1,lt,(p i).2.2.property.2,m.2⟩
      · ext x
        constructor
        · intro hx
          by_cases hw : x ∈ ⋃ i ∈ K, Icc (b i) (d i)
          · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hw
            let y : U := ⟨x,sub hx⟩
            have he : y = (p i).2.1 := mem_singleton_iff.mp
              ((h.good _ (mem_image_of_mem p hi)).2 ▸
                (show y ∈ range f ∩ window (p i) from ⟨(hr y).mp hx,(win i hi y).mp hx'⟩))
            exact Or.inl ⟨i,hi,(hp i hi).2.1.trans (congrArg Subtype.val he.symm)⟩
          · exact Or.inr ⟨sub hx,hw⟩
        · rintro (⟨i,hi,rfl⟩ | ⟨hx,hout⟩)
          · have m : (p i).2.1 ∈ range f ∩ window (p i) :=
              (h.good _ (mem_image_of_mem p hi)).2.symm ▸ mem_singleton _
            rw [(hp i hi).2.1]
            exact (hr _).mpr m.1
          · apply (hr ⟨x,hx⟩).mpr
            by_contra hn
            obtain ⟨_,⟨i,hi,rfl⟩,hw⟩ := h.covers _ hn
            exact hout (mem_iUnion₂.mpr ⟨i,hi,(win i hi ⟨x,hx⟩).mpr hw⟩)
  · rintro ⟨non,disj, (⟨all,one⟩ | ⟨ne,hb,eq⟩)⟩
    · refine Or.inl ⟨full.mp all,?_⟩
      have single (i) (hi : i ∈ K) : p i = (⊤,⊤,⊤) := by
        obtain ⟨a,b',c'⟩ := one i hi
        obtain ⟨u,v,w⟩ := hp i hi
        exact Prod.ext (Subtype.ext (u.symm.trans a))
          (Prod.ext (Subtype.ext (v.symm.trans b')) (Subtype.ext (w.symm.trans c')))
      apply Subset.antisymm
      · rintro _ ⟨i,hi,rfl⟩
        exact mem_singleton_iff.mpr (single i hi)
      · obtain ⟨i,hi⟩ := non
        exact singleton_subset_iff.mpr ⟨i,hi,single i hi⟩
    · refine Or.inr ⟨mt full.mpr ne,non.image p, (Set.to_countable K).image p,?_,?_,?_⟩
      · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hn
        exact Set.disjoint_left.mpr fun x hx hy =>
          Set.disjoint_left.mp (disj i hi j hj (fun e => hn (congrArg p e)))
            ((win i hi x).mpr hx) ((win j hj x).mpr hy)
      · rintro _ ⟨i,hi,rfl⟩
        have bd := hb i hi
        have lt := bd.2.1
        rw [(hp i hi).1,(hp i hi).2.2] at lt
        refine ⟨lt,?_⟩
        ext x
        rw [mem_inter_iff,← hr,← win i hi,eq,mem_singleton_iff]
        constructor
        · rintro ⟨(⟨j,hj,hx⟩ | ⟨_,hout⟩),hw⟩
          · have v : i = j := by
              by_contra hn
              exact Set.disjoint_left.mp (disj i hi j hj hn) hw (hx ▸ (hb j hj).2.2.2)
            subst j
            exact Subtype.ext (hx.symm.trans (hp i hi).2.1)
          · exact False.elim (hout (mem_iUnion₂.mpr ⟨i,hi,hw⟩))
        · rintro rfl
          rw [← (hp i hi).2.1]
          exact ⟨Or.inl ⟨i,hi,rfl⟩,bd.2.2.2⟩
      · intro y hy
        have hout : y.val ∉ ranF g := mt (hr y).mp hy
        rw [eq] at hout
        have hw : y.val ∈ ⋃ i ∈ K, Icc (b i) (d i) :=
          by_contra fun h => hout (Or.inr ⟨y.property,h⟩)
        obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hw
        exact ⟨p i,mem_image_of_mem p hi,(win i hi y).mp hx⟩

theorem origin23 (hf : LinkF f g) : rightF g = (origin f).val := by
  have he : (g '' Ioc 0 1).Nonempty := ⟨_, (⊤ : U).val, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hlow : ∀ t ∈ g '' Ioc 0 1, (origin f).val ≤ t := by
    rintro _ ⟨x,hx,rfl⟩
    let u : U := ⟨x,hx.1.le,hx.2⟩
    change _ ≤ g u.val
    rw [hf]
    exact show origin f ≤ f u from sInf_le (s := f '' Ioi ⊥) ⟨u,hx.1,rfl⟩
  have lower : (origin f).val ≤ rightF g := le_csInf he hlow
  have hle (u : U) (hu : ⊥ < u) : rightF g ≤ (f u).val := by
    rw [← hf]
    exact csInf_le ⟨_,hlow⟩ ⟨u.val,⟨hu,u.property.2⟩,rfl⟩
  let r : U := ⟨rightF g, (origin f).property.1.trans lower,
    (hle ⊤ bot_lt_top).trans (f ⊤).property.2⟩
  refine le_antisymm (show r ≤ origin f from ?_) lower
  apply le_sInf
  rintro _ ⟨u,hu,rfl⟩
  exact hle u hu

theorem pinv23 (hf : LinkF f g) (y : U) :
    sSup (insert 0 {z : ℝ | z ∈ Icc 0 1 ∧ g z < y.val}) = (pinv f y).val := by
  let A := insert 0 {z : ℝ | z ∈ Icc 0 1 ∧ g z < y.val}
  have h0 : (0 : ℝ) ∈ A := mem_insert _ _
  have hup : ∀ t ∈ A, t ≤ (pinv f y).val := by
    rintro t (rfl | ht)
    · exact (pinv f y).property.1
    let u : U := ⟨t,ht.1⟩
    have hx : g u.val < y.val := ht.2
    rw [hf] at hx
    exact show u ≤ pinv f y from le_sSup (s := {x | f x < y}) hx
  have upper : sSup A ≤ (pinv f y).val := csSup_le ⟨_,h0⟩ hup
  let r : U := ⟨sSup A, le_csSup ⟨_,hup⟩ h0, upper.trans (pinv f y).property.2⟩
  refine le_antisymm upper (show pinv f y ≤ r from ?_)
  apply sSup_le
  intro u hu
  have hm : u.val ∈ A := Or.inr ⟨u.property, by rw [hf]; exact hu⟩
  exact le_csSup ⟨_,hup⟩ hm

theorem tensorLink23 (hf : LinkF f g) (hs : LinkT S T) (x y : U) :
    tensor23 g T x.val y.val = (onRange S f x y).val := by
  unfold tensor23
  rw [hs, pinv23 hf, hf]
  rfl

theorem semiIff23 (hf : LinkF f g) (hs : LinkT S T) :
    Semi (onRange S f) (range f) ↔ semiF (ranF g) (tensor23 g T) := by
  constructor
  · intro h
    constructor
    · intro x hx y hy
      obtain ⟨a,rfl⟩ := (ran23 hf x).mp hx
      obtain ⟨b,rfl⟩ := (ran23 hf y).mp hy
      rw [tensorLink23 hf hs]
      exact (ran23 hf _).mpr ⟨pinv f (S (f a) (f b)),rfl⟩
    · intro x hx y hy z hz
      obtain ⟨a,rfl⟩ := (ran23 hf x).mp hx
      obtain ⟨b,rfl⟩ := (ran23 hf y).mp hy
      obtain ⟨c,rfl⟩ := (ran23 hf z).mp hz
      simp only [tensorLink23 hf hs]
      exact congrArg Subtype.val (h.2 _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩)
  · intro h
    refine ⟨fun x _ y _ => ⟨pinv f (S x y),rfl⟩, ?_⟩
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩
    have eq := h.2 _ ((ran23 hf _).mpr ⟨a,rfl⟩)
      _ ((ran23 hf _).mpr ⟨b,rfl⟩) _ ((ran23 hf _).mpr ⟨c,rfl⟩)
    simp only [tensorLink23 hf hs] at eq
    exact Subtype.ext eq

theorem enum23 (hf : LinkF f g) (hm : StrictMono f) (ha : Associated (range f) G) :
    ∃ (K : Set ℕ) (b c d : ℕ → ℝ), LinkG G K b c d ∧
      (0 < rightF g → 0 ∈ K ∧ b 0 = 0 ∧ c 0 = g 0 ∧ d 0 = rightF g) ∧
      (rightF g = 0 → 0 ∉ K) := by
  classical
  have cg : G.Countable := by
    rcases ha with ⟨_,rfl⟩ | ⟨_,h⟩
    · exact countable_singleton _
    · exact h.count
  obtain ⟨j,hj⟩ := Set.countable_iff_exists_injOn.mp cg
  let z := gapAt f ⊥
  let E := fun x : Triple => if 0 < rightF g ∧ x = z then 0 else j x + 1
  have hi : InjOn E G := by
    intro x hx y hy h
    unfold E at h
    by_cases h1 : 0 < rightF g ∧ x = z
    · by_cases h2 : 0 < rightF g ∧ y = z
      · exact h1.2.trans h2.2.symm
      · rw [ite_eq_left h1,ite_eq_right h2] at h
        exact False.elim (Nat.succ_ne_zero _ h.symm)
    · by_cases h2 : 0 < rightF g ∧ y = z
      · rw [ite_eq_right h1,ite_eq_left h2] at h
        exact False.elim (Nat.succ_ne_zero _ h)
      · rw [ite_eq_right h1,ite_eq_right h2] at h
        exact hj hx hy (Nat.add_right_cancel h)
  let p := Function.invFunOn E G
  have hp : ∀ x ∈ G, p (E x) = x := fun _ hx => hi.leftInvOn_invFunOn hx
  refine ⟨E '' G,fun i => (p i).1.val,fun i => (p i).2.1.val,fun i => (p i).2.2.val,
    ⟨p,?_,?_,fun _ _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [hp x hx,hp y hy] at eq
    exact congrArg E eq
  · ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [hp y hy]
    · intro hx
      exact ⟨E x,⟨x,hx,rfl⟩,hp x hx⟩
  · intro h
    have hl : low f ⊥ = ⊥ := by simp [low]
    have ho := origin23 hf
    have hz : z ∈ G := Associated.recovers hm ha (by rw [hl]; rw [ho] at h; exact h)
    have ez : E z = 0 := by simp [E,h]
    have pz : p 0 = z := ez ▸ hp z hz
    refine ⟨⟨z,hz,ez⟩,?_,?_,?_⟩
    · simp only [pz]
      exact congrArg Subtype.val hl
    · simp only [pz]
      exact (hf ⊥).symm
    · simp only [pz]
      exact ho.symm
  · rintro h ⟨x,_,hx⟩
    simp [E,h] at hx

theorem normOrigin23 (hf : LinkF f g) (hs : LinkT S T) :
    IdOrigin S f ↔ T (rightF g) (rightF g) = rightF g := by
  rw [origin23 hf, hs]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem toMain23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d)
    (hp : Prem g T K b c d) : Main3 S f G := by
  obtain ⟨_,hm,ha,_,_,hc,hi,ho,hse⟩ := hp
  obtain ⟨sc,st⟩ := (conormIff23 hs).mpr hc
  refine ⟨(assocIff23 hf hg).mpr ha, sc, st, ?_, (normOrigin23 hf hs).mpr hi,
    (singleIff23 hs hf sc st).mpr ho,(semiIff23 hf hs).mpr hse⟩
  intro x y hxy
  have h := hm x.property y.property hxy
  rw [hf,hf] at h
  exact h

theorem fromMain23 (ha : Main3 S f G) :
    ∃ (g : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (b c d : ℕ → ℝ),
    LinkF f g ∧ LinkT S T ∧ LinkG G K b c d ∧ Prem g T K b c d := by
  let g := fun x => (f (asUnit23 x)).val
  let T := fun x y => (S (asUnit23 x) (asUnit23 y)).val
  have hf : LinkF f g := by intro x; simp only [g, asUnitId23]
  have hs : LinkT S T := by intro x y; simp only [T, asUnitId23]
  obtain ⟨hG,hc,ht,hm,hi,ho,hse⟩ := ha
  obtain ⟨K,b,c,d,hg,hz,hp⟩ := enum23 hf hm hG
  refine ⟨g,T,K,b,c,d,hf,hs,hg,fun x _ => (f (asUnit23 x)).property,?_,
    (assocIff23 hf hg).mp hG,hz,hp,(conormIff23 hs).mp ⟨hc,ht⟩,
    (normOrigin23 hf hs).mp hi,(singleIff23 hs hf hc ht).mp ho,
    (semiIff23 hf hs).mp hse⟩
  intro x hx y hy hxy
  apply hm
  change (asUnit23 x).val < (asUnit23 y).val
  rwa [asUnitVal23 hx,asUnitVal23 hy]

theorem lower23 (hf : LinkF f g) (hg : LinkG G K b c d) (hm : StrictMono f)
    (ha : Associated (range f) G) (hp : Prem g T K b c d) (y : ℝ) :
    y ∈ lowerPieces23 K b c ↔ ∃ z ∈ initial f G, y = z.val := by
  obtain ⟨p,_,im,vals⟩ := hg
  have pi (i : ℕ) (hi : i ∈ K) : p i ∈ G := im ▸ mem_image_of_mem p hi
  have h0 : g 0 = (f ⊥).val := hf ⊥
  have mark (i : ℕ) (hi : i ∈ K) : (p i).2.1 = f ⊥ ↔ i = 0 := by
    constructor
    · intro eq
      have pos : 0 < rightF g := by
        rw [origin23 hf]
        have ep := Associated.endpoints hm ha (pi i hi) eq.symm
        rcases ha with ⟨_,h⟩ | ⟨_,h⟩
        · have a := pi i hi
          rw [h, mem_singleton_iff] at a
          rw [a] at eq
          exact False.elim ((hm (show (⊥:U) < ⊤ from bot_lt_top)).not_ge
            (show f ⊤ ≤ f ⊥ from le_top.trans_eq eq))
        · have e : ⊥ < (p i).2.2 := bot_le.trans_lt (h.good _ (pi i hi)).1
          rw [ep.2] at e
          exact e
      obtain ⟨hk,hb,_,hd⟩ := hp.2.2.2.1 pos
      by_contra ne
      have hmem : c i ∈ Icc (b i) (d i) := by
        rw [(vals i hi).1, (vals i hi).2.1, (vals i hi).2.2]
        exact (ha.at (pi i hi)).2
      apply Set.disjoint_left.mp (hp.2.2.1.2.1 i hi 0 hk ne) hmem
      rw [hb, hd, origin23 hf, (vals i hi).2.1, eq]
      exact ⟨(f ⊥).property.1, le_high hm ⊥⟩
    · rintro rfl
      have pos : 0 < rightF g := lt_of_le_of_ne
        (by rw [origin23 hf]; exact (origin f).property.1)
        (fun he => hp.2.2.2.2.1 he.symm hi)
      exact Subtype.ext ((vals 0 hi).2.1.symm.trans ((hp.2.2.2.1 pos).2.2.1.trans h0))
  constructor
  · rintro ⟨i,hi,ne,hb,hc⟩
    rw [(vals i hi).1] at hb
    rw [(vals i hi).2.1] at hc
    exact ⟨⟨y,(p i).1.property.1.trans hb,hc.trans (p i).2.1.property.2⟩,
      ⟨p i,pi i hi,mt (mark i hi).mp ne,hb,hc⟩, rfl⟩
  · rintro ⟨z,⟨w,hw,ne,hb,hc⟩,rfl⟩
    rw [← im] at hw
    obtain ⟨i,hi,rfl⟩ := hw
    refine ⟨i,hi,mt (mark i hi).mpr ne,?_,?_⟩
    · rw [(vals i hi).1]; exact hb
    · rw [(vals i hi).2.1]; exact hc

theorem lowerLift23 (hf : LinkF f g) (hg : LinkG G K b c d)
    (ha : Main3 S f G) (hp : Prem g T K b c d) :
    lowerPieces23 K b c = lift23 (initial f G) := by
  ext y
  rw [lower23 hf hg ha.2.2.2.1 ha.1 hp]
  exact ⟨fun ⟨z,h,e⟩ => ⟨z,h,e.symm⟩, fun ⟨z,h,e⟩ => ⟨z,h,e.symm⟩⟩

theorem dTwo23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d)
    (ha : Main3 S f G) (hp : Prem g T K b c d) :
    Audit.A5546.D2 S f G ↔ Audit.A5546s3.D2 g T K b c d := by
  unfold Audit.A5546.D2 Audit.A5546s3.D2
  rw [exclude23 hs, ← skip23, ← diff23, ranLift23 hf, midLift23 hg, lowerLift23 hf hg ha hp]
  simp only [mem_sdiff, mem_singleton_iff, and_imp]
  rfl

private theorem nonzero03 (hf : LinkF f g) (hm : StrictMono f)
    (ha : Associated (range f) G) (hp : Prem g T K b c d) (p : ℕ → Triple)
    (im : p '' K = G)
    (vals : ∀ i ∈ K, b i = (p i).1.val ∧ c i = (p i).2.1.val ∧ d i = (p i).2.2.val) :
    ∀ i ∈ K, (p i).2.1 = f ⊥ ↔ i = 0 := by
  have pi (i : ℕ) (hi : i ∈ K) : p i ∈ G := im ▸ mem_image_of_mem p hi
  have h0 : g 0 = (f ⊥).val := hf ⊥
  have mark (i : ℕ) (hi : i ∈ K) : (p i).2.1 = f ⊥ ↔ i = 0 := by
    constructor
    · intro eq
      have pos : 0 < rightF g := by
        rw [origin23 hf]
        have ep := Associated.endpoints hm ha (pi i hi) eq.symm
        rcases ha with ⟨_,h⟩ | ⟨_,h⟩
        · have a := pi i hi
          rw [h, mem_singleton_iff] at a
          rw [a] at eq
          exact False.elim ((hm (show (⊥:U) < ⊤ from bot_lt_top)).not_ge
            (show f ⊤ ≤ f ⊥ from le_top.trans_eq eq))
        · have e : ⊥ < (p i).2.2 := bot_le.trans_lt (h.good _ (pi i hi)).1
          rw [ep.2] at e
          exact e
      obtain ⟨hk,hb,_,hd⟩ := hp.2.2.2.1 pos
      by_contra ne
      have hmem : c i ∈ Icc (b i) (d i) := by
        rw [(vals i hi).1, (vals i hi).2.1, (vals i hi).2.2]
        exact (ha.at (pi i hi)).2
      apply Set.disjoint_left.mp (hp.2.2.1.2.1 i hi 0 hk ne) hmem
      rw [hb, hd, origin23 hf, (vals i hi).2.1, eq]
      exact ⟨(f ⊥).property.1, le_high hm ⊥⟩
    · rintro rfl
      have pos : 0 < rightF g := lt_of_le_of_ne
        (by rw [origin23 hf]; exact (origin f).property.1)
        (fun he => hp.2.2.2.2.1 he.symm hi)
      exact Subtype.ext ((vals 0 hi).2.1.symm.trans ((hp.2.2.2.1 pos).2.2.1.trans h0))
  exact mark

theorem dZero23 (hf : LinkF f g) (_hs : LinkT S T) (hg : LinkG G K b c d)
    (ha : Main3 S f G) (hp : Prem g T K b c d) :
    Audit.A5546.D0 f G ↔ Audit.A5546s3.D0 g T K b c d := by
  obtain ⟨p,_,im,vals⟩ := hg
  have mark := nonzero03 hf ha.2.2.2.1 ha.1 hp p im vals
  constructor
  · intro H i hi ne hd
    rw [(vals i hi).2.2] at hd
    rw [(vals i hi).2.1,(vals i hi).2.2]
    exact H _ (im ▸ mem_image_of_mem p hi : p i ∈ G) (mt (mark i hi).mp ne) hd
  · intro H w hw ne hd
    rw [← im] at hw
    obtain ⟨i,hi,rfl⟩ := hw
    have e := H i hi (mt (mark i hi).mpr ne)
    rw [(vals i hi).2.1, (vals i hi).2.2] at e
    exact e hd

theorem dThree23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d)
    (ha : Main3 S f G) (hp : Prem g T K b c d) :
    Audit.A5546.D3 S f G ↔ Audit.A5546s3.D3 g T K b c d := by
  unfold Audit.A5546s3.D3
  rw [ranLift23 hf, midLift23 hg, diff23]
  obtain ⟨p,_,im,vals⟩ := hg
  have mark := nonzero03 hf ha.2.2.2.1 ha.1 hp p im vals
  constructor
  · rintro H _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i hi ne hd
    rw [(vals i hi).2.2] at hd
    rw [hs, (vals i hi).2.2]
    exact fun e => H x hx y hy _ (im ▸ mem_image_of_mem p hi : p i ∈ G)
      (mt (mark i hi).mp ne) hd (Subtype.ext e)
  · intro H x hx y hy w hw ne hd
    rw [← im] at hw
    obtain ⟨i,hi,rfl⟩ := hw
    have e := H _ (mem23.mpr hx) _ (mem23.mpr hy) i hi (mt (mark i hi).mpr ne)
    rw [hs, (vals i hi).2.2] at e
    exact fun h => e hd (congrArg Subtype.val h)

theorem dFour23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d)
    (_ha : Main3 S f G) (_hp : Prem g T K b c d) :
    Audit.A5546.D4 S f G ↔ Audit.A5546s3.D4 g T K b c d := by
  unfold Audit.A5546.D4 Audit.A5546s3.D4
  rw [midLift23 hg]
  constructor
  · intro h
    constructor
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [tensorLink23 hf hs, mem23]
      exact h.1 a ha b hb
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
      simp only [tensorLink23 hf hs]
      exact congrArg Subtype.val (h.2 a ha b hb c hc)
  · intro h
    constructor
    · intro a ha b hb
      have H := h.1 _ (mem23.mpr ha) _ (mem23.mpr hb)
      rwa [tensorLink23 hf hs, mem23] at H
    · intro a ha b hb c hc
      have H := h.2 _ (mem23.mpr ha) _ (mem23.mpr hb) _ (mem23.mpr hc)
      simp only [tensorLink23 hf hs] at H
      exact Subtype.ext H

theorem dFive23 (hf : LinkF f g) (hs : LinkT S T) (hg : LinkG G K b c d)
    (ha : Main3 S f G) (hp : Prem g T K b c d) :
    Audit.A5546.D5 S f G ↔ Audit.A5546s3.D5 g T K b c d := by
  have hu (A B : Set U) : lift23 (A ∪ B) = lift23 A ∪ lift23 B := image_union (fun x : U => x.val) A B
  unfold Audit.A5546.D5 Audit.A5546s3.D5
  rw [exclude23 hs, hu, ← skip23, ← diff23, ranLift23 hf, midLift23 hg, lowerLift23 hf hg ha hp]
  rfl


theorem solution : Audit.A5546.claim_3 ↔ Audit.A5546s3.claim_1 := by
  constructor
  · intro H g T K b c d hp
    obtain ⟨S,f,G,hf,hs,hg⟩ := realize23 hp
    have ha := toMain23 hf hs hg hp
    have out := H S f G ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
      ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2
    exact ⟨(dZero23 hf hs hg ha hp).mp out.1,(dOne23 hf hs hg).mp out.2.1,
      (dTwo23 hf hs hg ha hp).mp out.2.2.1.1,(dThree23 hf hs hg ha hp).mp out.2.2.1.2.1,
      (dFour23 hf hs hg ha hp).mp out.2.2.1.2.2,(dFive23 hf hs hg ha hp).mp out.2.2.2⟩
  · intro H S f G a hc ht hm hi ho he
    have ha : Main3 S f G := ⟨a,hc,ht,hm,hi,ho,he⟩
    obtain ⟨g,T,K,b,c,d,hf,hs,hg,hp⟩ := fromMain23 ha
    have out := H g T K b c d hp
    exact ⟨(dZero23 hf hs hg ha hp).mpr out.1,(dOne23 hf hs hg).mpr out.2.1,
      ⟨(dTwo23 hf hs hg ha hp).mpr out.2.2.1,(dThree23 hf hs hg ha hp).mpr out.2.2.2.1,
      (dFour23 hf hs hg ha hp).mpr out.2.2.2.2.1⟩,(dFive23 hf hs hg ha hp).mpr out.2.2.2.2.2⟩

end Sub.S9392
