import Mathlib
import Audit.A3386

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8084

open Audit.A3386

universe v
variable {S X Y Z : Type v} [Ring S]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]

theorem maximalPointwise (P : X → Prop) (N : Submodule S X) (hN : ∀ x ∈ N, P x) :
    ∃ W : Submodule S X, N ≤ W ∧ Maximal (fun U : Submodule S X => ∀ x ∈ U, P x) W := by
  let D := {U : Submodule S X | ∀ x ∈ U, P x}
  have hh (c : Set (Submodule S X)) (hc : c ⊆ D) (ht : IsChain (· ≤ ·) c)
      (u : Submodule S X) (hu : u ∈ c) : ∃ U ∈ D, ∀ Q ∈ c, Q ≤ U := by
    have : Nonempty c := ⟨⟨u,hu⟩⟩
    refine ⟨⨆ Q : c, Q.val,?_,fun Q hQ => le_iSup (fun y : c => y.val) ⟨Q,hQ⟩⟩
    intro x hx
    obtain ⟨Q,hq⟩ := (Submodule.mem_iSup_of_directed (fun L : c => L.val)
      ht.directedOn.directed_val).mp hx
    exact hc Q.property x hq
  exact zorn_le_nonempty₀ D hh N hN

theorem maxDisjoint (N : Submodule S X) :
    ∃ W, Maximal (fun U : Submodule S X => Disjoint U N) W := by
  obtain ⟨W,_,hw⟩ := maximalPointwise (S:=S) (fun x => x ∈ N → x = 0) ⊥ (by simp)
  exact ⟨W,Submodule.disjoint_def.mpr hw.1,fun _ h => hw.2 (Submodule.disjoint_def.mp h)⟩

-- Adjoin a maximal disjoint summand to get an essential submodule.
theorem enlargeEssential (N : Submodule S X) :
    ∃ W : Submodule S X, Disjoint W N ∧ EssSub S X (W ⊔ N) := by
  obtain ⟨W,hW⟩ := maxDisjoint N
  refine ⟨W,hW.1,?_⟩
  intro K hk hbad
  have hdis : Disjoint (W ⊔ K) N := by
    apply Submodule.disjoint_def.mpr
    intro x hx hN
    obtain ⟨w,hw,k,hk',rfl⟩ := Submodule.mem_sup.mp hx
    have he : k ∈ (W ⊔ N) ⊓ K :=
      ⟨Submodule.mem_sup.mpr ⟨-w,W.neg_mem hw,w+k,hN,by abel⟩,hk'⟩
    rw [hbad,Submodule.mem_bot] at he
    rw [he,add_zero] at hN ⊢
    exact Submodule.disjoint_def.mp hW.1 _ hw hN
  have hkW : K ≤ W := (le_sup_right : K ≤ W ⊔ K).trans (hW.2 hdis le_sup_left)
  apply hk
  rw [Submodule.eq_bot_iff]
  intro k h
  have he : k ∈ (W ⊔ N) ⊓ K := ⟨(le_sup_left : W ≤ W ⊔ N) (hkW h),h⟩
  rwa [hbad,Submodule.mem_bot] at he

theorem injOnEssential {N : Submodule S X} (he : EssSub S X N) (f : X →ₗ[S] Y)
    (h : ∀ x ∈ N, f x = 0 → x = 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  apply he _ hne
  rw [Submodule.eq_bot_iff]
  exact fun x hx => h x hx.1 hx.2

theorem autoOnEssential [Module.Injective S X] (j : Y →ₗ[S] X) (hi : Function.Injective j)
    (he : EssSub S X j.range) (f : X →ₗ[S] X) (a : Y ≃ₗ[S] Y)
    (hf : ∀ x, f (j x) = j (a x)) : Function.Bijective f := by
  have hj : Function.Injective f := by
    apply injOnEssential he
    rintro _ ⟨x,rfl⟩ hx
    rw [hf,← map_zero j] at hx
    have h : x = 0 := a.injective ((hi hx).trans (map_zero a).symm)
    rw [h,map_zero]
  obtain ⟨g,hg⟩ := Module.Injective.out f hj (LinearMap.id : X →ₗ[S] X)
  have hgi : Function.Injective g := by
    apply injOnEssential he
    rintro _ ⟨y,rfl⟩ hy
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [← hf,hg,LinearMap.id_apply] at hy
    rw [← hf,hy,map_zero]
  exact ⟨hj,fun x => ⟨g x,hgi (hg _)⟩⟩

variable {P : Type v} [AddCommGroup P] [Module S P]

theorem essentialIff (N : Submodule S X) : EssSub S X N ↔
    ∀ x : X, x ≠ 0 → ∃ r : S, r • x ∈ N ∧ r • x ≠ 0 := by
  constructor
  · intro h x hx
    obtain ⟨y,⟨hy,hy'⟩,hn⟩ := Submodule.ne_bot_iff _ |>.mp
      (h (Submodule.span S {x}) (mt Submodule.span_singleton_eq_bot.mp hx))
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy'
    exact ⟨r,hy,hn⟩
  · intro h K hk
    obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp hk
    obtain ⟨r,hr,hr'⟩ := h x hn
    exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨hr,K.smul_mem r hx⟩,hr'⟩

theorem extendBySum [Module.Injective S X] (L W : Submodule S X) (h : Disjoint L W)
    (f g : X →ₗ[S] X) : ∃ F : X →ₗ[S] X, (∀ x ∈ L, F x = f x) ∧ ∀ x ∈ W, F x = g x := by
  have hi : Function.Injective (L.subtype.coprod W.subtype) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨x,y⟩ he
    change x.val + y.val = 0 at he
    have hx : x.val = 0 := Submodule.disjoint_def.mp h _ x.property
      (by rw [eq_neg_of_add_eq_zero_left he]; exact W.neg_mem y.property)
    rw [hx,zero_add] at he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext he)
  obtain ⟨F,hF⟩ := Module.Injective.out _ hi ((f.comp L.subtype).coprod (g.comp W.subtype))
  refine ⟨F,?_,?_⟩
  · intro x hx
    simpa using hF (⟨x,hx⟩,0)
  · intro y hy
    simpa using hF (0,⟨y,hy⟩)

theorem injectiveEmbedding (S X : Type v) [Ring S] [AddCommGroup X] [Module S X] :
    ∃ (Y : Type v) (_ : AddCommGroup Y) (_ : Module S Y) (i : X →ₗ[S] Y),
      Function.Injective i ∧ Module.Injective S Y := by
  let A := ModuleCat.of S X
  let J := CategoryTheory.Injective.under A
  let j := CategoryTheory.Injective.ι A
  have hi := (ModuleCat.mono_iff_injective j).mp (by infer_instance)
  have hj : Module.Injective S J :=
    Module.injective_module_of_injective_object S J
      (inj:=show CategoryTheory.Injective J by unfold J; infer_instance)
  exact ⟨J,inferInstance,inferInstance,ModuleCat.Hom.hom j,hi,hj⟩

-- A maximal essential extension inside an injective module is a retract.
theorem essentialRetract [Module.Injective S X] (N : Submodule S X) :
    ∃ W : Submodule S X, N ≤ W ∧ Module.Injective S W ∧
      ∀ x ∈ W, x ≠ 0 → ∃ a : S, a • x ∈ N ∧ a • x ≠ 0 := by
  let P (x : X) := x ≠ 0 → ∃ a : S, a • x ∈ N ∧ a • x ≠ 0
  obtain ⟨W,hw,hmax⟩ := maximalPointwise P N
    (fun x hx hn => ⟨1,by rw [one_smul]; exact hx,by rw [one_smul]; exact hn⟩)
  obtain ⟨L,hL⟩ := maxDisjoint W
  obtain ⟨F,hF,h₀⟩ := extendBySum W L hL.1.symm LinearMap.id 0
  have ht : W ≤ F.range := fun x hx => ⟨x,hF x hx⟩
  have hf : F.range ≤ W := by
    apply hmax.2 _ ht
    rintro _ ⟨x,rfl⟩ hn
    have hx : x ∉ L := fun hx => hn (h₀ x hx)
    have hd : ¬ Disjoint (L ⊔ Submodule.span S {x}) W := by
      intro hd
      exact hx ((hL.2 hd le_sup_left) (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton x))))
    rw [disjoint_iff] at hd
    obtain ⟨y,⟨hy,hyw⟩,hne⟩ := (Submodule.ne_bot_iff _).mp hd
    obtain ⟨z,hz,v,hv,he⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have ha := congrArg F he
    rw [map_add,h₀ z hz,LinearMap.zero_apply,zero_add,map_smul,hF y hyw,
      LinearMap.id_apply] at ha
    obtain ⟨b,hb,hb'⟩ := hmax.1 y hyw hne
    exact ⟨b*a,by rw [mul_smul,ha]; exact hb,by rw [mul_smul,ha]; exact hb'⟩
  refine ⟨W,hw,?_,hmax.1⟩
  constructor
  intro U V _ _ _ _ i hi g
  obtain ⟨G,hG⟩ := Module.Injective.out i hi (W.subtype.comp g)
  refine ⟨(F.comp G).codRestrict W (fun x => hf ⟨G x,rfl⟩),?_⟩
  intro x
  apply Subtype.ext
  change F (G (i x)) = (g x).val
  rw [hG]
  exact hF _ (g x).property

theorem getHull (S X : Type v) [Ring S] [AddCommGroup X] [Module S X] :
    ∃ (Y : Type v) (_ : AddCommGroup Y) (_ : Module S Y) (i : X →ₗ[S] Y), IsInjHull S X Y i := by
  obtain ⟨Y,_,_,i,hi,hY⟩ := injectiveEmbedding S X
  obtain ⟨W,hw,hW,he⟩ := essentialRetract i.range
  let j := i.codRestrict W (fun x => hw ⟨x,rfl⟩)
  refine ⟨W,inferInstance,inferInstance,j,fun x y h => hi (congrArg Subtype.val h),hW,?_⟩
  apply (essentialIff _).mpr
  intro x hx
  obtain ⟨a,⟨z,hz⟩,hn⟩ := he x.val x.property (fun h => hx (Subtype.ext h))
  exact ⟨a,⟨z,Subtype.ext hz⟩,fun h => hn (congrArg Subtype.val h)⟩


-- Choose a maximal pair of disjoint isomorphic submodules. Enlarge
-- them to injective modules in parallel, keeping both copies disjoint.
def separatedPair (H : Submodule S (X × X)) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x.1 + y.2 = 0 → x = 0 ∧ y = 0

theorem maximalPair (S X : Type v) [Ring S] [AddCommGroup X] [Module S X] :
    ∃ H : Submodule S (X × X), Maximal separatedPair H := by
  let D := {L : Submodule S (X × X) | separatedPair L}
  have hh (c : Set (Submodule S (X × X))) (hc : c ⊆ D) (ht : IsChain (· ≤ ·) c)
      (u : Submodule S (X × X)) (hu : u ∈ c) : ∃ P ∈ D, ∀ Q ∈ c, Q ≤ P := by
    have : Nonempty c := ⟨⟨u,hu⟩⟩
    refine ⟨⨆ Q : c, Q.val,?_,fun Q hQ => le_iSup (fun z : c => z.val) ⟨Q,hQ⟩⟩
    intro x hx y hy hxy
    obtain ⟨A,ha⟩ := (Submodule.mem_iSup_of_directed (fun Q : c => Q.val)
      ht.directedOn.directed_val).mp hx
    obtain ⟨B,hb⟩ := (Submodule.mem_iSup_of_directed (fun Q : c => Q.val)
      ht.directedOn.directed_val).mp hy
    obtain ⟨C,ha',hb'⟩ := ht.directedOn.directed_val A B
    exact hc C.property _ (ha' ha) _ (hb' hb) hxy
  obtain ⟨H,_,h⟩ := zorn_le_nonempty₀ D hh ⊥ (by simp [D,separatedPair])
  exact ⟨H,h⟩

theorem essentialPair {i : Y →ₗ[S] X} (h : EssSub S X i.range) :
    EssSub S (X × X) (i.prodMap i).range := by
  apply (essentialIff _).mpr
  rintro ⟨x,y⟩ hx
  rw [LinearMap.range_prodMap]
  by_cases hz : x = 0
  · have hy : y ≠ 0 := by rintro rfl; exact hx (Prod.ext hz rfl)
    obtain ⟨a,ha,hn⟩ := (essentialIff _).mp h y hy
    exact ⟨a,⟨by change a • x ∈ i.range; simp [hz],ha⟩,fun e => hn (congrArg Prod.snd e)⟩
  obtain ⟨a,ha,hn⟩ := (essentialIff _).mp h x hz
  by_cases hy : a • y = 0
  · exact ⟨a,⟨ha,by change a • y ∈ i.range; simp [hy]⟩,fun e => hn (congrArg Prod.fst e)⟩
  obtain ⟨b,hb,hn'⟩ := (essentialIff _).mp h (a • y) hy
  refine ⟨b*a,?_,?_⟩
  · rw [mul_smul]
    exact ⟨i.range.smul_mem _ ha,hb⟩
  · rw [mul_smul]
    exact fun e => hn' (congrArg Prod.snd e)

def firstAxis (H : Submodule S (X × X)) := (LinearMap.fst S X X).comp H.subtype
def secondAxis (H : Submodule S (X × X)) := (LinearMap.snd S X X).comp H.subtype

theorem enlargePair [Module.Injective S X] {H : Submodule S (X × X)}
    (h : separatedPair H) (i : H →ₗ[S] Y) (hi : IsInjHull S H Y i) :
    ∃ (j : (Y × Y) →ₗ[S] X) (q : X →ₗ[S] (Y × Y)), (∀ x, q (j x) = x) ∧
      ∀ x ∈ H, ∀ y ∈ H, q (x.1+y.2) = 0 → x = 0 ∧ y = 0 := by
  let _ := hi.2.1
  let f := (firstAxis H).coprod (secondAxis H)
  have hi' : Function.Injective (i.prodMap i) := by
    intro x y he
    exact Prod.ext (hi.1 (congrArg Prod.fst he)) (hi.1 (congrArg Prod.snd he))
  obtain ⟨j,hj⟩ := Module.Injective.out _ hi' f
  have hj' : Function.Injective j := by
    apply injOnEssential (essentialPair hi.2.2)
    rintro _ ⟨⟨x,y⟩,rfl⟩ hz
    rw [hj] at hz
    obtain ⟨hx,hy⟩ := h _ x.property _ y.property hz
    have he : (x,y) = (0:H × H) := Prod.ext (Subtype.ext hx) (Subtype.ext hy)
    rw [he,map_zero]
  obtain ⟨q₁,h₁⟩ := Module.Injective.out j hj' (LinearMap.fst S Y Y)
  obtain ⟨q₂,h₂⟩ := Module.Injective.out j hj' (LinearMap.snd S Y Y)
  let q := q₁.prod q₂
  have hq (z) : q (j z) = z := Prod.ext (h₁ _) (h₂ _)
  refine ⟨j,q,hq,?_⟩
  intro x hx y hy hz
  let z : H × H := (⟨x,hx⟩,⟨y,hy⟩)
  have he : j ((i.prodMap i) z) = x.1+y.2 := hj z
  rw [← he,hq] at hz
  exact h _ hx _ hy (he.symm.trans (by rw [hz,map_zero]))

theorem residualStructure [Module.Injective S X] (j : (Y × Y) →ₗ[S] X)
    (q : X →ₗ[S] (Y × Y)) (hq : ∀ y, q (j y) = y) :
    ∃ t : X →ₗ[S] q.ker, (∀ x : q.ker, t x.val = x) ∧
      (∀ x, (t x).val + j (q x) = x) ∧ Module.Injective S q.ker := by
  let t := ((LinearMap.id : X →ₗ[S] X) - j.comp q).codRestrict q.ker (fun x => by
    change q (x-j (q x)) = 0
    rw [map_sub,hq,sub_self])
  have ht (x : q.ker) : t x.val = x := by
    apply Subtype.ext
    change x.val - j (q x.val) = x.val
    rw [show q x.val = 0 from x.property,map_zero,sub_zero]
  refine ⟨t,ht,fun x => sub_add_cancel _ _,?_⟩
  constructor
  intro A B _ _ _ _ f hf g
  obtain ⟨G,hG⟩ := Module.Injective.out f hf (q.ker.subtype.comp g)
  exact ⟨t.comp G,fun x => by rw [LinearMap.comp_apply,hG]; exact ht _⟩

-- A meets every nonzero submodule of B.
def meets (A B : Submodule S X) : Prop :=
  ∀ x ∈ B, x ≠ 0 → ∃ a : S, a • x ∈ A ∧ a • x ≠ 0

theorem meets.ofLe {A B : Submodule S X} (h : B ≤ A) : meets A B :=
  fun x hx hn => ⟨1,by rw [one_smul]; exact h hx,by rw [one_smul]; exact hn⟩

theorem meets.trans {A B C : Submodule S X} (h : meets A B) (k : meets B C) : meets A C := by
  intro x hx hn
  obtain ⟨a,ha,ha'⟩ := k _ hx hn
  obtain ⟨b,hb,hb'⟩ := h _ ha ha'
  exact ⟨b*a,by rw [mul_smul]; exact hb,by rw [mul_smul]; exact hb'⟩

theorem meets.sup {A B C : Submodule S X} (h : meets A B) (k : meets A C)
    (hd : Disjoint B C) : meets A (B ⊔ C) := by
  intro x hx hn
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  by_cases h₀ : y = 0
  · rw [h₀,zero_add] at hn ⊢
    exact k _ hz hn
  obtain ⟨a,ha,ha'⟩ := h _ hy h₀
  by_cases hz' : a • z = 0
  · exact ⟨a,by rw [smul_add,hz',add_zero]; exact ha,by rw [smul_add,hz',add_zero]; exact ha'⟩
  obtain ⟨b,hb,hb'⟩ := k _ (C.smul_mem _ hz) hz'
  refine ⟨b*a,?_,?_⟩
  · rw [mul_smul,smul_add,smul_add]
    exact A.add_mem (A.smul_mem _ ha) hb
  · rw [mul_smul,smul_add,smul_add]
    intro he
    exact hb' (Submodule.disjoint_def.mp hd _
      (by rw [eq_neg_of_add_eq_zero_right he]; exact B.neg_mem (B.smul_mem _ (B.smul_mem _ hy)))
      (C.smul_mem _ (C.smul_mem _ hz)))

theorem meets.disjoint {A B C : Submodule S X} (h : meets A B) (hd : Disjoint A C) :
    Disjoint B C := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra hn
  obtain ⟨a,ha,h₀⟩ := h _ hx hn
  exact h₀ (Submodule.disjoint_def.mp hd _ ha (C.smul_mem _ hy))

def invariantSub (N : Submodule S X) :=
  ∀ a : X ≃ₗ[S] X, ∀ x ∈ N, a x ∈ N

def rigidMod (S X : Type v) [Ring S] [AddCommGroup X] [Module S X] :=
  ∀ (L : Submodule S X) (f : X →ₗ[S] X), Disjoint L (L.map f) →
    (∀ x ∈ L, f x = 0 → x = 0) → L = ⊥

theorem rigidRemainder {H : Submodule S (X × X)} (h : Maximal separatedPair H)
    {q : X →ₗ[S] (Y × Y)}
    (he : ∀ x ∈ H, ∀ y ∈ H, q (x.1+y.2) = 0 → x = 0 ∧ y = 0) :
    rigidMod S q.ker := by
  intro N f hd hi
  let u := q.ker.subtype.comp N.subtype
  let v := q.ker.subtype.comp (f.comp N.subtype)
  let L := (u.prod v).range
  have hs : separatedPair (H ⊔ L) := by
    intro x h₁ y h₂
    obtain ⟨x,hx,a,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h₁
    obtain ⟨y,hy,b,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h₂
    intro hab
    change (x.1 + a.val.val) + (y.2 + (f b.val).val) = 0 at hab
    rw [add_add_add_comm] at hab
    have hz := congrArg q hab
    rw [map_add,map_add q a.val.val,show q a.val.val = 0 from a.val.property,
      show q (f b.val).val = 0 from (f b.val).property,add_zero,add_zero,map_zero] at hz
    obtain ⟨ex,ey⟩ := he x hx y hy hz
    subst x
    subst y
    have hh : a.val + f b.val = 0 := Subtype.ext (by simpa using hab)
    have az : a.val = 0 := Submodule.disjoint_def.mp hd _ a.property
      ⟨-b.val,N.neg_mem b.property,by rw [map_neg,eq_neg_of_add_eq_zero_left hh]⟩
    rw [az,zero_add] at hh
    have bz : b = 0 := Subtype.ext (hi _ b.property hh)
    simp [show a = 0 from Subtype.ext az,bz]
  have hle : H ⊔ L ≤ H := h.2 hs le_sup_left
  rw [Submodule.eq_bot_iff]
  intro x hx
  let z := (u.prod v) (⟨x,hx⟩:N)
  have hz : z ∈ H := hle (Submodule.mem_sup_right ⟨_,rfl⟩)
  have hn : z = 0 := (he z hz 0 H.zero_mem (by
    change q (x.val+0) = 0
    rw [add_zero]; exact x.property)).1
  exact Subtype.ext (congrArg Prod.fst hn)

def twistPair (S X : Type v) [Ring S] [AddCommGroup X] [Module S X] (a : X →ₗ[S] X) :
    (X × X) ≃ₗ[S] (X × X) where
  toFun z := (z.2,z.1 + a z.2)
  invFun z := (z.2-a z.1,z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' := by intros; ext <;> simp; abel
  map_smul' := by intros; ext <;> simp [smul_add]

theorem pairInvariant {N : Submodule S (X × X)} (h : invariantSub N)
    (f : (X × X) →ₗ[S] (X × X)) (z : X × X) (hz : z ∈ N) : f z ∈ N := by
  have hh (x : X × X) (hx : x ∈ N) (a : X →ₗ[S] X) : (0,a x.2) ∈ N := by
    have hm := N.sub_mem (h (twistPair S X a) _ hx) (h (twistPair S X 0) _ hx)
    simpa [twistPair] using hm
  have hp (x : X × X) (hx : x ∈ N) (g : X →ₗ[S] (X × X)) : g x.2 ∈ N := by
    have h₁ := h (LinearEquiv.prodComm S X X) _ (hh x hx ((LinearMap.fst S X X).comp g))
    have h₂ := hh x hx ((LinearMap.snd S X X).comp g)
    simpa using N.add_mem h₁ h₂
  have h₁ := hp _ (h (LinearEquiv.prodComm S X X) z hz) (f.comp (LinearMap.inl S X X))
  have h₂ := hp z hz (f.comp (LinearMap.inr S X X))
  change f (z.1,0) ∈ N at h₁
  change f (0,z.2) ∈ N at h₂
  have ht := N.add_mem h₁ h₂
  rw [← map_add] at ht
  simpa using ht

theorem transferInv {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (j : Y →ₗ[S] X) (q : X →ₗ[S] Y) (hq : ∀ y, q (j y) = y) (A : Y ≃ₗ[S] Y)
    (x : P) : ∃ y, i y = j (A (q (i x)) - q (i x)) := by
  let v := (LinearMap.id : X →ₗ[S] X) + j.comp ((A.toLinearMap - LinearMap.id).comp q)
  have hv (x) : v x = x + j (A (q x) - q x) := rfl
  have hv' (x) : q (v x) = A (q x) := by rw [hv,map_add,hq,add_sub_cancel]
  have hi : Function.Injective v := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have he := congrArg q (LinearMap.mem_ker.mp hx)
    rw [hv',map_zero] at he
    have hz : q x = 0 := A.injective (he.trans (map_zero _).symm)
    rw [LinearMap.mem_ker,hv,hz,map_zero,sub_zero,map_zero,add_zero] at hx
    exact hx
  have hs : Function.Surjective v := by
    intro y
    refine ⟨y+j (A.symm (q y)-q y),?_⟩
    rw [hv,map_add,hq,add_sub_cancel,A.apply_symm_apply,map_sub,map_sub]
    abel
  obtain ⟨y,hy⟩ := ha X i h (LinearEquiv.ofBijective v ⟨hi,hs⟩) x
  change v (i x) = i y at hy
  exact ⟨y-x,by rw [map_sub,← hy,hv,add_sub_cancel_left]⟩

theorem summandData {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (j : Y →ₗ[S] X) (q : X →ₗ[S] Y) (hq : ∀ y, q (j y) = y) :
    invariantSub (q.comp i).range ∧ EssSub S Y (q.comp i).range ∧ Module.Injective S Y := by
  let _ := h.2.1
  refine ⟨?_,?_,?_⟩
  · rintro A _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := transferInv h ha j q hq A x
    exact ⟨y+x,by rw [LinearMap.comp_apply,map_add,hy,map_add,hq,sub_add_cancel]; rfl⟩
  · apply (essentialIff _).mpr
    intro y hy
    have hn : j y ≠ 0 := by
      intro h'
      exact hy ((hq y).symm.trans (by rw [h',map_zero]))
    obtain ⟨a,⟨x,hx⟩,h₁⟩ := (essentialIff _).mp h.2.2 _ hn
    rw [← map_smul] at hx h₁
    exact ⟨a,⟨x,by rw [LinearMap.comp_apply,hx,hq]⟩,fun h' => h₁ (by rw [h',map_zero])⟩
  · constructor
    intro U V _ _ _ _ f hf g
    obtain ⟨F,hF⟩ := Module.Injective.out f hf (j.comp g)
    exact ⟨q.comp F,fun x => by rw [LinearMap.comp_apply,hF]; exact hq _⟩

variable {ι : Type v}

def replaceable (S P : Type v) [Ring S] [AddCommGroup P] [Module S P] :=
  ∀ (V : Type v) [AddCommGroup V] [Module S V] (j : P →ₗ[S] V) (p : V →ₗ[S] P),
  (∀ x, p (j x) = x) → ∀ (ι : Type v) (B : ι → Submodule S V),
  FamIndep S V ι B → iSup B = ⊤ →
  ∃ C : ι → Submodule S V, C ≤ B ∧ IsCompl j.range (iSup C)

theorem famMono {B C : ι → Submodule S X} (h : FamIndep S X ι B) (hc : C ≤ B) :
    FamIndep S X ι C :=
  fun i => (h i).mono (hc i) (iSup_mono (fun j => iSup_mono (fun _ => hc j)))

theorem replaceProd (hx : replaceable S X) (hy : replaceable S Y) :
    replaceable S (X × Y) := by
  intro V _ _ j p hp I B hB ht
  let a := j.comp (LinearMap.inl S X Y)
  let b := j.comp (LinearMap.inr S X Y)
  let u := (LinearMap.fst S X Y).comp p
  let v := (LinearMap.snd S X Y).comp p
  obtain ⟨C,hC,hh⟩ := hx V a u (fun x => congrArg Prod.fst (hp (x,0))) I B hB ht
  let W := iSup C
  let q := W.projectionOnto _ hh.symm
  have hq : q.ker = a.range := Submodule.ker_projectionOnto _
  have hw (x : W) : q x.val = x := Submodule.projectionOnto_apply_left _ _
  have hz : a.range ≤ v.ker := by
    rintro _ ⟨x,rfl⟩
    exact congrArg Prod.snd (hp (x,0))
  have hs (y : Y) : v ((q (b y)).val) = y := by
    have he : (q (b y)).val - b y ∈ a.range := by
      rw [← hq,LinearMap.mem_ker,map_sub,hw,sub_self]
    have h := LinearMap.mem_ker.mp (hz he)
    rw [map_sub,sub_eq_zero] at h
    exact h.trans (congrArg Prod.snd (hp (0,y)))
  let D (k : I) := (C k).comap W.subtype
  have hm (k) : (D k).map W.subtype = C k :=
    (Submodule.map_comap_subtype _ _).trans (inf_eq_right.mpr (le_iSup C k))
  have hd : FamIndep S W I D := by
    intro k
    apply Submodule.disjoint_def.mpr
    intro y hy hy'
    apply Subtype.ext
    have he := Submodule.mem_map_of_mem (f:=W.subtype) hy'
    simp only [Submodule.map_iSup,hm] at he
    exact Submodule.disjoint_def.mp (famMono hB hC k) _ hy he
  have he : iSup D = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have me : y.val ∈ (iSup D).map W.subtype := by
      have hw' : (iSup D).map W.subtype = W := (Submodule.map_iSup W.subtype D).trans
        (congrArg iSup (funext hm))
      rw [hw']
      exact y.property
    obtain ⟨x,hx,he⟩ := me
    exact (show x = y from Subtype.ext he) ▸ hx
  obtain ⟨L,hL,hL'⟩ := hy W (q.comp b) (v.comp W.subtype) hs I D hd he
  refine ⟨fun k => (L k).map W.subtype,fun k => ?_,?_⟩
  · exact (Submodule.map_mono (f:=W.subtype) (hL k)).trans ((hm k).le.trans (hC k))
  rw [← Submodule.map_iSup]
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩ ⟨w,hw',hwj⟩
    have hv : q (a x) = 0 := LinearMap.mem_ker.mp (by rw [hq]; exact ⟨_,rfl⟩)
    have he' : q (b y) = w := by
      have hj := congrArg q hwj
      change q w.val = q (j (x,y)) at hj
      rw [hw,show j (x,y) = a x + b y from by
        change j _ = j (x,0) + j (0,y)
        rw [← map_add]; simp,map_add,hv,zero_add] at hj
      exact hj.symm
    have h0 := Submodule.disjoint_def.mp hL'.disjoint w ⟨y,he'⟩ hw'
    rw [← hwj,h0,map_zero]
  · rw [codisjoint_iff,Submodule.eq_top_iff']
    intro x
    have hm : q x ∈ (q.comp b).range ⊔ iSup L := by rw [hL'.sup_eq_top]; trivial
    obtain ⟨_,⟨y,rfl⟩,w,hW,hE⟩ := Submodule.mem_sup.mp hm
    have ha : x-(b y+w.val) ∈ a.range := by
      rw [← hq,LinearMap.mem_ker,map_sub,map_add,hw,sub_eq_zero]
      exact hE.symm
    obtain ⟨z,hz⟩ := ha
    refine Submodule.mem_sup.mpr ⟨a z+b y,⟨(z,y),?_⟩,_,⟨w,hW,rfl⟩,?_⟩
    · change j _ = j (z,0)+j (0,y)
      rw [← map_add]; simp
    · rw [hz]
      change x-(b y+w.val)+b y+w.val=x
      abel

open Finset

structure Coordinates (B : ι → Submodule S X) (q : ι → Module.End S X) : Prop where
  into : ∀ i x, q i x ∈ B i
  here : ∀ i, ∀ x ∈ B i, q i x = x
  other : ∀ i j, i ≠ j → ∀ x ∈ B j, q i x = 0
  total : ∀ x, ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → ∑ i ∈ t, q i x = x

theorem makeCoords {B : ι → Submodule S X} (h : FamIndep S X ι B) (ht : iSup B = ⊤) :
    ∃ q, Coordinates B q := by
  classical
  let D (i : ι) := ⨆ j, ⨆ _ : j ≠ i, B j
  have hc (i) : IsCompl (B i) (D i) :=
    ⟨h i,codisjoint_iff.mpr ((iSup_split_single B i).symm.trans ht)⟩
  let q (i) := (B i).subtype.comp ((B i).projectionOnto _ (hc i))
  have h₁ (i) (x) (hx : x ∈ B i) : q i x = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left (hc i) ⟨x,hx⟩)
  have h₂ (i j) (hij : i ≠ j) (x) (hx : x ∈ B j) : q i x = 0 := by
    have hd : x ∈ D i := (le_iSup₂ (f:=fun k (_ : k ≠ i) => B k) j hij.symm) hx
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right (hc i) ⟨x,hd⟩)
  refine ⟨q,fun i x => ((B i).projectionOnto _ (hc i) x).property,h₁,h₂,?_⟩
  intro x
  have hx : x ∈ iSup B := by rw [ht]; trivial
  refine Submodule.iSup_induction B (motive:=fun y => ∃ s : Finset ι,
    ∀ t : Finset ι, s ⊆ t → ∑ i ∈ t, q i y = y) hx ?_ ?_ ?_
  · intro i x hx
    refine ⟨{i},fun t hi => ?_⟩
    rw [sum_eq_single_of_mem i (singleton_subset_iff.mp hi) (fun j _ h => h₂ j i h x hx),h₁ i x hx]
  · exact ⟨∅,fun _ _ => by simp⟩
  · intro x y hx hy
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,hu⟩ := hy
    exact ⟨s ∪ t,fun u h => by
      simp only [map_add,sum_add_distrib,hs u ((subset_union_left).trans h),
        hu u ((subset_union_right).trans h)]⟩

theorem Coordinates.outside {B : ι → Submodule S X} {q : ι → Module.End S X}
    (h : Coordinates B q) (x : X) : ∃ t : Finset ι, ∀ i ∉ t, q i x = 0 := by
  obtain ⟨s,hs⟩ := h.total x
  refine ⟨s,fun i hi => ?_⟩
  have ht := congrArg (q i) (hs s subset_rfl)
  rw [map_sum,sum_eq_zero (fun j hj => h.other i j (by rintro rfl; contradiction) _ (h.into j x))] at ht
  exact ht.symm

def respects (q : ι → Module.End S X) (L : Submodule S X) : Prop :=
  ∀ i, ∀ x ∈ L, q i x ∈ L

theorem decomposeKer {B : ι → Submodule S X} {q : ι → Module.End S X} (h : Coordinates B q)
    {L : Submodule S X} (hl : respects q L) : (⨆ i, B i ⊓ L) = L := by
  refine le_antisymm (iSup_le fun _ => inf_le_right) ?_
  intro x hx
  obtain ⟨s,hs⟩ := h.total x
  rw [← hs s subset_rfl]
  exact Submodule.sum_mem _ fun i _ => le_iSup (fun j => B j ⊓ L) i ⟨h.into i x,hl i x hx⟩

theorem factorThrough [Module.Injective S X] (a b : Y →ₗ[S] X)
    (h : a.ker ≤ b.ker) : ∃ f : X →ₗ[S] X, ∀ y, f (a y) = b y := by
  let q := a.ker.liftQ a le_rfl
  have hi : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
      intro hz
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr hz
  obtain ⟨f,hf⟩ := Module.Injective.out _ hi (a.ker.liftQ b h)
  exact ⟨f,fun y => hf (Submodule.Quotient.mk y)⟩

theorem maxCoords {B : ι → Submodule S X} {q : ι → Module.End S X} (h : Coordinates B q)
    (j : P →ₗ[S] X) (p : X →ₗ[S] P) (hp : ∀ x, p (j x) = x) :
    ∃ L, Maximal (fun U => respects q U ∧ Disjoint U j.range) L ∧
      ∀ i, ∀ x ∈ B i, p x = 0 → x ∈ L := by
  let D := {U | respects q U ∧ Disjoint U j.range}
  let K := ⨅ i, (p.comp (q i)).ker
  have hk (x : X) : x ∈ K ↔ ∀ i, p (q i x) = 0 := by rw [Submodule.mem_iInf]; rfl
  have ht : K ∈ D := by
    constructor
    · intro i x hx
      rw [hk]
      intro k
      by_cases e : k = i
      · subst k; rw [h.here _ _ (h.into i x)]; exact (hk _).mp hx i
      · rw [h.other k i e _ (h.into i x),map_zero]
    · apply Submodule.disjoint_def.mpr
      rintro _ hx ⟨x,rfl⟩
      obtain ⟨s,hs⟩ := h.total (j x)
      have hh := congrArg p (hs s subset_rfl)
      rw [hp,map_sum,sum_eq_zero (fun i _ => (hk _).mp hx i)] at hh
      rw [← hh,map_zero]
  have hh (c : Set (Submodule S X)) (hc : c ⊆ D) (ht : IsChain (· ≤ ·) c)
      (u : Submodule S X) (hu : u ∈ c) : ∃ P ∈ D, ∀ Q ∈ c, Q ≤ P := by
    have : Nonempty c := ⟨⟨u,hu⟩⟩
    have e (x : X) := Submodule.mem_iSup_of_directed (x:=x) (fun Q : c => Q.val) ht.directedOn.directed_val
    refine ⟨⨆ Q : c, Q.val,⟨?_,?_⟩,fun Q hQ => le_iSup (fun x : c => x.val) ⟨Q,hQ⟩⟩
    · intro i x hx
      obtain ⟨P,hx⟩ := (e x).mp hx
      exact (e _).mpr ⟨P,(hc P.property).1 i x hx⟩
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      obtain ⟨P,hx⟩ := (e x).mp hx
      exact Submodule.disjoint_def.mp (hc P.property).2 _ hx hy
  obtain ⟨L,hl,he⟩ := zorn_le_nonempty₀ D hh K ht
  refine ⟨L,he,?_⟩
  intro i x hx hx'
  apply hl
  rw [hk]
  intro k
  by_cases e : k = i
  · subst k; rw [h.here i x hx,hx']
  · rw [h.other k i e x hx,map_zero]

theorem coordinateHit {B : ι → Submodule S X} {q : ι → Module.End S X} (h : Coordinates B q)
    {J L : Submodule S X} (hl : Maximal (fun U => respects q U ∧ Disjoint U J) L)
    {i : ι} {x : X} (hx : x ∈ B i) (hn : x ∉ L) :
    ∃ a : S, a • x ∈ L ⊔ J ∧ a • x ∉ L := by
  have hd : ¬ Disjoint (L ⊔ Submodule.span S {x}) J := by
    intro hd
    apply hn
    refine hl.2 ⟨?_,hd⟩ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
    intro k y hy
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add,map_smul]
    apply Submodule.add_mem _ (Submodule.mem_sup_left (hl.1.1 k z hz))
    by_cases e : k = i
    · subst k; rw [h.here i x hx]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)
    · rw [h.other k i e x hx,smul_zero]; exact Submodule.zero_mem _
  rw [disjoint_iff] at hd
  obtain ⟨y,⟨hy,hy'⟩,hne⟩ := (Submodule.ne_bot_iff _).mp hd
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨r,Submodule.mem_sup.mpr ⟨-z,L.neg_mem hz,_,hy',by abel⟩,
    fun hh => hne (Submodule.disjoint_def.mp hl.1.2 _ (L.add_mem hz hh) hy')⟩

-- A maximal coordinatewise complement is essential modulo itself.
-- Each reduction removes a coordinate from the finite support.
theorem supportHit {B : ι → Submodule S X} {q : ι → Module.End S X} (h : Coordinates B q)
    {J L : Submodule S X} (hl : Maximal (fun U => respects q U ∧ Disjoint U J) L)
    (x : X) (hn : x ∉ L) : ∃ a : S, a • x ∈ L ⊔ J ∧ a • x ∉ L := by
  classical
  obtain ⟨s,hs⟩ := h.outside x
  induction s using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨t,ht⟩ := h.total x
    have he := ht t subset_rfl
    rw [sum_eq_zero (fun i _ => hs i (notMem_empty _))] at he
    exact (hn (by rw [← he]; exact L.zero_mem)).elim
  | @insert i s _ ih =>
    have hw (a : S) : ∀ k ∉ s, q k (a • (x-q i x)) = 0 := by
      intro k hk
      rw [map_smul,map_sub]
      by_cases e : k = i
      · subst k; rw [h.here i _ (h.into i x),sub_self,smul_zero]
      · rw [hs k (by simp [e,hk]),h.other k i e _ (h.into i x),sub_zero,smul_zero]
    obtain ⟨a,ha,ha'⟩ : ∃ a : S, a • q i x ∈ L ⊔ J ∧ a • x ∉ L := by
      by_cases hh : q i x ∈ L
      · exact ⟨1,by rw [one_smul];exact Submodule.mem_sup_left hh,by rwa [one_smul]⟩
      obtain ⟨a,ha,ha'⟩ := coordinateHit h hl (h.into i x) hh
      exact ⟨a,ha,fun hm => ha' (by simpa only [map_smul] using hl.1.1 i _ hm)⟩
    by_cases hy : a • (x-q i x) ∈ L
    · exact ⟨a,by simpa only [smul_sub,sub_add_cancel] using (L ⊔ J).add_mem (Submodule.mem_sup_left hy) ha,ha'⟩
    obtain ⟨b,hb,hb'⟩ := ih _ hy (hw a)
    refine ⟨b*a,?_,?_⟩
    · rw [mul_smul]
      simpa only [smul_sub,sub_add_cancel] using (L ⊔ J).add_mem hb ((L ⊔ J).smul_mem b ha)
    · intro hm
      exact hb' (by simpa only [mul_smul,smul_sub,map_smul] using L.sub_mem hm (hl.1.1 i _ hm))

theorem quasiExchange [Module.Injective S X] (N : Submodule S X)
    (hN : ∀ f : Module.End S X, ∀ x ∈ N, f x ∈ N) : replaceable S N := by
  intro V _ _ j p hp I B hB ht
  obtain ⟨q,hq⟩ := makeCoords hB ht
  obtain ⟨L,hl,hk⟩ := maxCoords hq j p hp
  have hij : Function.Injective (L.subtype.coprod j) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨x,y⟩ hy
    change x.val + j y = 0 at hy
    have hx : x.val = 0 := Submodule.disjoint_def.mp hl.1.2 _ x.property
      ⟨-y,by rw [map_neg,eq_neg_of_add_eq_zero_left hy]⟩
    rw [hx,zero_add] at hy
    exact Prod.ext (Subtype.ext hx) (by change y=0; rw [← hp y,hy,map_zero])
  obtain ⟨F,hF⟩ := Module.Injective.out _ hij (N.subtype.comp (LinearMap.snd S L N))
  have h₀ (x) (hx : x ∈ L) : F x = 0 := by simpa using hF (⟨x,hx⟩,0)
  have hj (x) : F (j x) = x.val := by simpa using hF (0,x)
  have hr : ∀ x, F x ∈ N := by
    intro x
    obtain ⟨s,hs⟩ := hq.total x
    rw [← hs s subset_rfl,map_sum]
    apply Submodule.sum_mem
    intro i _
    have he : ((N.subtype.comp p).comp (B i).subtype).ker ≤ (F.comp (B i).subtype).ker := by
      intro y hy
      exact h₀ _ (hk _ _ y.property (Subtype.ext (LinearMap.mem_ker.mp hy)))
    obtain ⟨g,hg⟩ := factorThrough _ _ he
    have hu : g (p (q i x)).val = F (q i x) := hg ⟨_,hq.into i x⟩
    rw [← hu]
    exact hN g _ (p _).property
  have hf : F.ker ≤ L := by
    intro x hx
    by_contra hn
    obtain ⟨a,ha,ha'⟩ := supportHit hq hl x hn
    obtain ⟨z,hz,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp ha
    have he' := congrArg F he
    rw [map_add,h₀ _ hz,hj,map_smul,LinearMap.mem_ker.mp hx,smul_zero,zero_add] at he'
    rw [show y = 0 from Subtype.ext he',map_zero,add_zero] at he
    exact ha' (he ▸ hz)
  refine ⟨fun i => B i ⊓ L,fun _ => inf_le_left,?_⟩
  rw [decomposeKer hq hl.1.1]
  refine ⟨hl.1.2.symm,codisjoint_iff.mpr ?_⟩
  rw [Submodule.eq_top_iff']
  intro x
  let z : N := ⟨F x,hr x⟩
  exact Submodule.mem_sup.mpr ⟨j z,⟨z,rfl⟩,x-j z,hf (by
    rw [LinearMap.mem_ker,map_sub,hj]; exact sub_self _),add_sub_cancel _ _⟩

theorem replaceToExchange (e : P ≃ₗ[S] X) (h : replaceable S X) : ExchangeP S P := by
  intro V _ _ A H I B hc hi ht he
  let f := he.some.trans e
  let j := A.subtype.comp f.symm.toLinearMap
  let p := f.toLinearMap.comp (A.projectionOnto _ hc)
  have hp (y) : p (j y) = y := by
    change f (A.projectionOnto _ hc (f.symm y).val) = y
    rw [Submodule.projectionOnto_apply_left,f.apply_symm_apply]
  obtain ⟨C,hc',hs⟩ := h V j p hp I B hi ht
  have hr : j.range = A := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩; exact (f.symm x).property
    · intro x hx
      exact ⟨f ⟨x,hx⟩,congrArg Subtype.val (f.symm_apply_apply _)⟩
  exact ⟨C,hc',famMono hi hc',hr ▸ hs⟩

theorem exchangeReduction (rigid : ∀ (Z : Type v) [AddCommGroup Z] [Module S Z]
    [Module.Injective S Z] (N : Submodule S Z), EssSub S Z N → invariantSub N →
    rigidMod S Z → replaceable S N) (ha : AutoInv S P) : ExchangeP S P := by
  obtain ⟨E,_,_,i,h⟩ := getHull S P
  let _ := h.2.1
  obtain ⟨H,hH⟩ := maximalPair S E
  obtain ⟨U,_,_,k,hk⟩ := getHull S H
  obtain ⟨j,q,hq,he⟩ := enlargePair hH.1 k hk
  obtain ⟨t,ht,hs,hc⟩ := residualStructure j q hq
  obtain ⟨hA,_,hU⟩ := summandData h ha j q hq
  obtain ⟨hC,hD,_⟩ := summandData h ha q.ker.subtype t ht
  let A := (q.comp i).range
  let C := (t.comp i).range
  let F := (q.comp i).rangeRestrict.prod (t.comp i).rangeRestrict
  have hin : Function.Injective F := by
    intro x y heq
    have h₁ : q (i x) = q (i y) := congrArg (fun z : A × C => z.1.val) heq
    have h₂ : t (i x) = t (i y) := congrArg (fun z : A × C => z.2.val) heq
    apply h.1
    exact (hs _).symm.trans (by rw [h₁,h₂,hs])
  have h0 (x) : t (j x) = 0 := by
    have h' := hs (j x)
    rw [hq,add_eq_right] at h'
    exact Subtype.ext h'
  have hon : Function.Surjective F := by
    rintro ⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩
    let R := twistPair S U LinearMap.id
    obtain ⟨w,hw⟩ := hA R _ (show q (i (x-y)) ∈ A from ⟨_,rfl⟩)
    change q (i w) = R (q (i (x-y))) at hw
    obtain ⟨z,hz⟩ := transferInv h ha j q hq R w
    have hr (a) : R (R a) - R a = a := by ext <;> simp [R,twistPair]
    rw [hw,hr] at hz
    refine ⟨z+y,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change q (i (z+y)) = q (i x)
      rw [map_add,hz,map_add,hq,map_sub,map_sub,sub_add_cancel]
    · change t (i (z+y)) = t (i y)
      rw [map_add,hz,map_add,h0,zero_add]
  exact replaceToExchange (LinearEquiv.ofBijective F ⟨hin,hon⟩)
    (replaceProd (quasiExchange A (pairInvariant hA)) (rigid _ C hD hC (rigidRemainder hH he)))

theorem localMeet (h : rigidMod S X) {A : Submodule S X} (f : X →ₗ[S] X)
    (hf : ∀ x ∈ A, f x = 0 → x = 0) : meets (A.map f) A ∧ meets A (A.map f) := by
  have key (x) (hx : x ∈ A) (hn : x ≠ 0) :
      ∃ a b : S, a • x = b • f x ∧ a • x ≠ 0 := by
    let L := Submodule.span S {x}
    have hl : L ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr hx
    have hd : L ⊓ L.map f ≠ ⊥ := fun he =>
      hn (Submodule.span_singleton_eq_bot.mp (h L f (disjoint_iff.mpr he) (fun y hy => hf _ (hl hy))))
    obtain ⟨y,⟨hy,⟨z,hz,e⟩⟩,hne⟩ := (Submodule.ne_bot_iff _).mp hd
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul] at e
    exact ⟨a,b,e.symm,hne⟩
  constructor
  · intro x hx hn
    obtain ⟨a,b,e,he⟩ := key x hx hn
    exact ⟨a,⟨b • x,A.smul_mem _ hx,by rw [map_smul,e]⟩,he⟩
  · rintro _ ⟨x,hx,rfl⟩ hn
    obtain ⟨a,b,e,he⟩ := key x hx (fun hh => hn (by rw [hh,map_zero]))
    exact ⟨b,by rw [← e]; exact A.smul_mem _ hx,by rwa [← e]⟩

-- Normalize each endomorphism so that on a nonzero multiple of any
-- nonzero vector it either vanishes or fixes that multiple.
theorem normalizeRigid [Module.Injective S X] {N : Submodule S X} (hn : invariantSub N)
    (h : rigidMod S X) (f : Module.End S N) :
    ∃ g : Module.End S N, ∀ x : N, x ≠ 0 →
      ∃ a : S, a • x ≠ 0 ∧ (f (a • x) = 0 ∨ g (f (a • x)) = a • x) := by
  obtain ⟨F,hF⟩ := Module.Injective.out N.subtype N.subtype_injective (N.subtype.comp f)
  obtain ⟨L,hl,he⟩ := enlargeEssential F.ker
  obtain ⟨hf,hr⟩ := localMeet (A:=L) h F (fun x hx hz => Submodule.disjoint_def.mp hl x hx hz)
  have hd := hr.disjoint hl
  obtain ⟨u,hu,hu'⟩ := extendBySum _ _ hl F LinearMap.id
  have hi : Function.Injective u := by
    apply injOnEssential he
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,hu _ hx,hu' _ hy,LinearMap.id_apply]
    intro hh
    have h₀ : F x = 0 := Submodule.disjoint_def.mp hd _ (Submodule.mem_map_of_mem hx)
      (by rw [eq_neg_of_add_eq_zero_left hh]; exact F.ker.neg_mem hy)
    rw [h₀,zero_add] at hh
    rw [Submodule.disjoint_def.mp hl _ hx h₀,hh,zero_add]
  have hd' : EssSub S X u.range := by
    have ha : L.map F ⊔ F.ker ≤ u.range :=
      sup_le (by rintro _ ⟨x,hx,rfl⟩; exact ⟨_,hu x hx⟩) (fun y hy => ⟨_,hu' y hy⟩)
    have hm := (meets.ofLe ha).trans (((meets.ofLe le_sup_left).trans hf).sup
      (meets.ofLe le_sup_right) hl)
    apply (essentialIff _).mpr
    exact fun z => hm.trans (C:=⊤) (fun y _ => (essentialIff _).mp he y) z Submodule.mem_top
  obtain ⟨r,hr⟩ := Module.Injective.out u hi (LinearMap.id : X →ₗ[S] X)
  have hir : Function.Injective r := by
    apply injOnEssential hd'
    rintro _ ⟨x,rfl⟩ hx
    rw [hr,LinearMap.id_apply] at hx
    rw [hx,map_zero]
  let A := LinearEquiv.ofBijective u ⟨hi,fun x => ⟨r x,hir (hr _)⟩⟩
  let g := (A.symm.toLinearMap.comp N.subtype).codRestrict N (fun x => hn A.symm _ x.property)
  refine ⟨g,?_⟩
  intro x hx
  obtain ⟨a,ha,ha'⟩ := (essentialIff _).mp he x.val (fun e => hx (Subtype.ext e))
  let K := Submodule.span S {a • x.val}
  have hk : K ≤ L ⊔ F.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr ha
  by_cases h₀ : ∀ y ∈ K, F y = 0 → y = 0
  · have hmem : K.map F ≤ L.map F := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (hk hy)
      rw [map_add,LinearMap.mem_ker.mp hw,add_zero]
      exact Submodule.mem_map_of_mem hv
    have hm := (localMeet h F h₀).1
    obtain ⟨b,hb,hb'⟩ := hm _ (Submodule.subset_span (Set.mem_singleton _)) ha'
    obtain ⟨c,hc,hc'⟩ := (localMeet (A:=L) h F
      (fun y hy hz => Submodule.disjoint_def.mp hl _ hy hz)).2 _ (hmem hb) hb'
    refine ⟨c*(b*a),fun h => hc' (by rw [← mul_smul b,← mul_smul];exact congrArg Subtype.val h),Or.inr ?_⟩
    have hL : ((c*(b*a)) • x).val ∈ L := by rw [mul_smul,mul_smul]; exact hc
    apply Subtype.ext
    change A.symm (N.subtype.comp f _) = _
    rw [← hF,Submodule.coe_subtype,← hu _ hL]
    exact A.symm_apply_apply _
  · push Not at h₀
    obtain ⟨y,hy,he,hy'⟩ := h₀
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨b*a,fun h => hy' (by rw [← mul_smul]; exact congrArg Subtype.val h),Or.inl ?_⟩
    apply Subtype.ext
    change N.subtype.comp f _ = (0:X)
    rw [← hF]
    change F ((b*a) • x.val) = 0
    rw [mul_smul,he]

def pointFinite (f : ι → X →ₗ[S] Y) :=
  ∀ x, ∃ t : Finset ι, ∀ i ∉ t, f i x = 0

theorem trimSum {V : Type v} [AddCommGroup V] {w : ι → V}
    {s : Finset ι} (h : ∀ i ∉ s, w i = 0) : (∑ᶠ i, w i) = ∑ i ∈ s, w i :=
  finsum_eq_sum_of_support_subset _ (fun i hi => by_contra fun hn => hi (h i hn))

noncomputable def pointSum (f : ι → X →ₗ[S] Y) (h : pointFinite f) : X →ₗ[S] Y where
  toFun x := ∑ᶠ i, f i x
  map_add' := by
    classical
    intro x y
    obtain ⟨s,hs⟩ := h x
    obtain ⟨t,ht⟩ := h y
    have hx (i) (hi : i ∉ s ∪ t) := hs i (fun he => hi (mem_union_left _ he))
    have hy (i) (hi : i ∉ s ∪ t) := ht i (fun he => hi (mem_union_right _ he))
    rw [trimSum (w:=fun i => f i x) hx,trimSum (w:=fun i => f i y) hy,
      trimSum (w:=fun i => f i (x+y)) (s:=s ∪ t)
        (fun i hi => by rw [map_add,hx i hi,hy i hi,add_zero])]
    simp only [map_add,sum_add_distrib]
  map_smul' := by
    intro c x
    obtain ⟨s,hs⟩ := h x
    rw [trimSum (w:=fun i => f i x) hs,
      trimSum (w:=fun i => f i (c • x)) (s:=s)
        (fun i hi => by rw [map_smul,hs i hi,smul_zero])]
    simp only [map_smul,Finset.smul_sum,RingHom.id_apply]

-- Use a well-order on the indices. Only finitely many of the
-- earlier corrections enter the evaluation on any one vector.
theorem choosePriority (f : ι → Module.End S X) (h : pointFinite f) :
    ∃ d : ι → Module.End S X, ∀ x : X, x ≠ 0 →
      (∀ i, f i x = 0 ∨ f i x = x) → (∃ i, f i x = x) →
        ∃ j, d j (f j x) = x ∧ ∀ i, i ≠ j → d i (f i x) = 0 := by
  classical
  let r : ι → ι → Prop := WellOrderingRel
  have wf : WellFounded r := IsWellOrder.wf
  let part (i : ι) (e : ∀ j, r j i → Module.End S X) (j : ι) :=
    if h : r j i then (e j h).comp (f j) else 0
  have hp (i e) : pointFinite (part i e) := by
    intro x
    obtain ⟨t,ht⟩ := h x
    exact ⟨t,fun j hj => by unfold part; split <;> simp [ht j hj]⟩
  let step (i : ι) (e : ∀ j, r j i → Module.End S X) : Module.End S X :=
    1 - pointSum (part i e) (hp i e)
  let d := wf.fix (C:=fun _ => Module.End S X) step
  have hd (i : ι) (x : X) :
      d i x = x - ∑ᶠ j, if r j i then d j (f j x) else 0 := by
    conv_lhs => rw [show d i = step i (fun j _ => d j) from wf.fix_eq _ i]
    change x - ∑ᶠ j, part i (fun k _ => d k) j x = _
    congr 1
    apply finsum_congr
    intro j
    unfold part
    split <;> simp_all only [LinearMap.comp_apply,LinearMap.zero_apply]
  refine ⟨d,?_⟩
  intro x _ he ho
  obtain ⟨k,hk,hmin⟩ := wf.has_min {i | f i x = x} ho
  change f k x = x at hk
  have ht (i) (hi : f i x = x) (hne : i ≠ k) : r k i :=
    (trichotomous_of r k i).resolve_right
      (fun hh => hh.elim (Ne.symm hne) (hmin i hi))
  have hw : d k (f k x) = x := by
    rw [hk,hd]
    rw [finsum_eq_zero_of_forall_eq_zero,sub_zero]
    intro j
    split
    next hji =>
      have h₀ := (he j).resolve_right (fun h => hmin j h hji)
      rw [h₀,map_zero]
    next => rfl
  refine ⟨k,hw,?_⟩
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro hi
    rcases he i with h₀|h₁
    · rw [h₀,map_zero]
    rw [h₁,hd,finsum_eq_single _ k]
    · rw [ite_eq_left (ht i h₁ hi),hw,sub_self]
    · intro j hj
      split
      next hji => exact ih j hji hj
      next => rfl

def Marked (d : ι → Module.End S X) (i : ι) (x : X) :=
  d i x = x ∧ ∀ j, j ≠ i → d j x = 0

def MarkDense (d : ι → Module.End S X) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ (a : S) (i : ι), a • x ≠ 0 ∧ Marked d i (a • x)

theorem Marked.scale {d : ι → Module.End S X} {i : ι} {x : X} (h : Marked d i x) (a : S) :
    Marked d i (a • x) :=
  ⟨by rw [map_smul,h.1],fun j hj => by rw [map_smul,h.2 j hj,smul_zero]⟩

theorem markDenseOfRigid [Module.Injective S X] {N : Submodule S X} (hn : invariantSub N)
    (h : rigidMod S X) (f : ι → Module.End S N) (hf : pointFinite f)
    (hk : ∀ x, (∀ j, f j x = 0) → x = 0) :
    ∃ g : ι → Module.End S N, MarkDense (fun i => (g i).comp (f i)) := by
  classical
  choose v hv using fun i => normalizeRigid hn h (f i)
  let b (i) := (v i).comp (f i)
  have hb : pointFinite b := by
    intro x
    obtain ⟨s,hs⟩ := hf x
    exact ⟨s,fun i hi => by unfold b; rw [LinearMap.comp_apply,hs i hi,map_zero]⟩
  obtain ⟨u,hu⟩ := choosePriority b hb
  refine ⟨fun i => (u i).comp (v i),?_⟩
  intro x hx
  have common (s : Finset ι) :
      ∃ a : S, a • x ≠ 0 ∧ ∀ i ∈ s, f i (a • x) = 0 ∨ b i (a • x) = a • x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simpa using hx,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,ha,he⟩ := ih
      obtain ⟨r,hr,ht⟩ := hv i _ ha
      refine ⟨r*a,by rwa [mul_smul],?_⟩
      intro j hj
      rw [mul_smul]
      rcases mem_insert.mp hj with hji|hj
      · subst j; exact ht
      rcases he j hj with e|e
      · exact Or.inl (by rw [map_smul,e,smul_zero])
      · exact Or.inr (by rw [map_smul,e])
  obtain ⟨s,hs⟩ := hf x
  obtain ⟨a,ha,he⟩ := common s
  have hh (i) : f i (a • x) = 0 ∨ b i (a • x) = a • x := by
    by_cases hi : i ∈ s
    · exact he _ hi
    · exact Or.inl (by rw [map_smul,hs i hi,smul_zero])
  have h₁ (i) : b i (a • x) = 0 ∨ b i (a • x) = a • x :=
    (hh i).imp_left fun e => by unfold b; rw [LinearMap.comp_apply,e,map_zero]
  have h₂ : ∃ i, b i (a • x) = a • x := by
    by_contra! ht
    exact ha (hk _ (fun i => (hh i).resolve_right (ht i)))
  obtain ⟨i,hi⟩ := hu _ ha h₁ h₂
  exact ⟨a,i,ha,hi⟩

theorem fixedOnDense [Module.Injective S X] {N : Submodule S X} (he : EssSub S X N)
    (f : N →ₗ[S] X) (h : ∀ x, x ≠ 0 → ∃ a : S, a • x ≠ 0 ∧ f (a • x) = (a • x).val) :
    ∃ A : X ≃ₗ[S] X, ∀ x : N, A x.val = f x := by
  obtain ⟨F,hF⟩ := Module.Injective.out N.subtype N.subtype_injective f
  let K := (F-1).ker
  have hk : EssSub S X K := by
    apply (essentialIff _).mpr
    intro x hx
    obtain ⟨a,ha,ha'⟩ := (essentialIff _).mp he x hx
    let y : N := ⟨a • x,ha⟩
    obtain ⟨b,hb,hb'⟩ := h y (fun e => ha' (congrArg Subtype.val e))
    refine ⟨b*a,?_,?_⟩
    · rw [mul_smul]
      exact sub_eq_zero.mpr ((hF (b • y)).trans hb')
    · rw [mul_smul]
      exact fun e => hb (Subtype.ext e)
  have hi : Function.Bijective F := by
    apply autoOnEssential K.subtype K.subtype_injective
      (by rw [Submodule.range_subtype]; exact hk) _ (LinearEquiv.refl S _)
    intro x
    exact sub_eq_zero.mp x.property
  exact ⟨LinearEquiv.ofBijective F hi,hF⟩

-- Enlarge each marked submodule inside the injective hull and enforce
-- independence of the ranges while keeping the prescribed values.
theorem markLift [Module.Injective S X] {N : Submodule S X} (he : EssSub S X N)
    (hn : invariantSub N) {d : ι → Module.End S N} (h : MarkDense d) (i : ι) :
    ∃ r : Module.End S N, (∀ x, Marked d i x → r x = x) ∧
      ∀ x, r x ≠ 0 → ∃ a : S, a • r x ≠ 0 ∧ Marked d i (a • r x) := by
  let L : Submodule S N :=
    { carrier := {x | Marked d i x}
      zero_mem' := by simp [Marked]
      add_mem' := by
        intro x y hx hy
        change Marked d i x at hx
        change Marked d i y at hy
        exact ⟨by rw [map_add,hx.1,hy.1],fun j hj => by rw [map_add,hx.2 j hj,hy.2 j hj,add_zero]⟩
      smul_mem' := fun a _ hx => Marked.scale hx a }
  obtain ⟨U,hu,hi,hd⟩ := essentialRetract (L.map N.subtype)
  obtain ⟨p,hp⟩ := Module.Injective.out U.subtype U.subtype_injective (LinearMap.id : U →ₗ[S] U)
  let b := U.subtype.comp (p.comp (N.subtype.comp (d i)))
  have hb (x) (hx : d i x ∈ L) : b x = (d i x).val :=
    congrArg Subtype.val (hp ⟨_,hu (Submodule.mem_map_of_mem hx)⟩)
  let f := N.subtype + (b - N.subtype.comp (d i))
  have hf (x : N) : f x = x.val + (b x - (d i x).val) := rfl
  have ht (x) (hx : x ≠ 0) : ∃ a : S, a • x ≠ 0 ∧ f (a • x) = (a • x).val := by
    obtain ⟨a,j,ha,hj⟩ := h x hx
    have hm : d i (a • x) ∈ L := by
      by_cases e : i=j
      · subst j; rw [hj.1]; exact hj
      · rw [hj.2 i e]; exact L.zero_mem
    exact ⟨a,ha,by rw [hf,hb _ hm,sub_self,add_zero]⟩
  obtain ⟨A,hA⟩ := fixedOnDense he f ht
  have hmem (x) : b x ∈ N := by
    have hz := hn A x.val x.property
    rw [hA,hf] at hz
    simpa only [add_sub_cancel_left,sub_add_cancel] using N.add_mem (N.sub_mem hz x.property)
      (d i x).property
  let r := b.codRestrict N hmem
  refine ⟨r,?_,?_⟩
  · intro x hx
    exact Subtype.ext ((hb x (by rw [hx.1]; exact hx)).trans (congrArg Subtype.val hx.1))
  · intro x hx
    obtain ⟨a,⟨y,hy,hy'⟩,ha⟩ := hd _ (p (d i x).val).property
      (fun e => hx (Subtype.ext e))
    exact ⟨a,fun e => ha (congrArg Subtype.val e),
      (show y = a • r x from Subtype.ext hy') ▸ (show Marked d i y from hy)⟩

theorem independentMarkers {d : ι → Module.End S X} (w : ι → X)
    (h : ∀ i, ∀ a : S, a • w i ≠ 0 → ∃ b : S,
      b • a • w i ≠ 0 ∧ Marked d i (b • a • w i)) (s : Finset ι)
    (hs : (∑ i ∈ s, w i) = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  have refineAll (t : Finset ι) (hn : ∃ i ∈ t, w i ≠ 0) :
      ∃ a : S, (∃ j ∈ t, a • w j ≠ 0) ∧ ∀ i ∈ t, Marked d i (a • w i) := by
    induction t using Finset.induction_on with
    | empty => simp at hn
    | @insert i t hi ih =>
      by_cases hn' : ∃ j ∈ t, w j ≠ 0
      · obtain ⟨a,⟨j,hj,hj'⟩,ha⟩ := ih hn'
        by_cases hz : a • w i = 0
        · refine ⟨a,⟨j,mem_insert_of_mem hj,hj'⟩,?_⟩
          intro k hk
          rcases mem_insert.mp hk with rfl|hk
          · simp [hz,Marked]
          · exact ha _ hk
        obtain ⟨b,hb,hb'⟩ := h i a hz
        refine ⟨b*a,⟨i,mem_insert_self _ _,by rwa [mul_smul]⟩,?_⟩
        intro k hk
        rw [mul_smul]
        rcases mem_insert.mp hk with rfl|hk
        · exact hb'
        · exact (ha _ hk).scale b
      · push Not at hn'
        have hn₀ : (1:S) • w i ≠ 0 := by
          rw [one_smul]
          obtain ⟨j,hj,hj'⟩ := hn
          rcases mem_insert.mp hj with rfl|hj
          · exact hj'
          · exact (hj' (hn' _ hj)).elim
        obtain ⟨b,hb,hb'⟩ := h i 1 hn₀
        rw [one_smul] at hb hb'
        refine ⟨b,⟨i,mem_insert_self _ _,hb⟩,?_⟩
        intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact hb'
        · simp [hn' _ hk,Marked]
  intro i hi
  by_contra hne
  obtain ⟨a,⟨j,hj,hj'⟩,ha⟩ := refineAll s ⟨i,hi,hne⟩
  have hh := congrArg (fun x => d j (a • x)) hs
  change d j (a • ∑ k ∈ s, w k) = d j (a • (0:X)) at hh
  rw [Finset.smul_sum,map_sum,sum_eq_single_of_mem j hj
    (fun k hk hkj => (ha k hk).2 j hkj.symm),(ha j hj).1,smul_zero,map_zero] at hh
  exact hj' hh

theorem rigidExchange [Module.Injective S X] (N : Submodule S X) (he : EssSub S X N)
    (hn : invariantSub N) (hr : rigidMod S X) : replaceable S N := by
  classical
  intro V _ _ j p hp I B hB ht
  obtain ⟨q,hq⟩ := makeCoords hB ht
  let f (i : I) := p.comp ((q i).comp j)
  have hf : pointFinite f := by
    intro x
    obtain ⟨s,hs⟩ := hq.outside (j x)
    exact ⟨s,fun i hi => by change p (q i (j x)) = 0; rw [hs i hi,map_zero]⟩
  have hk (x) (hx : ∀ i, f i x = 0) : x = 0 := by
    obtain ⟨s,hs⟩ := hq.total (j x)
    have hh := congrArg p (hs s subset_rfl)
    rw [hp,map_sum,sum_eq_zero (fun i _ => (show p (q i (j x)) = 0 from hx i))] at hh
    exact hh.symm
  obtain ⟨g,hd⟩ := markDenseOfRigid hn hr f hf hk
  let d (i : I) := (g i).comp (f i)
  choose r hfix hmark using markLift he hn hd
  let w (i : I) := (r i).comp ((g i).comp (p.comp (q i)))
  have out (i x) (hx : q i x = 0) : w i x = 0 := by
    change r i (g i (p (q i x))) = 0
    rw [hx,map_zero,map_zero,map_zero]
  have hw : pointFinite w := by
    intro x
    obtain ⟨s,hs⟩ := hq.outside x
    exact ⟨s,fun i hi => out i x (hs _ hi)⟩
  let R := pointSum w hw
  have hR (x) : R x = ∑ᶠ i, w i x := rfl
  have ha : ∀ x : N, x ≠ 0 → ∃ a : S, a • x ≠ 0 ∧
      (N.subtype.comp (R.comp j)) (a • x) = (a • x).val := by
    intro x hx
    obtain ⟨a,i,ha,hm⟩ := hd x hx
    have hu (k) : w k (j (a • x)) = r k (d k (a • x)) := rfl
    refine ⟨a,ha,?_⟩
    change (R (j (a • x))).val = _
    rw [hR,finsum_eq_single _ i,hu,show d i (a • x) = a • x from hm.1,hfix _ _ hm]
    intro k hki
    rw [hu,show d k (a • x) = 0 from hm.2 k hki,map_zero]
  obtain ⟨A,hA⟩ := fixedOnDense he _ ha
  have hb : Function.Bijective (R.comp j) := by
    constructor
    · intro x y h
      exact Subtype.ext (A.injective ((hA x).trans ((congrArg N.subtype h).trans (hA y).symm)))
    · intro x
      let y : N := ⟨A.symm x,hn A.symm _ x.property⟩
      exact ⟨y,Subtype.ext ((hA y).symm.trans (A.apply_symm_apply x.val))⟩
  have hker : respects q R.ker := by
    intro i x hx
    obtain ⟨s,hs⟩ := hq.outside x
    have e : (∑ k ∈ s, w k x) = 0 :=
      (trimSum (w:=fun k => w k x) (fun k h => out k x (hs k h))).symm.trans (LinearMap.mem_ker.mp hx)
    have hz : w i x = 0 := by
      by_cases hi : i ∈ s
      · apply independentMarkers (d:=d) (fun k => w k x) _ s e i hi
        intro k a hn'
        have hw' : a • w k x = r k (a • g k (p (q k x))) := (map_smul (r k) a (g k (p (q k x)))).symm
        rw [hw'] at hn' ⊢
        exact hmark k _ hn'
      · exact out _ _ (hs _ hi)
    rw [LinearMap.mem_ker,hR,finsum_eq_single _ i]
    · change r i (g i (p (q i (q i x)))) = 0
      rw [hq.here _ _ (hq.into i x)]
      exact hz
    · intro k hki
      exact out _ _ (hq.other _ _ hki _ (hq.into _ _))
  refine ⟨fun i => B i ⊓ R.ker,fun _ => inf_le_left,?_⟩
  rw [decomposeKer hq hker]
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have e : x = 0 := hb.1 ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    rw [e,map_zero]
  · rw [codisjoint_iff,Submodule.eq_top_iff']
    intro x
    obtain ⟨y,hy⟩ := hb.2 (R x)
    exact Submodule.mem_sup.mpr ⟨_,⟨y,rfl⟩,x-j y,by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]; exact hy.symm,add_sub_cancel _ _⟩

theorem prove_claim_2 : Audit.A3386.claim_2 := by
  intro R M _ _ _ h
  exact exchangeReduction (fun _ _ _ _ => rigidExchange) h

-- Apply exchange in two copies of the module, and read the first
-- coordinate to complement the prescribed summand.
theorem exchangeSummand (h : ExchangeP S X) {N L : Submodule S X} (hn : IsCompl N L)
    {B : ι → Submodule S X} (hi : FamIndep S X ι B) (ht : iSup B = ⊤) :
    ∃ C : ι → Submodule S X, C ≤ B ∧ IsCompl N (iSup C) := by
  let f := LinearMap.inl S X X
  let g := LinearMap.inr S X X
  let p := LinearMap.fst S X X
  let A (i : Option ι) := i.elim g.range (fun k => (B k).map f)
  have he : (⨆ i, A (some i)) = f.range := by
    change (⨆ i, (B i).map f) = _
    rw [← Submodule.map_iSup,ht,Submodule.map_top]
  have ha : FamIndep S (X × X) _ A := by
    rintro (_|i)
    · simp only [iSup_option,ne_eq,not_true_eq_false,iSup_false,reduceCtorEq,
        not_false_eq_true,iSup_true,bot_sup_eq,he]
      exact LinearMap.isCompl_range_inl_inr.symm.disjoint
    · let T := ⨆ j, ⨆ _ : j ≠ i, B j
      have hm : (⨆ j, ⨆ _ : j ≠ some i, A j) ≤ T.comap p := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        cases j with
        | none => rintro _ ⟨x,rfl⟩; exact T.zero_mem
        | some k =>
          rintro _ ⟨x,hx,rfl⟩
          exact (le_iSup₂ (f:=fun j (_ : j ≠ i) => B j) k (by simpa using hj)) hx
      apply Submodule.disjoint_def.mpr
      rintro _ ⟨x,hx,rfl⟩ hy
      rw [Submodule.disjoint_def.mp (hi i) _ hx (hm hy),map_zero]
  have hb : iSup A = ⊤ := by
    rw [iSup_option,he]
    exact LinearMap.isCompl_range_inl_inr.symm.sup_eq_top
  have hc : IsCompl (N.prod L) (L.prod N) := by
    constructor
    · rw [disjoint_iff,Submodule.prod_inf_prod,hn.inf_eq_bot,hn.symm.inf_eq_bot,Submodule.prod_bot]
    · rw [codisjoint_iff,Submodule.prod_sup_prod,hn.sup_eq_top,hn.symm.sup_eq_top,Submodule.prod_top]
  obtain ⟨D,hd,_,hj⟩ := h _ _ _ _ A hc ha hb
    ⟨(N.prodEquiv L).trans (N.prodEquivOfIsCompl L hn)⟩
  let C (i) := (D (some i)).map p
  refine ⟨C,?_,?_,?_⟩
  · rintro i _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hd _ hz
    exact hy
  · have hm : iSup C ≤ (iSup D).comap f := by
      refine iSup_le fun i => ?_
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨y,hy,he⟩ := hd _ hz
      rw [← he] at hz ⊢
      exact le_iSup D _ hz
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact congrArg Prod.fst (Submodule.disjoint_def.mp hj.disjoint (f x)
      ⟨hx,L.zero_mem⟩ (hm hy))
  · have hm : iSup D ≤ (iSup C).comap p := by
      refine iSup_le fun i z hz => ?_
      cases i with
      | none =>
        obtain ⟨y,rfl⟩ := hd _ hz
        exact (iSup C).zero_mem
      | some k => exact le_iSup C k ⟨z,hz,rfl⟩
    rw [codisjoint_iff,Submodule.eq_top_iff']
    intro x
    have hx : f x ∈ N.prod L ⊔ iSup D := by rw [hj.sup_eq_top]; trivial
    obtain ⟨z,hz,w,hw,hx'⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨z.1,hz.1,p w,hm hw,congrArg p hx'⟩

theorem prove_claim_4 : Audit.A3386.claim_4 := by
  intro R M _ _ _ h I B hi ht he N hN
  obtain ⟨L,hl⟩ := hN
  obtain ⟨C,hc,hj⟩ := exchangeSummand (prove_claim_2 R M h) hl hi ht
  have hp (i) : C i = ⊥ ∨ C i = B i := by
    let T := ⨆ j, ⨆ _ : j ≠ i, C j
    have hr : C i ⊔ T = iSup C := (iSup_split_single C i).symm
    apply he i _ (hc i)
    refine ⟨(T ⊔ N) ⊓ B i,inf_le_right,?_,?_⟩
    · rw [← sup_inf_assoc_of_le _ (hc i),← sup_assoc,hr,hj.symm.sup_eq_top,top_inf_eq]
    · apply disjoint_iff.mp
      apply Submodule.disjoint_def.mpr
      intro x hx hy
      obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hy.1
      have hz' : z ∈ iSup C := by
        rw [← hr]
        rw [← e] at hx
        simpa using (C i ⊔ T).sub_mem (Submodule.mem_sup_left hx)
          (Submodule.mem_sup_right hy)
      rw [Submodule.disjoint_def.mp hj.disjoint _ hz hz',add_zero] at e
      exact Submodule.disjoint_def.mp (famMono hi hc i) _ hx (e ▸ hy)
  have eq : (⨆ i ∈ {i | C i = B i}, B i) = iSup C := by
    apply le_antisymm
    · exact iSup_le fun i => iSup_le fun h => (show B i ≤ C i from h.ge).trans (le_iSup C i)
    · refine iSup_le fun i => ?_
      rcases hp i with h|h
      · rw [h]; exact bot_le
      · exact h.le.trans (le_iSup₂ (f:=fun j (_ : j ∈ {k | C k = B k}) => B j) i h)
  exact ⟨_,eq.symm ▸ hj⟩

end Sub.S8084
