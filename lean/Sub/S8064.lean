import Mathlib
import Audit.A3386

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8064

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

def preserves (i : P →ₗ[S] X) (f : X →ₗ[S] X) : Prop :=
  ∀ x, ∃ y, f (i x) = i y

theorem liftPreserved {i : P →ₗ[S] X} (hi : Function.Injective i)
    {f : X →ₗ[S] X} (h : preserves i f) :
    ∃ g : P →ₗ[S] P, ∀ x, f (i x) = i (g x) := by
  choose g hg using h
  refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
  · intro x y
    apply hi
    rw [← hg,map_add,map_add,hg,hg,map_add]
  · intro a x
    apply hi
    change i (g (a • x)) = i (a • g x)
    rw [← hg,map_smul,map_smul,hg,map_smul]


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

def axisFree (z : X × X) := z.1 = 0 ↔ z.2 = 0

def firstAxis (H : Submodule S (X × X)) := (LinearMap.fst S X X).comp H.subtype
def secondAxis (H : Submodule S (X × X)) := (LinearMap.snd S X X).comp H.subtype

theorem bothInj {H : Submodule S (X × X)} (h : ∀ z ∈ H, axisFree z) :
    Function.Injective (firstAxis H) ∧ Function.Injective (secondAxis H) := by
  constructor
  · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    exact fun x hx => Subtype.ext (Prod.ext hx ((h x x.property).mp hx))
  · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    exact fun x hx => Subtype.ext (Prod.ext ((h x x.property).mpr hx) hx)

def noTransfer (D F : Submodule S X) : Prop :=
  ∀ (L : Submodule S X) (f : X →ₗ[S] X), Disjoint L D → Disjoint (L.map f) F →
    (∀ x ∈ L, f x = 0 → x = 0) → L = ⊥

-- A new graph between unmatched parts would strictly enlarge a maximal
-- graph of an isomorphism between two submodules.
theorem maximalMatching {H : Submodule S (X × X)}
    (h : Maximal (fun U : Submodule S (X × X) => ∀ z ∈ U, axisFree z) H) :
    noTransfer (firstAxis H).range (secondAxis H).range := by
  intro L f hD hF hfi
  let g := (LinearMap.id : X →ₗ[S] X).prod f
  have he : H ⊔ L.map g ≤ H := by
    apply h.2 _ le_sup_left
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
    change y.1 + w = 0 ↔ y.2 + f w = 0
    constructor
    · intro hn
      have h₀ : w = 0 := by
        apply Submodule.disjoint_def.mp hD _ hw
        exact ⟨-(⟨y,hy⟩:H),by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hn).symm⟩
      rw [h₀,add_zero] at hn
      rw [h₀,map_zero,add_zero]
      exact (h.1 _ hy).mp hn
    · intro hn
      have h₀ : f w = 0 := by
        apply Submodule.disjoint_def.mp hF _ (Submodule.mem_map_of_mem hw)
        exact ⟨-(⟨y,hy⟩:H),by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hn).symm⟩
      rw [h₀,add_zero] at hn
      rw [hfi _ hw h₀,add_zero]
      exact (h.1 _ hy).mpr hn
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hg : g x ∈ H := he (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx))
  exact Submodule.disjoint_def.mp hD _ hx ⟨⟨g x,hg⟩,rfl⟩

def orbitStage (U F : Submodule S X) (t : X →ₗ[S] X) : ℕ → Submodule S X
  | 0 => ⊥
  | k+1 => U ⊔ ((orbitStage U F t k) ⊓ F).map t

def orbitSum (U F : Submodule S X) (t : X →ₗ[S] X) :=
  ⨆ k : ℕ, orbitStage U F t k

theorem memOrbit {U F : Submodule S X} {t : X →ₗ[S] X} {x : X} :
    x ∈ orbitSum U F t ↔ ∃ k : ℕ, x ∈ orbitStage U F t k := by
  have h : Monotone (orbitStage U F t) := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => rw [orbitStage]; exact bot_le
    | succ k ih =>
      conv_lhs => rw [orbitStage]
      conv_rhs => rw [orbitStage]
      exact sup_le_sup le_rfl (Submodule.map_mono (inf_le_inf_right _ ih))
  exact Submodule.mem_iSup_of_directed _ h.directed_le

theorem orbitSeed (U F : Submodule S X) (t : X →ₗ[S] X) : U ≤ orbitSum U F t := by
  intro x hx
  apply memOrbit.mpr
  exact ⟨1,by rw [orbitStage]; exact Submodule.mem_sup_left hx⟩

theorem orbitStep {U F : Submodule S X} {t : X →ₗ[S] X} {x : X}
    (h : x ∈ orbitSum U F t ⊓ F) : t x ∈ orbitSum U F t := by
  obtain ⟨k,hk⟩ := memOrbit.mp h.1
  apply memOrbit.mpr
  refine ⟨k+1,?_⟩
  rw [orbitStage]
  exact Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨hk,h.2⟩)

theorem orbitTrivial {D F U : Submodule S X} (h : noTransfer D F) (hu : Disjoint U D)
    {t : X →ₗ[S] X} (ht : ∀ x ∈ F, t x ∈ D) (hi : ∀ x ∈ F, t x = 0 → x = 0)
    (k : ℕ) (L : Submodule S X) (f : X →ₗ[S] X) (hL : L ≤ orbitStage U F t k)
    (hF : Disjoint (L.map f) F) (hf : ∀ x ∈ L, f x = 0 → x = 0) : L = ⊥ := by
  induction k generalizing L f with
  | zero =>
    rw [orbitStage] at hL
    exact bot_unique hL
  | succ k ih =>
    let K := (orbitStage U F t k ⊓ F) ⊓ L.comap t
    have hK : K = ⊥ := by
      apply ih K (f.comp t) (inf_le_left.trans inf_le_left)
      · apply hF.mono_left
        intro x hx
        obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
        exact ⟨t z,hz.2,rfl⟩
      · intro x hx he
        exact hi x hx.1.2 (hf (t x) hx.2 he)
    apply h L f _ hF hf
    apply Submodule.disjoint_def.mpr
    intro x hx hD
    have hm := hL hx
    rw [orbitStage] at hm
    obtain ⟨u,hu',v,hv,hx'⟩ := Submodule.mem_sup.mp hm
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hv
    have hub : u = 0 := Submodule.disjoint_def.mp hu u hu'
      (by rw [← hx'] at hD; simpa using D.sub_mem hD (ht z hz.2))
    rw [hub,zero_add] at hx'
    have hz' : z ∈ K := ⟨hz,show t z ∈ L from hx'.symm ▸ hx⟩
    rw [hK,Submodule.mem_bot] at hz'
    rw [← hx',hz',map_zero]

theorem denseOrbit {D F U : Submodule S X} (h : noTransfer D F) (hu : Disjoint U D)
    {t : X →ₗ[S] X} (ht : ∀ x ∈ F, t x ∈ D) (hi : ∀ x ∈ F, t x = 0 → x = 0)
    {x : X} (hx : x ∈ orbitSum U F t) (hn : x ≠ 0) :
    ∃ r : S, r • x ∈ F ∧ r • x ≠ 0 := by
  obtain ⟨k,hk⟩ := memOrbit.mp hx
  let L := Submodule.span S {x}
  have hL : L ≤ orbitStage U F t k := (Submodule.span_singleton_le_iff_mem _ _).mpr hk
  have hn' : L ⊓ F ≠ ⊥ := by
    intro hz
    apply hn
    apply (Submodule.span_singleton_eq_bot (R:=S)).mp
    apply orbitTrivial h hu ht hi k L LinearMap.id hL
    · rw [Submodule.map_id,disjoint_iff]
      exact hz
    · exact fun _ _ h => h
  obtain ⟨y,⟨hy,hy'⟩,hn''⟩ := (Submodule.ne_bot_iff _).mp hn'
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a,hy',hn''⟩

theorem essentialInsideSum {W C F : Submodule S X} (hw : Disjoint W C)
    (he : EssSub S X (W ⊔ C)) (hf : ∀ x ∈ C, x ≠ 0 → ∃ r : S, r • x ∈ F ∧ r • x ≠ 0) :
    EssSub S X ((C ⊓ F) ⊔ W) := by
  apply (essentialIff _).mpr
  intro x hx
  obtain ⟨a,hm,hn⟩ := (essentialIff _).mp he x hx
  obtain ⟨w,h₁,c,h₂,hc⟩ := Submodule.mem_sup.mp hm
  by_cases hz : c = 0
  · rw [hz,add_zero] at hc
    exact ⟨a,Submodule.mem_sup_right (hc ▸ h₁),hn⟩
  obtain ⟨b,hb,hb'⟩ := hf c h₂ hz
  refine ⟨b*a,?_,?_⟩
  · rw [mul_smul,← hc,smul_add,add_comm]
    exact Submodule.mem_sup.mpr ⟨_,⟨C.smul_mem b h₂,hb⟩,_,W.smul_mem b h₁,rfl⟩
  · rw [mul_smul,← hc,smul_add]
    intro hh
    exact hb' (Submodule.disjoint_def.mp hw _ (by
      rw [eq_neg_of_add_eq_zero_right hh]; exact W.neg_mem (W.smul_mem b h₁))
      (C.smul_mem b h₂))

theorem splitSurjective [Module.Injective S X] (hd : EndDirectlyFinite S X)
    (f : X →ₗ[S] X) (hf : Function.Injective f) : Function.Surjective f := by
  obtain ⟨g,hg⟩ := Module.Injective.out f hf (LinearMap.id : X →ₗ[S] X)
  have hgf : g*f = 1 := LinearMap.ext hg
  exact fun x => ⟨g x,LinearMap.congr_fun (hd f g hgf) x⟩

-- If an unmatched U existed, shifting the successive copies of U
-- on their essential domains would give a proper split embedding.
theorem fullDomain [Module.Injective S X] (hd : EndDirectlyFinite S X)
    {D F : Submodule S X} (h : noTransfer D F)
    {t : X →ₗ[S] X} (ht : ∀ x ∈ F, t x ∈ D) (hi : ∀ x ∈ F, t x = 0 → x = 0) :
    EssSub S X D := by
  intro U hn hb
  have hu : Disjoint U D := Disjoint.symm (disjoint_iff.mpr hb)
  let C := orbitSum U F t
  obtain ⟨W,hw,he⟩ := enlargeEssential C
  have hsum : EssSub S X ((C ⊓ F) ⊔ W) :=
    essentialInsideSum hw he (fun _ hx => denseOrbit h hu ht hi hx)
  obtain ⟨v,hv,hw'⟩ := extendBySum (C ⊓ F) W (hw.symm.mono_left inf_le_left) t LinearMap.id
  have key (x : X) (hx : x ∈ (C ⊓ F) ⊔ W) (hy : v x ∈ U) : x = 0 := by
    obtain ⟨z,hz,w,hwz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,hv _ hz,hw' _ hwz,LinearMap.id_apply] at hy
    have hc : t z + w ∈ C := orbitSeed U F t hy
    have h₀ : w = 0 := Submodule.disjoint_def.mp hw _ hwz
      (by simpa using C.sub_mem hc (orbitStep (U:=U) (F:=F) (t:=t) hz))
    rw [h₀,add_zero] at hy ⊢
    exact hi z hz.2 (Submodule.disjoint_def.mp hu _ hy (ht z hz.2))
  have hv' := injOnEssential hsum v (fun x hx hz => key x hx (by rw [hz]; exact U.zero_mem))
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨y,rfl⟩ := splitSurjective hd v hv' x
  obtain ⟨a,ha,ha'⟩ := (essentialIff _).mp hsum y (by intro h; rw [h,map_zero] at hx'; contradiction)
  exact ha' (key _ ha (by rw [map_smul]; exact U.smul_mem _ hx))

theorem extendEmbedding [Module.Injective S X] (hd : EndDirectlyFinite S X)
    (i f : Y →ₗ[S] X) (hi : Function.Injective i) (hf : Function.Injective f) :
    ∃ A : X ≃ₗ[S] X, ∀ y, A (i y) = f y := by
  have hstart : ∀ z ∈ (i.prod f).range, axisFree z := by
    rintro _ ⟨y,rfl⟩
    change i y = 0 ↔ f y = 0
    conv_lhs => rw [← map_zero i,hi.eq_iff]
    rw [← map_zero f,hf.eq_iff]
  obtain ⟨H,hh,hmax⟩ := maximalPointwise axisFree _ hstart
  obtain ⟨ha,hb⟩ := bothInj hmax.1
  obtain ⟨t,ht⟩ := Module.Injective.out _ hb (firstAxis H)
  obtain ⟨s,hs⟩ := Module.Injective.out _ ha (secondAxis H)
  have he : EssSub S X (firstAxis H).range := by
    apply fullDomain hd (maximalMatching hmax) (t:=t)
    · rintro _ ⟨z,rfl⟩
      exact ⟨z,(ht z).symm⟩
    · rintro _ ⟨z,rfl⟩ hz
      rw [ht] at hz
      rw [ha (hz.trans (map_zero _).symm),map_zero]
  have hin : Function.Injective s := by
    apply injOnEssential he
    rintro _ ⟨z,rfl⟩ hz
    rw [hs] at hz
    rw [hb (hz.trans (map_zero _).symm),map_zero]
  refine ⟨LinearEquiv.ofBijective s ⟨hin,splitSurjective hd s hin⟩,?_⟩
  intro y
  exact hs ⟨(i.prod f) y,hh ⟨y,rfl⟩⟩

theorem restrictionUnit {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (A : X ≃ₗ[S] X) (f : Module.End S P) (hf : ∀ x, A (i x) = i (f x)) : IsUnit f := by
  obtain ⟨g,hg⟩ := liftPreserved h.1 (f:=A.symm.toLinearMap) (ha X i h A.symm)
  have he (x : P) : A.symm (i x) = i (g x) := hg x
  have hgf : g*f = 1 := by
    apply LinearMap.ext
    intro x
    apply h.1
    rw [mul_apply_eq_comp,one_apply_eq_self,← he,← hf,A.symm_apply_apply]
  have hfg : f*g = 1 := by
    apply LinearMap.ext
    intro x
    apply h.1
    rw [mul_apply_eq_comp,one_apply_eq_self,← hf,← he,A.apply_symm_apply]
  exact ⟨⟨f,g,hfg,hgf⟩,rfl⟩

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

theorem residualFinite {H : Submodule S (X × X)} (h : Maximal separatedPair H)
    {q : X →ₗ[S] (Y × Y)}
    (he : ∀ x ∈ H, ∀ y ∈ H, q (x.1+y.2) = 0 → x = 0 ∧ y = 0) :
    EndDirectlyFinite S q.ker := by
  intro s t ht
  have hts (x) : t (s x) = x := LinearMap.congr_fun ht x
  let u := q.ker.subtype.comp t.ker.subtype
  let v := q.ker.subtype.comp (s.comp t.ker.subtype)
  let L := (u.prod v).range
  have hs : separatedPair (H ⊔ L) := by
    intro x h₁ y h₂
    obtain ⟨x,hx,a,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h₁
    obtain ⟨y,hy,b,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h₂
    intro hab
    change (x.1 + a.val.val) + (y.2 + (s b.val).val) = 0 at hab
    rw [add_add_add_comm] at hab
    have hz := congrArg q hab
    rw [map_add,map_add q a.val.val,show q a.val.val = 0 from a.val.property,
      show q (s b.val).val = 0 from (s b.val).property,add_zero,add_zero,map_zero] at hz
    obtain ⟨ex,ey⟩ := he x hx y hy hz
    subst x
    subst y
    have hh : a.val + s b.val = 0 := Subtype.ext (by simpa using hab)
    have hb := congrArg t hh
    rw [map_add,show t a.val = 0 from a.property,zero_add,hts,map_zero] at hb
    have bz : b = 0 := Subtype.ext hb
    rw [hb,map_zero,add_zero] at hh
    have az : a = 0 := Subtype.ext hh
    simp [az,bz]
  have hle : H ⊔ L ≤ H := h.2 hs le_sup_left
  have hit : Function.Injective t := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    let z := (u.prod v) (⟨x,hx⟩:t.ker)
    have hz : z ∈ H := hle (Submodule.mem_sup_right ⟨_,rfl⟩)
    have hn : z = 0 := (he z hz 0 H.zero_mem (by
      change q (x.val+0) = 0
      rw [add_zero]; exact x.property)).1
    exact Subtype.ext (congrArg Prod.fst hn)
  exact LinearMap.ext fun x => hit (hts (t x))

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

theorem preserves.add {i : P →ₗ[S] X} {f g : Module.End S X}
    (hf : preserves i f) (hg : preserves i g) : preserves i (f+g) := by
  intro x
  obtain ⟨y,h₁⟩ := hf x
  obtain ⟨z,h₂⟩ := hg x
  exact ⟨y+z,by rw [LinearMap.add_apply,h₁,h₂,map_add]⟩

theorem preserves.sub {i : P →ₗ[S] X} {f g : Module.End S X}
    (hf : preserves i f) (hg : preserves i g) : preserves i (f-g) := by
  intro x
  obtain ⟨y,h₁⟩ := hf x
  obtain ⟨z,h₂⟩ := hg x
  exact ⟨y-z,by rw [LinearMap.sub_apply,h₁,h₂,map_sub]⟩

theorem preserves.mul {i : P →ₗ[S] X} {f g : Module.End S X}
    (hf : preserves i f) (hg : preserves i g) : preserves i (f*g) := by
  intro x
  obtain ⟨y,h₁⟩ := hg x
  obtain ⟨z,h₂⟩ := hf y
  exact ⟨z,by rw [mul_apply_eq_comp,h₁,h₂]⟩

theorem preserveNil {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (f : Module.End S X) (hf : f*f = 0) : preserves i f := by
  have hu : IsUnit (1+f) := by
    exact ⟨⟨1+f,1-f,by rw [add_mul,one_mul,mul_sub,mul_one,hf,sub_zero,sub_add_cancel],
      by rw [mul_add,mul_one,sub_mul,one_mul,hf,sub_zero,sub_add_cancel]⟩,rfl⟩
  have h' : preserves i (1+f) := ha X i h
    (LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hu))
  have hid : preserves i (1 : Module.End S X) := fun x => ⟨x,rfl⟩
  simpa only [add_sub_cancel_left] using h'.sub hid

-- In the endomorphism ring a pair of square-zero transfers
-- makes every map through the corresponding summand preserve P.
theorem preserveBlock {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (a b f : Module.End S X) (aa : a*a = 0) (bb : b*b = 0) (aba : a*b*a = a) :
    preserves i ((a*b)*f) ∧ preserves i (f*(a*b)) := by
  let e := a*b
  have ee : e*e = e := by unfold e; rw [← mul_assoc,aba]
  have e₁ : (1-e)*e = 0 := by rw [sub_mul,one_mul,ee,sub_self]
  have e₂ : e*(1-e) = 0 := by rw [mul_sub,mul_one,ee,sub_self]
  have ae : a*e = 0 := by unfold e; rw [← mul_assoc,aa,zero_mul]
  have eb : e*b = 0 := by unfold e; rw [mul_assoc,bb,mul_zero]
  constructor
  · have h₁ := preserveNil h ha (e*f*(1-e)) (by
      rw [mul_assoc,← mul_assoc (1-e),← mul_assoc (1-e),e₁,zero_mul,zero_mul,mul_zero])
    have h₂ := preserveNil h ha (e*f*a) (by
      rw [mul_assoc,← mul_assoc a,← mul_assoc a,ae,zero_mul,zero_mul,mul_zero])
    have hp := h₁.add (h₂.mul (preserveNil h ha b bb))
    rw [mul_assoc (e*f) a,mul_sub,mul_one,sub_add_cancel] at hp
    exact hp
  · have h₁ := preserveNil h ha ((1-e)*f*e) (by
      rw [mul_assoc,← mul_assoc e,← mul_assoc e,e₂,zero_mul,zero_mul,mul_zero])
    have h₂ := preserveNil h ha (b*f*e) (by
      rw [mul_assoc,← mul_assoc e,← mul_assoc e,eb,zero_mul,zero_mul,mul_zero])
    have hp := h₁.add ((preserveNil h ha a aa).mul h₂)
    rw [← mul_assoc a,← mul_assoc a,sub_mul,one_mul,sub_mul,sub_add_cancel] at hp
    exact hp

def factorStable (i : P →ₗ[S] X) (Y : Type v) [AddCommGroup Y] [Module S Y] :=
  ∀ (a : Y →ₗ[S] X) (b : X →ₗ[S] Y), preserves i (a.comp b)

theorem pairStable {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (j : (Y × Y) →ₗ[S] X) (q : X →ₗ[S] (Y × Y)) (hq : ∀ y, q (j y) = y) :
    factorStable i (Y × Y) := by
  let a := j.comp ((LinearMap.inl S Y Y).comp ((LinearMap.snd S Y Y).comp q))
  let b := j.comp ((LinearMap.inr S Y Y).comp ((LinearMap.fst S Y Y).comp q))
  have ha' (x) : a x = j ((q x).2,0) := rfl
  have hb' (x) : b x = j (0,(q x).1) := rfl
  have aa : a*a = 0 := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,ha',ha',hq]
    exact map_zero j
  have bb : b*b = 0 := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,hb',hb',hq]
    exact map_zero j
  have aba : a*b*a = a := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,ha',hb',ha',hq,hq]
  have bab : b*a*b = b := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hb',ha',hb',hq,hq]
  have e : a*b+b*a = j.comp q := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,ha',hb',hb',ha',hq,hq,
      ← map_add,LinearMap.comp_apply]
    simp
  intro u v
  have hu : preserves i (u.comp q) := by
    have ht := (preserveBlock h ha a b (u.comp q) aa bb aba).2.add
      (preserveBlock h ha b a (u.comp q) bb aa bab).2
    rw [← mul_add,e] at ht
    have he : u.comp q * j.comp q = u.comp q := by
      apply LinearMap.ext
      intro x
      rw [mul_apply_eq_comp,LinearMap.comp_apply,LinearMap.comp_apply,hq]
      rfl
    rwa [he] at ht
  have hv : preserves i (j.comp v) := by
    have ht := (preserveBlock h ha a b (j.comp v) aa bb aba).1.add
      (preserveBlock h ha b a (j.comp v) bb aa bab).1
    rw [← add_mul,e] at ht
    have he : j.comp q * j.comp v = j.comp v := by
      apply LinearMap.ext
      intro x
      rw [mul_apply_eq_comp,LinearMap.comp_apply,LinearMap.comp_apply,hq]
    rwa [he] at ht
  have he : u.comp q * j.comp v = u.comp v := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,LinearMap.comp_apply,LinearMap.comp_apply,hq]
    rfl
  exact he ▸ hu.mul hv

theorem fixedKernel [Module.Injective S X] (f : Module.End S X) (hf : EssSub S X f.ker) :
    Function.Bijective (1+f : Module.End S X) := by
  apply autoOnEssential f.ker.subtype f.ker.subtype_injective
    (by rw [Submodule.range_subtype]; exact hf) _ (LinearEquiv.refl S _)
  intro x
  change x.val + f x.val = x.val
  rw [show f x.val = 0 from x.property,add_zero]

theorem kernelStable {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (f : Module.End S X) (hf : EssSub S X f.ker) : preserves i f := by
  let _ := h.2.1
  have h' : preserves i (1+f) := ha X i h (LinearEquiv.ofBijective _ (fixedKernel f hf))
  have hid : preserves i (1 : Module.End S X) := fun x => ⟨x,rfl⟩
  simpa only [add_sub_cancel_left] using h'.sub hid

def realizable (i : P →ₗ[S] X) (u g : Y →ₗ[S] X) : Prop :=
  ∃ f : X →ₗ[S] X, preserves i f ∧ ∀ y, f (u y) = g y

theorem repairEssential {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    {u g : Y →ₗ[S] X} (hu : Function.Injective u) (hg : EssSub S Y g.ker) :
    realizable i u g := by
  let _ := h.2.1
  obtain ⟨r,hr⟩ := Module.Injective.out u hu g
  obtain ⟨W,hw,he⟩ := enlargeEssential u.range
  obtain ⟨f,hf,h₀⟩ := extendBySum _ _ hw.symm r 0
  have hfu (y) : f (u y) = g y := (hf _ ⟨y,rfl⟩).trans (hr y)
  refine ⟨f,kernelStable h ha _ ?_,hfu⟩
  have ht : EssSub S X ((u.range ⊓ f.ker) ⊔ W) := by
    apply essentialInsideSum hw he
    rintro _ ⟨y,rfl⟩ hy
    have hn : y ≠ 0 := by intro h; rw [h,map_zero] at hy; contradiction
    obtain ⟨a,hy',hn'⟩ := (essentialIff _).mp hg y hn
    refine ⟨a,?_,?_⟩
    · rw [LinearMap.mem_ker,← map_smul,hfu]
      exact hy'
    · rw [← map_smul,← map_zero u]
      exact fun h => hn' (hu h)
  have hk : (u.range ⊓ f.ker) ⊔ W ≤ f.ker :=
    sup_le inf_le_right (fun x hx => h₀ x hx)
  intro K hn hz
  exact ht K hn (bot_unique ((inf_le_inf_right K hk).trans hz.le))

theorem combineMaps {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    {u g : Y →ₗ[S] X} (hu : Function.Injective u) {L K : Submodule S Y}
    (he : EssSub S Y (L ⊔ K)) (v : X →ₗ[S] X) (hv : preserves i v)
    (hl : ∀ y ∈ L, v (u y) = g y) (hk : ∀ y ∈ K, v (u y) = g y) : realizable i u g := by
  have hm : L ⊔ K ≤ (g - v.comp u).ker := by
    apply sup_le
    · exact fun y hy => sub_eq_zero.mpr (hl y hy).symm
    · exact fun y hy => sub_eq_zero.mpr (hk y hy).symm
  have hd : EssSub S Y (g - v.comp u).ker := by
    intro C hn hz
    exact he C hn (bot_unique ((inf_le_inf_right C hm).trans hz.le))
  obtain ⟨f,hf,hf'⟩ := repairEssential h ha hu hd
  refine ⟨f+v,hf.add hv,?_⟩
  intro y
  rw [LinearMap.add_apply,hf',LinearMap.sub_apply,LinearMap.comp_apply,sub_add_cancel]

theorem extendComplement {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    {u g : Y →ₗ[S] X} (hu : Function.Injective u)
    (q : X →ₗ[S] Z) (hz : factorStable i Z)
    (hk : realizable i (u.comp (q.comp u).ker.subtype) (g.comp (q.comp u).ker.subtype)) :
    realizable i u g := by
  let _ := h.2.1
  let K := (q.comp u).ker
  obtain ⟨v,hv,hv'⟩ := hk
  obtain ⟨L,hl,he⟩ := enlargeEssential K
  have hm : Function.Injective ((q.comp u).comp L.subtype) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    exact fun x hx => Subtype.ext (Submodule.disjoint_def.mp hl _ x.property hx)
  obtain ⟨f,hf⟩ := Module.Injective.out _ hm ((g-v.comp u).comp L.subtype)
  apply combineMaps h ha hu he (v+f.comp q) (hv.add (hz _ _))
  · intro y hy
    have ht : f (q (u y)) = g y-v (u y) := hf ⟨y,hy⟩
    rw [LinearMap.add_apply,LinearMap.comp_apply,ht,add_sub_cancel]
  · intro y hy
    rw [LinearMap.add_apply,LinearMap.comp_apply,show q (u y) = 0 from hy,map_zero,add_zero]
    exact hv' ⟨y,hy⟩

theorem separateData [Module.Injective S X] {u : Y →ₗ[S] X} (hu : Function.Injective u)
    {K L : Submodule S Y} (hd : Disjoint K L) (g : Y →ₗ[S] X) :
    ∃ f : X →ₗ[S] X, (∀ x ∈ K, f (u x) = g x) ∧ (∀ x ∈ L, f (u x) = 0) := by
  obtain ⟨r,hr⟩ := Module.Injective.out u hu g
  have he : Disjoint (K.map u) (L.map u) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    rw [hu he] at hy
    rw [Submodule.disjoint_def.mp hd _ hx hy,map_zero]
  obtain ⟨f,hf,hf'⟩ := extendBySum _ _ he r 0
  exact ⟨f,fun x hx => (hf _ (Submodule.mem_map_of_mem hx)).trans (hr x),
    fun x hx => hf' _ (Submodule.mem_map_of_mem hx)⟩

theorem liftDiagonal {C : Submodule S X} (t : X →ₗ[S] C)
    (ht : ∀ x : C, t x.val = x) (A : C ≃ₗ[S] C) :
    ∃ V : X ≃ₗ[S] X, ∀ x, t (V x) = A (t x) := by
  let v := (LinearMap.id : X →ₗ[S] X) +
    C.subtype.comp ((A.toLinearMap - LinearMap.id).comp t)
  have hv (x) : v x = x + (A (t x) - t x).val := rfl
  have hv' (x) : t (v x) = A (t x) := by rw [hv,map_add,ht,add_sub_cancel]
  have hi : Function.Injective v := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have he := congrArg t (LinearMap.mem_ker.mp hx)
    rw [hv',map_zero] at he
    have hz : t x = 0 := A.injective (he.trans (map_zero _).symm)
    rw [LinearMap.mem_ker,hv,hz,map_zero,sub_zero,Submodule.coe_zero,add_zero] at hx
    exact hx
  have hs : Function.Surjective v := by
    intro y
    refine ⟨y+(A.symm (t y)-t y).val,?_⟩
    rw [hv,map_add,ht,add_sub_cancel,A.apply_symm_apply]
    simp only [Submodule.coe_sub]
    abel
  exact ⟨LinearEquiv.ofBijective v ⟨hi,hs⟩,hv'⟩

-- On the directly finite summand, match the injective part of the
-- projected map by an automorphism. The remaining piece factors
-- through the paired copies and can be corrected independently.
theorem diagonalExtension {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    {u g : Y →ₗ[S] X} (hu : Function.Injective u) (hg : Function.Injective g)
    (j : Z →ₗ[S] X) (q : X →ₗ[S] Z) (hz : factorStable i Z)
    (t : X →ₗ[S] q.ker) (ht : ∀ x : q.ker, t x.val = x)
    (hs : ∀ x, (t x).val + j (q x) = x)
    (hc : Module.Injective S q.ker) (hd : EndDirectlyFinite S q.ker)
    (hqu : ∀ x, q (u x) = 0) : realizable i u g := by
  let _ := h.2.1
  let K := (t.comp g).ker
  obtain ⟨L,hl,he⟩ := enlargeEssential K
  have hm : Function.Injective ((t.comp g).comp L.subtype) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    exact fun x hx => Subtype.ext (Submodule.disjoint_def.mp hl _ x.property hx)
  have hu' : Function.Injective (t.comp u) := by
    intro x y hxy
    have hval (z : Y) : ((t.comp u) z).val = u z := by
      simpa only [hqu,map_zero,add_zero,LinearMap.comp_apply] using hs (u z)
    exact hu (by rw [← hval x,← hval y,hxy])
  obtain ⟨A,hA⟩ := extendEmbedding hd ((t.comp u).comp L.subtype) _
    (hu'.comp L.subtype_injective) hm
  obtain ⟨V,hV⟩ := liftDiagonal t ht A
  have hv : preserves i V.toLinearMap := ha X i h V
  obtain ⟨F,hF⟩ := Module.Injective.out u hu (g-V.toLinearMap.comp u)
  let w := V.toLinearMap + j.comp (q.comp F)
  have hw : preserves i w := hv.add (hz j (q.comp F))
  have hw' (y : Y) (hy : y ∈ L) : w (u y) = g y := by
    have ht' : t (F (u y)) = 0 := by
      have hy' : A (t (u y)) = t (g y) := hA ⟨y,hy⟩
      rw [hF,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
      exact sub_eq_zero.mpr ((hV _).trans hy').symm
    have hv' := hs (F (u y))
    rw [ht',Submodule.coe_zero,zero_add] at hv'
    change V (u y) + j (q (F (u y))) = g y
    rw [hv',hF,LinearMap.sub_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,add_sub_cancel]
  have hi : Function.Injective ((q.comp g).comp K.subtype) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have hz' := hs (g x.val)
    rw [show t (g x.val) = 0 from x.property,show q (g x.val) = 0 from hx,
      Submodule.coe_zero,map_zero,add_zero] at hz'
    exact Subtype.ext (hg (hz'.symm.trans (map_zero _).symm))
  obtain ⟨B,hB⟩ := Module.Injective.out _ hi ((g-w.comp u).comp K.subtype)
  obtain ⟨R,hK,hL⟩ := separateData hu hl.symm g
  apply combineMaps h ha hu he (w+B.comp (q.comp R)) (hw.add (hz _ _))
  · intro y hy
    rw [LinearMap.add_apply,hw' y hy,LinearMap.comp_apply,LinearMap.comp_apply,hL y hy,
      map_zero,map_zero,add_zero]
  · intro y hy
    have hb : B (q (g y)) = g y - w (u y) := hB ⟨y,hy⟩
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hK y hy,hb,add_sub_cancel]

theorem partialInverse {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    {u g : Y →ₗ[S] X} (hu : Function.Injective u) (hg : Function.Injective g) :
    realizable i u g := by
  let _ := h.2.1
  obtain ⟨H,hH⟩ := maximalPair S X
  obtain ⟨U,_,_,k,hk⟩ := getHull S H
  obtain ⟨j,q,hq,he⟩ := enlargePair hH.1 k hk
  obtain ⟨t,ht,hs,hc⟩ := residualStructure j q hq
  have hz := pairStable h ha j q hq
  apply extendComplement h ha hu q hz
  exact diagonalExtension h ha (hu.comp (q.comp u).ker.subtype_injective)
    (hg.comp (q.comp u).ker.subtype_injective) j q hz t ht hs hc (residualFinite hH he)
    (fun x => x.property)

theorem essentialMapped {i : P →ₗ[S] X} (h : IsInjHull S P X i)
    {N : Submodule S P} (he : EssSub S P N) : EssSub S X (N.map i) := by
  apply (essentialIff _).mpr
  intro x hx
  obtain ⟨r,⟨z,hz⟩,hn⟩ := (essentialIff _).mp h.2.2 x hx
  have h₀ : z ≠ 0 := by
    intro e
    rw [e,map_zero] at hz
    exact hn hz.symm
  obtain ⟨s,hs,hn'⟩ := (essentialIff _).mp he z h₀
  refine ⟨s*r,?_,?_⟩
  · rw [mul_smul,← hz,← map_smul]
    exact Submodule.mem_map_of_mem hs
  · rw [mul_smul,← hz,← map_smul,← map_zero i]
    exact fun h' => hn' (h.1 h')

theorem kernelEssentialOfDense {N : Submodule S P} (he : EssSub S P N)
    (f : P →ₗ[S] Y) (hf : ∀ y ∈ N, f y = 0) : EssSub S P f.ker := by
  have h : N ≤ f.ker := fun x hx => hf x hx
  intro K hn hz
  exact he K hn (bot_unique ((inf_le_inf_right K h).trans hz.le))

theorem essentialRadical {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (f : Module.End S P) (hf : EssSub S P f.ker) : f ∈ JacSet (Module.End S P) := by
  let _ := h.2.1
  intro b
  obtain ⟨r,hr⟩ := Module.Injective.out i h.1 (i.comp (1-b*f))
  have he : EssSub S X (r-1).ker := by
    apply kernelEssentialOfDense (essentialMapped h hf)
    rintro _ ⟨y,hy,rfl⟩
    rw [LinearMap.sub_apply,hr,LinearMap.comp_apply,LinearMap.sub_apply,one_apply_eq_self,
      mul_apply_eq_comp,LinearMap.mem_ker.mp hy,map_zero,sub_zero,one_apply_eq_self,sub_self]
  have hb : Function.Bijective r := by
    simpa only [add_sub_cancel] using fixedKernel (r-1) he
  exact restrictionUnit h ha (LinearEquiv.ofBijective r hb) _ hr

theorem invertOnPart {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (r : Module.End S P) (L : Submodule S P) (hl : Disjoint L r.ker) :
    ∃ v : Module.End S P, ∀ y ∈ L, v (r y) = y := by
  have hf : Function.Injective (i.comp (r.comp L.subtype)) := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have hr : r x.val = 0 := h.1 ((LinearMap.mem_ker.mp hx).trans (map_zero i).symm)
    exact Subtype.ext (Submodule.disjoint_def.mp hl _ x.property hr)
  obtain ⟨F,hF,hv⟩ := partialInverse (g:=i.comp L.subtype) h ha hf (h.1.comp L.subtype_injective)
  obtain ⟨v,hv'⟩ := liftPreserved h.1 hF
  exact ⟨v,fun y hy => h.1 ((hv' (r y)).symm.trans (hv ⟨y,hy⟩))⟩

theorem radicalEssential {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (f : Module.End S P) (hf : f ∈ JacSet (Module.End S P)) : EssSub S P f.ker := by
  intro L hn hb
  obtain ⟨v,hv⟩ := invertOnPart h ha f L (disjoint_iff.mpr hb).symm
  have hi := ((Module.End.isUnit_iff _).mp (hf v)).1
  apply hn
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply hi
  rw [LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,hv y hy,sub_self,map_zero]

theorem regularModulo {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (f : Module.End S P) : ∃ v : Module.End S P, f-f*v*f ∈ JacSet (Module.End S P) := by
  obtain ⟨L,hl,he⟩ := enlargeEssential f.ker
  obtain ⟨v,hv⟩ := invertOnPart h ha f L hl
  refine ⟨v,essentialRadical h ha _ (kernelEssentialOfDense he _ ?_)⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_add,
    LinearMap.mem_ker.mp hz,add_zero,hv y hy,sub_self]

-- Build a genuine projection fixing A and annihilating B by first
-- taking a retract in which A is essential.
theorem projectPart [Module.Injective S X] {A B : Submodule S X} (hd : Disjoint A B) :
    ∃ e : Module.End S X, e*e = e ∧ (∀ x ∈ A, e x = x) ∧ ∀ y ∈ B, e y = 0 := by
  obtain ⟨U,hu,hi,he⟩ := essentialRetract A
  have hdis : Disjoint U B := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    by_contra hz
    obtain ⟨a,ha,hn⟩ := he _ hx hz
    exact hn (Submodule.disjoint_def.mp hd _ ha (B.smul_mem _ hy))
  obtain ⟨f,hf,hf'⟩ := extendBySum U B hdis LinearMap.id 0
  obtain ⟨p,hp⟩ := Module.Injective.out U.subtype U.subtype_injective (LinearMap.id : U →ₗ[S] U)
  let e := U.subtype.comp (p.comp f)
  have h₁ (x : U) : e x.val = x.val := by
    change (p (f x.val)).val = x.val
    rw [hf x.val x.property,LinearMap.id_apply]
    exact congrArg Subtype.val (hp x)
  refine ⟨e,LinearMap.ext (fun x => h₁ (p (f x))),fun x hx => h₁ ⟨x,hu hx⟩,?_⟩
  intro x hx
  change (p (f x)).val = 0
  rw [hf' x hx,LinearMap.zero_apply,map_zero,Submodule.coe_zero]

theorem liftIdempotent {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (r : Module.End S P) (hr : r-r*r ∈ JacSet (Module.End S P)) :
    ∃ e : Module.End S P, e*e = e ∧ e-r ∈ JacSet (Module.End S P) := by
  let _ := h.2.1
  let A := (1-r).ker
  let B := r.ker
  have fixed (x : P) : x ∈ A ↔ r x = x := by
    change (1-r : Module.End S P) x = 0 ↔ _
    rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero,eq_comm]
  have hdis : Disjoint (A.map i) (B.map i) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    rw [h.1 hxy] at hy
    have hx' : r x = 0 := hy
    rw [(fixed _).mp hx] at hx'
    rw [hx',map_zero]
  obtain ⟨E,hE,hA,hB⟩ := projectPart hdis
  obtain ⟨R,hR⟩ := Module.Injective.out i h.1 (i.comp r)
  have tag (x : P) (hx : x ∈ (r-r*r).ker) : E (i x) = i (r x) := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,mul_apply_eq_comp,sub_eq_zero] at hx
    have h₁ := hA _ (Submodule.mem_map_of_mem ((fixed (r x)).mpr hx.symm))
    have h₂ : x-r x ∈ B := by
      change r (x-r x) = 0
      rw [map_sub,sub_eq_zero]
      exact hx
    have h₃ := hB _ (Submodule.mem_map_of_mem h₂)
    rw [map_sub,map_sub,h₁,sub_eq_zero] at h₃
    exact h₃
  have he : EssSub S X (E-R).ker := by
    apply kernelEssentialOfDense (essentialMapped h (radicalEssential h ha _ hr))
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearMap.sub_apply,hR,LinearMap.comp_apply,tag _ hx,sub_self]
  have hR' : preserves i R := fun x => ⟨r x,hR x⟩
  have hE' : preserves i E := by
    simpa only [sub_add_cancel] using (kernelStable h ha _ he).add hR'
  obtain ⟨e,he'⟩ := liftPreserved h.1 hE'
  refine ⟨e,?_,essentialRadical h ha _ ?_⟩
  · apply LinearMap.ext
    intro x
    apply h.1
    rw [mul_apply_eq_comp,← he',← he',← mul_apply_eq_comp,hE]
  · apply kernelEssentialOfDense (radicalEssential h ha _ hr)
    intro x hx
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact h.1 ((he' x).symm.trans (tag x hx))

theorem prove_claim_1 : Audit.A3386.claim_1 := by
  intro R M E _ _ _ _ _ i h ha
  refine ⟨?_,regularModulo h ha,liftIdempotent h ha⟩
  exact Set.ext fun f => ⟨essentialRadical h ha f,radicalEssential h ha f⟩

end Sub.S8064
