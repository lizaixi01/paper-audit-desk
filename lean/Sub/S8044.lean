import Mathlib
import Audit.A3386

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8044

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

theorem extendAuto [Module.Injective S X] (j : Y →ₗ[S] X) (hi : Function.Injective j)
    (he : EssSub S X j.range) (a : Y ≃ₗ[S] Y) :
    ∃ A : X ≃ₗ[S] X, ∀ x, A (j x) = j (a x) := by
  obtain ⟨f,hf⟩ := Module.Injective.out j hi (j.comp a.toLinearMap)
  exact ⟨LinearEquiv.ofBijective f (autoOnEssential j hi he f a hf),hf⟩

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

-- A pair preserving the original module cannot have an invertible
-- composite and a non-injective second factor.
theorem secondInjective {i : P →ₗ[S] X} (h : IsInjHull S P X i)
    (ha : AutoInv S P) (hd : DirectlyFinite S P) (f g : X →ₗ[S] X)
    (hf : preserves i f) (hg : preserves i g) (hb : Function.Bijective (g.comp f)) :
    Function.Injective g := by
  let A := LinearEquiv.ofBijective (g.comp f) hb
  let r := A.symm.toLinearMap.comp g
  have hr (x : X) : r (f x) = x := A.symm_apply_apply x
  have hp : preserves i r := by
    intro x
    obtain ⟨y,hy⟩ := hg x
    obtain ⟨z,hz⟩ := ha X i h A.symm y
    exact ⟨z,by change A.symm (g (i x)) = i z; rw [hy,hz]⟩
  obtain ⟨a,ha⟩ := liftPreserved h.1 hf
  obtain ⟨b,hb⟩ := liftPreserved h.1 hp
  have he : b*a = 1 := by
    apply LinearMap.ext
    intro x
    apply h.1
    rw [mul_apply_eq_comp,one_apply_eq_self,← hb,← ha,hr]
  have he' := aux_df_iff.mp hd a b he
  have hfi (x : P) : f (r (i x)) = i x := by
    have h' := LinearMap.congr_fun he' x
    rw [mul_apply_eq_comp,one_apply_eq_self] at h'
    rw [hb,ha,h']
  apply injOnEssential h.2.2
  rintro _ ⟨x,rfl⟩ hx
  rw [← hfi x]
  have : r (i x) = 0 := by rw [LinearMap.comp_apply,hx,map_zero]
  rw [this,map_zero]

-- Adding a difference of two invertible shears to the identity lets
-- one act by any endomorphism on just the last copy.
def shear (Z : Type v) [AddCommGroup Z] [Module S Z] (a : Y →ₗ[S] Y) :
    (Z × Y × Y) ≃ₗ[S] (Z × Y × Y) where
  toFun x := (x.1,x.2.2,x.2.1 + a x.2.2)
  invFun x := (x.1,x.2.2 - a x.2.1,x.2.1)
  left_inv := by rintro ⟨x,y,z⟩; simp
  right_inv := by rintro ⟨x,y,z⟩; simp
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩
    simp only [map_add,Prod.mk_add_mk]
    congr 2
    abel
  map_smul' := by
    rintro c ⟨x,y,z⟩
    simp [smul_add]

theorem extendCorner {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (j : (Z × Y × Y) →ₗ[S] X) (hj : Function.Injective j) (he : EssSub S X j.range)
    (a : Y →ₗ[S] Y) : ∃ f : X →ₗ[S] X, preserves i f ∧
      ∀ z y x, f (j (z,y,x)) = j (z,y,a x) := by
  let _ := h.2.1
  obtain ⟨A,hA⟩ := extendAuto j hj he (shear Z a)
  obtain ⟨B,hB⟩ := extendAuto j hj he (shear Z (1 : Module.End S Y))
  refine ⟨LinearMap.id + A.toLinearMap - B.toLinearMap,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := ha X i h A x
    obtain ⟨z,hz⟩ := ha X i h B x
    exact ⟨x+y-z,by
      change i x + A (i x) - B (i x) = _
      rw [hy,hz,map_sub,map_add]⟩
  · intro z y x
    change j _ + A (j _) - B (j _) = _
    rw [hA,hB,← map_add,← map_sub]
    apply congrArg j
    change (z,y,x) + (z,x,y+a x) - (z,x,y+x) = _
    ext <;> simp
    abel

theorem cornerFinite {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (hd : DirectlyFinite S P) (j : (Z × Y × Y) →ₗ[S] X) (hj : Function.Injective j)
    (he : EssSub S X j.range) : EndDirectlyFinite S Y := by
  let _ := h.2.1
  intro a b hba
  obtain ⟨f,hf,hf'⟩ := extendCorner h ha j hj he a
  obtain ⟨g,hg,hg'⟩ := extendCorner h ha j hj he b
  have hgf : Function.Bijective (g.comp f) := by
    apply autoOnEssential j hj he _ (LinearEquiv.refl S _)
    rintro ⟨z,y,x⟩
    have hx := LinearMap.congr_fun hba x
    rw [mul_apply_eq_comp,one_apply_eq_self] at hx
    rw [LinearMap.comp_apply,hf',hg',hx]
    rfl
  have hgi := secondInjective h ha hd f g hf hg hgf
  have hbi : Function.Injective b := by
    intro x y heq
    have hxy : g (j (0,0,x)) = g (j (0,0,y)) := by rw [hg',hg',heq]
    exact congrArg (fun p => p.2.2) (hj (hgi hxy))
  apply LinearMap.ext
  intro x
  apply hbi
  rw [mul_apply_eq_comp,one_apply_eq_self,← mul_apply_eq_comp,hba,one_apply_eq_self]

theorem embeddedPair {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (hd : DirectlyFinite S P) (j : (Y × Y) →ₗ[S] X) (hj : Function.Injective j) :
    EndDirectlyFinite S Y := by
  obtain ⟨W,hw,he⟩ := enlargeEssential j.range
  apply cornerFinite h ha hd (W.subtype.coprod j)
  · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨w,z⟩ hz
    change w.val + j z = 0 at hz
    have hval : w.val = 0 := by
      apply Submodule.disjoint_def.mp hw _ w.property
      exact ⟨-z,by rw [map_neg,eq_neg_of_add_eq_zero_left hz]⟩
    rw [hval,zero_add] at hz
    exact Prod.ext (Subtype.ext hval) (hj (hz.trans (map_zero j).symm))
  · rw [LinearMap.range_coprod,Submodule.range_subtype]
    exact he

-- For t s = 1, take the increasing union of the finite sums
-- ker t, ker t + s²(ker t), and so on.
def evenStage (s t : X →ₗ[S] X) : ℕ → Submodule S X
  | 0 => ⊥
  | k+1 => t.ker ⊔ (evenStage s t k).map (s.comp s)

def evenPart (s t : X →ₗ[S] X) := ⨆ k : ℕ, evenStage s t k

theorem evenMono (s t : X →ₗ[S] X) : Monotone (evenStage s t) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => rw [evenStage]; exact bot_le
  | succ k ih =>
    conv_lhs => rw [evenStage]
    conv_rhs => rw [evenStage]
    exact sup_le_sup le_rfl (Submodule.map_mono ih)

theorem inEven {s t : X →ₗ[S] X} {x : X} :
    x ∈ evenPart s t ↔ ∃ k : ℕ, x ∈ evenStage s t k :=
  Submodule.mem_iSup_of_directed _ (evenMono s t).directed_le

theorem evenForward {s t : X →ₗ[S] X} {x : X} (hx : x ∈ evenPart s t) :
    s (s x) ∈ evenPart s t := by
  obtain ⟨k,hk⟩ := inEven.mp hx
  apply inEven.mpr
  refine ⟨k+1,?_⟩
  rw [evenStage]
  exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hk)

theorem evenBackward {s t : X →ₗ[S] X} (hst : ∀ x, t (s x) = x)
    {x : X} (hx : x ∈ evenPart s t) : t (t x) ∈ evenPart s t ∧ t x = s (t (t x)) := by
  obtain ⟨k,hk⟩ := inEven.mp hx
  cases k with
  | zero =>
    rw [evenStage,Submodule.mem_bot] at hk
    simp [hk]
  | succ k =>
    rw [evenStage] at hk
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hv
    rw [LinearMap.mem_ker] at hu
    rw [LinearMap.comp_apply,map_add t,hu,zero_add,hst,hst]
    exact ⟨inEven.mpr ⟨k,hz⟩,rfl⟩

theorem evenApart {s t : X →ₗ[S] X} (hst : ∀ x, t (s x) = x)
    {x y : X} (hx : x ∈ evenPart s t) (hy : y ∈ evenPart s t) (he : x = s y) : x = 0 := by
  obtain ⟨k,hk⟩ := inEven.mp hx
  clear hx
  induction k generalizing x y with
  | zero => rwa [evenStage,Submodule.mem_bot] at hk
  | succ k ih =>
    rw [evenStage] at hk
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hv
    have ht := congrArg t he
    rw [LinearMap.mem_ker] at hu
    rw [LinearMap.comp_apply,map_add,hu,zero_add,hst,hst] at ht
    have hi : t y = z := by rw [← ht,hst]
    obtain ⟨hy',he'⟩ := evenBackward hst hy
    have hzero : z = 0 := ih hy' (hi.symm.trans he') hz
    rw [he,← ht,hzero,map_zero,map_zero]

theorem evenPair {s t : X →ₗ[S] X} (hst : ∀ x, t (s x) = x) :
    Function.Injective ((evenPart s t).subtype.coprod (s.comp (evenPart s t).subtype)) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  rintro ⟨x,y⟩ hxy
  change x.val + s y.val = 0 at hxy
  have hx : x.val = 0 := evenApart hst x.property ((evenPart s t).neg_mem y.property)
    (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hxy)
  rw [hx,zero_add] at hxy
  have hy : y.val = 0 := by rw [← hst y.val,hxy,map_zero]
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

theorem prove_claim_5 : Audit.A3386.claim_5 := by
  intro R M E _ _ _ _ _ i h ha hd
  apply aux_df_iff.mpr
  intro s t hts
  have hst (x) : t (s x) = x := LinearMap.congr_fun hts x
  let U := evenPart s t
  let a : U →ₗ[R] U := ((s.comp s).comp U.subtype).codRestrict U (fun x => evenForward x.property)
  let b : U →ₗ[R] U := ((t.comp t).comp U.subtype).codRestrict U
    (fun x => (evenBackward hst x.property).1)
  have hba : b*a = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change t (t (s (s x.val))) = x.val
    rw [hst,hst]
  have hu : EndDirectlyFinite R U := embeddedPair h ha hd _ (evenPair hst)
  have hab := hu a b hba
  have ht : Function.Injective t := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have hU : x ∈ U := by
      apply inEven.mpr
      refine ⟨1,?_⟩
      rw [evenStage]
      exact Submodule.mem_sup_left hx
    have hz := congrArg Subtype.val (LinearMap.congr_fun hab (⟨x,hU⟩ : U))
    change s (s (t (t x))) = x at hz
    rw [LinearMap.mem_ker] at hx
    rw [hx,map_zero,map_zero,map_zero] at hz
    exact hz.symm
  apply LinearMap.ext
  intro x
  exact ht (hst (t x))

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

theorem radicalFromKernel {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (hd : EndDirectlyFinite S X) (r : Module.End S P) (hr : EssSub S P r.ker) :
    r ∈ JacSet (Module.End S P) := by
  let _ := h.2.1
  intro b
  have hi : Function.Injective (1-b*r : Module.End S P) := by
    apply injOnEssential hr
    intro x hx he
    rw [LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,
      LinearMap.mem_ker.mp hx,map_zero,sub_zero] at he
    exact he
  obtain ⟨A,hA⟩ := extendEmbedding hd i (i.comp (1-b*r)) h.1 (h.1.comp hi)
  exact restrictionUnit h ha A _ hA

theorem regularUnit {i : P →ₗ[S] X} (h : IsInjHull S P X i) (ha : AutoInv S P)
    (hd : EndDirectlyFinite S X) (r : Module.End S P) :
    ∃ u : Module.End S P, IsUnit u ∧ r-r*u*r ∈ JacSet (Module.End S P) := by
  let _ := h.2.1
  obtain ⟨L,hl,he⟩ := enlargeEssential r.ker
  let j := i.comp L.subtype
  let f := i.comp (r.comp L.subtype)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have hr : r x.val = 0 := h.1 ((LinearMap.mem_ker.mp hx).trans (map_zero i).symm)
    exact Subtype.ext (Submodule.disjoint_def.mp hl x.val x.property hr)
  obtain ⟨A,hA⟩ := extendEmbedding hd f j hf (h.1.comp Subtype.val_injective)
  obtain ⟨u,hu⟩ := liftPreserved h.1 (f:=A.toLinearMap) (ha X i h A)
  refine ⟨u,restrictionUnit h ha A u hu,radicalFromKernel h ha hd _ ?_⟩
  have hk : L ⊔ r.ker ≤ (r-r*u*r).ker := by
    apply sup_le
    · intro x hx
      have he' : u (r x) = x := h.1 ((hu (r x)).symm.trans (hA ⟨x,hx⟩))
      rw [LinearMap.mem_ker,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,he',sub_self]
    · intro x hx
      rw [LinearMap.mem_ker,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.mem_ker.mp hx,
        map_zero,sub_zero]
  intro K hn hz
  exact he K hn (bot_unique ((inf_le_inf_right K hk).trans hz.le))

theorem prove_claim_6 : Audit.A3386.claim_6 := by
  intro R M _ _ _ ha hd
  obtain ⟨E,_,_,i,h⟩ := getHull R M
  have he := prove_claim_5 R M E i h ha hd
  exact regularUnit h ha (aux_df_iff.mp he)

theorem rotateUnit {A : Type v} [Ring A] (a b : A) (h : IsUnit (1-b*a)) :
    IsUnit (1-a*b) := by
  let w : A := ↑(h.unit⁻¹)
  have h₁ : (1-b*a)*w = 1 := by rw [← h.unit_spec]; exact Units.mul_inv _
  have h₂ : w*(1-b*a) = 1 := by rw [← h.unit_spec]; exact Units.inv_mul _
  refine ⟨⟨1-a*b,1+a*w*b,?_,?_⟩,rfl⟩
  · calc
      _ = 1 - a*b + a*((1-b*a)*w)*b := by noncomm_ring
      _ = 1 := by rw [h₁,mul_one,sub_add_cancel]
  · calc
      _ = 1 - a*b + a*(w*(1-b*a))*b := by noncomm_ring
      _ = 1 := by rw [h₂,mul_one,sub_add_cancel]

theorem stableAdjustment {A : Type v} [Ring A] (a c u : A) (hu : IsUnit u)
    (hr : a-a*u*a ∈ JacSet A) : ∃ x, IsUnit (a+(1-a*c)*x) := by
  obtain ⟨w,hw⟩ := hu.exists_left_inv
  refine ⟨(1-a*u)*w,hu.mul_right_iff.mp ?_⟩
  have h : IsUnit (1-c*(1-a*u)*a) := by
    rw [mul_assoc c,sub_mul,one_mul]
    exact hr c
  rw [add_mul,mul_assoc (1-a*c),mul_assoc (1-a*u),hw,mul_one]
  rw [show a*u+(1-a*c)*(1-a*u) = 1-a*(c*(1-a*u)) by noncomm_ring]
  exact rotateUnit _ _ h

-- A split epimorphism with kernel H and a specified copy of P.
theorem projections {A H : Submodule S X} (hc : IsCompl A H) (e : A ≃ₗ[S] P) :
    ∃ (p : X →ₗ[S] P) (q : P →ₗ[S] X), (∀ y, p (q y) = y) ∧ p.ker = H := by
  refine ⟨e.toLinearMap.comp (A.projectionOnto H hc),A.subtype.comp e.symm.toLinearMap,?_,?_⟩
  · intro y
    change e (A.projectionOnto H hc (e.symm y).val) = y
    rw [Submodule.projectionOnto_apply_left,e.apply_symm_apply]
  · rw [LinearMap.ker_comp,LinearEquiv.ker,Submodule.comap_bot,Submodule.ker_projectionOnto]

theorem complementFromUnit (p : X →ₗ[S] P) (q : P →ₗ[S] X)
    (h : IsUnit (p.comp q)) : IsCompl q.range p.ker := by
  obtain ⟨hi,hs⟩ := (Module.End.isUnit_iff _).mp h
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hx' : x = 0 := hi ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    rw [hx',map_zero]
  · rw [codisjoint_iff,Submodule.eq_top_iff']
    intro x
    obtain ⟨y,hy⟩ := hs (p x)
    refine Submodule.mem_sup.mpr ⟨q y,⟨y,rfl⟩,x-q y,?_,by abel⟩
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hy.symm

theorem commonComplement (ha : AutoInv S P) (hd : DirectlyFinite S P) :
    SubstitutionP S P := by
  intro V _ _ A H B K hA hB e₁ e₂
  obtain ⟨p,q,hq,hp⟩ := projections hA e₁.some
  obtain ⟨r,s,hs,hr⟩ := projections hB e₂.some
  let a := r.comp q
  let c := p.comp s
  obtain ⟨u,hu,hreg⟩ := prove_claim_6 S P ha hd a
  obtain ⟨x,hx⟩ := stableAdjustment a c u hu hreg
  let t := q + (s-q.comp c).comp x
  have hpt : p.comp t = 1 := by
    apply LinearMap.ext
    intro y
    change p (q y + (s (x y) - q (p (s (x y))))) = y
    rw [map_add,hq,map_sub,hq,sub_self,add_zero]
  have hrt : r.comp t = a+(1-a*c)*x := by
    apply LinearMap.ext
    intro y
    change r (q y + (s (x y) - q (p (s (x y))))) = r (q y) + (x y - r (q (p (s (x y)))))
    rw [map_add,map_sub,hs]
  have ht : Function.Injective t := by
    intro y z h
    have h' := congrArg p h
    change (p.comp t) y = (p.comp t) z at h'
    rwa [hpt,one_apply_eq_self,one_apply_eq_self] at h'
  refine ⟨t.range,?_,?_,⟨(LinearEquiv.ofInjective t ht).symm⟩⟩
  · rw [← hp]
    exact complementFromUnit p t (by rw [hpt]; exact isUnit_one)
  · rw [← hr]
    exact complementFromUnit r t (by rwa [hrt])

theorem prove_claim_7 : Audit.A3386.claim_7 := by
  intro R M _ _ _ ha
  have h₁ : DirectlyFinite R M → SubstitutionP R M := commonComplement ha
  have h₂ : SubstitutionP R M → CancellationP R M := aux_subst_canc
  have h₃ : CancellationP R M → InternalCancellationP R M := aux_canc_internal
  have h₄ : InternalCancellationP R M → DirectlyFinite R M := aux_internal_df
  exact ⟨⟨fun h => h₃ (h₂ (h₁ h)),h₄⟩,⟨fun h => h₂ (h₁ (h₄ h)),h₃⟩,
    ⟨fun h => h₁ (h₄ (h₃ h)),h₂⟩⟩

end Sub.S8044
