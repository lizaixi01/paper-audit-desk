import Mathlib
import Audit.A3386

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8070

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

theorem injOnEssential {N : Submodule S X} (he : EssSub S X N) (f : X →ₗ[S] Y)
    (h : ∀ x ∈ N, f x = 0 → x = 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  apply he _ hne
  rw [Submodule.eq_bot_iff]
  exact fun x hx => h x hx.1 hx.2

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

def differenceMap (f : X →ₗ[S] X) : (X × X) →ₗ[S] X :=
  f.comp (LinearMap.fst S X X) - LinearMap.snd S X X

def inputs (H : Submodule S (X × X)) := H.map (LinearMap.fst S X X)
def outputs (f : X →ₗ[S] X) (H : Submodule S (X × X)) := H.map (differenceMap f)

-- A graph encodes a projection on its domain. Its difference with f
-- must be injective, with domain and image meeting each other essentially.
structure CleanGraph (f : X →ₗ[S] X) (H : Submodule S (X × X)) : Prop where
  unique : ∀ z ∈ H, z.1 = 0 → z = 0
  project : ∀ z ∈ H, (z.2,z.2) ∈ H
  regular : ∀ z ∈ H, differenceMap f z = 0 → z = 0
  forward : meets (outputs f H) (inputs H)
  backward : meets (inputs H) (outputs f H)

theorem meetsOnChain {U : Type v} [AddCommGroup U] [Module S U]
    (a b : U →ₗ[S] X) {I : Type v} [Nonempty I] (C : I → Submodule S U)
    (hd : Directed (· ≤ ·) C) (h : ∀ i, meets ((C i).map a) ((C i).map b)) :
    meets ((⨆ i, C i).map a) ((⨆ i, C i).map b) := by
  rintro _ ⟨x,hx,rfl⟩ hn
  obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed C hd).mp hx
  obtain ⟨r,hr,hr'⟩ := h i _ (Submodule.mem_map_of_mem hi) hn
  exact ⟨r,Submodule.map_mono (le_iSup C i) hr,hr'⟩

theorem maxClean (f : X →ₗ[S] X) :
    ∃ H : Submodule S (X × X), Maximal (CleanGraph f) H := by
  let D := {H : Submodule S (X × X) | CleanGraph f H}
  have hh (c : Set (Submodule S (X × X))) (hc : c ⊆ D) (ht : IsChain (· ≤ ·) c)
      (u : Submodule S (X × X)) (hu : u ∈ c) : ∃ P ∈ D, ∀ Q ∈ c, Q ≤ P := by
    have : Nonempty c := ⟨⟨u,hu⟩⟩
    let C (i : c) := i.val
    have h (a : c) : CleanGraph f (C a) := hc a.property
    have hd : Directed (· ≤ ·) C := ht.directedOn.directed_val
    refine ⟨⨆ a, C a,⟨?_,?_,?_,?_,?_⟩,fun Q hQ => le_iSup C ⟨Q,hQ⟩⟩
    · intro z hz
      obtain ⟨a,ha⟩ := (Submodule.mem_iSup_of_directed C hd).mp hz
      exact (h a).unique _ ha
    · intro z hz
      obtain ⟨a,ha⟩ := (Submodule.mem_iSup_of_directed C hd).mp hz
      exact le_iSup C a ((h a).project _ ha)
    · intro z hz
      obtain ⟨a,ha⟩ := (Submodule.mem_iSup_of_directed C hd).mp hz
      exact (h a).regular _ ha
    · exact meetsOnChain _ _ C hd fun a => (h a).forward
    · exact meetsOnChain _ _ C hd fun a => (h a).backward
  have h₀ : CleanGraph f ⊥ := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [meets,outputs,inputs]
  obtain ⟨H,_,h⟩ := zorn_le_nonempty₀ D hh ⊥ h₀
  exact ⟨H,h⟩

structure FullPiece (f : X →ₗ[S] X) (H : Submodule S (X × X)) : Prop where
  unique : ∀ z ∈ H, z.1 = 0 → z = 0
  project : ∀ z ∈ H, (z.2,z.2) ∈ H
  regular : ∀ z ∈ H, differenceMap f z = 0 → z = 0
  equal : inputs H = outputs f H
  nonzero : ∃ z ∈ H, z.1 ≠ 0

theorem makePiece (f : X →ₗ[S] X) (a b : Y →ₗ[S] X) (ha : Function.Injective a)
    (hn : ∃ y : Y, y ≠ 0) (hb : ∀ x, ∃ y, a y = b x ∧ b y = b x)
    (T : Y → Y) (ht : Function.Bijective T) (he : ∀ y, f (a y)-b y = a (T y)) :
    FullPiece f (a.prod b).range := by
  have hd (y : Y) : differenceMap f ((a.prod b) y) = a (T y) := he y
  have h0 : T 0 = 0 := by
    apply ha
    rw [← he,map_zero,map_zero,map_zero,sub_zero]
  constructor
  · rintro _ ⟨y,rfl⟩ hy
    have hz : y = 0 := ha (hy.trans (map_zero _).symm)
    rw [hz,map_zero]
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,h₁,h₂⟩ := hb y
    exact ⟨z,Prod.ext h₁ h₂⟩
  · rintro _ ⟨y,rfl⟩ hy
    rw [hd] at hy
    have hz : y = 0 := ht.1 ((ha (hy.trans (map_zero _).symm)).trans h0.symm)
    rw [hz,map_zero]
  · apply le_antisymm
    · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
      obtain ⟨z,rfl⟩ := ht.2 y
      exact ⟨_,⟨z,rfl⟩,hd z⟩
    · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨_,⟨T y,rfl⟩,(hd y).symm⟩
  · obtain ⟨y,hy⟩ := hn
    exact ⟨_,⟨y,rfl⟩,fun h => hy (ha (h.trans (map_zero _).symm))⟩

-- On a one-sided shift the even positions form U and the odd positions
-- form sU. The projection sends x + s y to x + s² y - y.
theorem shiftPiece (s t : X →ₗ[S] X) (hst : ∀ x, t (s x) = x) (hn : t.ker ≠ ⊥) :
    ∃ H, FullPiece s H := by
  let U := evenPart s t
  let a := U.subtype.coprod (s.comp U.subtype)
  let b := U.subtype.coprod ((s.comp s).comp U.subtype - U.subtype)
  let T (z : U × U) := (z.2 - z.1,z.1)
  have ht : Function.Bijective T := by
    have hh (z : U × U) : T (z.2,z.1+z.2) = z := by simp [T]
    refine ⟨?_,fun z => ⟨_,hh z⟩⟩
    exact (show Function.LeftInverse (fun z : U × U => (z.2,z.1+z.2)) T by
      rintro ⟨x,y⟩; simp [T]).injective
  refine ⟨_,makePiece s a b (evenPair hst) ?_ ?_ T ht ?_⟩
  · obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp hn
    have hu : x ∈ U := by
      apply inEven.mpr
      exact ⟨1,by rw [evenStage]; exact Submodule.mem_sup_left hx⟩
    exact ⟨(⟨x,hu⟩,0),fun h => h₀ (congrArg (fun z : U × U => z.1.val) h)⟩
  · rintro ⟨x,y⟩
    let z : U := ⟨b (x,y),U.add_mem x.property (U.sub_mem (evenForward y.property) y.property)⟩
    refine ⟨(z,0),?_,?_⟩
    · change z.val + s 0 = b (x,y)
      rw [map_zero,add_zero]
    · change z.val + (s (s 0) - 0) = b (x,y)
      rw [map_zero,map_zero,sub_zero,add_zero]
  · rintro ⟨x,y⟩
    change s (x.val + s y.val) - (x.val + (s (s y.val)-y.val)) = (y.val-x.val)+s x.val
    rw [map_add]
    abel

theorem nonzeroPiece [Module.Injective S X] (f : X →ₗ[S] X) (hn : ∃ x : X, x ≠ 0) :
    ∃ H, FullPiece f H := by
  by_cases hi : Function.Injective f
  · obtain ⟨t,h⟩ := Module.Injective.out f hi (LinearMap.id : X →ₗ[S] X)
    by_cases ht : t.ker = ⊥
    · have hf : Function.Bijective f := ⟨hi,fun x => ⟨t x,(LinearMap.ker_eq_bot.mp ht) (h _)⟩⟩
      exact ⟨_,makePiece f LinearMap.id 0 (fun _ _ h => h) hn
        (fun _ => ⟨0,rfl,rfl⟩) f hf (fun _ => sub_zero _)⟩
    · exact shiftPiece f t h ht
  · obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hi)
    refine ⟨_,makePiece f f.ker.subtype f.ker.subtype f.ker.subtype_injective
      ⟨⟨x,hx⟩,fun h => h₀ (congrArg Subtype.val h)⟩ (fun z => ⟨z,rfl,rfl⟩)
      (fun z => -z) (Function.Involutive.bijective neg_neg) ?_⟩
    intro y
    change f y.val - y.val = -y.val
    rw [show f y.val = 0 from y.property,zero_sub]

theorem cleanComplement [Module.Injective S X] (D : Submodule S X) :
    ∃ (W : Submodule S X) (p : X →ₗ[S] W), Module.Injective S W ∧
      (∀ x : W, p x.val = x) ∧ D ≤ p.ker ∧ meets D p.ker := by
  obtain ⟨W,hW⟩ := maxDisjoint D
  obtain ⟨U,hu,hi,he⟩ := essentialRetract W
  have hd : Disjoint U D := meets.disjoint he hW.1
  have hU := hW.eq_of_le hd hu
  subst U
  obtain ⟨g,hg⟩ := Module.Injective.out W.subtype W.subtype_injective (LinearMap.id : W →ₗ[S] W)
  obtain ⟨r,hr,hr'⟩ := extendBySum W D hW.1 LinearMap.id 0
  let p := g.comp r
  have hp (x : W) : p x.val = x := by rw [LinearMap.comp_apply,hr _ x.property]; exact hg x
  have hD : D ≤ p.ker := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hr' x hx,LinearMap.zero_apply,map_zero]
  refine ⟨W,p,hi,hp,hD,?_⟩
  intro x hx hn
  have h₀ : x ∉ W := by
    intro h
    exact hn (congrArg Subtype.val ((hp ⟨x,h⟩).symm.trans (LinearMap.mem_ker.mp hx)))
  have hd' : ¬ Disjoint (W ⊔ Submodule.span S {x}) D := by
    intro hs
    exact h₀ ((hW.2 hs le_sup_left) (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton x))))
  rw [disjoint_iff] at hd'
  obtain ⟨z,⟨hz,hz'⟩,hn'⟩ := (Submodule.ne_bot_iff _).mp hd'
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hw₀ : w = 0 := by
    have hh := LinearMap.mem_ker.mp (hD hz')
    rw [map_add,map_smul,LinearMap.mem_ker.mp hx,smul_zero,add_zero] at hh
    exact congrArg Subtype.val ((hp ⟨w,hw⟩).symm.trans hh)
  rw [hw₀,zero_add] at hz' hn'
  exact ⟨a,hz',hn'⟩

-- A piece in the complement is lifted to the ambient module. Its two
-- ranges differ only by vectors from the kernel of the projection.
structure AddedPiece (f : X →ₗ[S] X) (L : Submodule S (X × X)) (N : Submodule S X) : Prop where
  unique : ∀ z ∈ L, z.1 = 0 → z = 0
  project : ∀ z ∈ L, (z.2,z.2) ∈ L
  regular : ∀ z ∈ L, differenceMap f z = 0 → z = 0
  left : Disjoint N (inputs L)
  right : Disjoint N (outputs f L)
  leOut : inputs L ≤ N ⊔ outputs f L
  leIn : outputs f L ≤ N ⊔ inputs L
  nonzero : ∃ z ∈ L, z.1 ≠ 0

theorem liftPiece (f : X →ₗ[S] X) {W : Submodule S X} (p : X →ₗ[S] W)
    (hp : ∀ x : W, p x.val = x) {H : Submodule S (W × W)}
    (h : FullPiece ((p.comp f).comp W.subtype) H) :
    AddedPiece f (H.map (W.subtype.prodMap W.subtype)) p.ker := by
  let a := (p.comp f).comp W.subtype
  let J := W.subtype.prodMap W.subtype
  have he (z : W × W) : p (differenceMap f (J z)) = differenceMap a z := by
    change p (f z.1.val-z.2.val) = _
    rw [map_sub,hp]; rfl
  have hi (z : W × W) : p (J z).1 = z.1 := hp z.1
  have h₀ (z : W × W) (hz : z ∈ H) (hq : p (differenceMap f (J z)) = 0) : J z = 0 := by
    rw [he] at hq
    rw [h.regular _ hz hq,map_zero]
  have hsup {A : Submodule S X} {x y : X} (hx : p x = p y) (hy : y ∈ A) :
      x ∈ p.ker ⊔ A :=
    Submodule.mem_sup.mpr ⟨x-y,by rw [LinearMap.mem_ker,map_sub,hx,sub_self],
      y,hy,sub_add_cancel x y⟩
  constructor
  · rintro _ ⟨z,hz,rfl⟩ h'
    have hv : z.1 = 0 := Subtype.ext h'
    rw [h.unique z hz hv,map_zero]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(z.2,z.2),h.project z hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩ h'
    exact h₀ z hz (by rw [h',map_zero])
  · apply Submodule.disjoint_def.mpr
    rintro _ hk ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hz₀ : z.1 = 0 := (hi z).symm.trans (LinearMap.mem_ker.mp hk)
    rw [h.unique z hz hz₀,map_zero,map_zero]
  · apply Submodule.disjoint_def.mpr
    rintro _ hk ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact (congrArg (differenceMap f) (h₀ z hz (LinearMap.mem_ker.mp hk))).trans (map_zero _)
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hy : z.1 ∈ outputs a H := h.equal ▸ (show z.1 ∈ inputs H from ⟨z,hz,rfl⟩)
    obtain ⟨w,hw,hw'⟩ := hy
    exact hsup ((hi z).trans (hw'.symm.trans (he w).symm)) ⟨J w,⟨w,hw,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hy : differenceMap a z ∈ inputs H := by
      rw [h.equal]
      exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hw'⟩ := hy
    exact hsup ((he z).trans (hw'.symm.trans (hi w).symm)) ⟨J w,⟨w,hw,rfl⟩,rfl⟩
  · obtain ⟨z,hz,hn⟩ := h.nonzero
    exact ⟨J z,⟨z,hz,rfl⟩,fun hh => hn (Subtype.ext hh)⟩

theorem meetEnlarged {D R N A B : Submodule S X} (hd : meets R D)
    (hn : meets R N) (ha : Disjoint D A) (hb : Disjoint N B) (h : A ≤ N ⊔ B) :
    meets (R ⊔ B) (D ⊔ A) := by
  have hl : meets (R ⊔ B) N := (meets.ofLe le_sup_left).trans hn
  have hr : meets (R ⊔ B) B := meets.ofLe le_sup_right
  exact ((meets.ofLe le_sup_left).trans hd).sup
    ((hl.sup hr hb).trans (meets.ofLe h)) ha

theorem addCleanPiece {f : X →ₗ[S] X} {H L : Submodule S (X × X)} {N : Submodule S X}
    (h : CleanGraph f H) (hn : meets (inputs H) N) (hd : inputs H ≤ N)
    (hl : AddedPiece f L N) : CleanGraph f (H ⊔ L) := by
  have hi := hl.left.mono_left hd
  have ho := h.backward.disjoint (hl.right.mono_left hd)
  have cancel {A B : Submodule S X} (hAB : Disjoint A B) {x y : X} (hx : x ∈ A) (hy : y ∈ B)
      (he : x+y=0) : x=0 ∧ y=0 := by
    have hz := Submodule.disjoint_def.mp hAB _ hx
      (by rw [eq_neg_of_add_eq_zero_left he]; exact B.neg_mem hy)
    exact ⟨hz,by rwa [hz,zero_add] at he⟩
  have h₁ : inputs (H ⊔ L) = inputs H ⊔ inputs L := Submodule.map_sup _ _ _
  have h₂ : outputs f (H ⊔ L) = outputs f H ⊔ outputs f L := Submodule.map_sup _ _ _
  constructor
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    intro he
    obtain ⟨a,b⟩ := cancel hi (x:=x.1) (y:=y.1) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he
    rw [h.unique x hx a,hl.unique y hy b,zero_add]
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    exact Submodule.mem_sup.mpr ⟨_,h.project x hx,_,hl.project y hy,rfl⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    intro he
    obtain ⟨a,b⟩ := cancel ho (x:=differenceMap f x) (y:=differenceMap f y)
      ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he
    rw [h.regular x hx a,hl.regular y hy b,zero_add]
  · rw [h₁,h₂]
    exact meetEnlarged h.forward (h.forward.trans hn) hi hl.right hl.leOut
  · rw [h₁,h₂]
    exact meetEnlarged h.backward hn ho hl.left hl.leIn

theorem maxDense [Module.Injective S X] {f : X →ₗ[S] X} {H : Submodule S (X × X)}
    (hm : Maximal (CleanGraph f) H) :
    EssSub S X (inputs H) ∧ EssSub S X (outputs f H) := by
  obtain ⟨W,p,hw,hp,hd,hme⟩ := cleanComplement (inputs H)
  have hz : ∀ x : W, x = 0 := by
    intro w
    by_contra hn
    obtain ⟨L,hL⟩ := nonzeroPiece ((p.comp f).comp W.subtype) ⟨w,hn⟩
    have ha := liftPiece f p hp hL
    have hm' := hm.2 (addCleanPiece hm.1 hme hd ha) le_sup_left
    obtain ⟨z,hz,hn'⟩ := ha.nonzero
    have hmz : z ∈ H := hm' (Submodule.mem_sup_right hz)
    exact hn' (Submodule.disjoint_def.mp ha.left _ (hd (show z.1 ∈ inputs H from
      ⟨z,hmz,rfl⟩)) ⟨z,hz,rfl⟩)
  have ht : EssSub S X (inputs H) := by
    apply (essentialIff _).mpr
    exact fun x => hme x (LinearMap.mem_ker.mpr (hz (p x)))
  exact ⟨ht,(essentialIff _).mpr fun x => hm.1.forward.trans
    (B:=inputs H) (C:=⊤) (fun y _ => (essentialIff _).mp ht y) x Submodule.mem_top⟩

theorem graphProjection [Module.Injective S X] {f : X →ₗ[S] X} {H : Submodule S (X × X)}
    (h : CleanGraph f H) :
    ∃ e : Module.End S X, e*e = e ∧ ∀ z ∈ H, (f-e) z.1 = differenceMap f z := by
  let A := H.map (LinearMap.snd S X X)
  let B := H.map (LinearMap.fst S X X - LinearMap.snd S X X)
  have hd : Disjoint A B := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    change y.1-y.2 = x.2 at he
    have hz := H.sub_mem (h.project x hx) (H.sub_mem hy (h.project y hy))
    have hh := h.unique _ hz (show x.2 - (y.1-y.2) = 0 by rw [he,sub_self])
    have hs : x.2 - (y.2-y.2) = 0 := congrArg Prod.snd hh
    rw [sub_self,sub_zero] at hs
    exact hs
  obtain ⟨e,he,hA,hB⟩ := projectPart hd
  refine ⟨e,he,?_⟩
  intro z hz
  have h₁ : e z.2 = z.2 := hA _ ⟨z,hz,rfl⟩
  have h₂ : e (z.1-z.2) = 0 := hB _ ⟨z,hz,rfl⟩
  rw [map_sub,h₁,sub_eq_zero] at h₂
  rw [LinearMap.sub_apply,h₂]
  rfl

theorem cleanInjective [Module.Injective S X] (f : Module.End S X) :
    ∃ e : Module.End S X, e*e = e ∧ Function.Bijective (f-e : Module.End S X) := by
  obtain ⟨H,hH⟩ := maxClean f
  obtain ⟨hi,ho⟩ := maxDense hH
  obtain ⟨e,he,hf⟩ := graphProjection hH.1
  have hi' : Function.Injective (f-e : Module.End S X) := by
    apply injOnEssential hi
    rintro _ ⟨z,hz,rfl⟩ he'
    change (f-e : Module.End S X) z.1 = 0 at he'
    rw [hf _ hz] at he'
    exact congrArg Prod.fst (hH.1.regular _ hz he')
  obtain ⟨g,hg⟩ := Module.Injective.out _ hi' (LinearMap.id : X →ₗ[S] X)
  have hgi : Function.Injective g := by
    apply injOnEssential ho
    rintro _ ⟨z,hz,rfl⟩ hz'
    rw [← hf _ hz,hg,LinearMap.id_apply] at hz'
    rw [← hf _ hz,hz',map_zero]
  exact ⟨e,he,hi',fun x => ⟨g x,hgi (hg _)⟩⟩

theorem prove_claim_3 : Audit.A3386.claim_3 := by
  intro R M _ _ _ ha r
  obtain ⟨E,_,_,i,h⟩ := getHull R M
  let _ := h.2.1
  obtain ⟨f,hf⟩ := Module.Injective.out i h.1 (i.comp r)
  obtain ⟨e,he,hb⟩ := cleanInjective f
  let A := LinearEquiv.ofBijective (f-e) hb
  obtain ⟨u,hu⟩ := liftPreserved h.1 (f:=A.toLinearMap) (ha E i h A)
  have hu' : IsUnit u := restrictionUnit h ha A u hu
  have hp (x) : i ((r-u) x) = e (i x) := by
    have hux : f (i x) - e (i x) = i (u x) := hu x
    rw [LinearMap.sub_apply,map_sub,← hux,← LinearMap.comp_apply,← hf,sub_sub_cancel]
  refine ⟨r-u,u,?_,hu',(sub_add_cancel r u).symm⟩
  apply LinearMap.ext
  intro x
  apply h.1
  rw [mul_apply_eq_comp,hp,hp,← mul_apply_eq_comp,he]

end Sub.S8070
