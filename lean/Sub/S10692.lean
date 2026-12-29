import Mathlib
import Audit.A2927

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10692

/- 原文引布尔巴基《交换代数》（Bourbaki AC IX，第 41 页推论），未附证明。这里完整自证。
存在类型 R₁ 及其交换环、局部环和诺特环实例，正是存在诺特局部环 R₁ 的形式化。
目标域 k₁ 上给定的剩余域 k 代数结构表示域扩张 k₁/k。结论三项依次表示平坦性、
极大理想满足 m₁ = mR₁，以及 R₁/m₁ 与 k₁ 在 k 上代数同构。
每次用多项式环添加一个元素，必要时取首一关系的商，再在求值核处局部化。
用佐恩引理和直极限得到所需的环 R₁，映射 φ 由各步的结构映射诱导。 -/

open IsLocalRing Polynomial

-- 用里斯代数的商控制理想在各阶的首项。
theorem noethApprox {A : Type} [CommRing A] [IsLocalRing A]
    (m : Ideal A) [m.IsMaximal] (fg : m.FG)
    {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (J : Ideal A) (F : ι → Ideal A) (hF : Monotone F)
    (sub : ∀ i, F i ≤ J) (cover : ∀ x ∈ J, ∃ i, x ∈ F i) :
    ∃ i, ∀ x ∈ J, ∀ n : ℕ, x ∈ F i ⊔ m ^ n := by
  let B := reesAlgebra m
  let D := m.map (algebraMap A B)
  let q := Ideal.Quotient.mk D
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : IsNoetherianRing (B ⧸ D) := isNoetherianRing_reesAlgebra_quotient fg
  let G (i : ι) := ((Ideal.map (C : A →+* A[X]) (F i)).comap
    (reesAlgebra m).val.toRingHom).map q
  have mono : Monotone G := fun _ _ h =>
    Ideal.map_mono (Ideal.comap_mono (Ideal.map_mono (hF h)))
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (IsNoetherian.wf (inferInstance :
    IsNoetherian (B ⧸ D) (B ⧸ D))).exists_maximal (Set.range G) (Set.range_nonempty G)
  have top (j : ι) : G j ≤ G i := by
    obtain ⟨k, ik, jk⟩ := exists_ge_ge i j
    exact (mono jk).trans (hi ⟨k, rfl⟩ (mono ik))
  refine ⟨i, fun x hx n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ih
    obtain ⟨j, hj⟩ := cover b (by simpa using J.sub_mem hx (sub i ha))
    let p : reesAlgebra m := ⟨monomial n b, reesAlgebra.monomial_mem.mpr hb⟩
    have hp : q p ∈ G i := by
      apply top j
      apply Ideal.mem_map_of_mem
      apply Ideal.mem_map_C_iff.mpr
      intro t
      change (monomial n b).coeff t ∈ F j
      rw [coeff_monomial, Finsupp.single_apply]
      split
      · exact hj
      · exact (F j).zero_mem
    change p ∈ Ideal.comap q (G i) at hp
    unfold G q at hp
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hp
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hp
    have vmem : v.val.coeff n ∈ F i := Ideal.mem_map_C_iff.mp hv n
    have wmem : w.val.coeff n ∈ m ^ (n + 1) :=
      (mem_map_algebraMap_reesAlgebra_iff w).mp hw n
    have e := congrArg (fun t : reesAlgebra m => t.val.coeff n) he
    change (v.val + w.val).coeff n = (monomial n b).coeff n at e
    rw [coeff_add, coeff_monomial, Finsupp.single_eq_same] at e
    exact Submodule.mem_sup.mpr ⟨_, (F i).add_mem ha vmem, _, wmem, by rw [add_assoc, e]⟩

theorem closedIdeal {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (x : A) (hx : ∀ n : ℕ, x ∈ I ⊔ maximalIdeal A ^ n) : x ∈ I := by
  let q := Ideal.Quotient.mk I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x ∈ (⊥ : Submodule A (A ⧸ I))
  rw [← (maximalIdeal A).iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal.isMaximal A).ne_top,
    Submodule.mem_iInf]
  intro n
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (hx n)
  have he' : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [← he, map_add, he', zero_add]
  simpa only [Algebra.smul_def, mul_one] using! (Submodule.smul_mem_smul hz
    (show (1 : A ⧸ I) ∈ (⊤ : Submodule A (A ⧸ I)) from Submodule.mem_top))

theorem contractFlat {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    {f : A →+* B} (hf : f.Flat) (hl : IsLocalHom f) (I : Ideal A) :
    (I.map f).comap f = I := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  have : IsLocalHom (algebraMap A B) := hl
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I

theorem injFlat {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    {f : A →+* B} (hf : f.Flat) (hl : IsLocalHom f) : Function.Injective f := by
  intro x y h
  apply sub_eq_zero.mp
  change x - y ∈ (⊥ : Ideal A)
  rw [← contractFlat hf hl ⊥, Ideal.mem_comap, map_sub, h, sub_self]
  exact zero_mem _

-- 先在伴随分次环上稳定，再将任意阶的逼近降回某个诺特局部环。
theorem noethUnion {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, IsNoetherianRing (A i)] {L : Type} [CommRing L] [IsLocalRing L]
    (f : ∀ i j, i ≤ j → A i →+* A j) (g : ∀ i, A i →+* L)
    (comm : ∀ i j h, (g j).comp (f i j h) = g i)
    (cov : ∀ x, ∃ i y, g i y = x)
    (flat : ∀ i, (g i).Flat) (loc : ∀ i, IsLocalHom (g i))
    (maxi : ∀ i, (maximalIdeal (A i)).map (g i) = maximalIdeal L) :
    IsNoetherianRing L := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let F (i : ι) := (J.comap (g i)).map (g i)
  have mono : Monotone F := by
    intro i j h
    unfold F
    rw [← comm i j h, ← Ideal.map_map]
    apply Ideal.map_mono
    exact Ideal.map_le_iff_le_comap.mpr le_rfl
  have cover : ∀ x ∈ J, ∃ i, x ∈ F i := by
    intro x hx
    obtain ⟨i,y,rfl⟩ := cov x
    exact ⟨i, Ideal.mem_map_of_mem (g i) (show y ∈ J.comap (g i) from hx)⟩
  obtain ⟨o⟩ := ‹Nonempty ι›
  have fg : (maximalIdeal L).FG := by
    rw [← maxi o]
    exact (maximalIdeal (A o)).fg_of_isNoetherianRing.map _
  obtain ⟨i, hi⟩ := noethApprox (maximalIdeal L) fg J F mono (fun _ => Ideal.map_comap_le) cover
  suffices J = F i from this.symm ▸ (J.comap (g i)).fg_of_isNoetherianRing.map (g i)
  refine le_antisymm ?_ Ideal.map_comap_le
  intro x hx
  obtain ⟨j,y,rfl⟩ := cov x
  obtain ⟨k, ik, jk⟩ := exists_ge_ge i j
  let H := (J.comap (g i)).map (f i k ik)
  have he : H.map (g k) = F i := by unfold H F; rw [Ideal.map_map, comm]
  rw [← he, ← comm j k jk, RingHom.comp_apply]
  apply Ideal.mem_map_of_mem
  apply closedIdeal
  intro n
  rw [← contractFlat (flat k) (loc k) (H ⊔ maximalIdeal (A k) ^ n), Ideal.mem_comap,
    Ideal.map_sup, he, Ideal.map_pow, maxi, ← RingHom.comp_apply, comm]
  exact hi _ hx n

-- 有限关系在同一层成立，平坦性的等式判据遂传到直极限。
theorem flatUnion {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A : ι → Type} [∀ i, CommRing (A i)] {L : Type} [CommRing L]
    (f : ∀ i j, i ≤ j → A i →+* A j) (g : ∀ i, A i →+* L)
    (comm : ∀ i j h, (g j).comp (f i j h) = g i)
    (cov : ∀ x, ∃ i y, g i y = x)
    (inj : ∀ i, Function.Injective (g i))
    (flat : ∀ i j h, (f i j h).Flat) (i : ι) : (g i).Flat := by
  let := (g i).toAlgebra
  change Module.Flat (A i) L
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a x hx
  choose j y hy using fun t : Fin n => cov (x t)
  obtain ⟨k, hk⟩ := (Set.finite_range j).bddAbove
  obtain ⟨l, il, kl⟩ := exists_ge_ge i k
  let z (t : Fin n) := f _ l ((hk (Set.mem_range_self t)).trans kl) (y t)
  have hz (t) : g l (z t) = x t := by
    unfold z
    rw [← RingHom.comp_apply, comm, hy]
  let := (f i l il).toAlgebra
  have : Module.Flat (A i) (A l) := flat i l il
  have sm (r : A i) (b : A l) : g l (r • b) = r • g l b := by
    change g l (f i l il r * b) = g i r * g l b
    rw [map_mul, ← RingHom.comp_apply, comm]
  have he : ∑ t, a t • z t = 0 := by
    apply inj l
    rw [map_sum, map_zero]
    simpa only [sm, hz] using hx
  obtain ⟨d, m, w, hw, hm⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := a) (x := z) he
  refine ⟨d, m, fun t => g l (w t), fun t => ?_, hm⟩
  rw [← hz, hw, map_sum]
  simp only [sm]

theorem kerLocal {A K : Type} [CommRing A] [IsLocalRing A] [Field K]
    (e : A →+* K) [IsLocalHom e] : RingHom.ker e = maximalIdeal A := by
  ext x
  rw [RingHom.mem_ker, ← not_iff_not, notMem_maximalIdeal]
  change e x ≠ 0 ↔ IsUnit x
  rw [← isUnit_iff_ne_zero]
  exact ⟨isUnit_of_map_unit e x, fun h => h.map e⟩

-- 提升一个元素的全部多项式关系。非零的剩余关系可取首一生成元。
theorem onePoly {A K : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field K] (e : A →+* K) [IsLocalHom e] (x : K) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B)
      (q : A[X] →+* B) (d : B →+* K),
      Function.Surjective q ∧ d.comp q = eval₂RingHom e x ∧
      (q.comp C).Flat ∧ RingHom.ker d = (maximalIdeal A).map (q.comp C) := by
  let p := RingHom.ker (eval₂RingHom e x)
  have hc : p.comap C = maximalIdeal A := by
    rw [← kerLocal e]
    ext a
    change eval₂ e x (C a) = 0 ↔ e a = 0
    rw [eval₂_C]
  by_cases hp : p = (p.comap C).map C
  · refine ⟨A[X], inferInstance, inferInstance, RingHom.id _, eval₂RingHom e x,
      Function.surjective_id, rfl, ?_, ?_⟩
    · exact (RingHom.flat_algebraMap_iff (R := A) (S := A[X])).mpr inferInstance
    · rw [hc] at hp
      exact hp
  obtain ⟨r, hr, he⟩ := Polynomial.exists_monic_span_sup_map_eq A p
    (by rw [hc]; infer_instance) hp
  rw [hc] at he
  have hrp : r ∈ p := he.symm ▸ (show r ∈ (maximalIdeal A).map C ⊔ Ideal.span {r}
    from Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton r)))
  let q := AdjoinRoot.mk r
  let d := AdjoinRoot.lift e x (show eval₂ e x r = 0 from hrp)
  have hd : d.comp q = eval₂RingHom e x := RingHom.ext fun a => AdjoinRoot.lift_mk (show eval₂ e x r = 0 from hrp) a
  have hq : Function.Surjective q := AdjoinRoot.mk_surjective
  have : IsNoetherianRing (AdjoinRoot r) := isNoetherianRing_of_surjective A[X] _ q hq
  refine ⟨AdjoinRoot r, inferInstance, this, q, d, hq, hd, ?_, ?_⟩
  · have : Module.Free A (AdjoinRoot r) := Module.Free.of_basis (AdjoinRoot.powerBasis' hr).basis
    exact (RingHom.flat_algebraMap_iff (R := A) (S := AdjoinRoot r)).mpr inferInstance
  · have hk : (RingHom.ker d).comap q = p := by
      unfold p
      rw [← hd]
      rfl
    have hzero : (Ideal.span {r}).map q = ⊥ := by
      rw [Ideal.map_span, Set.image_singleton, show q r = 0 from AdjoinRoot.mk_self, Ideal.span_singleton_eq_bot.mpr rfl]
    rw [← Ideal.map_comap_of_surjective q hq (RingHom.ker d), hk, he, Ideal.map_sup,
      hzero, sup_bot_eq, Ideal.map_map]

theorem oneStep {A K : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field K] (e : A →+* K) [IsLocalHom e] (x : K) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T) (_ : IsNoetherianRing T)
      (f : A →+* T) (d : T →+* K) (z : T),
      IsLocalHom d ∧ d.comp f = e ∧ d z = x ∧ f.Flat ∧
      (maximalIdeal A).map f = maximalIdeal T ∧
      ∀ (U : Type) [CommRing U] (g h : T →+* U), g.comp f = h.comp f → g z = h z → g = h := by
  obtain ⟨B, b, nb, q, t, hq, ht, hf, he⟩ := onePoly e x
  let p := RingHom.ker t
  have : p.IsPrime := RingHom.ker_isPrime t
  let T := Localization.AtPrime p
  let l := algebraMap B T
  have hu (y : p.primeCompl) : IsUnit (t y) := isUnit_iff_ne_zero.mpr y.2
  let d : T →+* K := IsLocalization.lift hu
  have hd : d.comp l = t := IsLocalization.lift_comp hu
  have hl : p.map l = maximalIdeal T := IsLocalization.AtPrime.map_eq_maximalIdeal p T
  have hdl : IsLocalHom d := by
    have hh : maximalIdeal T ≤ RingHom.ker d := by
      rw [← hl, Ideal.map_le_iff_le_comap]
      intro y hy
      change (d.comp l) y = 0
      rw [hd]
      exact hy
    exact ⟨fun a ha => notMem_maximalIdeal.mp fun hm =>
      (isUnit_iff_ne_zero.mp ha) (hh hm)⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, l.comp (q.comp C), d,
    l (q X), hdl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hd, ← RingHom.comp_assoc, ht]
    exact RingHom.ext fun a => eval₂_C e x
  · change ((d.comp l).comp q) X = x
    rw [hd, ht]
    exact eval₂_X _ _
  · exact hf.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T p.primeCompl))
  · rw [← Ideal.map_map, ← he]
    exact hl
  · intro U _ g h heq hz
    apply IsLocalization.ringHom_ext p.primeCompl
    suffices (g.comp l).comp q = (h.comp l).comp q from
      RingHom.ext fun a => by
        obtain ⟨a,rfl⟩ := hq a
        exact DFunLike.congr_fun this a
    exact Polynomial.ringHom_ext' heq hz

-- 为剩余域像中的元素选定提升，要求这些提升连同基环唯一确定出发的同态。
-- 因而任意链上保留这些数据的过渡映射自动满足相容性。
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K]

structure Point2927 (u : R →+* K) where
  A : Type
  cr : CommRing A
  lr : IsLocalRing A
  nr : IsNoetherianRing A
  r : R →+* A
  e : A →+* K
  loc : IsLocalHom e
  base : e.comp r = u
  flat : r.Flat
  maxi : (maximalIdeal R).map r = maximalIdeal A
  mark : K → A
  sec : ∀ x ∈ Set.range e, e (mark x) = x
  rigid : ∀ (U : Type) [CommRing U] (g h : A →+* U), g.comp r = h.comp r →
    (∀ x ∈ Set.range e, g (mark x) = h (mark x)) → g = h

variable {u : R →+* K}

instance (a : Point2927 u) : CommRing a.A := a.cr
instance (a : Point2927 u) : IsLocalRing a.A := a.lr
instance (a : Point2927 u) : IsNoetherianRing a.A := a.nr
instance (a : Point2927 u) : IsLocalHom a.e := a.loc

structure Link2927 (a b : Point2927 u) (f : a.A →+* b.A) : Prop where
  flat : f.Flat
  base : f.comp a.r = b.r
  ev : b.e.comp f = a.e
  mark : ∀ x ∈ Set.range a.e, f (a.mark x) = b.mark x

variable {a b c : Point2927 u} {f : a.A →+* b.A} {g : b.A →+* c.A}

theorem linkRange (h : Link2927 a b f) : Set.range a.e ⊆ Set.range b.e := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f x, DFunLike.congr_fun h.ev x⟩

theorem linkComp (h : Link2927 a b f) (j : Link2927 b c g) :
    Link2927 a c (g.comp f) where
  flat := h.flat.comp j.flat
  base := by rw [RingHom.comp_assoc, h.base, j.base]
  ev := by rw [← RingHom.comp_assoc, j.ev, h.ev]
  mark x hx := by rw [RingHom.comp_apply, h.mark x hx, j.mark x (linkRange h hx)]

theorem linkId (a : Point2927 u) : Link2927 a a (RingHom.id _) :=
  ⟨RingHom.Flat.id _, rfl, rfl, fun _ _ => rfl⟩

theorem linkUnique {f' : a.A →+* b.A} (h : Link2927 a b f) (h' : Link2927 a b f') :
    f = f' := a.rigid _ _ _ (h.base.trans h'.base.symm)
      (fun x hx => (h.mark x hx).trans (h'.mark x hx).symm)

theorem linkLocal (h : Link2927 a b f) : IsLocalHom f := by
  have : IsLocalHom (b.e.comp f) := h.ev.symm ▸ a.loc
  exact isLocalHom_of_comp f b.e

-- 严格扩张必须增大剩余域的像，使每条链可以用小类型编号。
instance : PartialOrder (Point2927 u) where
  le a b := a = b ∨ (Set.range a.e < Set.range b.e ∧ ∃ f, Link2927 a b f)
  le_refl _ := Or.inl rfl
  le_trans a b c h k := by
    rcases h with rfl | ⟨h, f, hf⟩
    · exact k
    rcases k with rfl | ⟨k, g, hg⟩
    · exact Or.inr ⟨h, f, hf⟩
    exact Or.inr ⟨h.trans k, _, linkComp hf hg⟩
  le_antisymm a b h k := by
    rcases h with h | h
    · exact h
    rcases k with k | k
    · exact k.symm
    exact (h.1.asymm k.1).elim

theorem linkOfLE (h : a ≤ b) : ∃ f, Link2927 a b f := by
  rcases h with rfl | h
  · exact ⟨_, linkId _⟩
  exact h.2

theorem growPoint (a : Point2927 u) (x : K) (hx : x ∉ Set.range a.e) :
    ∃ b, a < b := by
  classical
  obtain ⟨T, ct, lt, nt, f, d, z, hd, he, hz, hf, hm, hu⟩ := oneStep a.e x
  let m (y : K) := if y ∈ Set.range a.e then f (a.mark y)
    else if y = x then z else Function.invFun d y
  have hmold (y) (hy : y ∈ Set.range a.e) : f (a.mark y) = m y := by simp only [m, ite_eq_left hy]
  have hmnew : m x = z := by unfold m; rw [ite_eq_right hx, ite_eq_left rfl]
  have sec (y) (hy : y ∈ Set.range d) : d (m y) = y := by
    by_cases h : y ∈ Set.range a.e
    · rw [← hmold _ h, ← RingHom.comp_apply, he, a.sec _ h]
    by_cases h' : y = x
    · rw [h', hmnew, hz]
    simpa only [m, ite_eq_right h, ite_eq_right h'] using Function.invFun_eq hy
  have sub : Set.range a.e ⊆ Set.range d := by
    rintro _ ⟨y,rfl⟩
    exact ⟨f y, DFunLike.congr_fun he y⟩
  let b : Point2927 u := {
    A := T
    cr := ct
    lr := lt
    nr := nt
    r := f.comp a.r
    e := d
    loc := hd
    base := by rw [← RingHom.comp_assoc, he, a.base]
    flat := a.flat.comp hf
    maxi := by rw [← Ideal.map_map, a.maxi, hm]
    mark := m
    sec := sec
    rigid := by
      intro U _ g h hr hg
      apply hu
      · apply a.rigid
        · exact hr
        intro y hy
        simp only [RingHom.comp_apply, hmold _ hy, hg _ (sub hy)]
      · rw [← hmnew]
        exact hg x ⟨z, hz⟩ }
  have hlt : Set.range a.e < Set.range b.e :=
    lt_of_le_not_ge sub (fun h => hx (h (show x ∈ Set.range b.e from ⟨z,hz⟩)))
  have hab : a ≤ b := Or.inr ⟨hlt, f, hf, rfl, he, hmold⟩
  refine ⟨b, lt_of_le_not_ge hab fun h => ?_⟩
  obtain ⟨_, hh⟩ := linkOfLE h
  exact hlt.not_ge (linkRange hh)

theorem firstPoint [IsNoetherianRing R] (u : R →+* K) [IsLocalHom u] :
    Nonempty (Point2927 u) := by
  classical
  exact ⟨{
    A := R
    cr := inferInstance
    lr := inferInstance
    nr := inferInstance
    r := RingHom.id R
    e := u
    loc := inferInstance
    base := rfl
    flat := RingHom.Flat.id _
    maxi := by rw [Ideal.map_id]
    mark := Function.invFun u
    sec := fun _ h => Function.invFun_eq h
    rigid := fun _ _ _ _ h _ => h }⟩

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

omit [Nonempty ι] in
theorem unionMarks (s : ι → Point2927 u) {L : Type} [CommRing L]
    (d : L →+* K) (g : ∀ i, (s i).A →+* L)
    (ev : ∀ i, d.comp (g i) = (s i).e)
    (cov : ∀ x, ∃ i y, g i y = x)
    (f : ∀ i j, i ≤ j → (s i).A →+* (s j).A)
    (link : ∀ i j h, Link2927 (s i) (s j) (f i j h))
    (comm : ∀ i j h, (g j).comp (f i j h) = g i) :
    ∃ m : K → L, (∀ x ∈ Set.range d, d (m x) = x) ∧
      ∀ i x, x ∈ Set.range (s i).e → g i ((s i).mark x) = m x := by
  classical
  have get (x : K) (hx : x ∈ Set.range d) : ∃ i, x ∈ Set.range (s i).e := by
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨i,z,rfl⟩ := cov y
    exact ⟨i,z,(DFunLike.congr_fun (ev i) z).symm⟩
  choose j hj using get
  let m (x : K) := if h : x ∈ Set.range d then
    g (j x h) ((s (j x h)).mark x) else 0
  have compat (i k : ι) (h : i ≤ k) (x) (hx : x ∈ Set.range (s i).e) :
      g i ((s i).mark x) = g k ((s k).mark x) := by
    rw [← comm i k h, RingHom.comp_apply, (link i k h).mark x hx]
  refine ⟨m, ?_, ?_⟩
  · intro x hx
    simp only [m, dite_eq_left hx]
    rw [← RingHom.comp_apply, ev, (s _).sec _ (hj x hx)]
  · intro i x hx
    have h : x ∈ Set.range d :=
      ⟨_, (DFunLike.congr_fun (ev i) ((s i).mark x)).trans ((s i).sec x hx)⟩
    simp only [m, dite_eq_left h]
    obtain ⟨k, ik, jk⟩ := exists_ge_ge i (j x h)
    exact (compat i k ik x hx).trans (compat _ k jk x (hj x h)).symm

-- 将相容环系的直极限装备成新的扩张，并保留所有已选提升。
theorem assemblePoint (s : ι → Point2927 u) {L : Type} [CommRing L]
    (d : L →+* K) (g : ∀ i, (s i).A →+* L)
    (ev : ∀ i, d.comp (g i) = (s i).e)
    (cov : ∀ x, ∃ i y, g i y = x)
    (inj : ∀ i, Function.Injective (g i))
    (f : ∀ i j, i ≤ j → (s i).A →+* (s j).A)
    (link : ∀ i j h, Link2927 (s i) (s j) (f i j h))
    (comm : ∀ i j h, (g j).comp (f i j h) = g i) :
    ∃ b, ∀ i, ∃ t, Link2927 (s i) b t := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have : Nontrivial L := ⟨⟨0,1, fun h => zero_ne_one (α := K)
    (by simpa only [map_zero, map_one] using congrArg d h)⟩⟩
  have : IsLocalRing L := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨i,y,rfl⟩ := cov x
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show y + (1 - y) = 1 by abel) with h|h
    · exact Or.inl (h.map (g i))
    · exact Or.inr (by simpa only [map_sub, map_one] using h.map (g i))
  have hd : IsLocalHom d := by
    constructor
    intro x hx
    obtain ⟨i,y,rfl⟩ := cov x
    apply IsUnit.map (g i)
    apply isUnit_of_map_unit (s i).e y
    rw [← ev i]
    exact hx
  have gl (i) : IsLocalHom (g i) := by
    have : IsLocalHom (d.comp (g i)) := by rw [ev]; infer_instance
    exact isLocalHom_of_comp _ d
  have gf := flatUnion (A := fun i => (s i).A) f g comm cov inj
    (fun i j h => (link i j h).flat)
  let r := (g o).comp (s o).r
  have compat (i j : ι) (h : i ≤ j) : (g i).comp (s i).r = (g j).comp (s j).r := by
    rw [← comm i j h, RingHom.comp_assoc, (link i j h).base]
  have base (i) : (g i).comp (s i).r = r := by
    obtain ⟨j, ij, oj⟩ := exists_ge_ge i o
    exact (compat i j ij).trans (compat o j oj).symm
  have gm (i) : (maximalIdeal (s i).A).map (g i) = (maximalIdeal R).map r := by
    rw [← (s i).maxi, Ideal.map_map, base]
  have hm : (maximalIdeal R).map r = maximalIdeal L := by
    apply le_antisymm
    · rw [← gm o, Ideal.map_le_iff_le_comap]
      exact fun x hx => show ¬ IsUnit (g o x) from fun h => hx (isUnit_of_map_unit (g o) x h)
    · intro x hx
      obtain ⟨i,y,rfl⟩ := cov x
      rw [← gm i]
      apply Ideal.mem_map_of_mem
      exact fun h => hx (h.map (g i))
  have hn := noethUnion (A := fun i => (s i).A) f g comm cov gf gl (fun i => (gm i).trans hm)
  obtain ⟨m, sec, mark⟩ := unionMarks s d g ev cov f link comm
  let b : Point2927 u := {
    A := L
    cr := inferInstance
    lr := inferInstance
    nr := hn
    r := r
    e := d
    loc := hd
    base := by unfold r; rw [← RingHom.comp_assoc, ev, (s o).base]
    flat := (s o).flat.comp (gf o)
    maxi := hm
    mark := m
    sec := sec
    rigid := by
      intro U _ p q hr h
      apply RingHom.ext
      intro x
      obtain ⟨i,y,rfl⟩ := cov x
      suffices p.comp (g i) = q.comp (g i) from DFunLike.congr_fun this y
      apply (s i).rigid
      · rw [RingHom.comp_assoc, RingHom.comp_assoc, base, hr]
      · intro z hz
        rw [RingHom.comp_apply, RingHom.comp_apply, mark _ _ hz]
        exact h z ⟨_, sec z (by
          obtain ⟨v,rfl⟩ := hz
          exact ⟨_, DFunLike.congr_fun (ev i) v⟩)⟩ }
  exact ⟨b, fun i => ⟨g i, gf i, base i, ev i, mark i⟩⟩

theorem limitPoint (s : ι → Point2927 u) (hs : Monotone s) :
    ∃ b, ∀ i, ∃ t, Link2927 (s i) b t := by
  classical
  choose f link using fun i j (h : i ≤ j) => linkOfLE (hs h)
  let A := fun i => (s i).A
  let F := fun i j (h : i ≤ j) => ⇑(f i j h)
  have : DirectedSystem A (F · · ·) := by
    constructor
    · intro i x
      exact DFunLike.congr_fun (linkUnique (link i i le_rfl) (linkId _)) x
    · intro k j i h l x
      exact DFunLike.congr_fun (linkUnique (linkComp (link i j h) (link j k l))
        (link i k (h.trans l))) x
  let L := Ring.DirectLimit A F
  let g := Ring.DirectLimit.of A F
  let d : L →+* K := Ring.DirectLimit.lift A F K (fun i => (s i).e)
    (fun i j h x => DFunLike.congr_fun (link i j h).ev x)
  have ev (i) : d.comp (g i) = (s i).e := by
    ext x
    exact Ring.DirectLimit.lift_of (G := A) (f := F) K (fun j => (s j).e)
      (fun j k h y => DFunLike.congr_fun (link j k h).ev y) i x
  have inj (i) : Function.Injective (g i) :=
    Ring.DirectLimit.of_injective (G := A) f
      (fun i j h => injFlat (link i j h).flat (linkLocal (link i j h))) i
  exact assemblePoint s d g ev (fun x => Ring.DirectLimit.exists_of x) inj f link
    (fun i j h => RingHom.ext fun x => Ring.DirectLimit.of_f (G := A) (f := F) h x)

-- 链中的不同点有不同的剩余域像，故可缩小指标的宇宙。
theorem chainBound (c : Set (Point2927 u)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  classical
  by_cases ht : ∃ a ∈ c, ∀ b ∈ c, b ≤ a
  · obtain ⟨a, _, ha⟩ := ht
    exact ⟨a, fun _ h => ha _ h⟩
  have eq {a b : Point2927 u} (h : a ≤ b) (he : Set.range a.e = Set.range b.e) :
      a = b := by
    rcases h with h | h
    · exact h
    · exact (h.1.ne he).elim
  have inj : Function.Injective (fun a : c => Set.range a.val.e) := by
    intro a b h
    apply Subtype.ext
    rcases hc.total a.2 b.2 with l|l
    · exact eq l h
    · exact (eq l h.symm).symm
  have : Small.{0} c := small_of_injective inj
  let I := Shrink.{0} c
  let w : I ≃ c := (equivShrink c).symm
  let s (i : I) := (w i).val
  let : Preorder I := Preorder.lift s
  have : Nonempty I := ⟨w.symm ⟨hne.choose, hne.choose_spec⟩⟩
  have : IsDirectedOrder I := by
    constructor
    intro i j
    rcases hc.total (w i).2 (w j).2 with h | h
    · exact ⟨j,h,le_rfl⟩
    · exact ⟨i,le_rfl,h⟩
  obtain ⟨b, hb⟩ := limitPoint s (fun _ _ h => h)
  have links (a) (ha : a ∈ c) : ∃ f, Link2927 a b f := by
    obtain ⟨i,hi⟩ := w.surjective ⟨a,ha⟩
    have he : s i = a := congrArg Subtype.val hi
    rw [← he]
    exact hb i
  refine ⟨b, fun a ha => ?_⟩
  obtain ⟨f, hf⟩ := links a ha
  refine Or.inr ⟨lt_of_le_not_ge (linkRange hf) ?_, f, hf⟩
  intro h
  apply ht
  refine ⟨a,ha,fun z hz => ?_⟩
  rcases hc.total hz ha with l|l
  · exact l
  obtain ⟨_,hl⟩ := linkOfLE l
  obtain ⟨_,hz'⟩ := links z hz
  exact (eq l (Set.Subset.antisymm (linkRange hl) ((linkRange hz').trans h))).symm.le

theorem fullPoint [IsNoetherianRing R] (u : R →+* K) [IsLocalHom u] :
    ∃ a : Point2927 u, Function.Surjective a.e := by
  have := firstPoint u
  obtain ⟨a, ha⟩ := zorn_le_nonempty (chainBound (u := u))
  refine ⟨a, fun x => ?_⟩
  by_contra h
  obtain ⟨b,hb⟩ := growPoint a x h
  exact hb.not_ge (ha hb.le)

theorem prove_claim_4 : Audit.A2927.claim_4 := by
  intro R _ _ _ K _ _
  let u := (algebraMap (ResidueField R) K).comp (residue R)
  have hu : IsLocalHom u := by
    constructor
    intro x hx
    apply isUnit_of_map_unit (residue R) x
    apply isUnit_iff_ne_zero.mpr
    intro he
    apply isUnit_iff_ne_zero.mp hx
    simp only [u, RingHom.comp_apply, he, map_zero]
  obtain ⟨a, ha⟩ := fullPoint u
  have hl : IsLocalHom a.r := by
    have : IsLocalHom (a.e.comp a.r) := by rw [a.base]; exact hu
    exact isLocalHom_of_comp _ a.e
  refine ⟨a.A, a.cr, a.lr, a.nr, a.r, hl, a.flat, a.maxi.symm, ?_⟩
  let : Algebra (ResidueField R) (ResidueField a.A) := (ResidueField.map a.r).toAlgebra
  let d := ResidueField.lift a.e
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,rfl⟩ := ha x
    exact ⟨residue a.A y, ResidueField.lift_residue_apply _ _⟩
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective d ⟨d.injective,hd⟩) ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  change d (ResidueField.map a.r (residue R y)) = u y
  rw [ResidueField.map_residue]
  exact DFunLike.congr_fun a.base y

end Sub.S10692
