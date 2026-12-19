import Mathlib
import Audit.A5891

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8412

open Audit.A5891

open Finset
open scoped Classical

variable {F A H G C : Type*} [Field F] [Group G] [Group H] [Group C]
  [Ring A] [Algebra F A]

def Cocycle (α : H → H → Fˣ) :=
  ∀ a b c, α a b * α (a*b) c = α b c * α a (b*c)

variable {α : H → H → Fˣ}

lemma Cocycle.left (h : Cocycle α) (x : H) : α 1 x = α 1 1 := by
  have he := h 1 1 x
  rw [one_mul,one_mul] at he
  exact (mul_right_cancel he).symm

lemma Cocycle.right (h : Cocycle α) (x : H) : α x 1 = α 1 1 := by
  have he := h x 1 1
  rw [mul_one,mul_one] at he
  exact mul_right_cancel he

structure Cover (h : Cocycle α) where
  factor : Fˣ
  key : H

variable {h : Cocycle α}

lemma cover_ext {x y : Cover h} (hf : x.factor=y.factor) (hk : x.key=y.key) : x=y := by
  cases x; cases y; congr

instance cover_group (h : Cocycle α) : Group (Cover h) where
  mul x y := ⟨x.factor*y.factor*α x.key y.key,x.key*y.key⟩
  one := ⟨(α 1 1)⁻¹,1⟩
  inv x := ⟨(α 1 1)⁻¹ * (x.factor * α x.key⁻¹ x.key)⁻¹, x.key⁻¹⟩
  one_mul x := cover_ext (by
    change (α 1 1)⁻¹*x.factor*α 1 x.key=x.factor
    rw [h.left x.key,mul_right_comm,inv_mul_cancel,one_mul]) (one_mul _)
  mul_one x := cover_ext (by
    change x.factor*(α 1 1)⁻¹*α x.key 1=x.factor
    rw [h.right x.key,mul_assoc,inv_mul_cancel,mul_one]) (mul_one _)
  inv_mul_cancel x := cover_ext (by
    change (α 1 1)⁻¹ * (x.factor * α x.key⁻¹ x.key)⁻¹ * x.factor * α x.key⁻¹ x.key = (α 1 1)⁻¹
    group) (inv_mul_cancel _)
  mul_assoc x y z := by
    apply cover_ext _ (mul_assoc _ _ _)
    change x.factor*y.factor*α x.key y.key*z.factor*α (x.key*y.key) z.key =
      x.factor*(y.factor*z.factor*α y.key z.key)*α x.key (y.key*z.key)
    rw [show x.factor*y.factor*α x.key y.key*z.factor*α (x.key*y.key) z.key =
        x.factor*y.factor*z.factor*(α x.key y.key * α (x.key*y.key) z.key) by ac_rfl,
      h x.key y.key z.key]
    ac_rfl

def project (h : Cocycle α) : Cover h →* H where
  toFun x := x.key
  map_one' := rfl
  map_mul' _ _ := rfl

def adjust (h : Cocycle α) : Fˣ →* Cover h where
  toFun a := ⟨a*(α 1 1)⁻¹,1⟩
  map_one' := cover_ext (one_mul _) rfl
  map_mul' a b := cover_ext (by
    change a*b*(α 1 1)⁻¹ = a*(α 1 1)⁻¹*(b*(α 1 1)⁻¹)*α 1 1
    group
    ac_rfl) (one_mul _).symm

lemma adjust_commute (h : Cocycle α) (a : Fˣ) (x : Cover h) : Commute (adjust h a) x := by
  apply cover_ext _ (by exact (one_mul x.key).trans (mul_one _).symm)
  change a*(α 1 1)⁻¹*x.factor*α 1 x.key = x.factor*(a*(α 1 1)⁻¹)*α x.key 1
  rw [h.left x.key,h.right x.key]
  ac_rfl

-- Split the central extension over a cyclic subgroup. Correct the order
-- of a lifted generator using one root in the ground field.
lemma split_cyclic [Finite C] [IsCyclic C] [IsAlgClosed F] (h : Cocycle α) (φ : C →* H) :
    ∃ ψ : C →* Cover h, ∀ c, project h (ψ c) = φ c := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=C)
  let x : Cover h := ⟨1,φ g⟩
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  have hh : (x^n).key = 1 := by
    change project h (x^n) = _
    rw [map_pow,show project h x=φ g from rfl,← map_pow,pow_orderOf_eq_one g,map_one]
  let d := (x^n).factor * α 1 1
  have hd : x^n = adjust h d := cover_ext (by
    change _ = ((x^n).factor*α 1 1)*(α 1 1)⁻¹
    group) hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d⁻¹:Fˣ):F) hn
  have hne : z ≠ 0 := by
    intro h0
    rw [h0,zero_pow hn.ne'] at hz
    exact d⁻¹.ne_zero hz.symm
  let t := Units.mk0 z hne
  have ht : t^n=d⁻¹ := Units.ext (by simpa [t] using hz)
  let y := adjust h t * x
  have hy : y^n=1 := by
    unfold y
    rw [(adjust_commute h t x).mul_pow,← map_pow,ht,hd,map_inv,inv_mul_cancel]
  choose k hk using fun c => (Submonoid.mem_powers_iff _ _).mp (hg c)
  let ψ : C →* Cover h :=
    { toFun c := y ^ k c
      map_one' := by
        rw [← pow_zero y]
        exact pow_eq_pow_of_modEq (pow_eq_pow_iff_modEq.mp (by rw [hk,pow_zero])) hy
      map_mul' := fun a b => by
        rw [← pow_add]
        exact pow_eq_pow_of_modEq (pow_eq_pow_iff_modEq.mp (by rw [hk,pow_add,hk,hk])) hy }
  refine ⟨ψ,fun c => ?_⟩
  change project h (y^k c) = _
  rw [map_pow,show project h y=φ g from one_mul _,← map_pow,hk]

variable {r : ℕ} {D Z : Subgroup G} {s : Fin r → G} {i j k : Fin r}

lemma rel_id (D Z : Subgroup G) (s : Fin r → G) (i : Fin r) : RelSim D Z s i i :=
  ⟨1,D.one_mem,by simp⟩

lemma rel_symm (h : RelSim D Z s i j) : RelSim D Z s j i := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x⁻¹,D.inv_mem hx,by simpa [mul_assoc] using Z.inv_mem he⟩

lemma rel_trans (h : RelSim D Z s i j) (h' : RelSim D Z s j k) : RelSim D Z s i k := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨y,hy,hf⟩ := h'
  exact ⟨x*y,D.mul_mem hx hy,by simpa [mul_assoc] using Z.mul_mem he hf⟩

lemma partition_indices (D Z : Subgroup G) (s : Fin r → G) :
    ∃ (l : ℕ) (B : Fin l → Finset (Fin r)),
      (∀ a, (B a).Nonempty) ∧ (∀ a b, a ≠ b → Disjoint (B a) (B b)) ∧
      univ.biUnion B = univ ∧ (∑ a, (B a).card) = r ∧
      ∀ a, ∃ t ∈ B a, ∀ u, u ∈ B a ↔ RelSim D Z s t u := by
  let f (t : Fin r) := univ.filter (RelSim D Z s t)
  let L := univ.image f
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let B (a : Fin L.card) := (E a).val
  have he (a) : ∃ t ∈ B a, ∀ u, u ∈ B a ↔ RelSim D Z s t u := by
    obtain ⟨t,_,ht⟩ := mem_image.mp (E a).property
    unfold B
    rw [← ht]
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,rel_id D Z s t⟩,fun u => by simp [f]⟩
  have hd (a b) (hab : a ≠ b) : Disjoint (B a) (B b) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,hp⟩ := he a
    obtain ⟨q,_,hq⟩ := he b
    have h1 := rel_trans ((hp _).mp hx) (rel_symm ((hq _).mp hy))
    apply hab
    apply E.injective
    apply Subtype.ext
    change B a = B b
    ext v
    rw [hp,hq]
    exact ⟨rel_trans (rel_symm h1),rel_trans h1⟩
  have hu : univ.biUnion B = univ := by
    apply eq_univ_of_forall
    intro x
    let y : L := ⟨f x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    refine mem_biUnion.mpr ⟨E.symm y,mem_univ _,?_⟩
    rw [show B (E.symm y)=f x from congrArg Subtype.val (E.apply_symm_apply y)]
    exact mem_filter.mpr ⟨mem_univ _,rel_id D Z s x⟩
  refine ⟨L.card,B,fun a => by obtain ⟨t,ht,_⟩ := he a; exact ⟨t,ht⟩,hd,hu,?_,he⟩
  rw [← card_biUnion (fun a _ b _ hab => hd a b hab),hu,card_univ,Fintype.card_fin]

lemma nat_power [Finite G] {g x : G} :
    (∃ a : ℕ, x = g^a) ↔ x ∈ Subgroup.zpowers g := by
  rw [← mem_powers_iff_mem_zpowers,Submonoid.mem_powers_iff]
  exact exists_congr fun _ => eq_comm

lemma cyclic_comm {g x y : G} (hx : x ∈ Subgroup.zpowers g)
    (hy : y ∈ Subgroup.zpowers g) : Commute x y := by
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨b,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact ((Commute.refl g).zpow_left a).zpow_right b

def stabilizerPart (D Z : Subgroup G) (s : Fin r → G) (q : Fin r) :=
  Subgroup.map (MulAut.conj (s q)⁻¹) D ⊓ Z

variable {q : Fin r} {B : Finset (Fin r)}

def embedBase (D Z : Subgroup G) (s : Fin r → G) (q : Fin r) :
    stabilizerPart D Z s q →* D where
  toFun c := ⟨s q*c.val*(s q)⁻¹,by
    obtain ⟨y,hy,he⟩ := c.property.1
    change (s q)⁻¹*y*((s q)⁻¹)⁻¹ = c.val at he
    rw [← he]
    simpa [mul_assoc] using hy⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

structure Chart (D Z : Subgroup G) (s : Fin r → G) (q : Fin r) (B : Finset (Fin r)) where
  tag : Fin r → D
  mem : ∀ i ∈ B, modelDeg s (tag i) q i ∈ Z

lemma chart_exists (hr : ∀ u, u ∈ B ↔ RelSim D Z s q u) : Nonempty (Chart D Z s q B) := by
  have ht (i : Fin r) : ∃ x : D, i ∈ B → modelDeg s x q i ∈ Z := by
    by_cases hi : i ∈ B
    · obtain ⟨x,hx,he⟩ := (hr i).mp hi
      exact ⟨⟨x,hx⟩,fun _ => he⟩
    exact ⟨1,fun h => (hi h).elim⟩
  choose t ht' using ht
  exact ⟨⟨t,ht'⟩⟩

variable (U : Chart D Z s q B)

def Chart.w (i : Fin r) := modelDeg s (U.tag i) q i

def Chart.label (c : stabilizerPart D Z s q) (i j : Fin r) :=
  (U.tag i)⁻¹ * embedBase D Z s q c * U.tag j

lemma Chart.degree (c : stabilizerPart D Z s q) (i j : Fin r) :
    modelDeg s (U.label c i j) i j = (U.w i)⁻¹ * c.val * U.w j := by
  simp only [Chart.label,Chart.w,modelDeg,Subgroup.coe_mul,Subgroup.coe_inv,embedBase,
    MonoidHom.coe_mk,OneHom.coe_mk]
  group

lemma Chart.compat (c : stabilizerPart D Z s q) (hi : i ∈ B) (hj : j ∈ B) :
    modelDeg s (U.label c i j) i j ∈ Z := by
  rw [U.degree]
  exact Z.mul_mem (Z.mul_mem (Z.inv_mem (U.mem i hi)) c.property.2) (U.mem j hj)

lemma Chart.inject {c d : stabilizerPart D Z s q}
    (he : U.label c i j = U.label d i j) : c = d := by
  have hh := congrArg (fun x : D => modelDeg s x i j) he
  simp only [U.degree] at hh
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hh))

lemma label_unique {a b : D} (he : modelDeg s a i j = modelDeg s b i j) : a=b :=
  Subtype.ext (mul_left_cancel (mul_right_cancel he))

lemma Chart.surj (hi : i ∈ B) (hj : j ∈ B) (y : D) (hy : modelDeg s y i j ∈ Z) :
    ∃ c, U.label c i j = y := by
  let z := U.w i * modelDeg s y i j * (U.w j)⁻¹
  have hz : z ∈ stabilizerPart D Z s q := by
    constructor
    · refine ⟨(U.tag i).val * y.val * (U.tag j).val⁻¹,
        D.mul_mem (D.mul_mem (U.tag i).property y.property) (D.inv_mem (U.tag j).property),?_⟩
      change (s q)⁻¹*((U.tag i).val * y.val * (U.tag j).val⁻¹)*((s q)⁻¹)⁻¹ = z
      unfold z Chart.w modelDeg
      group
    · exact Z.mul_mem (Z.mul_mem (U.mem i hi) hy) (Z.inv_mem (U.mem j hj))
  refine ⟨⟨z,hz⟩,label_unique (s:=s) (i:=i) (j:=j) ?_⟩
  rw [U.degree]
  change (U.w i)⁻¹ * (U.w i * modelDeg s y i j * (U.w j)⁻¹) * U.w j = _
  group

variable {g : G} {ω : D → D → Fˣ}

structure Coeffs (U : Chart D Z s q B) (ω : D → D → Fˣ) where
  scale : stabilizerPart D Z s q → Fin r → Fin r → Fˣ
  law : ∀ a b i j k, scale a i j * scale b j k * ω (U.label a i j) (U.label b j k) =
    scale (a*b) i k

lemma Chart.compose_labels (a b : stabilizerPart D Z s q) (i j k : Fin r) :
    U.label a i j * U.label b j k = U.label (a*b) i k := by
  simp [Chart.label,map_mul,mul_assoc]

lemma coefficients [Fintype G] [IsAlgClosed F] (V : Chart D (Subgroup.zpowers g) s q B)
    (hc : Cocycle ω) : Nonempty (Coeffs V ω) := by
  let C := stabilizerPart D (Subgroup.zpowers g) s q
  let φ := embedBase D (Subgroup.zpowers g) s q
  have hle : C ≤ Subgroup.zpowers g := inf_le_right
  have : IsCyclic C := Subgroup.isCyclic_of_le hle
  obtain ⟨ψ,hψ⟩ := split_cyclic hc φ
  let L (i : Fin r) : Cover hc := ⟨1,V.tag i⟩
  let T (c : C) (i j : Fin r) := (L i)⁻¹ * ψ c * L j
  have he (c : C) (i j : Fin r) : (T c i j).key = V.label c i j := by
    change project hc (T c i j) = _
    rw [show T c i j = (L i)⁻¹ * ψ c * L j from rfl,map_mul,map_mul,map_inv,hψ]
    rfl
  refine ⟨⟨fun c i j => (T c i j).factor,?_⟩⟩
  intro a b i j k
  have hh : T a i j * T b j k = T (a*b) i k := by
    unfold T
    rw [map_mul]
    group
  rw [← he,← he]
  exact congrArg Cover.factor hh

abbrev Key (D : Subgroup G) (r : ℕ) := D × Fin r × Fin r
variable [DecidableEq G]

abbrev BMap (F A : Type*) [Field F] [Ring A] [Algebra F A] (D : Subgroup G) (r : ℕ) :=
  A ≃ₗ[F] (Key D r → F)

noncomputable def unitAt (e : BMap F A D r) (a : D) (i j : Fin r) :=
  e.symm (Pi.single (a,i,j) 1)

def entryDegree (s : Fin r → G) (v : Key D r) := modelDeg s v.1 v.2.1 v.2.2

def onKeys (P : Key D r → Prop) : Submodule F (Key D r → F) where
  carrier := {x | ∀ t, x t ≠ 0 → P t}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t ht
    by_cases he : x t = 0
    · exact hy t (by simpa [he] using ht)
    exact hx t he
  smul_mem' := by
    intro a x hx t ht
    exact hx t (fun he => ht (by simp [he]))

lemma model_iff [Fintype G] (x : Key D r → F) :
    x ∈ modelComp s g ↔ ∀ v, x v ≠ 0 → entryDegree s v = g := by
  constructor
  · have hs : modelComp s g ≤ onKeys (F:=F) (fun v : Key D r => entryDegree s v = g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,i,j,hd,rfl⟩ v hv
      by_cases he : v = (a,i,j)
      · subst v; exact hd
      simp [he] at hv
    exact fun h => hs h
  · intro h
    have hx : (∑ v, x v • Pi.single v (1:F)) = x := by
      funext k
      simp [Pi.single_apply,Finset.sum_apply]
    rw [← hx]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : x v = 0
    · simp [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨v.1,v.2.1,v.2.2,h v hv,rfl⟩)

variable [Fintype G] {E : BMap F A D r} {S : G → Submodule F A}

lemma entry_iff (hp : HasPresentation S ω s E) (x : A) (u : G) :
    x ∈ S u ↔ ∀ t, E x t ≠ 0 → entryDegree s t = u :=
  (hp.2.1 _ _).trans (model_iff _)

lemma entry_mem (hp : HasPresentation S ω s E) (a : D) (i j : Fin r) :
    unitAt E a i j ∈ S (modelDeg s a i j) := by
  rw [hp.2.1,unitAt,E.apply_symm_apply]
  exact Submodule.subset_span ⟨a,i,j,rfl,rfl⟩

lemma expand_key (E : BMap F A D r) (x : A) :
    ∑ v : Key D r, E x v • unitAt E v.1 v.2.1 v.2.2 = x := by
  apply E.injective
  rw [map_sum]
  simp only [unitAt,map_smul,LinearEquiv.apply_symm_apply]
  funext t
  simp [Finset.sum_apply,Pi.single_apply]

def allowed (s : Fin r → G) (g : G) (B : Finset (Fin r)) (v : Key D r) :=
  v.2.1 ∈ B ∧ v.2.2 ∈ B ∧ entryDegree s v ∈ Subgroup.zpowers g

lemma allowed_mem (E : BMap F A D r) (v : Key D r) (h : allowed s g B v) :
    unitAt E v.1 v.2.1 v.2.2 ∈ blockSpan E s g B :=
  Submodule.subset_span ⟨_,_,_,h.1,h.2.1,nat_power.mpr h.2.2,rfl⟩

lemma block_iff (x : A) : x ∈ blockSpan E s g B ↔ ∀ v, E x v ≠ 0 → allowed s g B v := by
  constructor
  · have hu : blockSpan E s g B ≤ (onKeys (allowed s g B)).comap E.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,i,j,hi,hj,hg,rfl⟩ v hv
      change E (E.symm _) v ≠ 0 at hv
      rw [E.apply_symm_apply] at hv
      by_cases he : v=(a,i,j)
      · subst v; exact ⟨hi,hj,nat_power.mp hg⟩
      simp [he] at hv
    exact fun h => hu h
  · intro h
    have ht := expand_key E x
    refine ht ▸ ?_
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : E x v = 0
    · simp [hv]
    exact Submodule.smul_mem _ _ (allowed_mem E v (h v hv))

omit [DecidableEq G] [Fintype G] in
lemma support_nonempty {x : A} (E : BMap F A D r) (hn : x ≠ 0) :
    ∃ v, E x v ≠ 0 := by
  by_contra! h
  exact hn (E.injective (by rw [map_zero]; exact funext h))

lemma blocks_disjoint {B' : Finset (Fin r)} (hd : Disjoint B B') :
    Disjoint (blockSpan E s g B) (blockSpan E s g B') := by
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  by_contra hn
  obtain ⟨v,hv⟩ := support_nonempty E hn
  exact disjoint_left.mp hd (((block_iff _).mp hx) v hv).1 (((block_iff _).mp hx') v hv).1

lemma blocks_span {l : ℕ} (R : Fin l → Finset (Fin r))
    (hp : HasPresentation S ω s E) (hu : univ.biUnion R = univ)
    (he : ∀ a, ∃ t ∈ R a, ∀ u, u ∈ R a ↔ RelSim D (Subgroup.zpowers g) s t u) :
    (⨆ a, blockSpan E s g (R a)) = ⨆ j : Fin (orderOf g), S (g^j.val) := by
  apply le_antisymm
  · apply iSup_le
    intro a
    apply Submodule.span_le.mpr
    rintro _ ⟨h,i,j,_,_,⟨k,hk⟩,rfl⟩
    apply le_iSup (fun j : Fin (orderOf g) => S (g^j.val))
      (⟨k % orderOf g,Nat.mod_lt _ (orderOf_pos _)⟩ : Fin (orderOf g))
    change unitAt E h i j ∈ S (g^(k % orderOf g))
    rw [pow_mod_orderOf,← hk]
    exact entry_mem hp _ _ _
  · apply iSup_le
    intro k x hx
    have ht := expand_key E x
    refine ht ▸ ?_
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : E x v = 0
    · simp [hv]
    apply Submodule.smul_mem
    have hdeg : entryDegree s v ∈ Subgroup.zpowers g :=
      nat_power.mp ⟨_,(entry_iff hp _ _).mp hx v hv⟩
    obtain ⟨a,_,hi⟩ := mem_biUnion.mp (show v.2.1 ∈ univ.biUnion R by rw [hu]; simp)
    obtain ⟨t,_,ha⟩ := he a
    have hr : RelSim D (Subgroup.zpowers g) s v.2.1 v.2.2 :=
      ⟨v.1.val,v.1.property,hdeg⟩
    have hj := (ha _).mpr (rel_trans ((ha _).mp hi) hr)
    exact (le_iSup (fun a => blockSpan E s g (R a)) a)
      (allowed_mem E v ⟨hi,hj,hdeg⟩)

-- Choose one representative per left coset. A page fixes the left
-- multiplier relative to this representative, independently of the pair.
noncomputable def cosRep (C : Subgroup G) (x : G) :=
  Classical.epsilon (fun y => ∃ c : C, y=c.val*x)

omit [DecidableEq G] [Fintype G] in
lemma cosRep_spec (C : Subgroup G) (x : G) : ∃ c : C, cosRep C x=c.val*x :=
  Classical.epsilon_spec (show ∃ y, ∃ c : C, y=c.val*x from ⟨_,1,rfl⟩)

noncomputable def repShift (C : Subgroup G) (x : G) := (cosRep_spec C x).choose

omit [DecidableEq G] [Fintype G] in
lemma cosRep_mul (C : Subgroup G) (x : G) (c : C) :
    cosRep C (c.val*x) = cosRep C x := by
  unfold cosRep
  congr 1
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*c,by rw [Subgroup.coe_mul,mul_assoc]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a*c⁻¹,by rw [Subgroup.coe_mul,Subgroup.coe_inv]; group⟩

omit [DecidableEq G] [Fintype G] in
lemma different_pages (C : Subgroup G) (x y : G) (c d : C)
    (he : c.val * cosRep C x = d.val * cosRep C y) : c=d := by
  have hx : cosRep C (c.val*cosRep C x) = cosRep C x := by
    rw [cosRep_mul]
    conv => lhs; arg 2; rw [(cosRep_spec C x).choose_spec]
    rw [cosRep_mul]
  have hy : cosRep C (d.val*cosRep C y) = cosRep C y := by
    rw [cosRep_mul]
    conv => lhs; arg 2; rw [(cosRep_spec C y).choose_spec]
    rw [cosRep_mul]
  have hh : cosRep C x = cosRep C y := hx.symm.trans ((congrArg (cosRep C) he).trans hy)
  rw [hh] at he
  exact Subtype.ext (mul_right_cancel he)

variable (V : Chart D (Subgroup.zpowers g) s q B)

def Chart.offset (i j : Fin r) := (V.w i)⁻¹ * V.w j
noncomputable def Chart.pageKey (c : stabilizerPart D (Subgroup.zpowers g) s q) (i j : Fin r) :=
  V.label (c * repShift _ (V.offset i j)) i j

omit [DecidableEq G] [Fintype G] in
lemma Chart.page_degree (c : stabilizerPart D (Subgroup.zpowers g) s q) (hi : i ∈ B) (j : Fin r) :
    modelDeg s (V.pageKey c i j) i j = c.val * cosRep (stabilizerPart D (Subgroup.zpowers g) s q) (V.offset i j) := by
  let C := stabilizerPart D (Subgroup.zpowers g) s q
  let d := c * repShift C (V.offset i j)
  have hc : Commute (V.w i)⁻¹ d.val :=
    cyclic_comm ((Subgroup.zpowers g).inv_mem (V.mem _ hi)) d.property.2
  rw [Chart.pageKey,V.degree]
  change (V.w i)⁻¹*d.val*V.w j=c.val*cosRep C (V.offset i j)
  rw [hc.eq,mul_assoc,(cosRep_spec C (V.offset i j)).choose_spec]
  change (c.val*(repShift C (V.offset i j)).val)*V.offset i j = _
  rw [mul_assoc]; rfl

noncomputable def Chart.page (c : stabilizerPart D (Subgroup.zpowers g) s q)
    (E : BMap F A D r) :=
  Submodule.span F {x | ∃ i j, i ∈ B ∧ j ∈ B ∧ x = unitAt E (V.pageKey c i j) i j}

lemma page_sum (E : BMap F A D r) : (⨆ c, V.page c E) = blockSpan E s g B := by
  apply le_antisymm
  · refine iSup_le fun c => Submodule.span_le.mpr ?_
    rintro _ ⟨i,j,hi,hj,rfl⟩
    exact allowed_mem E (V.pageKey c i j,i,j) ⟨hi,hj,V.compat _ hi hj⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨y,i,j,hi,hj,hg,rfl⟩
  obtain ⟨c,hc⟩ := V.surj hi hj y (nat_power.mp hg)
  let d := repShift (stabilizerPart D (Subgroup.zpowers g) s q) (V.offset i j)
  apply le_iSup (fun k => V.page k E) (c*d⁻¹)
  refine Submodule.subset_span ⟨i,j,hi,hj,?_⟩
  change unitAt E y i j = unitAt E (V.label (c*d⁻¹*d) i j) i j
  rw [inv_mul_cancel_right,hc]

lemma page_weight (hp : HasPresentation S ω s E) (c : stabilizerPart D (Subgroup.zpowers g) s q)
    (u : G) (hu : u ∈ weightSet S (V.page c E)) :
    ∃ x, u = c.val * cosRep (stabilizerPart D (Subgroup.zpowers g) s q) x := by
  obtain ⟨a,ha,hs,hn⟩ := hu
  let P (v : Key D r) := ∃ x, entryDegree s v = c.val * cosRep
    (stabilizerPart D (Subgroup.zpowers g) s q) x
  have ht : V.page c E ≤ (onKeys P).comap E.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hi,hj,rfl⟩ v hv
    change E (E.symm _) v ≠ 0 at hv
    rw [E.apply_symm_apply] at hv
    by_cases he : v = (V.pageKey c i j,i,j)
    · subst v
      exact ⟨_,V.page_degree c hi j⟩
    simp [he] at hv
  obtain ⟨v,hv⟩ := support_nonempty E hn
  have he : P v := ht ha v hv
  unfold P at he
  rwa [(entry_iff hp _ _).mp hs v hv] at he

include V in
lemma pages (hp : HasPresentation S ω s E) :
    ∃ (c : ℕ) (hh : Fin c → Fin r → Fin r → D) (page : Fin c → Submodule F A),
      (∀ k u v, u ∈ B → v ∈ B →
        modelDeg s (hh k u v) u v ∈ Subgroup.zpowers g) ∧
      (∀ k, page k = Submodule.span F {x | ∃ u v, u ∈ B ∧ v ∈ B ∧
        x = E.symm (Pi.single (hh k u v, u, v) 1)}) ∧
      (⨆ k, page k) = blockSpan E s g B ∧
      (∀ k k', k ≠ k' → weightSet S (page k) ∩ weightSet S (page k') = ∅) := by
  let C := stabilizerPart D (Subgroup.zpowers g) s q
  let f := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C,fun k => V.pageKey (f k),fun k => V.page (f k) E,
    fun k u v hu hv => V.compat _ hu hv,fun _ => rfl,?_,?_⟩
  · exact (f.surjective.iSup_comp (fun k => V.page k E)).trans (page_sum V E)
  intro k l h
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a,ha⟩ := page_weight V hp (f k) x hx.1
  obtain ⟨b,hb⟩ := page_weight V hp (f l) x hx.2
  exact h (f.injective (different_pages C a b _ _ (ha.symm.trans hb)))

noncomputable def loc (B : Finset (Fin r)) : Fin B.card ↪ Fin r :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ B))

lemma loc_mem (B : Finset (Fin r)) (i : Fin B.card) : loc B i ∈ B :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm i).property

lemma loc_surj (hi : i ∈ B) : ∃ j, loc B j=i := by
  let f := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  exact ⟨f ⟨i,hi⟩,congrArg Subtype.val (f.symm_apply_apply ⟨i,hi⟩)⟩

abbrev CellKey (D : Subgroup G) (g : G) (s : Fin r → G) (q : Fin r) (B : Finset (Fin r)) :=
  Key (stabilizerPart D (Subgroup.zpowers g) s q) B.card

noncomputable def Chart.slot (v : CellKey D g s q B) : Key D r :=
  (V.label v.1 (loc B v.2.1) (loc B v.2.2),loc B v.2.1,loc B v.2.2)

omit [DecidableEq G] [Fintype G] in
lemma slot_good (v : CellKey D g s q B) : allowed s g B (V.slot v) :=
  ⟨loc_mem B _,loc_mem B _,V.compat _ (loc_mem B _) (loc_mem B _)⟩

omit [DecidableEq G] [Fintype G] in
lemma slot_all {t : Key D r} (ht : allowed s g B t) : ∃ v, V.slot v=t := by
  obtain ⟨h,i,j⟩ := t
  obtain ⟨hi,hj,hg⟩ := ht
  change i ∈ B at hi
  change j ∈ B at hj
  obtain ⟨a,rfl⟩ := loc_surj hi
  obtain ⟨b,rfl⟩ := loc_surj hj
  obtain ⟨c,hc⟩ := V.surj hi hj h hg
  exact ⟨(c,a,b),by simp [Chart.slot,hc]⟩

omit [DecidableEq G] [Fintype G] in
lemma slot_inj : Function.Injective V.slot := by
  rintro ⟨a,i,j⟩ ⟨b,k,l⟩ he
  simp only [Chart.slot,Prod.mk.injEq,(loc B).injective.eq_iff] at he
  obtain ⟨ha,rfl,rfl⟩ := he
  exact Prod.ext (V.inject ha) rfl

variable {V : Chart D (Subgroup.zpowers g) s q B}

noncomputable def Coeffs.wt (W : Coeffs V ω) (t : CellKey D g s q B) : F :=
  (W.scale t.1 (loc B t.2.1) (loc B t.2.2) : F)

omit [DecidableEq G] [Fintype G] in
lemma Coeffs.wt_ne (W : Coeffs V ω) (t : CellKey D g s q B) : W.wt t ≠ 0 :=
  (W.scale _ _ _).ne_zero

noncomputable def Coeffs.row (W : Coeffs V ω) (E : BMap F A D r) (t : CellKey D g s q B) :=
  W.wt t • E.symm (Pi.single (V.slot t) 1)

lemma row_mem (W : Coeffs V ω) (E : BMap F A D r) (t : CellKey D g s q B) :
    W.row E t ∈ blockSpan E s g B :=
  Submodule.smul_mem _ _ (allowed_mem E _ (slot_good V t))

noncomputable def Coeffs.read (W : Coeffs V ω) (E : BMap F A D r) :
    A →ₗ[F] (CellKey D g s q B → F) where
  toFun x t := (W.wt t)⁻¹ * E x (V.slot t)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

omit [Fintype G] in
lemma read_row (W : Coeffs V ω) (E : BMap F A D r) (t : CellKey D g s q B) :
    W.read E (W.row E t) = Pi.single t 1 := by
  funext u
  change (W.wt u)⁻¹ * E _ _ = _
  simp only [Coeffs.row,map_smul,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,(slot_inj V).eq_iff]
  by_cases h : u=t
  · subst u; simp [W.wt_ne]
  simp [h]

lemma read_inj (W : Coeffs V ω) (E : BMap F A D r) {x y : A}
    (hx : x ∈ blockSpan E s g B) (hy : y ∈ blockSpan E s g B)
    (he : W.read E x = W.read E y) : x = y := by
  apply E.injective
  funext t
  by_cases ht : allowed s g B t
  · obtain ⟨v,rfl⟩ := slot_all V ht
    exact mul_left_cancel₀ (inv_ne_zero (W.wt_ne v)) (congrFun he v)
  have ha := not_imp_not.mpr ((block_iff x).mp hx t)
  have hb := not_imp_not.mpr ((block_iff y).mp hy t)
  exact (not_not.mp (ha ht)).trans (not_not.mp (hb ht)).symm

noncomputable def Coeffs.write (W : Coeffs V ω) (E : BMap F A D r) :
    (CellKey D g s q B → F) →ₗ[F] A where
  toFun f := ∑ v, f v • W.row E v
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_smul,smul_sum]

lemma write_mem (W : Coeffs V ω) (E : BMap F A D r) (f : CellKey D g s q B → F) :
    W.write E f ∈ blockSpan E s g B :=
  Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (row_mem W E v)

lemma read_write (W : Coeffs V ω) (E : BMap F A D r) (f : CellKey D g s q B → F) :
    W.read E (W.write E f) = f := by
  change W.read E (∑ v, f v • W.row E v) = _
  simp only [map_sum,map_smul,read_row]
  funext t
  simp [Finset.sum_apply,Pi.single_apply]

lemma write_read (W : Coeffs V ω) (E : BMap F A D r) (x : ↥(blockSpan E s g B)) :
    W.write E (W.read E x.val) = x.val :=
  read_inj W E (write_mem W E _) x.property (read_write W E _)

noncomputable def Coeffs.equiv (W : Coeffs V ω) (E : BMap F A D r) :
    ↥(blockSpan E s g B) ≃ₗ[F] (CellKey D g s q B → F) where
  toFun x := W.read E x.val
  invFun f := ⟨W.write E f,write_mem W E f⟩
  map_add' _ _ := map_add (W.read E) _ _
  map_smul' _ _ := map_smul (W.read E) _ _
  left_inv x := Subtype.ext (write_read W E x)
  right_inv f := read_write W E f

lemma read_grade (W : Coeffs V ω) (hp : HasPresentation S ω s E)
    (γ : G) (x : ↥(blockSpan E s g B)) :
    x.val ∈ S γ ↔ W.equiv E x ∈ modelComp (fun i => V.w (loc B i)) γ := by
  rw [entry_iff hp,model_iff]
  have he (t : CellKey D g s q B) :
      W.equiv E x t ≠ 0 ↔ E x.val (V.slot t) ≠ 0 := by
    change (W.wt t)⁻¹ * E x.val (V.slot t) ≠ 0 ↔ _
    simp [W.wt_ne]
  have hd (t : CellKey D g s q B) : entryDegree s (V.slot t) =
      entryDegree (fun i => V.w (loc B i)) t := V.degree _ _ _
  constructor
  · intro h t ht
    exact (hd t).symm.trans (h _ ((he t).mp ht))
  intro h i hi
  obtain ⟨t,rfl⟩ := slot_all V ((block_iff _).mp x.property i hi)
  exact (hd t).trans (h _ ((he t).mpr hi))

lemma model_point (ω : D → D → Fˣ) (a b : D) (i j k l : Fin r) :
    modelMul ω (Pi.single (a,i,j) 1) (Pi.single (b,k,l) 1) =
      if j=k then (ω a b:F) • Pi.single (a*b,i,l) 1 else 0 := by
  funext t
  obtain ⟨p,u,v⟩ := t
  simp only [modelMul,Pi.single_apply,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul,ite_apply,Pi.zero_apply]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · rw [sum_eq_single j]
      · split_ifs <;> simp_all
      · intro w _ hw
        simp [hw]
      simp
    · intro w _ hw
      simp [hw]
    simp
  · intro w _ hw
    simp [hw]
  simp

lemma unit_product (hp : HasPresentation S ω s E) (a b : D) (i j k l : Fin r) :
    unitAt E a i j * unitAt E b k l =
      if j=k then (ω a b:F) • unitAt E (a*b) i l else 0 := by
  apply E.injective
  rw [hp.1]
  simp only [unitAt,E.apply_symm_apply,model_point]
  split_ifs <;> simp

lemma row_product (W : Coeffs V ω) (hp : HasPresentation S ω s E)
    (v w : CellKey D g s q B) :
    W.row E v * W.row E w =
      if v.2.2=w.2.1 then W.row E (v.1*w.1,v.2.1,w.2.2) else 0 := by
  obtain ⟨a,i,j⟩ := v
  obtain ⟨b,k,l⟩ := w
  change W.wt (a,i,j) • unitAt E (V.label a (loc B i) (loc B j)) (loc B i) (loc B j) *
    (W.wt (b,k,l) • unitAt E (V.label b (loc B k) (loc B l)) (loc B k) (loc B l)) = _
  rw [smul_mul_assoc,mul_smul_comm,unit_product hp]
  simp only [(loc B).injective.eq_iff]
  by_cases he : j=k
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,smul_smul,smul_smul,V.compose_labels]
    have hh := congrArg Units.val (W.law a b (loc B i) (loc B j) (loc B l))
    simp only [Units.val_mul] at hh
    unfold Coeffs.wt
    dsimp only
    rw [hh]
    rfl
  simp [he]

lemma write_point (W : Coeffs V ω) (E : BMap F A D r) (v : CellKey D g s q B) :
    W.write E (Pi.single v 1) = W.row E v := by
  change (∑ u, (Pi.single v 1 : CellKey D g s q B → F) u • W.row E u) = _
  simp [Pi.single_apply,ite_smul]

noncomputable def convFirst (ω : D → D → Fˣ) (v : Key D r → F) :
    (Key D r → F) →ₗ[F] (Key D r → F) where
  toFun x := modelMul ω x v
  map_add' x y := by
    funext t
    simp [modelMul,mul_add,add_mul,sum_add_distrib]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    funext t
    simp [modelMul,mul_sum,mul_ite,mul_left_comm,mul_assoc]

noncomputable def convSecond (ω : D → D → Fˣ) (v : Key D r → F) :
    (Key D r → F) →ₗ[F] (Key D r → F) where
  toFun x := modelMul ω v x
  map_add' x y := by
    funext t
    simp [modelMul,mul_add,sum_add_distrib]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    funext t
    simp [modelMul,mul_sum,mul_ite,mul_left_comm,mul_assoc]

lemma check_axes {ι : Type*} [Fintype ι] [DecidableEq ι] (L M : (ι → F) →ₗ[F] A)
    (x : ι → F) (hh : ∀ i, L (Pi.single i 1) = M (Pi.single i 1)) : L x = M x := by
  have h : ∑ v, x v • Pi.single v (1:F) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← h]
  simp only [map_sum,map_smul,hh]

lemma write_product (W : Coeffs V ω) (hp : HasPresentation S ω s E)
    (x y : CellKey D g s q B → F) :
    W.write E x * W.write E y = W.write E (modelMul (fun _ _ => 1) x y) := by
  let L := W.write E
  let f : stabilizerPart D (Subgroup.zpowers g) s q →
      stabilizerPart D (Subgroup.zpowers g) s q → Fˣ := fun _ _ => 1
  refine check_axes ((LinearMap.mulRight F (L y)).comp L)
    (L.comp (convFirst f y)) x fun i => ?_
  refine check_axes ((LinearMap.mulLeft F (L (Pi.single i 1))).comp L)
    (L.comp (convSecond f (Pi.single i 1))) y fun j => ?_
  obtain ⟨a,i,k⟩ := i
  obtain ⟨b,j,l⟩ := j
  change W.write E (Pi.single (a,i,k) 1) * W.write E (Pi.single (b,j,l) 1) =
    W.write E (modelMul f (Pi.single (a,i,k) 1) (Pi.single (b,j,l) 1))
  rw [write_point,write_point,row_product W hp,model_point]
  simp only [f,Units.val_one,one_smul]
  split_ifs <;> simp [write_point]

lemma read_mul (W : Coeffs V ω) (hp : HasPresentation S ω s E)
    (x y : ↥(blockSpan E s g B)) (hxy : x.val*y.val ∈ blockSpan E s g B) :
    W.equiv E ⟨x.val*y.val,hxy⟩ =
      modelMul (fun _ _ => 1) (W.equiv E x) (W.equiv E y) := by
  change W.read E (x.val*y.val) = modelMul _ (W.read E x.val) (W.read E y.val)
  conv => lhs; rw [← write_read W E x,← write_read W E y]
  rw [write_product W hp,read_write]

theorem prove_claim_5 : Audit.A5891.claim_5 := by
  intro F G A _ _ _ _ _ _ _ _ _ _ S _ _ H ω r s E hp g
  obtain ⟨l,B,hne,hd,hu,hc,he⟩ := partition_indices H (Subgroup.zpowers g) s
  refine ⟨l,B,hne,hd,hu,hc,fun i j hij => blocks_disjoint (hd i j hij),
    blocks_span B hp hu he,?_,?_⟩
  · intro i
    obtain ⟨q,hq,hs⟩ := he i
    obtain ⟨V⟩ := chart_exists hs
    obtain ⟨W⟩ := coefficients V hp.2.2
    exact ⟨q,hq,hs,stabilizerPart H (Subgroup.zpowers g) s q,rfl,
      fun a => V.w (loc (B i) a),W.equiv E,read_mul W hp,read_grade W hp⟩
  intro i
  obtain ⟨q,_,hs⟩ := he i
  obtain ⟨V⟩ := chart_exists hs
  exact pages V hp

end Sub.S8412
