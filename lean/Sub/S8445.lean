import Mathlib
import Audit.A4010

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8445

open Audit.A4010

universe w
variable {D : Type w} [Group D] {B : SkewLeftBrace D} {S : Set D}

structure Stable (B : SkewLeftBrace D) (S : Set D) : Prop where
  fin : S.Finite
  first : ∀ x ∈ S, ∀ y ∈ S, rho1 B x y ∈ S
  second : ∀ x ∈ S, ∀ y ∈ S, rho2 B x y ∈ S

def action (B : SkewLeftBrace D) (x : D) : D →* D where
  toFun := lamG B.toCircGroup x
  map_one' := by
    have he := lamG_mul_of_brace B x 1 1
    rw [one_mul] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  map_mul' := lamG_mul_of_brace B x

def preserves (B : SkewLeftBrace D) (S : Set D) (x : D) :=
  Set.MapsTo (action B x) S S

lemma Stable.pres (h : Stable B S) {x : D} (hx : x ∈ S) : preserves B S x :=
  fun _ hy => h.first _ hx _ hy

lemma Stable.inv_pres (h : Stable B S) {x : D} (hp : preserves B S x) :
    Set.MapsTo (lamInv B.toCircGroup x) S S := by
  have hb := (h.fin.injOn_iff_bijOn_of_mapsTo hp).mp (lamG_inj B.toCircGroup x).injOn
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hb.surjOn hy
  change lamInv B.toCircGroup x (lamG B.toCircGroup x z) ∈ S
  rwa [lam_lamInv]

lemma Stable.circ_inv (h : Stable B S) {x : D} (hp : preserves B S x) :
    preserves B S (B.oinv x) := by
  intro y hy
  change lamG B.toCircGroup (B.oinv x) y ∈ S
  rw [lamG_oinv_eq_lamInv]
  exact h.inv_pres hp hy

lemma Stable.inv_tag (h : Stable B S) {x : D} (hx : x ∈ S) : (B.oinv x)⁻¹ ∈ S := by
  have he : action B x (B.oinv x) = x⁻¹ := lamG_oinv_self B x
  have he' : lamG B.toCircGroup x (B.oinv x)⁻¹ = x := by
    change action B x _ = _
    rw [map_inv,he,inv_inv]
  have hz := h.inv_pres (h.pres hx) hx
  nth_rw 2 [← he'] at hz
  rwa [lam_lamInv] at hz

lemma Stable.inv_generator (h : Stable B S) {x : D} (hx : x ∈ S) :
    preserves B S x⁻¹ := by
  have hm : Set.MapsTo (fun y => (B.oinv y)⁻¹) S S := fun _ hy => h.inv_tag hy
  have hi : Function.Injective (fun y => (B.oinv y)⁻¹) := by
    intro u v he
    have hh := congrArg B.oinv (inv_injective he)
    rwa [oinv_oinv,oinv_oinv] at hh
  obtain ⟨y,hy,hxy⟩ := ((h.fin.injOn_iff_bijOn_of_mapsTo hm).mp hi.injOn).surjOn hx
  change (B.oinv y)⁻¹ = x at hxy
  rw [← hxy,inv_inv]
  exact h.circ_inv (h.pres hy)

lemma Stable.conjugates (h : Stable B S) {x : D} (hx : x ∈ S) :
    Set.MapsTo (fun y => x⁻¹*y*x) S S := by
  intro y hy
  let z := lamInv B.toCircGroup y x
  have hz := h.inv_pres (h.pres hy) hx
  have he : rho1 B y z = x := lamInv_lam _ _ _
  have hs := h.first _ (h.first y hy z hz) _ (h.second y hy z hz)
  rw [rho_rho1,← mul_lamG_eq,show lamG B.toCircGroup y z=x from he,he,← mul_assoc] at hs
  exact hs

lemma pres_mul {x y : D} (hx : preserves B S x) (hy : preserves B S y) :
    preserves B S (x * action B x y) := by
  change preserves B S (x*lamG B.toCircGroup x y)
  rw [mul_lamG_eq]
  intro z hz
  change lamG B.toCircGroup (B.omul x y) z ∈ S
  rw [lamG_comp_of_brace]
  exact hx (hy hz)

lemma Stable.global_action (h : Stable B S) (hgen : Subgroup.closure S = ⊤) (a : D) :
    preserves B S a := by
  have ha : a ∈ Subgroup.closure S := by rw [hgen]; trivial
  induction ha using Subgroup.closure_induction_right with
  | one =>
    intro y hy
    change lamG B.toCircGroup 1 y ∈ S
    rw [← oone_eq_one_of_brace B.toCircGroup B.compat,prove_sub_6 D B]
    exact hy
  | mul_right x _ y hy ih =>
    have hh := pres_mul ih (h.pres (h.inv_pres ih hy))
    change preserves B S (x*lamG B.toCircGroup x (lamInv B.toCircGroup x y)) at hh
    rwa [lamInv_lam] at hh
  | mul_inv_cancel x _ y hy ih =>
    have hh := pres_mul ih (h.inv_generator (h.inv_pres ih hy))
    rw [map_inv] at hh
    change preserves B S (x*(lamG B.toCircGroup x (lamInv B.toCircGroup x y))⁻¹) at hh
    rwa [lamInv_lam] at hh

def conjugacy (x : D) : D →* D := (MulAut.conj x⁻¹).toMonoidHom

lemma conjugacy_eval (x y : D) : conjugacy x y = x⁻¹*y*x := by
  change x⁻¹*y*(x⁻¹)⁻¹=_
  rw [inv_inv]

lemma Stable.global_conj (h : Stable B S) (hgen : Subgroup.closure S = ⊤) (a : D) :
    Set.MapsTo (conjugacy a) S S := by
  have ha : a ∈ Subgroup.closure S := by rw [hgen]; trivial
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    intro y hy
    rw [conjugacy_eval]
    exact h.conjugates hx hy
  | one => intro y hy; simpa [conjugacy_eval]
  | mul x y _ _ hx hy =>
    intro z hz
    have ht := hy (hx hz)
    simpa [conjugacy_eval,mul_assoc] using ht
  | inv x _ hx =>
    have hinj : Function.Injective (conjugacy x) := by
      intro u v he
      simpa [conjugacy_eval] using he
    intro y hy
    obtain ⟨z,hz,rfl⟩ := ((h.fin.injOn_iff_bijOn_of_mapsTo hx).mp hinj.injOn).surjOn hy
    simpa [conjugacy_eval,mul_assoc] using hz

lemma invisible (B : SkewLeftBrace D) {x y : D}
    (hl : action B x = action B y) (hc : conjugacy x = conjugacy y) :
    x*y⁻¹ ∈ Soc B := by
  have hl' (z) : lamG B.toCircGroup x z = lamG B.toCircGroup y z :=
    DFunLike.congr_fun hl z
  have hxy : x*y⁻¹ = B.omul x (B.oinv y) := by
    rw [← mul_lamG_eq,hl',lamG_oinv_self]
  have hz (a : D) : x*y⁻¹*a = a*(x*y⁻¹) := by
    have he := DFunLike.congr_fun hc a
    rw [conjugacy_eval,conjugacy_eval] at he
    have hh := congrArg (fun w => x*w*y⁻¹) he.symm
    simpa [mul_assoc] using hh
  constructor
  · intro b
    rw [← mul_lamG_eq B (x*y⁻¹) b]
    have he : lamG B.toCircGroup (x*y⁻¹) b = b := by
      rw [hxy,lamG_comp_of_brace,hl',lamG_oinv_eq_lamInv,lamInv_lam]
    rw [he]
  intro b
  rw [← mul_lamG_eq B b (x*y⁻¹),mul_assoc b (lamG _ _ _),lamG_central B hz b b]

abbrev SocQuot (B : SkewLeftBrace D) :=
  Quotient (idealSetoid B (Soc B) (isIdealStrong B (soc_ideal B)))

lemma finite_socle (h : Stable B S) (hgen : Subgroup.closure S = ⊤) : Finite (SocQuot B) := by
  have : Finite S := h.fin
  let L (x : D) (s : S) : S := ⟨action B x s.val,h.global_action hgen x s.property⟩
  let R (x : D) (s : S) : S := ⟨conjugacy x s.val,h.global_conj hgen x s.property⟩
  let code (q : SocQuot B) := (L q.out,R q.out)
  apply Finite.of_injective code
  intro p q he
  have hl : L p.out = L q.out := congrArg Prod.fst he
  have hr : R p.out = R q.out := congrArg Prod.snd he
  have hL : action B p.out = action B q.out := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    exact fun x hx => congrArg Subtype.val (congrFun hl ⟨x,hx⟩)
  have hR : conjugacy p.out = conjugacy q.out := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    exact fun x hx => congrArg Subtype.val (congrFun hr ⟨x,hx⟩)
  refine p.out_eq.symm.trans (Eq.trans ?_ q.out_eq)
  exact Quotient.sound (invisible B hL hR)

lemma finite_iff_explicit {X : Type w} : IsFiniteType X ↔ Finite X := by
  constructor
  · rintro ⟨n,f,h⟩
    exact Finite.of_surjective f h
  intro h
  let _ := Fintype.ofFinite X
  exact ⟨Fintype.card X,(Fintype.equivFin X).symm,(Fintype.equivFin X).symm.surjective⟩

theorem prove_claim_11 : Audit.A4010.claim_11 := by
  intro X hx r _ B hc
  have : Finite X := finite_iff_explicit.mp hx
  let S : Set (EnvelopingGroup r) := Set.range (envIota r)
  have hs : Stable B S := by
    refine ⟨Set.finite_range _,?_,?_⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact ⟨(r (x,y)).1,congrArg Prod.fst (hc x y).symm⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨(r (x,y)).2,congrArg Prod.snd (hc x y).symm⟩
  have hg : Subgroup.closure S = ⊤ := PresentedGroup.closure_range_of (envRel r)
  exact ⟨finite_iff_explicit.mpr (finite_socle hs hg),quotCG_brace _ _⟩

-- The paper presents the structure group using the circle product.
-- The same result holds for generators with respect to that product.
def CircleGenerates (B : SkewLeftBrace D) (S : Set D) : Prop :=
  let _ : Group (OpCarrier D) := opGroup B.toCircGroup
  Subgroup.closure (OpCarrier.mk '' S) = ⊤

lemma preserves_closure (x : D) (hp : preserves B S x) {a : D}
    (ha : a ∈ Subgroup.closure S) : action B x a ∈ Subgroup.closure S := by
  have hm : Subgroup.closure S ≤ (Subgroup.closure S).comap (action B x) := by
    apply (Subgroup.closure_le _).mpr
    exact fun _ h => Subgroup.subset_closure (hp h)
  exact hm ha

lemma from_circle (h : Stable B S) (hgen : CircleGenerates B S) :
    Subgroup.closure S = ⊤ := by
  let _ : Group (OpCarrier D) := opGroup B.toCircGroup
  have hall (x : OpCarrier D) : x.val ∈ Subgroup.closure S := by
    have hx : x ∈ Subgroup.closure (OpCarrier.mk '' S) := by
      rw [show Subgroup.closure (OpCarrier.mk '' S) = ⊤ from hgen]
      trivial
    induction hx using Subgroup.closure_induction_left with
    | one =>
      change B.oone ∈ Subgroup.closure S
      rw [oone_eq_one_of_brace _ B.compat]
      exact Subgroup.one_mem _
    | mul_left a ha y _ hy =>
      obtain ⟨s,hs,rfl⟩ := ha
      change B.omul s y.val ∈ Subgroup.closure S
      rw [← mul_lamG_eq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure hs)
        (preserves_closure s (h.pres hs) hy)
    | inv_mul_cancel a ha y _ hy =>
      obtain ⟨s,hs,rfl⟩ := ha
      change B.omul (B.oinv s) y.val ∈ Subgroup.closure S
      rw [← mul_lamG_eq]
      have hi := (Subgroup.closure S).inv_mem (Subgroup.subset_closure (h.inv_tag hs))
      rw [inv_inv] at hi
      exact Subgroup.mul_mem _ hi (preserves_closure _ (h.circ_inv (h.pres hs)) hy)
  exact top_unique fun x _ => hall ⟨x⟩

theorem socle_circle_generated (h : Stable B S) (hgen : CircleGenerates B S) :
    let hI := isIdealStrong B (soc_ideal B)
    IsFiniteType (Quotient (idealSetoid B (Soc B) hI)) ∧
      IsBraceOn (qmul B hI) (qinv B hI) (quotCG B hI) :=
  ⟨finite_iff_explicit.mpr (finite_socle h (from_circle h hgen)),quotCG_brace _ _⟩

end Sub.S8445
