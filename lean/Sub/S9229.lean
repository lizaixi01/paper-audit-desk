import Mathlib
import Audit.A3804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9229

open Audit.A3804

open scoped BigOperators

theorem w517_gaussian_symm (q ell i : ℕ) (hq : 2 ≤ q) (hi : i ≤ ell) :
    nkGaussian q ell (ell - i) = nkGaussian q ell i := by
  let P : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, ((q : ℝ) ^ (j + 1) - 1)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hP : ∀ n, 0 < P n := by
    intro n
    apply Finset.prod_pos
    intro j _
    have : (1 : ℝ) < (q : ℝ) ^ (j + 1) := one_lt_pow₀ hq1 (by omega)
    linarith
  have key : ∀ j : ℕ, j ≤ ell → nkGaussian q ell j * (P j * P (ell - j)) = P ell := by
    intro j hj
    have hnum : (∏ x ∈ Finset.range j, ((q : ℝ) ^ (ell - j + x + 1) - 1)) * P (ell - j)
        = P ell := by
      have h := Finset.prod_range_add (fun x => (q : ℝ) ^ (x + 1) - 1) (ell - j) j
      rw [Nat.sub_add_cancel hj] at h
      rw [mul_comm]
      exact h.symm
    unfold nkGaussian
    rw [if_pos hj, Finset.prod_div_distrib]
    simp only [← add_assoc]
    have hPj : P j ≠ 0 := (hP j).ne'
    have hden : (∏ x ∈ Finset.range j, ((q : ℝ) ^ (x + 1) - 1)) = P j := rfl
    rw [hden]
    field_simp
    have := hnum
    linear_combination this
  have h1 := key i hi
  have h2 := key (ell - i) (Nat.sub_le ell i)
  rw [Nat.sub_sub_self hi] at h2
  exact mul_right_cancel₀ (b := P (ell - i) * P i)
    (mul_ne_zero (hP _).ne' (hP _).ne')
    (h2.trans (by rw [mul_comm (P (ell - i)) (P i)]; exact h1.symm))

theorem w517_card_linMap {K X Y : Type} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y] {i : ℕ}
    (hX : Module.finrank K X = i) (hY : Module.finrank K Y = i) :
    Nat.card (X →ₗ[K] Y) = Fintype.card K ^ (i * i) := by
  classical
  letI : Finite Y := Finite.of_injective (Module.finBasis K Y).equivFun
    (Module.finBasis K Y).equivFun.injective
  letI : Fintype Y := Fintype.ofFinite Y
  let bX := (Module.finBasis K X).reindex (finCongr hX)
  have e : (X →ₗ[K] Y) ≃ (Fin i → Y) :=
    { toFun := fun f j => f (bX j)
      invFun := fun g => bX.constr K g
      left_inv := fun f => by
        apply Module.Basis.ext bX
        intro j
        exact Module.Basis.constr_basis bX K (fun j => f (bX j)) j
      right_inv := fun g => by
        funext j
        exact Module.Basis.constr_basis bX K g j }
  rw [Nat.card_congr e]
  have hcardY : Nat.card Y = Fintype.card K ^ i := by
    rw [@Nat.card_eq_fintype_card Y _, (Module.card_eq_pow_finrank (K := K) (V := Y)), hY]
  rw [@Nat.card_eq_fintype_card (Fin i → Y) _, Fintype.card_fun (α := Fin i) (β := Y), ← @Nat.card_eq_fintype_card Y _, hcardY,
    ← pow_mul, Fintype.card_fin]


def w517_A {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) : Submodule K X :=
  Submodule.comap (LinearMap.inl K X Y) U

def w517_B {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) : Submodule K Y :=
  Submodule.map (LinearMap.snd K X Y) U

theorem w517_finrank_A {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) :
    Module.finrank K (w517_A U) =
      Module.finrank K ↥(U ⊓ Submodule.prod ⊤ ⊥) := by
  have hmap : Submodule.map (LinearMap.inl K X Y) (w517_A U) =
      U ⊓ Submodule.prod ⊤ ⊥ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_bot K).mpr rfl⟩⟩
    · rintro ⟨hp, hprod⟩
      have hp2 : p.2 = 0 := (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hprod).2
      refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
      show (p.1, 0) ∈ U
      have h : (p.1, 0) = p := Prod.ext rfl hp2.symm
      rw [h]; exact hp
  have hinj : Function.Injective (LinearMap.inl K X Y) :=
    fun a b h => congrArg Prod.fst h
  exact (Submodule.equivMapOfInjective (LinearMap.inl K X Y) hinj (w517_A U)).finrank_eq.trans
    (congrArg (fun S : Submodule K (X × Y) => Module.finrank K S) hmap)

theorem w517_finrank_eq {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [Module.Finite K X] [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (U : Submodule K (X × Y)) :
    Module.finrank K U = Module.finrank K (w517_B U) + Module.finrank K (w517_A U) := by
  let f : U →ₗ[K] Y := (LinearMap.snd K X Y).comp U.subtype
  have hrange : LinearMap.range f = w517_B U := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K (w517_A U) := by
    let e : LinearMap.ker f ≃ₗ[K] w517_A U :=
      { toFun := fun u => ⟨u.val.val.1, by
          have h2 : u.val.val.2 = 0 := u.property
          show (u.val.val.1, 0) ∈ U
          have h : (u.val.val.1, 0) = u.val.val := Prod.ext rfl h2.symm
          rw [h]; exact u.val.property⟩
        invFun := fun a => ⟨⟨(a.val, 0), a.property⟩, rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun u => by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext rfl u.property.symm
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at h
  omega

def w517_projB {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) : U →ₗ[K] w517_B U :=
  LinearMap.codRestrict (w517_B U) ((LinearMap.snd K X Y).comp U.subtype)
    (fun u => ⟨u.val, u.property, rfl⟩)

theorem w517_projB_surjective {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) :
    Function.Surjective (w517_projB U) := by
  intro b
  rcases b.property with ⟨p, hp, hp2⟩
  exact ⟨⟨p, hp⟩, Subtype.ext hp2⟩

def w517_projQ {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) :
    U →ₗ[K] (X ⧸ w517_A U) :=
  ((w517_A U).mkQ).comp ((LinearMap.fst K X Y).comp U.subtype)

theorem w517_ker_le {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) :
    LinearMap.ker (w517_projB U) ≤ LinearMap.ker (w517_projQ U) := by
  intro u hu
  have h2 : u.val.2 = 0 := congrArg Subtype.val hu
  have hA : u.val.1 ∈ w517_A U := by
    show (u.val.1, 0) ∈ U
    have h : (u.val.1, 0) = u.val := Prod.ext rfl h2.symm
    rw [h]; exact u.property
  show w517_projQ U u = 0
  simp only [w517_projQ, LinearMap.comp_apply, LinearMap.fst_apply, Submodule.subtype_apply]
  rw [Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero (w517_A U)).mpr hA

noncomputable def w517_phi {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) :
    w517_B U →ₗ[K] (X ⧸ w517_A U) :=
  (Submodule.liftQ (LinearMap.ker (w517_projB U)) (w517_projQ U) (w517_ker_le U)).comp
    (LinearMap.quotKerEquivOfSurjective (w517_projB U)
      (w517_projB_surjective U)).symm.toLinearMap

theorem w517_phi_apply {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (U : Submodule K (X × Y)) (p : X × Y) (hp : p ∈ U) :
    w517_phi U ⟨p.2, ⟨p, hp, rfl⟩⟩ = (w517_A U).mkQ p.1 := by
  have h1 : (⟨p.2, ⟨p, hp, rfl⟩⟩ : w517_B U) = w517_projB U ⟨p, hp⟩ := rfl
  rw [h1]
  unfold w517_phi
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h2 : (LinearMap.quotKerEquivOfSurjective (w517_projB U)
        (w517_projB_surjective U)).symm (w517_projB U ⟨p, hp⟩) =
      Submodule.Quotient.mk ⟨p, hp⟩ := by
    apply (LinearMap.quotKerEquivOfSurjective (w517_projB U)
      (w517_projB_surjective U)).injective
    simp [LinearMap.quotKerEquivOfSurjective]
  rw [h2]
  simp [w517_projQ]

def w517_graph {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : Submodule K X) (B : Submodule K Y)
    (φ : B →ₗ[K] (X ⧸ A)) : Submodule K (X × Y) :=
  Submodule.comap
    (LinearMap.prod (A.mkQ.comp (LinearMap.fst K X Y)) (LinearMap.snd K X Y))
    (LinearMap.range (LinearMap.prod φ B.subtype))

theorem w517_mem_graph {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : Submodule K X) (B : Submodule K Y)
    (φ : B →ₗ[K] (X ⧸ A)) (p : X × Y) :
    p ∈ w517_graph A B φ ↔ ∃ b : B, φ b = A.mkQ p.1 ∧ b.val = p.2 := by
  constructor
  · intro hp
    rcases hp with ⟨b, hb⟩
    refine ⟨b, ?_, ?_⟩
    · exact congrArg Prod.fst hb
    · exact congrArg Prod.snd hb
  · rintro ⟨b, hb1, hb2⟩
    exact ⟨b, Prod.ext hb1 hb2⟩

theorem w517_A_graph {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : Submodule K X) (B : Submodule K Y)
    (φ : B →ₗ[K] (X ⧸ A)) : w517_A (w517_graph A B φ) = A := by
  ext x
  constructor
  · intro hx
    have hx' : (x, 0) ∈ w517_graph A B φ := hx
    rcases (w517_mem_graph A B φ (x, 0)).mp hx' with ⟨b, hb1, hb2⟩
    have hb : b = 0 := Subtype.ext hb2
    rw [hb] at hb1
    simp only [map_zero] at hb1
    rw [Submodule.mkQ_apply] at hb1
    exact (Submodule.Quotient.mk_eq_zero A).mp hb1.symm
  · intro hx
    show (x, 0) ∈ w517_graph A B φ
    rw [w517_mem_graph]
    refine ⟨0, ?_, rfl⟩
    simp only [map_zero, ZeroMemClass.coe_zero]
    rw [Submodule.mkQ_apply]
    exact ((Submodule.Quotient.mk_eq_zero A).mpr hx).symm

theorem w517_B_graph {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : Submodule K X) (B : Submodule K Y)
    (φ : B →ₗ[K] (X ⧸ A)) : w517_B (w517_graph A B φ) = B := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (w517_mem_graph A B φ p).mp hp with ⟨b, -, hb2⟩
    show p.2 ∈ B
    rw [← hb2]; exact b.property
  · intro hy
    rcases Quotient.exists_rep (φ ⟨y, hy⟩) with ⟨x, hx⟩
    refine ⟨(x, y), ?_, rfl⟩
    show (x, y) ∈ w517_graph A B φ
    rw [w517_mem_graph]
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    show φ ⟨y, hy⟩ = A.mkQ x
    rw [Submodule.mkQ_apply, ← hx]
    rfl



theorem w517_cast_mkQ {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    {A1 A2 : Submodule K X} (h : A1 = A2) (x : X) :
    cast (congrArg (fun A : Submodule K X => X ⧸ A) h) (A1.mkQ x) = A2.mkQ x := by
  cases h
  rfl

theorem w517_heq_phi {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {A1 A2 : Submodule K X} {B1 B2 : Submodule K Y}
    (hA : A1 = A2) (hB : B1 = B2) (φ1 : B1 →ₗ[K] (X ⧸ A1)) (φ2 : B2 →ₗ[K] (X ⧸ A2))
    (h : ∀ b1 : B1, ∀ b2 : B2, b1.val = b2.val →
      cast (congrArg (fun A : Submodule K X => X ⧸ A) hA) (φ1 b1) = φ2 b2) :
    HEq φ1 φ2 := by
  cases hA
  cases hB
  apply heq_of_eq
  ext b
  have hb := h b b rfl
  simpa using hb

theorem w517_heq_sigma {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {A1 A2 : Submodule K X} {B1 B2 : Submodule K Y}
    {i : ℕ} (hA : A1 = A2) (hB : B1 = B2)
    {p1 : Module.finrank K B1 = i} {p2 : Module.finrank K B2 = i}
    (φ1 : B1 →ₗ[K] (X ⧸ A1)) (φ2 : B2 →ₗ[K] (X ⧸ A2)) (hphi : HEq φ1 φ2) :
    HEq (⟨⟨B1, p1⟩, φ1⟩ : Σ B : nkGrassmann (K := K) (W := Y) i, (B.val →ₗ[K] (X ⧸ A1)))
      (⟨⟨B2, p2⟩, φ2⟩ : Σ B : nkGrassmann (K := K) (W := Y) i, (B.val →ₗ[K] (X ⧸ A2))) := by
  cases hA
  cases hB
  exact heq_of_eq (Sigma.ext (Subtype.ext rfl) hphi)

noncomputable def w517_layerEquiv {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [Module.Finite K X] [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    {ell i : ℕ} (hi : i ≤ ell) :
    {U : Submodule K (X × Y) // Module.finrank K U = ell ∧
      Module.finrank K ↥(U ⊓ Submodule.prod ⊤ ⊥) = ell - i} ≃
    Σ A : nkGrassmann (K := K) (W := X) (ell - i),
      Σ B : nkGrassmann (K := K) (W := Y) i, (B.val →ₗ[K] (X ⧸ A.val)) where
  toFun U :=
    ⟨⟨w517_A U.val, by rw [w517_finrank_A]; exact U.property.2⟩,
     ⟨w517_B U.val, by
       have h := w517_finrank_eq U.val
       rw [U.property.1] at h
       have hA : Module.finrank K (w517_A U.val) = ell - i := by
         rw [w517_finrank_A]; exact U.property.2
       omega⟩,
     w517_phi U.val⟩
  invFun t :=
    ⟨w517_graph t.1.val t.2.1.val t.2.2, ⟨by
       rw [w517_finrank_eq, w517_A_graph, w517_B_graph, t.1.property, t.2.1.property]
       omega, by
       rw [← w517_finrank_A, w517_A_graph]; exact t.1.property⟩⟩
  left_inv U := by
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      change p ∈ w517_graph (w517_A U.val) (w517_B U.val) (w517_phi U.val) at hp
      rcases (w517_mem_graph _ _ _ p).mp hp with ⟨b, hb1, hb2⟩
      rcases b.property with ⟨q, hq, hq2⟩
      have hphi : (w517_A U.val).mkQ q.1 = (w517_A U.val).mkQ p.1 := by
        have h := w517_phi_apply U.val q hq
        have hbb : (⟨q.2, ⟨q, hq, rfl⟩⟩ : w517_B U.val) = b := Subtype.ext hq2
        rw [hbb] at h
        exact h.symm.trans hb1
      have hdiff : q.1 - p.1 ∈ w517_A U.val := by
        have h0 : (w517_A U.val).mkQ (q.1 - p.1) = 0 := by
          rw [map_sub, hphi, sub_self]
        rw [Submodule.mkQ_apply] at h0
        exact (Submodule.Quotient.mk_eq_zero (w517_A U.val)).mp h0
      have hmem : (q.1 - p.1, 0) ∈ U.val := hdiff
      have hsub := U.val.sub_mem hq hmem
      have heq : q - (q.1 - p.1, 0) = p := by
        refine Prod.ext (by simp) ?_
        simp only [Prod.snd_sub, sub_zero]
        exact (show q.2 = b.val from hq2).trans hb2
      rw [heq] at hsub
      exact hsub
    · intro hp
      change p ∈ w517_graph (w517_A U.val) (w517_B U.val) (w517_phi U.val)
      rw [w517_mem_graph]
      exact ⟨⟨p.2, ⟨p, hp, rfl⟩⟩, w517_phi_apply U.val p hp, rfl⟩
  right_inv t := by
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, φ⟩ := t
    dsimp only []
    refine Sigma.ext (Subtype.ext (w517_A_graph A B φ)) ?_
    refine w517_heq_sigma (w517_A_graph A B φ) (w517_B_graph A B φ)
      (w517_phi (w517_graph A B φ)) φ ?_
    refine w517_heq_phi (w517_A_graph A B φ) (w517_B_graph A B φ)
      (w517_phi (w517_graph A B φ)) φ ?_
    intro b1 b2 hb
    rcases Quotient.exists_rep (φ b2) with ⟨x, hx⟩
    have hmem : (x, b1.val) ∈ w517_graph A B φ := by
      rw [w517_mem_graph]
      refine ⟨b2, ?_, hb.symm⟩
      show φ b2 = A.mkQ x
      rw [Submodule.mkQ_apply, ← hx]
      rfl
    have h := w517_phi_apply (w517_graph A B φ) (x, b1.val) hmem
    have hbb : (⟨(x, b1.val).2, ⟨(x, b1.val), hmem, rfl⟩⟩ :
        w517_B (w517_graph A B φ)) = b1 := rfl
    rw [hbb] at h
    rw [h, w517_cast_mkQ (w517_A_graph A B φ) x]
    show A.mkQ x = φ b2
    rw [Submodule.mkQ_apply, ← hx]
    rfl

theorem w517_finite_submodule {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Finite W] : Finite (Submodule K W) := by
  classical
  exact Finite.of_injective (fun V : Submodule K W => fun w : W => decide (w ∈ V)) (by
    intro A B h
    ext x
    have e := congrFun h x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp_all)

theorem w517_layer_count {K X Y : Type} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y] {ell i : ℕ}
    (hX : Module.finrank K X = ell) (hi : i ≤ ell) :
    (Nat.card {U : Submodule K (X × Y) // Module.finrank K U = ell ∧
      Module.finrank K ↥(U ⊓ Submodule.prod ⊤ ⊥) = ell - i} : ℝ) =
    (Fintype.card K : ℝ) ^ (i ^ 2) * nkGaussian (Fintype.card K) ell i *
      nkGaussian (Fintype.card K) (Module.finrank K Y) i := by
  classical
  letI : Finite X := Finite.of_injective (Module.finBasis K X).equivFun
    (Module.finBasis K X).equivFun.injective
  letI : Finite Y := Finite.of_injective (Module.finBasis K Y).equivFun
    (Module.finBasis K Y).equivFun.injective
  letI : Finite (Submodule K X) := w517_finite_submodule
  letI : Finite (Submodule K Y) := w517_finite_submodule
  letI : Finite (nkGrassmann (K := K) (W := X) (ell - i)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite (nkGrassmann (K := K) (W := Y) i) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : ∀ A : nkGrassmann (K := K) (W := X) (ell - i), Finite (X ⧸ A.val) :=
    fun A => Finite.of_surjective Submodule.Quotient.mk (fun q => Quotient.exists_rep q)
  letI : Fintype (nkGrassmann (K := K) (W := X) (ell - i)) := Fintype.ofFinite _
  letI : Fintype (nkGrassmann (K := K) (W := Y) i) := Fintype.ofFinite _
  letI : ∀ A : nkGrassmann (K := K) (W := X) (ell - i),
      ∀ B : nkGrassmann (K := K) (W := Y) i, Finite (B.val →ₗ[K] (X ⧸ A.val)) :=
    fun A B => Finite.of_injective (fun f : B.val →ₗ[K] (X ⧸ A.val) => ⇑f)
      DFunLike.coe_injective
  letI : ∀ A : nkGrassmann (K := K) (W := X) (ell - i),
      Fintype (Σ B : nkGrassmann (K := K) (W := Y) i, (B.val →ₗ[K] (X ⧸ A.val))) :=
    fun A => Fintype.ofFinite _
  have hlin : ∀ A : nkGrassmann (K := K) (W := X) (ell - i),
      ∀ B : nkGrassmann (K := K) (W := Y) i,
      Nat.card (B.val →ₗ[K] (X ⧸ A.val)) = Fintype.card K ^ (i * i) := by
    intro A B
    have hq : Module.finrank K (X ⧸ A.val) = i := by
      have h := Submodule.finrank_quotient_add_finrank A.val
      rw [A.property, hX] at h
      omega
    exact w517_card_linMap B.property hq
  have hcard : Nat.card {U : Submodule K (X × Y) // Module.finrank K U = ell ∧
        Module.finrank K ↥(U ⊓ Submodule.prod ⊤ ⊥) = ell - i} =
      Nat.card (nkGrassmann (K := K) (W := X) (ell - i)) *
        Nat.card (nkGrassmann (K := K) (W := Y) i) * Fintype.card K ^ (i * i) := by
    rw [Nat.card_congr (w517_layerEquiv hi), Nat.card_sigma]
    simp_rw [Nat.card_sigma, hlin]
    simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      nsmul_eq_mul, Nat.cast_id]
    ring
  rw [hcard]
  push_cast
  have hAcount : (Nat.card (nkGrassmann (K := K) (W := X) (ell - i)) : ℝ) =
      nkGaussian (Fintype.card K) ell i := by
    have h := nkGrassmannCount (K := K) (W := X) (ell - i) (by rw [hX]; omega)
    rw [hX] at h
    rw [h]
    exact w517_gaussian_symm (Fintype.card K) ell i Fintype.one_lt_card hi
  by_cases hiY : i ≤ Module.finrank K Y
  · have hBcount := nkGrassmannCount (K := K) (W := Y) i hiY
    rw [hAcount, hBcount, show i * i = i ^ 2 from (pow_two i).symm]
    ring
  · have hB0 : Nat.card (nkGrassmann (K := K) (W := Y) i) = 0 := by
      have hempty : IsEmpty (nkGrassmann (K := K) (W := Y) i) :=
        ⟨fun B => hiY (by
          have hle := Submodule.finrank_mono (show B.val ≤ ⊤ from le_top)
          rw [Submodule.topEquiv.finrank_eq, B.property] at hle
          exact hle)⟩
      simp [Nat.card_eq_zero, hempty]
    have hG0 : nkGaussian (Fintype.card K) (Module.finrank K Y) i = 0 := by
      unfold nkGaussian
      rw [if_neg hiY]
    rw [hB0, hG0]
    simp


theorem w517_finrank_map_inf {K W Z : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    (V : Submodule K W) (V' : Submodule K Z) (e : W ≃ₗ[K] Z)
    (he : ∀ p : Z, p ∈ V' ↔ e.symm p ∈ V) (U : Submodule K W) :
    Module.finrank K ↥(Submodule.map e.toLinearMap U ⊓ V') =
      Module.finrank K ↥(U ⊓ V) := by
  have hmap : Submodule.map e.toLinearMap (U ⊓ V) =
      Submodule.map e.toLinearMap U ⊓ V' := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu.1, rfl⟩, (he (e u)).mpr (by simpa using hu.2)⟩
    · rintro ⟨⟨u, hu, hup⟩, hprod⟩
      refine ⟨u, ⟨hu, ?_⟩, hup⟩
      have h := (he p).mp hprod
      rw [← hup] at h
      simpa using h
  rw [← hmap]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective (U ⊓ V)).finrank_eq).symm

theorem w517_heq_subtype {α : Type} {P Q : α → Prop} (h : P = Q)
    (u : Subtype P) (v : Subtype Q) (hv : u.val = v.val) : HEq u v := by
  cases h
  exact heq_of_eq (Subtype.ext hv)

theorem prove_claim_5 : claim_5 := by
  intro K W _ _ _ _ _ N ell t V hN hV ht
  classical
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  letI : Finite (Submodule K W) := w517_finite_submodule
  obtain ⟨C, hCcompl⟩ := Submodule.exists_isCompl V
  let e : W ≃ₗ[K] (V × C) := (Submodule.prodEquivOfIsCompl V C hCcompl).symm
  have he : ∀ p : V × C, p ∈ Submodule.prod (⊤ : Submodule K V) (⊥ : Submodule K C) ↔ e.symm p ∈ V := by
    intro p
    have hcoe : e.symm p = p.1.val + p.2.val := rfl
    constructor
    · intro hp
      have hp2 : p.2 = 0 :=
        (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hp).2
      rw [hcoe, hp2]
      simp [p.1.property]
    · intro hp
      rw [hcoe] at hp
      have h2V : p.2.val ∈ V := by
        have h := V.sub_mem hp p.1.property
        simpa using h
      have h2 : p.2.val ∈ V ⊓ C := ⟨h2V, p.2.property⟩
      rw [hCcompl.inf_eq_bot] at h2
      have hp2 : p.2 = 0 := Subtype.ext ((Submodule.mem_bot K).mp h2)
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, (Submodule.mem_bot K).mpr hp2⟩
  have hCfin : Module.finrank K C = N - ell := by
    have h1 : Module.finrank K W = Module.finrank K (V × C) := e.finrank_eq
    rw [hN, Module.finrank_prod, hV] at h1
    omega
  have hlayer : ∀ i : ℕ, i ≤ t →
      (Nat.card {U : Submodule K W // Module.finrank K U = ell ∧
        Module.finrank K ↥(U ⊓ V) = ell - i} : ℝ) =
      (Fintype.card K : ℝ) ^ (i ^ 2) * nkGaussian (Fintype.card K) ell i *
        nkGaussian (Fintype.card K) (N - ell) i := by
    intro i hi
    have hequiv : {U : Submodule K W // Module.finrank K U = ell ∧
          Module.finrank K ↥(U ⊓ V) = ell - i} ≃
        {U : Submodule K (V × C) // Module.finrank K U = ell ∧
          Module.finrank K ↥(U ⊓ Submodule.prod ⊤ ⊥) = ell - i} :=
      { toFun := fun U => ⟨Submodule.map e.toLinearMap U.val, ⟨by
            rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective U.val).finrank_eq]
            exact U.property.1, by
            rw [w517_finrank_map_inf V (Submodule.prod (⊤ : Submodule K V) (⊥ : Submodule K C)) e he U.val]
            exact U.property.2⟩⟩
        invFun := fun U => ⟨Submodule.map e.symm.toLinearMap U.val, ⟨by
            rw [← (Submodule.equivMapOfInjective e.symm.toLinearMap
              e.symm.injective U.val).finrank_eq]
            exact U.property.1, by
            have he' : ∀ p : W, p ∈ V ↔ e p ∈ Submodule.prod (⊤ : Submodule K V) (⊥ : Submodule K C) := by
              intro p
              constructor
              · intro hp
                exact (he (e p)).mpr (by simpa using hp)
              · intro hp
                have h := (he (e p)).mp hp
                simpa using h
            rw [w517_finrank_map_inf (Submodule.prod (⊤ : Submodule K V) (⊥ : Submodule K C)) V e.symm
              (fun p => by simpa using he' p) U.val]
            exact U.property.2⟩⟩
        left_inv := fun U => by
          apply Subtype.ext
          ext w
          constructor
          · rintro ⟨p, ⟨u, hu, rfl⟩, hp⟩
            have : w = u := by
              have h := hp
              simp only [LinearEquiv.coe_coe] at h
              rw [LinearEquiv.symm_apply_apply] at h
              exact h.symm
            rw [this]; exact hu
          · intro hw
            exact ⟨e w, ⟨w, hw, rfl⟩, by simp⟩
        right_inv := fun U => by
          apply Subtype.ext
          ext p
          constructor
          · rintro ⟨w, ⟨u, hu, rfl⟩, hp⟩
            have : p = u := by
              have h := hp
              simp only [LinearEquiv.coe_coe] at h
              rw [LinearEquiv.apply_symm_apply] at h
              exact h.symm
            rw [this]; exact hu
          · intro hp
            exact ⟨e.symm p, ⟨p, hp, rfl⟩, by simp⟩ }
    rw [Nat.card_congr hequiv]
    have h := w517_layer_count (K := K) (X := V) (Y := C) hV (hi.trans ht)
    rw [hCfin] at h
    exact h
  have hstrat : Nat.card (nkSphere V ell t) =
      ∑ i ∈ Finset.range (t + 1),
        Nat.card {U : Submodule K W // Module.finrank K U = ell ∧
          Module.finrank K ↥(U ⊓ V) = ell - i} := by
    letI : ∀ i : Fin (t + 1), Fintype
        {U : Submodule K W // Module.finrank K U = ell ∧
          Module.finrank K ↥(U ⊓ V) = ell - i.val} :=
      fun i => Fintype.ofFinite _
    have hequiv : nkSphere V ell t ≃
        Σ i : Fin (t + 1), {U : Submodule K W // Module.finrank K U = ell ∧
          Module.finrank K ↥(U ⊓ V) = ell - i.val} :=
      { toFun := fun U =>
          ⟨⟨ell - Module.finrank K ↥(U.val ⊓ V), by
              have hd : Module.finrank K ↥(U.val ⊓ V) ≤ ell := by
                have hle := Submodule.finrank_mono (show U.val ⊓ V ≤ U.val from inf_le_left)
                rw [U.property.1] at hle
                exact hle
              have hdist := ncDistanceDim U.val V
              rw [U.property.1, hV] at hdist
              have hle := U.property.2
              omega⟩,
           ⟨U.val, U.property.1, by
              have hd : Module.finrank K ↥(U.val ⊓ V) ≤ ell := by
                have hle := Submodule.finrank_mono (show U.val ⊓ V ≤ U.val from inf_le_left)
                rw [U.property.1] at hle
                exact hle
              show Module.finrank K ↥(U.val ⊓ V) =
                ell - (ell - Module.finrank K ↥(U.val ⊓ V))
              omega⟩⟩
        invFun := fun s => ⟨s.2.val, s.2.property.1, by
          have hdist := ncDistanceDim s.2.val V
          rw [s.2.property.1, hV, s.2.property.2] at hdist
          have hi1 : s.1.val ≤ t := Nat.lt_succ.mp s.1.isLt
          have hiell : s.1.val ≤ ell := hi1.trans ht
          have hnc : ncDistance s.2.val V = 2 * s.1.val := by omega
          rw [hnc]
          omega⟩
        left_inv := fun U => rfl
        right_inv := fun s => by
          have hi1 : s.1.val ≤ t := Nat.lt_succ.mp s.1.isLt
          have hiell : s.1.val ≤ ell := hi1.trans ht
          dsimp only []
          refine Sigma.ext (Fin.ext (by
            show ell - Module.finrank K ↥(s.2.val ⊓ V) = s.1.val
            rw [s.2.property.2]
            omega)) ?_
          refine w517_heq_subtype ?_ _ s.2 rfl
          funext U
          have hval : ell - (ell - Module.finrank K ↥(s.2.val ⊓ V)) = ell - s.1.val := by
            rw [s.2.property.2]
            omega
          rw [hval] }
    rw [Nat.card_congr hequiv, Nat.card_sigma]
    exact Fin.sum_univ_eq_sum_range
      (fun i => Nat.card {U : Submodule K W // Module.finrank K U = ell ∧
        Module.finrank K ↥(U ⊓ V) = ell - i}) (t + 1)
  rw [hstrat]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  exact hlayer i (Nat.lt_succ.mp (Finset.mem_range.mp hi))

end Sub.S9229
