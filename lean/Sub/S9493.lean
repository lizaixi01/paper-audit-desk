import Mathlib
import Audit.A3804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9493

open Audit.A3804

lemma aux_finrank_map {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (C : Submodule K W) :
    Module.finrank K (C.map φ.toLinearMap) = Module.finrank K C :=
  (LinearEquiv.finrank_eq (φ.submoduleMap C)).symm

lemma aux_map_inf {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (A B : Submodule K W) :
    (A ⊓ B).map φ.toLinearMap = A.map φ.toLinearMap ⊓ B.map φ.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', h⟩⟩
    have hxx : x = x' := φ.injective h.symm
    subst hxx
    exact ⟨x, ⟨hx, hx'⟩, rfl⟩

lemma aux_dist_map {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] W) (A B : Submodule K W) :
    ncDistance (A.map φ.toLinearMap) (B.map φ.toLinearMap) = ncDistance A B := by
  unfold ncDistance
  rw [← Submodule.map_sup, ← aux_map_inf, aux_finrank_map, aux_finrank_map]

lemma aux_compl_in {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {U A : Submodule K W} (hUA : U ≤ A) :
    ∃ A₁ : Submodule K W, Disjoint U A₁ ∧ U ⊔ A₁ = A ∧
      Module.finrank K A₁ + Module.finrank K U = Module.finrank K A := by
  obtain ⟨A₁', hA₁'⟩ := Submodule.exists_isCompl (U.comap A.subtype)
  refine ⟨A₁'.map A.subtype, ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxU hxA₁
    obtain ⟨y, hy, hyx⟩ := hxA₁
    have hyU : y ∈ U.comap A.subtype := by
      show (y : W) ∈ U
      have hyx' : (y : W) = x := hyx
      rw [hyx']; exact hxU
    have : y = 0 := Submodule.disjoint_def.mp hA₁'.disjoint y hyU hy
    rw [← hyx, this]; rfl
  · have h1 : (U.comap A.subtype) ⊔ A₁' = ⊤ := hA₁'.codisjoint.eq_top
    have h2 := congrArg (Submodule.map A.subtype) h1
    rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.mpr hUA] at h2
    rw [h2, Submodule.map_subtype_top]
  · have e1 := (U.comap A.subtype).prodEquivOfIsCompl A₁' hA₁'
    have hfr : Module.finrank K A =
        Module.finrank K (U.comap A.subtype) + Module.finrank K A₁' := by
      rw [← LinearEquiv.finrank_eq e1, Module.finrank_prod]
    have hU : Module.finrank K (U.comap A.subtype) = Module.finrank K U := by
      have hmap : (U.comap A.subtype).map A.subtype = U := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUA]
      have h := LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective A.subtype A.subtype_injective
          (U.comap A.subtype))
      rwa [hmap] at h
    have hA₁ : Module.finrank K (A₁'.map A.subtype) = Module.finrank K A₁' :=
      (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective A.subtype A.subtype_injective _)).symm
    omega

lemma aux_decomp {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (A B : Submodule K W) :
    ∃ (U A₁ B₁ D : Submodule K W)
      (e : (((↥U × ↥A₁) × ↥B₁) × ↥D) ≃ₗ[K] W),
      U = A ⊓ B ∧
      (∀ x, e x = ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W)) ∧
      A = ((((⊤ : Submodule K ↥U).prod ⊤).prod ⊥).prod ⊥).map e.toLinearMap ∧
      B = ((((⊤ : Submodule K ↥U).prod ⊥).prod ⊤).prod ⊥).map e.toLinearMap ∧
      Module.finrank K A₁ + Module.finrank K U = Module.finrank K A ∧
      Module.finrank K B₁ + Module.finrank K U = Module.finrank K B ∧
      Module.finrank K D + Module.finrank K ↥(A ⊔ B) = Module.finrank K W := by
  obtain ⟨A₁, hdisA, hsupA, hfrA⟩ := aux_compl_in (U := A ⊓ B) (A := A) inf_le_left
  obtain ⟨B₁, hdisB, hsupB, hfrB⟩ := aux_compl_in (U := A ⊓ B) (A := B) inf_le_right
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  set U := A ⊓ B with hU
  have hA₁le : A₁ ≤ A := by
    have : A₁ ≤ U ⊔ A₁ := le_sup_right
    rwa [hsupA] at this
  have hB₁le : B₁ ≤ B := by
    have : B₁ ≤ U ⊔ B₁ := le_sup_right
    rwa [hsupB] at this
  have hdisAB₁ : Disjoint A B₁ := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB₁
    have hxU : x ∈ U := ⟨hxA, hB₁le hxB₁⟩
    exact Submodule.disjoint_def.mp hdisB x hxU hxB₁
  have hdisUA₁ : Disjoint U A₁ := hdisA
  -- the sum map
  let eMap : ((↥U × ↥A₁) × ↥B₁) × ↥D →ₗ[K] W :=
    ((U.subtype.coprod A₁.subtype).coprod B₁.subtype).coprod D.subtype
  have heMap : ∀ x, eMap x =
      ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W) := by
    intro x
    simp [eMap, LinearMap.coprod_apply]
  have hbij : Function.Bijective eMap := by
    constructor
    · intro x y hxy
      -- reduce to kernel
      have h0 : eMap (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      rw [heMap] at h0
      simp only [Prod.fst_sub, Prod.snd_sub, Submodule.coe_sub] at h0
      set u : W := (x.1.1.1 : W) - (y.1.1.1 : W) with hu
      set a : W := (x.1.1.2 : W) - (y.1.1.2 : W) with ha
      set b : W := (x.1.2 : W) - (y.1.2 : W) with hb
      set d : W := (x.2 : W) - (y.2 : W) with hd
      have huU : u ∈ U := U.sub_mem x.1.1.1.2 y.1.1.1.2
      have haA₁ : a ∈ A₁ := A₁.sub_mem x.1.1.2.2 y.1.1.2.2
      have hbB₁ : b ∈ B₁ := B₁.sub_mem x.1.2.2 y.1.2.2
      have hdD : d ∈ D := D.sub_mem x.2.2 y.2.2
      have hsum : ((u + a) + b) + d = 0 := h0
      have hd0 : d = 0 := by
        have hmem : (u + a) + b ∈ A ⊔ B := by
          apply Submodule.add_mem
          · exact Submodule.mem_sup_left (by
              have : u + a ∈ U ⊔ A₁ := Submodule.add_mem _ (Submodule.mem_sup_left huU)
                (Submodule.mem_sup_right haA₁)
              rwa [hsupA] at this)
          · exact Submodule.mem_sup_right (hB₁le hbB₁)
        have : d ∈ A ⊔ B := by
          have := hsum
          have hd_eq : d = -((u + a) + b) := eq_neg_of_add_eq_zero_right hsum
          rw [hd_eq]; exact Submodule.neg_mem _ hmem
        exact Submodule.disjoint_def.mp hD.disjoint d this hdD
      rw [hd0, add_zero] at hsum
      have hb0 : b = 0 := by
        have hmem : u + a ∈ A := by
          have : u + a ∈ U ⊔ A₁ := Submodule.add_mem _ (Submodule.mem_sup_left huU)
            (Submodule.mem_sup_right haA₁)
          rwa [hsupA] at this
        have hb_eq : b = -(u + a) := eq_neg_of_add_eq_zero_right hsum
        have : b ∈ A := by rw [hb_eq]; exact Submodule.neg_mem _ hmem
        exact Submodule.disjoint_def.mp hdisAB₁ b this hbB₁
      rw [hb0, add_zero] at hsum
      have ha0 : a = 0 := by
        have ha_eq : a = -u := eq_neg_of_add_eq_zero_right hsum
        have : a ∈ U := by rw [ha_eq]; exact Submodule.neg_mem _ huU
        exact Submodule.disjoint_def.mp hdisUA₁ a this haA₁
      have hu0 : u = 0 := by rw [ha0, add_zero] at hsum; exact hsum
      -- component equality
      have e1 : x.1.1.1 = y.1.1.1 := Subtype.ext (sub_eq_zero.mp hu0)
      have e2 : x.1.1.2 = y.1.1.2 := Subtype.ext (sub_eq_zero.mp ha0)
      have e3 : x.1.2 = y.1.2 := Subtype.ext (sub_eq_zero.mp hb0)
      have e4 : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp hd0)
      exact Prod.ext (Prod.ext (Prod.ext e1 e2) e3) e4
    · intro w
      have hw : w ∈ (A ⊔ B) ⊔ D := by
        rw [hD.codisjoint.eq_top]; trivial
      obtain ⟨s, hs, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
      have ha' : a ∈ U ⊔ A₁ := by rwa [hsupA]
      obtain ⟨u, hu, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha'
      have hb' : b ∈ U ⊔ B₁ := by rwa [hsupB]
      obtain ⟨u', hu', b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hb'
      refine ⟨(((⟨u + u', U.add_mem hu hu'⟩, ⟨a₁, ha₁⟩), ⟨b₁, hb₁⟩), ⟨d, hd⟩), ?_⟩
      rw [heMap]
      simp only []
      abel
  let e := LinearEquiv.ofBijective eMap hbij
  have he : ∀ x, e x = ((x.1.1.1 : W) + (x.1.1.2 : W)) + (x.1.2 : W) + (x.2 : W) :=
    fun x => heMap x
  have hfrD : Module.finrank K D + Module.finrank K ↥(A ⊔ B) = Module.finrank K W := by
    have e1 := (A ⊔ B).prodEquivOfIsCompl D hD
    have h := LinearEquiv.finrank_eq e1
    rw [Module.finrank_prod] at h
    omega
  refine ⟨U, A₁, B₁, D, e, rfl, he, ?_, ?_, hfrA, hfrB, hfrD⟩
  · apply le_antisymm
    · intro a ha
      have ha' : a ∈ U ⊔ A₁ := by rwa [hsupA]
      obtain ⟨u, hu, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha'
      refine ⟨(((⟨u, hu⟩, ⟨a₁, ha₁⟩), 0), 0), ?_, ?_⟩
      · simp [Submodule.mem_prod]
      · have h := he (((⟨u, hu⟩, ⟨a₁, ha₁⟩), 0), 0)
        simpa using h
    · rintro y ⟨x, hx, rfl⟩
      change e x ∈ A
      rw [he]
      have hb : x.1.2 = 0 := hx.1.2
      have hd : x.2 = 0 := hx.2
      rw [hb, hd]
      simp only [ZeroMemClass.coe_zero, add_zero]
      have : (x.1.1.1 : W) + (x.1.1.2 : W) ∈ U ⊔ A₁ :=
        Submodule.add_mem _ (Submodule.mem_sup_left x.1.1.1.2)
          (Submodule.mem_sup_right x.1.1.2.2)
      rwa [hsupA] at this
  · apply le_antisymm
    · intro b hb
      have hb' : b ∈ U ⊔ B₁ := by rwa [hsupB]
      obtain ⟨u, hu, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hb'
      refine ⟨(((⟨u, hu⟩, 0), ⟨b₁, hb₁⟩), 0), ?_, ?_⟩
      · simp [Submodule.mem_prod]
      · change e (((⟨u, hu⟩, 0), ⟨b₁, hb₁⟩), 0) = u + b₁
        rw [he]; simp
    · rintro y ⟨x, hx, rfl⟩
      change e x ∈ B
      rw [he]
      have ha : x.1.1.2 = 0 := hx.1.1.2
      have hd : x.2 = 0 := hx.2
      rw [ha, hd]
      simp only [ZeroMemClass.coe_zero, add_zero]
      have : (x.1.1.1 : W) + (x.1.2 : W) ∈ U ⊔ B₁ :=
        Submodule.add_mem _ (Submodule.mem_sup_left x.1.1.1.2)
          (Submodule.mem_sup_right x.1.2.2)
      rwa [hsupB] at this



lemma aux_pair_equiv {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {A B A' B' : Submodule K W}
    (hA : Module.finrank K A = Module.finrank K A')
    (hB : Module.finrank K B = Module.finrank K B')
    (hInf : Module.finrank K ↥(A ⊓ B) = Module.finrank K ↥(A' ⊓ B'))
    (hSup : Module.finrank K ↥(A ⊔ B) = Module.finrank K ↥(A' ⊔ B')) :
    ∃ φ : W ≃ₗ[K] W, A.map φ.toLinearMap = A' ∧ B.map φ.toLinearMap = B' := by
  obtain ⟨U, A₁, B₁, D, e, hU, he, hAeq, hBeq, hfrA, hfrB, hfrD⟩ := aux_decomp A B
  obtain ⟨U', A₁', B₁', D', e', hU', he', hA'eq, hB'eq, hfrA', hfrB', hfrD'⟩ :=
    aux_decomp A' B'
  have hfrU : Module.finrank K U = Module.finrank K U' := by
    rw [hU, hU']; exact hInf
  have hfrA₁ : Module.finrank K A₁ = Module.finrank K A₁' := by omega
  have hfrB₁ : Module.finrank K B₁ = Module.finrank K B₁' := by omega
  have hfrD₁ : Module.finrank K D = Module.finrank K D' := by omega
  let eU : ↥U ≃ₗ[K] ↥U' := LinearEquiv.ofFinrankEq _ _ hfrU
  let eA₁ : ↥A₁ ≃ₗ[K] ↥A₁' := LinearEquiv.ofFinrankEq _ _ hfrA₁
  let eB₁ : ↥B₁ ≃ₗ[K] ↥B₁' := LinearEquiv.ofFinrankEq _ _ hfrB₁
  let eD : ↥D ≃ₗ[K] ↥D' := LinearEquiv.ofFinrankEq _ _ hfrD₁
  let F : (((↥U × ↥A₁) × ↥B₁) × ↥D) ≃ₗ[K] (((↥U' × ↥A₁') × ↥B₁') × ↥D') :=
    ((eU.prodCongr eA₁).prodCongr eB₁).prodCongr eD
  have hF : ∀ x, F x = (((eU x.1.1.1, eA₁ x.1.1.2), eB₁ x.1.2), eD x.2) := by
    intro x; rfl
  have hFinv : ∀ x, F.symm x =
      (((eU.symm x.1.1.1, eA₁.symm x.1.1.2), eB₁.symm x.1.2), eD.symm x.2) := by
    intro x; rfl
  refine ⟨(e.symm.trans F).trans e', ?_, ?_⟩
  · apply le_antisymm
    · rintro y ⟨a, ha, rfl⟩
      rw [hAeq] at ha
      obtain ⟨x, hx, hxeq⟩ := ha
      have hφa : ((e.symm.trans F).trans e') a = e' (F x) := by
        simp only [LinearEquiv.trans_apply]
        have : e.symm a = x := by
          apply e.injective
          rw [LinearEquiv.apply_symm_apply]
          exact hxeq.symm
        rw [this]
      change ((e.symm.trans F).trans e') a ∈ A'
      rw [hφa, hA'eq]
      refine ⟨F x, ?_, rfl⟩
      have hb : (F x).1.2 = 0 := by rw [hF, hx.1.2]; exact map_zero _
      have hd : (F x).2 = 0 := by rw [hF, hx.2]; exact map_zero _
      exact ⟨⟨⟨trivial, trivial⟩, hb⟩, hd⟩
    · intro y hy
      rw [hA'eq] at hy
      obtain ⟨x', hx', hx'eq⟩ := hy
      refine ⟨e (F.symm x'), ?_, ?_⟩
      · rw [hAeq]
        refine ⟨F.symm x', ?_, rfl⟩
        have hb : (F.symm x').1.2 = 0 := by rw [hFinv, hx'.1.2]; exact map_zero _
        have hd : (F.symm x').2 = 0 := by rw [hFinv, hx'.2]; exact map_zero _
        exact ⟨⟨⟨trivial, trivial⟩, hb⟩, hd⟩
      · change ((e.symm.trans F).trans e') (e (F.symm x')) = y
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply]
        exact hx'eq
  · apply le_antisymm
    · rintro y ⟨a, ha, rfl⟩
      rw [hBeq] at ha
      obtain ⟨x, hx, hxeq⟩ := ha
      have hφa : ((e.symm.trans F).trans e') a = e' (F x) := by
        simp only [LinearEquiv.trans_apply]
        have : e.symm a = x := by
          apply e.injective
          rw [LinearEquiv.apply_symm_apply]
          exact hxeq.symm
        rw [this]
      change ((e.symm.trans F).trans e') a ∈ B'
      rw [hφa, hB'eq]
      refine ⟨F x, ?_, rfl⟩
      have ha : (F x).1.1.2 = 0 := by rw [hF, hx.1.1.2]; exact map_zero _
      have hd : (F x).2 = 0 := by rw [hF, hx.2]; exact map_zero _
      exact ⟨⟨⟨trivial, ha⟩, trivial⟩, hd⟩
    · intro y hy
      rw [hB'eq] at hy
      obtain ⟨x', hx', hx'eq⟩ := hy
      refine ⟨e (F.symm x'), ?_, ?_⟩
      · rw [hBeq]
        refine ⟨F.symm x', ?_, rfl⟩
        have ha : (F.symm x').1.1.2 = 0 := by rw [hFinv, hx'.1.1.2]; exact map_zero _
        have hd : (F.symm x').2 = 0 := by rw [hFinv, hx'.2]; exact map_zero _
        exact ⟨⟨⟨trivial, ha⟩, trivial⟩, hd⟩
      · change ((e.symm.trans F).trans e') (e (F.symm x')) = y
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply]
        exact hx'eq

theorem prove_claim_46 : claim_46 := by
  unfold claim_46 ncPrintedGrassmannScheme
  intro K W _ _ _ _ _ ℓ i j k _hℓ
  by_cases hex : ∃ A B : Submodule K W, Module.finrank K A = ℓ ∧
      Module.finrank K B = ℓ ∧ ncDistance A B = 2 * k
  · obtain ⟨A0, B0, hA0, hB0, hd0⟩ := hex
    refine ⟨Nat.card {C : Submodule K W // Module.finrank K C = ℓ ∧
      ncDistance A0 C = 2 * i ∧ ncDistance C B0 = 2 * j}, ?_⟩
    intro A B hA hB hd
    have hsum0 := Submodule.finrank_sup_add_finrank_inf_eq A0 B0
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hA0, hB0] at hsum0
    rw [hA, hB] at hsum
    have hd0' : Module.finrank K ↥(A0 ⊔ B0) - Module.finrank K ↥(A0 ⊓ B0) = 2 * k := hd0
    have hd' : Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B) = 2 * k := hd
    have hle0 : Module.finrank K ↥(A0 ⊓ B0) ≤ ℓ := by
      have h := Submodule.finrank_mono (R := K) (s := A0 ⊓ B0) (t := A0) inf_le_left
      rwa [hA0] at h
    have hle : Module.finrank K ↥(A ⊓ B) ≤ ℓ := by
      have h := Submodule.finrank_mono (R := K) (s := A ⊓ B) (t := A) inf_le_left
      rwa [hA] at h
    have hInf : Module.finrank K ↥(A0 ⊓ B0) = Module.finrank K ↥(A ⊓ B) := by omega
    have hSup : Module.finrank K ↥(A0 ⊔ B0) = Module.finrank K ↥(A ⊔ B) := by omega
    obtain ⟨φ, hφA, hφB⟩ := aux_pair_equiv (A := A0) (B := B0) (A' := A) (B' := B)
      (by rw [hA0, hA]) (by rw [hB0, hB]) hInf hSup
    have hmap_symm : ∀ C : Submodule K W,
        (C.map φ.toLinearMap).map φ.symm.toLinearMap = C := by
      intro C
      apply le_antisymm
      · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change φ.symm (φ x) ∈ C
        rw [LinearEquiv.symm_apply_apply]; exact hx
      · intro y hy
        exact ⟨φ y, ⟨y, hy, rfl⟩, by
          change φ.symm (φ y) = y
          rw [LinearEquiv.symm_apply_apply]⟩
    have hmap_symm' : ∀ C : Submodule K W,
        (C.map φ.symm.toLinearMap).map φ.toLinearMap = C := by
      intro C
      apply le_antisymm
      · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change φ (φ.symm x) ∈ C
        rw [LinearEquiv.apply_symm_apply]; exact hx
      · intro y hy
        exact ⟨φ.symm y, ⟨y, hy, rfl⟩, by
          change φ (φ.symm y) = y
          rw [LinearEquiv.apply_symm_apply]⟩
    have equiv : {C : Submodule K W // Module.finrank K C = ℓ ∧
          ncDistance A0 C = 2 * i ∧ ncDistance C B0 = 2 * j} ≃
        {C : Submodule K W // Module.finrank K C = ℓ ∧
          ncDistance A C = 2 * i ∧ ncDistance C B = 2 * j} :=
      { toFun := fun C => ⟨C.1.map φ.toLinearMap, by
        refine ⟨by rw [aux_finrank_map]; exact C.2.1, ?_, ?_⟩
        · rw [← hφA, aux_dist_map]; exact C.2.2.1
        · rw [← hφB, aux_dist_map]; exact C.2.2.2⟩,
        invFun := fun C => ⟨C.1.map φ.symm.toLinearMap, by
        refine ⟨by rw [aux_finrank_map]; exact C.2.1, ?_, ?_⟩
        · have h := C.2.2.1
          have h2 : ncDistance (A0.map φ.toLinearMap)
              ((C.1.map φ.symm.toLinearMap).map φ.toLinearMap) = 2 * i := by
            rw [hφA, hmap_symm']; exact h
          rwa [aux_dist_map] at h2
        · have h := C.2.2.2
          have h2 : ncDistance ((C.1.map φ.symm.toLinearMap).map φ.toLinearMap)
              (B0.map φ.toLinearMap) = 2 * j := by
            rw [hφB, hmap_symm']; exact h
          rwa [aux_dist_map] at h2⟩,
        left_inv := fun C => Subtype.ext (hmap_symm C.1),
        right_inv := fun C => Subtype.ext (hmap_symm' C.1) }
    exact (Nat.card_congr equiv).symm
  · refine ⟨0, ?_⟩
    intro A B hA hB hd
    exact (hex ⟨A, B, hA, hB, hd⟩).elim

end Sub.S9493
