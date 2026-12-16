import Mathlib
import Audit.A5082

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5304

open Audit.A5082
open scoped BigOperators

-- ============================================================
-- Shared InnerProd and linear algebra helpers
-- ============================================================

lemma ip_add_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x y z : E) :
    ip.inner x (y + z) = ip.inner x y + ip.inner x z := by
  rw [← ip.symm, ip.add_left, ip.symm x y, ip.symm x z]

lemma ip_smul_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (c : ℝ) (x y : E) :
    ip.inner x (c • y) = c * ip.inner x y := by
  rw [← ip.symm, ip.smul_left, ip.symm x y]

lemma ip_zero_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (y : E) :
    ip.inner 0 y = 0 := by
  have h := ip.smul_left 0 0 y
  simpa using h

lemma ip_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x : E) :
    ip.inner x 0 = 0 := by
  rw [← ip.symm, ip_zero_left]

lemma ip_neg_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x y : E) :
    ip.inner (-x) y = -ip.inner x y := by
  have h := ip.smul_left (-1) x y
  simpa using h

lemma ip_neg_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x y : E) :
    ip.inner x (-y) = -ip.inner x y := by
  rw [← ip.symm, ip_neg_left, ip.symm]

lemma ip_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x y z : E) :
    ip.inner (x - y) z = ip.inner x z - ip.inner y z := by
  rw [sub_eq_add_neg, ip.add_left, ip_neg_left, ← sub_eq_add_neg]

lemma ip_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (x y z : E) :
    ip.inner x (y - z) = ip.inner x y - ip.inner x z := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, ← sub_eq_add_neg]

lemma ip_adjoint {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) (x : E) (y : F) :
    ipE.inner x (InnerProd.adjoint ipE ipF T y) = ipF.inner (T x) y := by
  change (ipE.toDualEquiv (ipE.toDualEquiv.symm (T.dualMap (ipF.toDual y)))) x = ipF.inner (T x) y
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma ip_adjoint_right {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) (y : F) (x : E) :
    ipE.inner (InnerProd.adjoint ipE ipF T y) x = ipF.inner y (T x) := by
  rw [ipE.symm, ip_adjoint, ipF.symm]

lemma ip_eq_zero_of_forall_inner {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) {x : E} (h : ∀ y : E, ip.inner y x = 0) : x = 0 :=
  ip.definite x (h x)

lemma ip_adjoint_adjoint {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    InnerProd.adjoint ipF ipE (InnerProd.adjoint ipE ipF T) = T := by
  ext x
  apply sub_eq_zero.mp
  apply ip_eq_zero_of_forall_inner ipF
  intro y
  rw [ip_sub_right, ip_adjoint, ip_adjoint_right, sub_self]

def orthComp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x : E | ∀ u ∈ U, ip.inner x u = 0}
  add_mem' hx hy u hu := by rw [ip.add_left, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := ip_zero_left ip u
  smul_mem' c x hx u hu := by rw [ip.smul_left, hx u hu, mul_zero]

lemma inf_orthComp_eq_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) :
    U ⊓ orthComp ip U = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxU, hxO⟩
  exact ip.definite x (hxO x hxU)

lemma sup_orthComp_eq_top {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) :
    U ⊔ orthComp ip U = ⊤ := by
  let φ : E →ₗ[ℝ] Module.Dual ℝ U :=
    { toFun := fun x => (ip.toDual x).comp U.subtype
      map_add' := fun x y => by ext u; change ip.inner u.1 (x + y) = _; exact ip_add_right ip u.1 x y
      map_smul' := fun c x => by ext u; change ip.inner u.1 (c • x) = _; exact ip_smul_right ip c u.1 x }
  have hker : LinearMap.ker φ = orthComp ip U := by
    ext x
    simp only [LinearMap.mem_ker, orthComp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hx u hu
      have h0 : φ x ⟨u, hu⟩ = 0 := by rw [hx]; rfl
      rw [ip.symm]; exact h0
    · intro hx
      ext ⟨u, hu⟩
      change ip.inner u x = 0
      rw [ip.symm]; exact hx u hu
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hle1 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (Module.Dual ℝ U) :=
    Submodule.finrank_le (LinearMap.range φ)
  rw [Subspace.dual_finrank_eq] at hle1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (orthComp ip U)
  rw [inf_orthComp_eq_bot, finrank_bot, add_zero] at hsup
  have hle2 : Module.finrank ℝ (U ⊔ orthComp ip U : Submodule ℝ E) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le (U ⊔ orthComp ip U)
  apply Submodule.eq_top_of_finrank_eq
  omega

lemma isCompl_orthComp {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) :
    IsCompl U (orthComp ip U) :=
  ⟨disjoint_iff.mpr (inf_orthComp_eq_bot ip U), codisjoint_iff.mpr (sup_orthComp_eq_top ip U)⟩

noncomputable def orthProj {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) : E →ₗ[ℝ] E :=
  U.subtype.comp (Submodule.projectionOnto U (orthComp ip U) (isCompl_orthComp ip U))

lemma orthProj_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) (x : E) :
    orthProj ip U x ∈ U :=
  (Submodule.projectionOnto U (orthComp ip U) (isCompl_orthComp ip U) x).2

lemma orthProj_apply_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) {u : E} (hu : u ∈ U) :
    orthProj ip U u = u := by
  change (Submodule.projectionOnto U (orthComp ip U) (isCompl_orthComp ip U) (⟨u, hu⟩ : U) : E) = u
  rw [Submodule.projectionOnto_apply_left (isCompl_orthComp ip U) ⟨u, hu⟩]

lemma orthProj_apply_orth {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) {v : E} (hv : v ∈ orthComp ip U) :
    orthProj ip U v = 0 := by
  change (Submodule.projectionOnto U (orthComp ip U) (isCompl_orthComp ip U) (⟨v, hv⟩ : orthComp ip U) : E) = 0
  rw [Submodule.projectionOnto_apply_right (isCompl_orthComp ip U) ⟨v, hv⟩]
  rfl

lemma orthProj_sub_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) (x : E) :
    x - orthProj ip U x ∈ orthComp ip U := by
  have hx : x ∈ U ⊔ orthComp ip U := by rw [sup_orthComp_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [map_add, orthProj_apply_mem ip U hu, orthProj_apply_orth ip U hv, add_zero, add_sub_cancel_left]
  exact hv

lemma isOrthogonalProj_orthProj {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) (x : E) :
    IsOrthogonalProj ip U x (orthProj ip U x) :=
  ⟨orthProj_mem ip U x, orthProj_sub_mem ip U x⟩

lemma isOrthogonalProj_unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) {x p q : E}
    (hp : IsOrthogonalProj ip U x p) (hq : IsOrthogonalProj ip U x q) : p = q := by
  apply sub_eq_zero.mp
  apply ip.definite
  have hmem : p - q ∈ U := U.sub_mem hp.1 hq.1
  have h1 : ip.inner (x - p) (p - q) = 0 := hp.2 (p - q) hmem
  have h2 : ip.inner (x - q) (p - q) = 0 := hq.2 (p - q) hmem
  have hdiff : p - q = (x - q) - (x - p) := by abel
  calc ip.inner (p - q) (p - q)
      = ip.inner ((x - q) - (x - p)) (p - q) := by rw [hdiff]
    _ = ip.inner (x - q) (p - q) - ip.inner (x - p) (p - q) := ip_sub_left ip _ _ _
    _ = 0 := by rw [h2, h1, sub_self]

lemma orthProj_symm {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) (x y : E) :
    ip.inner (orthProj ip U x) y = ip.inner x (orthProj ip U y) := by
  have hx := orthProj_sub_mem ip U x (orthProj ip U y) (orthProj_mem ip U y)
  have hy := orthProj_sub_mem ip U y (orthProj ip U x) (orthProj_mem ip U x)
  rw [ip_sub_left] at hx hy
  linarith [ip.symm (orthProj ip U x) y, ip.symm (orthProj ip U x) (orthProj ip U y)]

lemma orthComp_orthComp {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ip : InnerProd E) (U : Submodule ℝ E) :
    orthComp ip (orthComp ip U) = U := by
  apply le_antisymm
  · intro x hx
    have hsub : x - orthProj ip U x ∈ orthComp ip U := orthProj_sub_mem ip U x
    have h0 : ip.inner (x - orthProj ip U x) (x - orthProj ip U x) = 0 := by
      rw [ip_sub_left]
      have h1 : ip.inner x (x - orthProj ip U x) = 0 := hx _ hsub
      have h2 : ip.inner (orthProj ip U x) (x - orthProj ip U x) = 0 := by
        rw [ip.symm]; exact hsub _ (orthProj_mem ip U x)
      linarith
    have heq : x = orthProj ip U x := sub_eq_zero.mp (ip.definite _ h0)
    rw [heq]; exact orthProj_mem ip U x
  · intro u hu v hv
    rw [ip.symm]; exact hv u hu

lemma ker_adjoint_eq_orthComp_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    LinearMap.ker (InnerProd.adjoint ipE ipF T) = orthComp ipF (LinearMap.range T) := by
  ext y
  simp only [LinearMap.mem_ker, orthComp, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq, LinearMap.mem_range]
  constructor
  · rintro hy _ ⟨x, rfl⟩
    rw [ipF.symm, ← ip_adjoint ipE ipF T, hy, ip_zero_right]
  · intro hy
    apply ip_eq_zero_of_forall_inner ipE
    intro x
    rw [ip_adjoint, ipF.symm]
    exact hy (T x) ⟨x, rfl⟩

lemma range_adjoint_eq_orthComp_ker {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    LinearMap.range (InnerProd.adjoint ipE ipF T) = orthComp ipE (LinearMap.ker T) := by
  have h := ker_adjoint_eq_orthComp_range ipF ipE (InnerProd.adjoint ipE ipF T)
  rw [ip_adjoint_adjoint] at h
  rw [h, orthComp_orthComp]

lemma ker_adjoint_comp_self {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    LinearMap.ker ((InnerProd.adjoint ipE ipF T).comp T) = LinearMap.ker T := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    apply ipF.definite
    rw [← ip_adjoint ipE ipF T, h, ip_zero_right]
  · intro h
    rw [h, map_zero]

lemma range_adjoint_comp_self {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    LinearMap.range ((InnerProd.adjoint ipE ipF T).comp T) =
      LinearMap.range (InnerProd.adjoint ipE ipF T) := by
  have hsymm : InnerProd.adjoint ipE ipE ((InnerProd.adjoint ipE ipF T).comp T) =
      (InnerProd.adjoint ipE ipF T).comp T := by
    ext x
    apply sub_eq_zero.mp
    apply ip_eq_zero_of_forall_inner ipE
    intro y
    rw [ip_sub_right, ip_adjoint, LinearMap.comp_apply, LinearMap.comp_apply,
      ip_adjoint_right, ip_adjoint, sub_self]
  have h1 := range_adjoint_eq_orthComp_ker ipE ipE ((InnerProd.adjoint ipE ipF T).comp T)
  rw [hsymm, ker_adjoint_comp_self, ← range_adjoint_eq_orthComp_ker ipE ipF T] at h1
  exact h1

lemma exists_moorePenrose {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) :
    ∃ T_dag : F →ₗ[ℝ] E, IsMoorePenrose ipE ipF T T_dag := by
  let U := orthComp ipE (LinearMap.ker T)
  let V := LinearMap.range T
  let Tres : U →ₗ[ℝ] V :=
    { toFun := fun u => ⟨T u.1, u.1, rfl⟩
      map_add' := fun u v => by apply Subtype.ext; exact map_add T u.1 v.1
      map_smul' := fun c u => by apply Subtype.ext; exact map_smul T c u.1 }
  have hbij : Function.Bijective Tres := by
    constructor
    · intro u1 u2 h
      apply Subtype.ext
      have hker : u1.1 - u2.1 ∈ LinearMap.ker T := by
        simp only [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      have horth : u1.1 - u2.1 ∈ U := U.sub_mem u1.2 u2.2
      have hbot : u1.1 - u2.1 ∈ LinearMap.ker T ⊓ U := ⟨hker, horth⟩
      rw [inf_orthComp_eq_bot] at hbot
      exact sub_eq_zero.mp hbot
    · rintro ⟨y, x, rfl⟩
      have hx : x ∈ LinearMap.ker T ⊔ U := by rw [sup_orthComp_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      change T b = T (a + b)
      rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
  let e : U ≃ₗ[ℝ] V := LinearEquiv.ofBijective Tres hbij
  let projV : F →ₗ[ℝ] V := Submodule.projectionOnto V (orthComp ipF V) (isCompl_orthComp ipF V)
  let T_dag : F →ₗ[ℝ] E := U.subtype.comp (e.symm.toLinearMap.comp projV)
  have hT_Tdag : ∀ y : F, T (T_dag y) = orthProj ipF V y := by
    intro y
    change (Tres (e.symm (projV y)) : F) = (projV y : F)
    have : Tres (e.symm (projV y)) = projV y := e.apply_symm_apply (projV y)
    rw [this]
  have hTdag_T : ∀ x : E, T_dag (T x) = orthProj ipE U x := by
    intro x
    have hx : x ∈ LinearMap.ker T ⊔ U := by rw [sup_orthComp_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    have hTa : T (a + b) = T b := by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
    have hproj : projV (T (a + b)) = Tres ⟨b, hb⟩ := by
      rw [hTa]
      exact Submodule.projectionOnto_apply_left (isCompl_orthComp ipF V) (Tres ⟨b, hb⟩)
    have hlhs : T_dag (T (a + b)) = b := by
      change (e.symm (projV (T (a + b))) : E) = b
      rw [hproj]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
    have hrhs : orthProj ipE U (a + b) = b := by
      have ha' : a ∈ orthComp ipE U := by rw [orthComp_orthComp]; exact ha
      rw [map_add, orthProj_apply_orth ipE U ha', orthProj_apply_mem ipE U hb, zero_add]
    rw [hlhs, hrhs]
  refine ⟨T_dag, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, hT_Tdag]
    exact orthProj_apply_mem ipF V ⟨x, rfl⟩
  · ext y
    simp only [LinearMap.comp_apply, hTdag_T]
    exact orthProj_apply_mem ipE U (e.symm (projV y)).2
  · intro y1 y2
    rw [hT_Tdag, hT_Tdag]
    exact orthProj_symm ipF V y1 y2
  · intro x1 x2
    rw [hTdag_T, hTdag_T]
    exact orthProj_symm ipE U x1 x2

lemma moorePenrose_comp_self_isOrthProj {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ipE : InnerProd E) (ipF : InnerProd F) (T : E →ₗ[ℝ] F) (T_dag : F →ₗ[ℝ] E)
    (hmp : IsMoorePenrose ipE ipF T T_dag) (x : E) :
    IsOrthogonalProj ipE (LinearMap.range (InnerProd.adjoint ipE ipF T)) x (T_dag (T x)) := by
  rw [range_adjoint_eq_orthComp_ker ipE ipF T]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hmp.2.2.2, LinearMap.mem_ker.mp hz, map_zero, ip_zero_right]
  · intro u hu
    have hker : x - T_dag (T x) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 : T (T_dag (T x)) = T x := LinearMap.congr_fun hmp.1 x
      rw [h1, sub_self]
    rw [ipE.symm]
    exact hu _ hker

-- ============================================================
-- Claim 1 (Lemma 4.4: Closedness δ_{k+1} ∘ δ_k = 0)
-- ============================================================

def doubleFaceInv (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : (p.2 : ℕ) < (p.1 : ℕ) then
    (p.2.castSucc, ⟨(p.1 : ℕ) - 1, by omega⟩)
  else
    (p.2.succ, ⟨(p.1 : ℕ), by omega⟩)

lemma doubleFaceInv_invol (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    doubleFaceInv k (doubleFaceInv k p) = p := by
  rcases p with ⟨j, i⟩
  unfold doubleFaceInv
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true, Fin.val_castSucc]
    have h2 : ¬ ((j : ℕ) - 1 < (i : ℕ)) := by omega
    simp only [h2, dite_false]
    ext <;> simp <;> omega
  · simp only [h, dite_false, Fin.val_succ]
    have h2 : (j : ℕ) < (i : ℕ) + 1 := by omega
    simp only [h2, dite_true]
    ext <;> simp

lemma doubleFaceInv_succAbove (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) (x : Fin (k + 1)) :
    p.1.succAbove (p.2.succAbove x) =
      (doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x) := by
  rcases p with ⟨j, i⟩
  apply Fin.ext
  unfold doubleFaceInv
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true]
    rw [succAbove_val_eq, succAbove_val_eq, succAbove_val_eq, succAbove_val_eq]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  · simp only [h, dite_false]
    rw [succAbove_val_eq, succAbove_val_eq, succAbove_val_eq, succAbove_val_eq]
    simp only [Fin.val_succ]
    split_ifs <;> omega

lemma doubleFaceInv_sign (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    (-1 : ℝ) ^ ((doubleFaceInv k p).1 : ℕ) * (-1 : ℝ) ^ ((doubleFaceInv k p).2 : ℕ) =
      -((-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ)) := by
  rcases p with ⟨j, i⟩
  unfold doubleFaceInv
  rw [← pow_add, ← pow_add]
  by_cases h : (i : ℕ) < (j : ℕ)
  · simp only [h, dite_true, Fin.val_castSucc]
    have heq : (j : ℕ) + (i : ℕ) = ((i : ℕ) + ((j : ℕ) - 1)) + 1 := by omega
    rw [heq, pow_succ]
    ring
  · simp only [h, dite_false, Fin.val_succ]
    have heq : ((i : ℕ) + 1) + (j : ℕ) = ((j : ℕ) + (i : ℕ)) + 1 := by omega
    rw [heq, pow_succ]
    ring

theorem helper_prove_claim_1 : Audit.A5082.claim_1 := by
  intro n K k
  ext f t
  change coboundaryRaw K (k + 1) (coboundaryRaw K k f.1) t = 0
  unfold coboundaryRaw
  split_ifs with hmem
  · have hmem_face : ∀ j : Fin (k + 3),
        Finset.image (t ∘ j.succAbove) Finset.univ ∈ K.simplicesOfDim (k + 1) := by
      intro j
      simp only [SimplicialComplex.simplicesOfDim, Finset.mem_filter] at hmem ⊢
      have hinj_t : Function.Injective t := by
        have hc : (Finset.image t Finset.univ).card = (Finset.univ : Finset (Fin (k + 3))).card := by
          rw [hmem.2, Finset.card_univ, Fintype.card_fin]
        intro a b hab
        exact Finset.card_image_iff.mp hc (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hinj_comp : Function.Injective (t ∘ j.succAbove) :=
        hinj_t.comp (Fin.succAbove_right_injective)
      have hsub : Finset.image (t ∘ j.succAbove) Finset.univ ⊆ Finset.image t Finset.univ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_image.mpr ⟨j.succAbove a, Finset.mem_univ _, rfl⟩
      have hne : (Finset.image (t ∘ j.succAbove) Finset.univ).Nonempty :=
        ⟨(t ∘ j.succAbove) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      refine ⟨K.down_closed _ hmem.1 _ hsub hne, ?_⟩
      rw [Finset.card_image_of_injective _ hinj_comp, Finset.card_univ, Fintype.card_fin]
    have hsimp :
        ∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
            (if Finset.image (t ∘ j.succAbove) Finset.univ ∈ K.simplicesOfDim (k + 1) then
              ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f.1 ((t ∘ j.succAbove) ∘ i.succAbove)
            else 0) =
        ∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) * f.1 (fun x => t (p.1.succAbove (p.2.succAbove x))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmem_face j, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      rfl
    rw [hsimp]
    let e : Equiv.Perm (Fin (k + 3) × Fin (k + 2)) :=
      ⟨doubleFaceInv k, doubleFaceInv k, doubleFaceInv_invol k, doubleFaceInv_invol k⟩
    have hneg :
        (∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x)))) =
        -(∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change (-1 : ℝ) ^ (p.1 : ℕ) * (-1 : ℝ) ^ (p.2 : ℕ) *
            f.1 (fun x => t (p.1.succAbove (p.2.succAbove x))) =
        -((-1 : ℝ) ^ ((doubleFaceInv k p).1 : ℕ) * (-1 : ℝ) ^ ((doubleFaceInv k p).2 : ℕ) *
            f.1 (fun x => t ((doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x))))
      have harg : (fun x => t ((doubleFaceInv k p).1.succAbove ((doubleFaceInv k p).2.succAbove x))) =
          (fun x => t (p.1.succAbove (p.2.succAbove x))) := by
        funext x; rw [← doubleFaceInv_succAbove]
      rw [harg, doubleFaceInv_sign]
      ring
    linarith
  · rfl

-- ============================================================
-- Claim 3 (Theorem 4.7: Hodge Decomposition)
-- ============================================================

lemma laplacian_ker_eq {n : ℕ} (K : SimplicialComplex n)
    (ip : ∀ m : ℕ, InnerProd (Cochain K m)) (k : ℕ) :
    LinearMap.ker (laplacian K ip k) =
      LinearMap.ker (coboundary K k) ⊓ prevAdjointKer K ip k := by
  cases k with
  | zero =>
    simp only [laplacian, prevAdjointKer, inf_top_eq, coboundaryAdjoint]
    exact ker_adjoint_comp_self (ip 0) (ip 1) (coboundary K 0)
  | succ k =>
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_inf, prevAdjointKer, laplacian,
      LinearMap.add_apply, LinearMap.comp_apply, coboundaryAdjoint]
    constructor
    · intro hf
      have hinner : (ip (k + 1)).inner f (laplacian K ip (k + 1) f) = 0 := by
        change (ip (k + 1)).inner f ((InnerProd.adjoint (ip (k + 1)) (ip (k + 2)) (coboundary K (k + 1)))
          (coboundary K (k + 1) f) + coboundary K k (InnerProd.adjoint (ip k) (ip (k + 1)) (coboundary K k) f)) = 0
        rw [hf, ip_zero_right]
      have hsum : (ip (k + 1)).inner f (laplacian K ip (k + 1) f) =
          (ip (k + 2)).inner (coboundary K (k + 1) f) (coboundary K (k + 1) f) +
          (ip k).inner (InnerProd.adjoint (ip k) (ip (k + 1)) (coboundary K k) f)
            (InnerProd.adjoint (ip k) (ip (k + 1)) (coboundary K k) f) := by
        simp only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, coboundaryAdjoint]
        rw [ip_add_right, ip_adjoint (ip (k + 1)) (ip (k + 2)), ← ip_adjoint_right (ip k) (ip (k + 1))]
      rw [hsum] at hinner
      have hnn1 := (ip (k + 2)).nonneg (coboundary K (k + 1) f)
      have hnn2 := (ip k).nonneg (InnerProd.adjoint (ip k) (ip (k + 1)) (coboundary K k) f)
      exact ⟨(ip (k + 2)).definite _ (by linarith), (ip k).definite _ (by linarith)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, map_zero, map_zero, add_zero]

theorem helper_prove_claim_3 : Audit.A5082.claim_3 := by
  intro n K ip k
  dsimp only
  have hker := laplacian_ker_eq K ip k
  have h12 : ∀ u ∈ prevCoboundaryRange K k, ∀ v ∈ LinearMap.ker (laplacian K ip k),
      (ip k).inner u v = 0 := by
    intro u hu v hv
    rw [hker] at hv
    cases k with
    | zero =>
      have : u = 0 := hu
      rw [this, ip_zero_left]
    | succ k =>
      rcases hu with ⟨g, rfl⟩
      rw [← ip_adjoint (ip k) (ip (k + 1)) (coboundary K k)]
      change (ip k).inner g (coboundaryAdjoint K ip k v) = 0
      rw [LinearMap.mem_ker.mp hv.2, ip_zero_right]
  have h13 : ∀ u ∈ prevCoboundaryRange K k, ∀ w ∈ LinearMap.range (coboundaryAdjoint K ip k),
      (ip k).inner u w = 0 := by
    intro u hu w hw
    rcases hw with ⟨h, rfl⟩
    cases k with
    | zero =>
      have : u = 0 := hu
      rw [this, ip_zero_left]
    | succ k =>
      rcases hu with ⟨g, rfl⟩
      rw [coboundaryAdjoint, ip_adjoint]
      have h0 : coboundary K (k + 1) (coboundary K k g) = 0 :=
        LinearMap.congr_fun (helper_prove_claim_1 n K k) g
      rw [h0, ip_zero_left]
  have h23 : ∀ v ∈ LinearMap.ker (laplacian K ip k),
      ∀ w ∈ LinearMap.range (coboundaryAdjoint K ip k), (ip k).inner v w = 0 := by
    intro v hv w hw
    rw [hker] at hv
    rcases hw with ⟨h, rfl⟩
    rw [coboundaryAdjoint, ip_adjoint, LinearMap.mem_ker.mp hv.1, ip_zero_left]
  have horth : orthComp (ip k) (prevCoboundaryRange K k ⊔ LinearMap.range (coboundaryAdjoint K ip k)) =
      LinearMap.ker (laplacian K ip k) := by
    rw [hker]
    ext x
    simp only [orthComp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, Submodule.mem_inf]
    constructor
    · intro hx
      constructor
      · rw [LinearMap.mem_ker]
        apply ip_eq_zero_of_forall_inner (ip (k + 1))
        intro y
        rw [← ip_adjoint_right (ip k) (ip (k + 1)) (coboundary K k), (ip k).symm]
        exact hx _ (Submodule.mem_sup_right ⟨y, rfl⟩)
      · cases k with
        | zero => trivial
        | succ k =>
          rw [prevAdjointKer, LinearMap.mem_ker]
          apply ip_eq_zero_of_forall_inner (ip k)
          intro g
          rw [coboundaryAdjoint, ip_adjoint, (ip (k + 1)).symm]
          exact hx _ (Submodule.mem_sup_left ⟨g, rfl⟩)
    · rintro ⟨hx1, hx2⟩ z hz
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, w, hw, rfl⟩
      rw [ip_add_right]
      have hxu : (ip k).inner x u = 0 := by
        rw [(ip k).symm]
        exact h12 u hu x (by rw [hker]; exact ⟨hx1, hx2⟩)
      have hxw : (ip k).inner x w = 0 :=
        h23 x (by rw [hker]; exact ⟨hx1, hx2⟩) w hw
      rw [hxu, hxw, add_zero]
  have hspan : prevCoboundaryRange K k ⊔ LinearMap.ker (laplacian K ip k) ⊔
      LinearMap.range (coboundaryAdjoint K ip k) = ⊤ := by
    have htop := sup_orthComp_eq_top (ip k)
      (prevCoboundaryRange K k ⊔ LinearMap.range (coboundaryAdjoint K ip k))
    rw [horth] at htop
    simpa [sup_assoc, sup_comm, sup_left_comm] using htop
  exact ⟨h12, h13, h23, hspan, hker⟩

-- ============================================================
-- Claim 2 (Lemma 4.6: Δ_k PSD and dim ker Δ_k = β_k(K))
-- ============================================================

theorem helper_prove_claim_2 : Audit.A5082.claim_2 := by
  intro n K ip k
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    cases k with
    | zero =>
      simp only [laplacian, LinearMap.comp_apply, coboundaryAdjoint]
      rw [ip_adjoint_right, ← ip_adjoint]
    | succ k =>
      simp only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, coboundaryAdjoint]
      rw [(ip (k + 1)).add_left, ip_add_right,
        ip_adjoint_right (ip (k + 1)) (ip (k + 2)), ← ip_adjoint (ip (k + 1)) (ip (k + 2)),
        ← ip_adjoint (ip k) (ip (k + 1)), ip_adjoint_right (ip k) (ip (k + 1))]
  · intro f
    cases k with
    | zero =>
      simp only [laplacian, LinearMap.comp_apply, coboundaryAdjoint]
      rw [ip_adjoint]
      exact (ip 1).nonneg _
    | succ k =>
      simp only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, coboundaryAdjoint]
      rw [ip_add_right, ip_adjoint (ip (k + 1)) (ip (k + 2)), ← ip_adjoint_right (ip k) (ip (k + 1))]
      exact add_nonneg ((ip (k + 2)).nonneg _) ((ip k).nonneg _)
  · cases k with
    | zero =>
      have hker := laplacian_ker_eq K ip 0
      simp only [prevAdjointKer, inf_top_eq] at hker
      rw [hker, bettiNumber]
    | succ k =>
      obtain ⟨h12, _, h23, hspan, hker⟩ := helper_prove_claim_3 n K ip (k + 1)
      dsimp only [prevCoboundaryRange, prevAdjointKer] at h12 h23 hspan hker
      have hinf : LinearMap.range (coboundary K k) ⊓ LinearMap.ker (laplacian K ip (k + 1)) = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        exact (ip (k + 1)).definite x (h12 x hx1 x hx2)
      have hsup : LinearMap.range (coboundary K k) ⊔ LinearMap.ker (laplacian K ip (k + 1)) =
          LinearMap.ker (coboundary K (k + 1)) := by
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rintro _ ⟨g, rfl⟩
            exact LinearMap.congr_fun (helper_prove_claim_1 n K k) g
          · rw [hker]; exact inf_le_left
        · intro x hx
          have hxtop : x ∈ LinearMap.range (coboundary K k) ⊔ LinearMap.ker (laplacian K ip (k + 1)) ⊔
              LinearMap.range (coboundaryAdjoint K ip (k + 1)) := by rw [hspan]; trivial
          rcases Submodule.mem_sup.mp hxtop with ⟨u12, hu12, u3, hu3, rfl⟩
          have hu12_ker : u12 ∈ LinearMap.ker (coboundary K (k + 1)) := by
            rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
            refine Submodule.add_mem _ ?_ ?_
            · rcases hu1 with ⟨g, rfl⟩
              exact LinearMap.congr_fun (helper_prove_claim_1 n K k) g
            · rw [hker] at hu2; exact hu2.1
          have hu3_ker : u3 ∈ LinearMap.ker (coboundary K (k + 1)) := by
            have := Submodule.sub_mem _ hx hu12_ker
            simpa using this
          have hu3_zero : u3 = 0 := by
            rcases hu3 with ⟨h, rfl⟩
            have h0 : coboundary K (k + 1) (coboundaryAdjoint K ip (k + 1) h) = 0 :=
              LinearMap.mem_ker.mp hu3_ker
            apply (ip (k + 1)).definite
            change (ip (k + 1)).inner (coboundaryAdjoint K ip (k + 1) h)
              (InnerProd.adjoint (ip (k + 1)) (ip (k + 2)) (coboundary K (k + 1)) h) = 0
            rw [ip_adjoint, h0, ip_zero_left]
          rw [hu3_zero, add_zero]
          exact hu12
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (coboundary K k)) (LinearMap.ker (laplacian K ip (k + 1)))
      rw [hsup, hinf, finrank_bot, add_zero] at hdim
      change Module.finrank ℝ (LinearMap.ker (laplacian K ip (k + 1))) =
        Module.finrank ℝ (LinearMap.ker (coboundary K (k + 1))) -
        Module.finrank ℝ (LinearMap.range (coboundary K k))
      omega

-- ============================================================
-- Claim 4 (Theorem 4.8: Helmholtz Decomposition)
-- ============================================================

theorem helper_prove_claim_4 : Audit.A5082.claim_4 := by
  intro n G
  dsimp only
  obtain ⟨h12, h13, h23, hspan, hker⟩ :=
    helper_prove_claim_3 n (cliqueComplex G) (fun m => unweightedInnerProd (cliqueComplex G) m) 1
  dsimp only [prevCoboundaryRange, prevAdjointKer] at h12 h13 h23 hspan hker
  have hdivker : LinearMap.ker (divergence (cliqueComplex G)
      (fun m => unweightedInnerProd (cliqueComplex G) m)) =
      LinearMap.ker (coboundaryAdjoint (cliqueComplex G)
        (fun m => unweightedInnerProd (cliqueComplex G) m) 0) := by
    ext x
    simp [divergence]
  rw [← hdivker] at hker
  exact ⟨h12, h13, h23, hspan, hker⟩

-- ============================================================
-- Claim 5 (Theorem 5.1 (i): FALSE as printed due to ∑_k w_{kk})
-- ============================================================

theorem helper_refute_claim_5 : ¬ Audit.A5082.claim_5 := by
  intro h
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  have hw_sym : ∀ i j : Fin 2, w i j = w j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hw_nonneg : ∀ i j : Fin 2, 0 ≤ w i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hw_edge : ∀ i j : Fin 2, 0 < w i j ↔ G.Adj i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w, G]
  obtain ⟨_, _, _, hΔ⟩ := h 2 G w hw_sym hw_nonneg hw_edge 0
  let K := cliqueComplex G
  let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
  let δ0 := coboundary K 0
  let Δ0 := laplacian K ip 0
  have hdiag := hΔ 0 0
  have hrhs : (∑ k : Fin 2, w k k) = 0 := by
    simp [Fin.sum_univ_two, w]
  have h00 : (Δ0 (basis0 G 0)).1 ![0] = 0 := by
    simpa [Δ0, K, ip, hrhs] using hdiag
  have hinner_lhs : (ip 0).inner (basis0 G 0) (Δ0 (basis0 G 0)) = 0 := by
    change (1 / ((0 + 1).factorial : ℝ)) *
        ∑ t : Fin 1 → Fin 2, (basis0 G 0).1 t * (Δ0 (basis0 G 0)).1 t = 0
    have hsum : ∑ t : Fin 1 → Fin 2, (basis0 G 0).1 t * (Δ0 (basis0 G 0)).1 t =
        (Δ0 (basis0 G 0)).1 ![0] := by
      have heq : ∑ t : Fin 1 → Fin 2, (basis0 G 0).1 t * (Δ0 (basis0 G 0)).1 t =
          ∑ x : Fin 2, (basis0 G 0).1 ![x] * (Δ0 (basis0 G 0)).1 ![x] := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun t => ?_
        have ht : t = ![t 0] := by funext a; fin_cases a; rfl
        conv_lhs => rw [ht]
        rfl
      rw [heq, Fin.sum_univ_two]
      simp [basis0]
    rw [hsum, h00, mul_zero]
  have hinner_rhs : (ip 0).inner (basis0 G 0) (Δ0 (basis0 G 0)) =
      (ip 1).inner (δ0 (basis0 G 0)) (δ0 (basis0 G 0)) := by
    change (ip 0).inner (basis0 G 0) ((coboundaryAdjoint K ip 0) (δ0 (basis0 G 0))) = _
    rw [coboundaryAdjoint, ip_adjoint]
  have hval01 : (δ0 (basis0 G 0)).1 ![0, 1] = -1 := by
    change coboundaryRaw K 0 (basis0 G 0).1 ![0, 1] = -1
    unfold coboundaryRaw
    have hmem : Finset.image (![0, 1] : Fin 2 → Fin 2) Finset.univ ∈ K.simplicesOfDim 1 := by
      classical
      have himg : Finset.image (![0, 1] : Fin 2 → Fin 2) Finset.univ = ({0, 1} : Finset (Fin 2)) := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      rw [himg]
      simp only [SimplicialComplex.simplicesOfDim, K, cliqueComplex, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨⟨0, by simp⟩, ?_⟩, by decide⟩
      intro a _ b _ hab
      exact hab
    simp only [hmem, ite_true, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
      pow_one]
    have h1 : ((![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove) 0 = 1 := rfl
    have h2 : ((![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove) 0 = 0 := rfl
    simp [basis0, h1, h2]
  have hpos : (1 / 2 : ℝ) ≤ (ip 1).inner (δ0 (basis0 G 0)) (δ0 (basis0 G 0)) := by
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin 2,
      w (t 0) (t 1) * (δ0 (basis0 G 0)).1 t * (δ0 (basis0 G 0)).1 t
    have hnn : ∀ t ∈ (Finset.univ : Finset (Fin 2 → Fin 2)),
        0 ≤ w (t 0) (t 1) * (δ0 (basis0 G 0)).1 t * (δ0 (basis0 G 0)).1 t := by
      intro t _
      have hw := hw_nonneg (t 0) (t 1)
      have hsq : 0 ≤ (δ0 (basis0 G 0)).1 t * (δ0 (basis0 G 0)).1 t := mul_self_nonneg _
      nlinarith
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ (![0, 1] : Fin 2 → Fin 2))
    have hterm : w ((![0, 1] : Fin 2 → Fin 2) 0) ((![0, 1] : Fin 2 → Fin 2) 1) *
        (δ0 (basis0 G 0)).1 ![0, 1] * (δ0 (basis0 G 0)).1 ![0, 1] = 1 := by
      rw [hval01]
      norm_num [w]
    linarith
  linarith

-- ============================================================
-- Claim 6 (Theorem 5.1 (ii): residual R* and projections)
-- ============================================================

theorem helper_prove_claim_6 : Audit.A5082.claim_6 := by
  intro n G w hw_sym hw_nonneg hw_edge Ybar
  dsimp only
  let K := cliqueComplex G
  let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
  let δ0 := coboundary K 0
  let curl := coboundary K 1
  let curl_adj := coboundaryAdjoint K ip 1
  let div := divergence K ip
  let Δ0 := laplacian K ip 0
  let Δ1 := laplacian K ip 1
  refine ⟨exists_moorePenrose (ip 0) (ip 0) Δ0,
    exists_moorePenrose (ip 1) (ip 2) curl,
    exists_moorePenrose (ip 1) (ip 1) Δ1, ?_, ?_, ?_⟩
  · intro Δ0_dag hmp0
    let s_star := -(Δ0_dag (div Ybar))
    let R_star := Ybar - δ0 s_star
    have hΔ0_s : Δ0 s_star = coboundaryAdjoint K ip 0 Ybar := by
      have hs : s_star = Δ0_dag (coboundaryAdjoint K ip 0 Ybar) := by
        simp [s_star, div, divergence]
      rw [hs]
      have hmem : coboundaryAdjoint K ip 0 Ybar ∈ LinearMap.range Δ0 := by
        change coboundaryAdjoint K ip 0 Ybar ∈
          LinearMap.range ((InnerProd.adjoint (ip 0) (ip 1) δ0).comp δ0)
        rw [range_adjoint_comp_self]
        exact ⟨Ybar, rfl⟩
      rcases hmem with ⟨z, hz⟩
      rw [← hz]
      exact LinearMap.congr_fun hmp0.1 z
    have hdivR : div R_star = 0 := by
      change -(coboundaryAdjoint K ip 0 (Ybar - δ0 s_star)) = 0
      rw [map_sub]
      change -(coboundaryAdjoint K ip 0 Ybar - Δ0 s_star) = 0
      rw [hΔ0_s, sub_self, neg_zero]
    obtain ⟨h12, h13, h23, hspan, hker⟩ := helper_prove_claim_3 n K ip 1
    have hYmem : Ybar ∈ LinearMap.range δ0 ⊔ LinearMap.ker Δ1 ⊔ LinearMap.range curl_adj := by
      dsimp only [δ0, Δ1, curl_adj]
      change Ybar ∈ prevCoboundaryRange K 1 ⊔ LinearMap.ker (laplacian K ip 1) ⊔
        LinearMap.range (coboundaryAdjoint K ip 1)
      rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hYmem with ⟨u12, hu12, p_curl, hp_curl, hY1⟩
    rcases Submodule.mem_sup.mp hu12 with ⟨p_grad, hp_grad, p_harm, hp_harm, hY2⟩
    have hdecomp : Ybar = p_grad + p_harm + p_curl := by rw [← hY1, ← hY2]
    have hR_orth : IsOrthogonalProj (ip 1) (LinearMap.range δ0) Ybar (δ0 s_star) := by
      refine ⟨⟨s_star, rfl⟩, ?_⟩
      rintro _ ⟨g, rfl⟩
      rw [(ip 1).symm, ← ip_adjoint (ip 0) (ip 1) δ0]
      have : coboundaryAdjoint K ip 0 R_star = 0 := by
        have h' : -coboundaryAdjoint K ip 0 R_star = 0 := hdivR
        exact neg_eq_zero.mp h'
      change (ip 0).inner g (coboundaryAdjoint K ip 0 R_star) = 0
      rw [this, ip_zero_right]
    have hpgrad_orth : IsOrthogonalProj (ip 1) (LinearMap.range δ0) Ybar p_grad := by
      refine ⟨hp_grad, ?_⟩
      intro u hu
      have hdiff : Ybar - p_grad = p_harm + p_curl := by rw [hdecomp]; abel
      rw [hdiff, (ip 1).add_left, (ip 1).symm u p_harm, (ip 1).symm u p_curl,
        h12 u hu p_harm hp_harm, h13 u hu p_curl hp_curl, add_zero]
    have heq_grad : δ0 s_star = p_grad :=
      isOrthogonalProj_unique (ip 1) (LinearMap.range δ0) hR_orth hpgrad_orth
    refine ⟨hdivR, p_curl, p_harm, ?_, ?_, ?_, ?_⟩
    · refine ⟨hp_curl, ?_⟩
      intro w hw
      have hdiff : Ybar - p_curl = p_grad + p_harm := by rw [hdecomp]; abel
      rw [hdiff, (ip 1).add_left, h13 p_grad hp_grad w hw, h23 p_harm hp_harm w hw, add_zero]
    · refine ⟨hp_harm, ?_⟩
      intro v hv
      have hdiff : Ybar - p_harm = p_grad + p_curl := by rw [hdecomp]; abel
      rw [hdiff, (ip 1).add_left, h12 p_grad hp_grad v hv, (ip 1).symm v p_curl,
        h23 v hv p_curl hp_curl, add_zero]
    · change Ybar - δ0 s_star = p_curl + p_harm
      rw [heq_grad, hdecomp]; abel
    · rw [(ip 1).symm]; exact h23 p_harm hp_harm p_curl hp_curl
  · intro curl_dag hmp_curl X
    exact moorePenrose_comp_self_isOrthProj (ip 1) (ip 2) curl curl_dag hmp_curl X
  · intro Δ1_dag hmp_Δ1 X
    have hmp_proj := moorePenrose_comp_self_isOrthProj (ip 1) (ip 1) Δ1 Δ1_dag hmp_Δ1 X
    rw [range_adjoint_eq_orthComp_ker (ip 1) (ip 1) Δ1] at hmp_proj
    have hker_mem : X - Δ1_dag (Δ1 X) ∈ LinearMap.ker Δ1 := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 : Δ1 (Δ1_dag (Δ1 X)) = Δ1 X := LinearMap.congr_fun hmp_Δ1.1 X
      rw [h1, sub_self]
    refine ⟨hker_mem, ?_⟩
    intro v hv
    have hsub : X - (X - Δ1_dag (Δ1 X)) = Δ1_dag (Δ1 X) := by abel
    rw [hsub]
    exact hmp_proj.1 v hv

-- ============================================================
-- Claim 7 (Theorem 5.2: β_1(K_G^3) = 0 implies curl-free is gradient)
-- ============================================================

lemma image_fin3_eq {n : ℕ} (t : Fin 3 → Fin n) :
    Finset.image t Finset.univ = ({t 0, t 1, t 2} : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem prove_claim_7 : Audit.A5082.claim_7 := by
  intro n G
  dsimp only
  intro hβ X hcurl
  let K3 := cliqueComplex3 G
  have hXker : X ∈ LinearMap.ker (coboundary K3 1) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext t
    have ht : t = ![t 0, t 1, t 2] := by funext a; fin_cases a <;> rfl
    by_cases hmem : Finset.image t Finset.univ ∈ K3.simplicesOfDim 2
    · rw [ht]
      exact hcurl (t 0) (t 1) (t 2) ((image_fin3_eq t) ▸ hmem)
    · exact (coboundary K3 1 X).2.2 t hmem
  have hle : LinearMap.range (coboundary K3 0) ≤ LinearMap.ker (coboundary K3 1) := by
    rintro _ ⟨s, rfl⟩
    exact LinearMap.congr_fun (helper_prove_claim_1 n K3 0) s
  have hfin_le : Module.finrank ℝ (LinearMap.range (coboundary K3 0)) ≤
      Module.finrank ℝ (LinearMap.ker (coboundary K3 1)) := Submodule.finrank_mono hle
  have hβ' : Module.finrank ℝ (LinearMap.ker (coboundary K3 1)) -
      Module.finrank ℝ (LinearMap.range (coboundary K3 0)) = 0 := hβ
  have hfin_eq : Module.finrank ℝ (LinearMap.range (coboundary K3 0)) =
      Module.finrank ℝ (LinearMap.ker (coboundary K3 1)) := by omega
  have heq : LinearMap.range (coboundary K3 0) = LinearMap.ker (coboundary K3 1) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [← heq] at hXker
  rcases hXker with ⟨s, hs⟩
  exact ⟨s, hs.symm⟩

-- ============================================================
-- Claim 11 (Theorem 7.1: FALSE as printed due to K_2 omitting injectivity)
-- ============================================================

theorem helper_refute_claim_11 : ¬ Audit.A5082.claim_11 := by
  intro h
  let w_alpha : Fin 1 → Fin 3 → Fin 3 → ℝ := fun _ i j => if i = j then 0 else 1
  let Y_alpha : Fin 1 → Fin 3 → Fin 3 → ℝ :=
    fun _ i j => if i = j then 0 else if (i.1 + 1) % 3 = j.1 then 1 else -1
  have h1 : ∀ α i j, w_alpha α i j = w_alpha α j i := by
    intro α i j; fin_cases α; fin_cases i <;> fin_cases j <;> simp [w_alpha]
  have h2 : ∀ α i j, 0 ≤ w_alpha α i j := by
    intro α i j; fin_cases α; fin_cases i <;> fin_cases j <;> simp [w_alpha]
  have h3 : ∀ α i, w_alpha α i i = 0 := by
    intro α i; simp [w_alpha]
  have h4 : ∀ α i j, Y_alpha α i j = -Y_alpha α j i := by
    intro α i j; fin_cases α; fin_cases i <;> fin_cases j <;> simp [Y_alpha]
  have h5 : ∀ α i j, i ≠ j → Y_alpha α i j = 1 ∨ Y_alpha α i j = -1 := by
    intro α i j hij; fin_cases α; fin_cases i <;> fin_cases j <;> simp [Y_alpha] at hij ⊢
  obtain ⟨X1, X2, X3, F, _, _, _, _, _, hX3_min, hF_fas, _, _, _, h_iii_eq⟩ :=
    h 3 1 w_alpha Y_alpha h1 h2 h3 h4 h5
  let w : Fin 3 → Fin 3 → ℝ := fun i j => ∑ α : Fin 1, w_alpha α i j
  let Ybar : Fin 3 → Fin 3 → ℝ :=
    fun i j => if 0 < w i j then (∑ α : Fin 1, w_alpha α i j * Y_alpha α i j) / w i j else 0
  have hw_val : ∀ i j : Fin 3, w i j = if i = j then 0 else 1 := by
    intro i j; simp [w, w_alpha]
  have hYbar_val : ∀ i j : Fin 3, Ybar i j = Y_alpha 0 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Ybar, hw_val, w_alpha, Y_alpha]
  have hYbar_mem : Ybar ∈ transitiveRegionPrinted w := by
    refine ⟨?_, fun _ => 0, fun i j _ => by simp⟩
    intro i j; rw [hYbar_val, hYbar_val]; exact h4 0 i j
  have hobj_iii_le :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, w i j * |X3 i j - Ybar i j| ≤
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, w i j * |Ybar i j - Ybar i j| :=
    hX3_min Ybar hYbar_mem
  have hobj_iii_zero :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, w i j * |Ybar i j - Ybar i j| = 0 := by
    simp
  have hobj_iii_nonneg :
      0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, w i j * |X3 i j - Ybar i j| := by
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    apply mul_nonneg
    · rw [hw_val]; split_ifs <;> norm_num
    · exact abs_nonneg _
  have hfas_nn : ∀ e ∈ F, 0 ≤ w e.1 e.2 * Ybar e.1 e.2 := by
    intro e he
    have hpos : 0 < Ybar e.1 e.2 := hF_fas.1 e he
    have hw_nn : 0 ≤ w e.1 e.2 := by rw [hw_val]; split_ifs <;> norm_num
    nlinarith
  have h01 : 0 < Ybar (0 : Fin 3) 1 := by rw [hYbar_val]; norm_num [Y_alpha]
  have h12 : 0 < Ybar (1 : Fin 3) 2 := by rw [hYbar_val]; norm_num [Y_alpha]
  have h20 : 0 < Ybar (2 : Fin 3) 0 := by rw [hYbar_val]; norm_num [Y_alpha]
  rcases hF_fas.2 with ⟨σ, hσ⟩
  have hmem_one : ((0 : Fin 3), (1 : Fin 3)) ∈ F ∨ ((1 : Fin 3), (2 : Fin 3)) ∈ F ∨
      ((2 : Fin 3), (0 : Fin 3)) ∈ F := by
    by_contra hnone
    push_neg at hnone
    have c1 := hσ 0 1 h01 hnone.1
    have c2 := hσ 1 2 h12 hnone.2.1
    have c3 := hσ 2 0 h20 hnone.2.2
    exact lt_irrefl (σ 0) (lt_trans (lt_trans c1 c2) c3)
  have hfas_ge : (1 : ℝ) ≤ ∑ e ∈ F, w e.1 e.2 * Ybar e.1 e.2 := by
    rcases hmem_one with hmem | hmem | hmem
    · have hle := Finset.single_le_sum hfas_nn hmem
      have hv : w (0 : Fin 3) 1 * Ybar 0 1 = 1 := by rw [hw_val, hYbar_val]; norm_num [Y_alpha]
      linarith
    · have hle := Finset.single_le_sum hfas_nn hmem
      have hv : w (1 : Fin 3) 2 * Ybar 1 2 = 1 := by rw [hw_val, hYbar_val]; norm_num [Y_alpha]
      linarith
    · have hle := Finset.single_le_sum hfas_nn hmem
      have hv : w (2 : Fin 3) 0 * Ybar 2 0 = 1 := by rw [hw_val, hYbar_val]; norm_num [Y_alpha]
      linarith
  linarith

-- ============================================================
-- Claim 12 (Theorem 7.2: FALSE as printed for n = 5, m = 13)
-- ============================================================

def mkPerm5 (f g : Fin 5 → Fin 5) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, hgf, hfg⟩

def ceP0 : Equiv.Perm (Fin 5) := 1
def ceP1 : Equiv.Perm (Fin 5) := mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3] (by decide) (by decide)
def ceP2 : Equiv.Perm (Fin 5) := mkPerm5 ![3, 4, 0, 1, 2] ![2, 3, 4, 0, 1] (by decide) (by decide)
def ceP3 : Equiv.Perm (Fin 5) := mkPerm5 ![2, 3, 0, 4, 1] ![2, 4, 0, 1, 3] (by decide) (by decide)
def ceP4 : Equiv.Perm (Fin 5) := mkPerm5 ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4] (by decide) (by decide)
def ceP5 : Equiv.Perm (Fin 5) := mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
def ceSigmaB : Equiv.Perm (Fin 5) := mkPerm5 ![1, 4, 0, 2, 3] ![2, 0, 3, 4, 1] (by decide) (by decide)

def ceProfile : Fin 13 → Equiv.Perm (Fin 5) :=
  ![ceP0, ceP0, ceP0, ceP1, ceP1, ceP2, ceP2, ceP2, ceP2, ceP2, ceP3, ceP4, ceP5]

def permSignInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then 0 else if σ i < σ j then -1 else 1

lemma permRanking_eq_int {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permRanking σ i j = (permSignInt σ i j : ℝ) := by
  unfold permRanking permSignInt binarySign
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    by_cases hlt : σ i < σ j
    · have hlt' : ¬ (0 ≤ ((σ i : ℝ) - (σ j : ℝ))) := by
        have : (σ i : ℝ) < (σ j : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      simp [hlt, hlt']
    · have hge : (σ j : ℕ) ≤ (σ i : ℕ) := le_of_not_gt hlt
      have hge' : 0 ≤ ((σ i : ℝ) - (σ j : ℝ)) := by
        have : (σ j : ℝ) ≤ (σ i : ℝ) := Nat.cast_le.mpr hge
        linarith
      simp [hlt, hge']

lemma kemenyDist_eq_invCount {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kemenyDist σ τ = ∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (1 : ℝ) else 0 := by
  unfold kemenyDist
  have hpoint : ∀ i j : Fin n,
      |permRanking σ i j - permRanking τ i j| =
        (if σ i < σ j ∧ τ j < τ i then (2 : ℝ) else 0) +
        (if σ j < σ i ∧ τ i < τ j then (2 : ℝ) else 0) := by
    intro i j
    rw [permRanking_eq_int, permRanking_eq_int]
    unfold permSignInt
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      have hneσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      have hneτ : τ i ≠ τ j := fun h => hij (τ.injective h)
      rcases lt_or_gt_of_ne hneσ with hσ | hσ <;> rcases lt_or_gt_of_ne hneτ with hτ | hτ
      · simp [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ]
      · simp only [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ, ite_true, ite_false, and_self,
          and_false, add_zero]
        norm_num
      · simp only [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ, ite_true, ite_false, and_self,
          and_false, zero_add]
        norm_num
      · simp [hσ, hτ, not_lt_of_gt hσ, not_lt_of_gt hτ]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, |permRanking σ i j - permRanking τ i j| =
      4 * ∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (1 : ℝ) else 0 := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if σ j < σ i ∧ τ i < τ j then (2 : ℝ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if σ i < σ j ∧ τ j < τ i then (2 : ℝ) else 0) := by
      rw [Finset.sum_comm]
    rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring

def ceInvMat : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 6, 6, 7],
    ![13, 0, 6, 6, 7],
    ![7, 7, 0, 1, 3],
    ![7, 7, 12, 0, 4],
    ![6, 6, 10, 9, 0]]

def ceInvCount (i j : Fin 5) : ℕ :=
  ∑ α : Fin 13, if ceProfile α j < ceProfile α i then 1 else 0

lemma ceInvCount_eq : ∀ i j : Fin 5, ceInvCount i j = ceInvMat i j := by decide

def ceBordaInt (i : Fin 5) : ℤ :=
  -∑ α : Fin 13, ∑ k : Fin 5, permSignInt (ceProfile α) i k

lemma ceBorda_order : ∀ i j : Fin 5, ceSigmaB i < ceSigmaB j ↔ ceBordaInt j < ceBordaInt i := by
  decide

def ceKemenyScore5 (a b c d e : Fin 5) : ℕ :=
  let f : Fin 5 → Fin 5 := ![a, b, c, d, e]
  ∑ i : Fin 5, ∑ j : Fin 5, if f i < f j then ceInvMat i j else 0

lemma ceKemeny_unique_nat :
    ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e →
      ¬ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4) →
      46 < ceKemenyScore5 a b c d e := by
  decide

lemma ceKemeny_val_one : ceKemenyScore5 0 1 2 3 4 = 46 := by decide

theorem helper_refute_claim_12 : ¬ Audit.A5082.claim_12 := by
  intro h
  have h1 := h.1 5 13 (by omega) (by omega) ceProfile 1 ceSigmaB
  have hkem : ∀ σ : Equiv.Perm (Fin 5), σ ≠ 1 → kemenyObj ceProfile 1 < kemenyObj ceProfile σ := by
    have hobj : ∀ σ : Equiv.Perm (Fin 5),
        kemenyObj ceProfile σ = (ceKemenyScore5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) : ℝ) := by
      intro σ
      unfold kemenyObj ceKemenyScore5
      simp_rw [kemenyDist_eq_invCount]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin 5,
          (∑ α : Fin 13, ∑ j : Fin 5, if σ i < σ j ∧ ceProfile α j < ceProfile α i then (1 : ℝ) else 0) =
          ∑ j : Fin 5, if σ i < σ j then (ceInvMat i j : ℝ) else 0 := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : σ i < σ j
        · simp only [hlt, true_and, ite_true, ← ceInvCount_eq i j, ceInvCount, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        · simp [hlt]
      simp_rw [hinner]
      have hf : (![σ 0, σ 1, σ 2, σ 3, σ 4] : Fin 5 → Fin 5) = fun x => σ x := by
        funext x; fin_cases x <;> rfl
      rw [hf]
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    intro σ hne
    rw [hobj 1, hobj σ]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [ceKemeny_val_one]
    exact Nat.cast_lt.mpr (ceKemeny_unique_nat (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (fun e => by have := σ.injective e; contradiction)
      (by
        rintro ⟨h0, h1, h2, h3, h4⟩
        apply hne
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3, h4]))
  have hbor : ∀ i j : Fin 5, ceSigmaB i < ceSigmaB j ↔ bordaScore ceProfile j < bordaScore ceProfile i := by
    intro i j
    have hb : ∀ x : Fin 5, bordaScore ceProfile x = (ceBordaInt x : ℝ) := by
      intro x
      unfold bordaScore ceBordaInt
      simp_rw [permRanking_eq_int]
      push_cast
      rfl
    rw [hb i, hb j, Int.cast_lt]
    exact ceBorda_order i j
  have hres := (h1 hkem hbor).2
  have hbwin : ceSigmaB.symm ⟨0, by omega⟩ = (2 : Fin 5) := rfl
  have hblose : ceSigmaB.symm ⟨5 - 1, by omega⟩ = (1 : Fin 5) := rfl
  rw [hbwin, hblose] at hres
  simp only [Equiv.Perm.coe_one, id_eq] at hres
  exact absurd hres (by decide)

-- ============================================================
-- Claims 9 and 10 (Propositions 6.1 and 6.2: Hahn-Banach strong LP duality)
-- ============================================================

lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases (by omega : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1) with h0 | h0
  · have h0' : σ 0 = 0 := Fin.ext h0
    left
    ext x
    fin_cases x
    · exact congrArg Fin.val h0'
    · rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1) with h1 | h1
      · exfalso
        have h1' : σ 1 = 0 := Fin.ext h1
        have := σ.injective (h0'.trans h1'.symm)
        exact absurd this (by decide)
      · exact h1
  · have h0' : σ 0 = 1 := Fin.ext h0
    right
    ext x
    fin_cases x
    · exact congrArg Fin.val h0'
    · rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1) with h1 | h1
      · exact h1
      · exfalso
        have h1' : σ 1 = 1 := Fin.ext h1
        have := σ.injective (h0'.trans h1'.symm)
        exact absurd this (by decide)

lemma cochain1_antisymm {n : ℕ} {K : SimplicialComplex n} (X : Cochain K 1) (i j : Fin n) :
    X.1 ![j, i] = -X.1 ![i, j] := by
  have hcomp : (![i, j] : Fin 2 → Fin n) ∘ Equiv.swap (0 : Fin 2) 1 = ![j, i] := by
    funext a; fin_cases a <;> rfl
  have h := X.2.1 ![i, j] (Equiv.swap (0 : Fin 2) 1)
  rw [hcomp, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
  simpa using h

lemma cochain1_diag {n : ℕ} {K : SimplicialComplex n} (X : Cochain K 1) (i : Fin n) :
    X.1 ![i, i] = 0 := by
  have h := cochain1_antisymm X i i
  linarith

noncomputable def edgeBasis {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) (hij : G.Adj i j) :
    Cochain (cliqueComplex G) 1 :=
  ⟨fun t => if t 0 = i ∧ t 1 = j then 1 else if t 0 = j ∧ t 1 = i then -1 else 0, by
    have hne : i ≠ j := G.ne_of_adj hij
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · rcases perm_fin2_cases σ with rfl | rfl
      · simp only [Equiv.Perm.coe_one, Function.comp_id, map_one, Units.val_one, Int.cast_one, one_mul]
        rfl
      · rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        by_cases h1 : t 1 = i ∧ t 0 = j
        · simp [h1.1, h1.2, hne, Ne.symm hne]
        · by_cases h2 : t 1 = j ∧ t 0 = i
          · simp [h2.1, h2.2, hne, Ne.symm hne]
          · have h3 : ¬ (t 0 = i ∧ t 1 = j) := fun h => h2 ⟨h.2, h.1⟩
            have h4 : ¬ (t 0 = j ∧ t 1 = i) := fun h => h1 ⟨h.2, h.1⟩
            simp [h1, h2, h3, h4]
    · have hij_mem : ({i, j} : Finset (Fin n)) ∈ (cliqueComplex G).simplicesOfDim 1 := by
        classical
        simp only [SimplicialComplex.simplicesOfDim, cliqueComplex, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨⟨i, by simp⟩, ?_⟩, Finset.card_pair hne⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hij
        · exact hij.symm
        · exact absurd rfl hab
      have himg : Finset.image t Finset.univ = ({t 0, t 1} : Finset (Fin n)) := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      by_cases h1 : t 0 = i ∧ t 1 = j
      · exfalso; apply ht; rw [himg, h1.1, h1.2]; exact hij_mem
      · by_cases h2 : t 0 = j ∧ t 1 = i
        · exfalso; apply ht; rw [himg, h2.1, h2.2, Finset.pair_comm]; exact hij_mem
        · simp [h1, h2]⟩

noncomputable def weightedL1Cochain {n : ℕ} {K : SimplicialComplex n}
    (a : Fin n → Fin n → ℝ) (Z : Cochain K 1) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * |Z.1 ![i, j]|

lemma weightedL1Cochain_nonneg {n : ℕ} {K : SimplicialComplex n}
    (a : Fin n → Fin n → ℝ) (ha_nn : ∀ i j, 0 ≤ a i j) (Z : Cochain K 1) :
    0 ≤ weightedL1Cochain a Z := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha_nn i j) (abs_nonneg _)

lemma weightedL1Cochain_neg {n : ℕ} {K : SimplicialComplex n}
    (a : Fin n → Fin n → ℝ) (Z : Cochain K 1) :
    weightedL1Cochain a (-Z) = weightedL1Cochain a Z := by
  unfold weightedL1Cochain
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change a i j * |-Z.1 ![i, j]| = a i j * |Z.1 ![i, j]|
  rw [abs_neg]

lemma weightedL1Cochain_add {n : ℕ} {K : SimplicialComplex n}
    (a : Fin n → Fin n → ℝ) (ha_nn : ∀ i j, 0 ≤ a i j) (Z1 Z2 : Cochain K 1) :
    weightedL1Cochain a (Z1 + Z2) ≤ weightedL1Cochain a Z1 + weightedL1Cochain a Z2 := by
  unfold weightedL1Cochain
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change a i j * |Z1.1 ![i, j] + Z2.1 ![i, j]| ≤ a i j * |Z1.1 ![i, j]| + a i j * |Z2.1 ![i, j]|
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (ha_nn i j)

lemma weightedL1Cochain_smul {n : ℕ} {K : SimplicialComplex n}
    (a : Fin n → Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (Z : Cochain K 1) :
    weightedL1Cochain a (c • Z) = c * weightedL1Cochain a Z := by
  unfold weightedL1Cochain
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a i j * |c * Z.1 ![i, j]| = c * (a i j * |Z.1 ![i, j]|)
  rw [abs_mul, abs_of_nonneg hc]
  ring

lemma weightedL1Cochain_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → ℝ) (ha_nn : ∀ i j, 0 ≤ a i j)
    (ha_pos : ∀ i j, G.Adj i j → 0 < a i j)
    (Z : Cochain (cliqueComplex G) 1) (hZ : weightedL1Cochain a Z = 0) : Z = 0 := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, a i j * |Z.1 ![i, j]| = 0 := by
    unfold weightedL1Cochain at hZ
    linarith
  have hall : ∀ i j : Fin n, a i j * |Z.1 ![i, j]| = 0 := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (ha_nn x y) (abs_nonneg _))).mp hsum i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg (ha_nn i y) (abs_nonneg _))).mp hi j (Finset.mem_univ j)
  apply Subtype.ext
  funext t
  by_cases hmem : Finset.image t Finset.univ ∈ (cliqueComplex G).simplicesOfDim 1
  · have himg : Finset.image t Finset.univ = ({t 0, t 1} : Finset (Fin n)) := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    have ht : t = ![t 0, t 1] := by funext x; fin_cases x <;> rfl
    have hadj : G.Adj (t 0) (t 1) := by
      classical
      rw [himg] at hmem
      simp only [SimplicialComplex.simplicesOfDim, cliqueComplex, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      have hne : t 0 ≠ t 1 := by
        intro h
        rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hmem
        omega
      exact hmem.1.2 (by simp) (by simp) hne
    have h0 := hall (t 0) (t 1)
    have hpos := ha_pos (t 0) (t 1) hadj
    have habs : |Z.1 ![t 0, t 1]| = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos)
    rw [ht]
    exact abs_eq_zero.mp habs
  · exact Z.2.2 t hmem

lemma sum_fin2_eq_double {n : ℕ} (f : (Fin 2 → Fin n) → ℝ) :
    ∑ t : Fin 2 → Fin n, f t = ∑ i : Fin n, ∑ j : Fin n, f ![i, j] := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    ⟨fun t => (t 0, t 1), fun p => ![p.1, p.2],
     fun t => by funext a; fin_cases a <;> rfl, fun _ => rfl⟩
  trans (∑ p : Fin n × Fin n, f ![p.1, p.2])
  · refine Fintype.sum_equiv e _ _ fun t => ?_
    have ht : t = ![t 0, t 1] := by funext a; fin_cases a <;> rfl
    conv_lhs => rw [ht]
    rfl
  · exact Fintype.sum_prod_type (fun p : Fin n × Fin n => f ![p.1, p.2])

lemma inner_edgeBasis {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_sym : ∀ i j, w i j = w j i)
    (hw_pos : ∀ i j, ({i, j} : Finset (Fin n)) ∈ (cliqueComplex G).simplicesOfDim 1 → 0 < w i j)
    (i j : Fin n) (hij : G.Adj i j) (X : Cochain (cliqueComplex G) 1) :
    (weightedInnerProd1 (cliqueComplex G) w hw_pos).inner (edgeBasis G i j hij) X =
      w i j * X.1 ![i, j] := by
  have hne : i ≠ j := G.ne_of_adj hij
  change (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n,
      w (t 0) (t 1) * (edgeBasis G i j hij).1 t * X.1 t = w i j * X.1 ![i, j]
  rw [sum_fin2_eq_double]
  have hdouble :
      ∑ a : Fin n, ∑ b : Fin n,
        w ((![a, b] : Fin 2 → Fin n) 0) ((![a, b] : Fin 2 → Fin n) 1) *
          (edgeBasis G i j hij).1 ![a, b] * X.1 ![a, b] =
      w i j * X.1 ![i, j] - w j i * X.1 ![j, i] := by
    have hterm : ∀ a b : Fin n,
        w a b * (edgeBasis G i j hij).1 ![a, b] * X.1 ![a, b] =
          (if a = i ∧ b = j then w i j * X.1 ![i, j] else 0) +
          (if a = j ∧ b = i then -(w j i * X.1 ![j, i]) else 0) := by
      intro a b
      change w a b * (if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0) * X.1 ![a, b] = _
      by_cases h1 : a = i ∧ b = j
      · rw [h1.1, h1.2]
        have h2 : ¬ (i = j ∧ j = i) := fun h => hne h.1
        simp [h2]
      · by_cases h2 : a = j ∧ b = i
        · rw [h2.1, h2.2]
          have h1' : ¬ (j = i ∧ i = j) := fun h => hne h.2
          simp [h1']
        · simp [h1, h2]
    have hstep : ∀ a : Fin n,
        ∑ b : Fin n, w ((![a, b] : Fin 2 → Fin n) 0) ((![a, b] : Fin 2 → Fin n) 1) *
          (edgeBasis G i j hij).1 ![a, b] * X.1 ![a, b] =
        (if a = i then w i j * X.1 ![i, j] else 0) +
        (if a = j then -(w j i * X.1 ![j, i]) else 0) := by
      intro a
      calc ∑ b : Fin n, w a b * (edgeBasis G i j hij).1 ![a, b] * X.1 ![a, b]
          = ∑ b : Fin n, ((if a = i ∧ b = j then w i j * X.1 ![i, j] else 0) +
              (if a = j ∧ b = i then -(w j i * X.1 ![j, i]) else 0)) :=
            Finset.sum_congr rfl fun b _ => hterm a b
        _ = (∑ b : Fin n, if a = i ∧ b = j then w i j * X.1 ![i, j] else 0) +
            (∑ b : Fin n, if a = j ∧ b = i then -(w j i * X.1 ![j, i]) else 0) :=
            Finset.sum_add_distrib
        _ = (if a = i then w i j * X.1 ![i, j] else 0) +
            (if a = j then -(w j i * X.1 ![j, i]) else 0) := by
            congr 1
            · by_cases ha : a = i <;> simp [ha]
            · by_cases ha : a = j <;> simp [ha]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    simp [sub_eq_add_neg]
  rw [hdouble, hw_sym j i, cochain1_antisymm X i j]
  ring

lemma weightedL1_edgeBasis {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → ℝ) (ha_sym : ∀ i j, a i j = a j i)
    (i j : Fin n) (hij : G.Adj i j) :
    weightedL1Cochain a (edgeBasis G i j hij) = a i j := by
  have hne : i ≠ j := G.ne_of_adj hij
  unfold weightedL1Cochain
  have hstep : ∀ x : Fin n,
      ∑ y : Fin n, a x y * |(edgeBasis G i j hij).1 ![x, y]| =
        (if x = i then a i j else 0) + (if x = j then a j i else 0) := by
    intro x
    have hterm : ∀ y : Fin n,
        a x y * |(edgeBasis G i j hij).1 ![x, y]| =
          (if x = i ∧ y = j then a i j else 0) + (if x = j ∧ y = i then a j i else 0) := by
      intro y
      change a x y * |if x = i ∧ y = j then (1 : ℝ) else if x = j ∧ y = i then -1 else 0| = _
      by_cases h1 : x = i ∧ y = j
      · rw [h1.1, h1.2]
        have h2 : ¬ (i = j ∧ j = i) := fun h => hne h.1
        simp [h2]
      · by_cases h2 : x = j ∧ y = i
        · rw [h2.1, h2.2]
          have h1' : ¬ (j = i ∧ i = j) := fun h => hne h.2
          simp [h1']
        · simp [h1, h2]
    calc ∑ y : Fin n, a x y * |(edgeBasis G i j hij).1 ![x, y]|
        = ∑ y : Fin n, ((if x = i ∧ y = j then a i j else 0) + (if x = j ∧ y = i then a j i else 0)) :=
          Finset.sum_congr rfl fun y _ => hterm y
      _ = (∑ y : Fin n, if x = i ∧ y = j then a i j else 0) +
          (∑ y : Fin n, if x = j ∧ y = i then a j i else 0) := Finset.sum_add_distrib
      _ = (if x = i then a i j else 0) + (if x = j then a j i else 0) := by
          congr 1
          · by_cases hx : x = i <;> simp [hx]
          · by_cases hx : x = j <;> simp [hx]
  simp_rw [hstep]
  rw [Finset.sum_add_distrib]
  simp [ha_sym j i]
  ring

lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma exists_min_weightedL1 {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → ℝ) (ha_nn : ∀ i j, 0 ≤ a i j)
    (ha_pos : ∀ i j, G.Adj i j → 0 < a i j)
    (U : Submodule ℝ (Cochain (cliqueComplex G) 1))
    (Y : Cochain (cliqueComplex G) 1) :
    ∃ u_opt ∈ U, ∀ u ∈ U, weightedL1Cochain a (u_opt - Y) ≤ weightedL1Cochain a (u - Y) := by
  have : Module.Free ℝ U := Module.Free.of_divisionRing ℝ U
  let d := Module.finrank ℝ U
  let b := Module.finBasis ℝ U
  let e : U ≃ₗ[ℝ] (Fin d → ℝ) := b.equivFun
  by_cases hd : d = 0
  · refine ⟨0, U.zero_mem, fun u hu => ?_⟩
    have h0 : e ⟨u, hu⟩ = 0 := by funext k; exact Fin.elim0 (hd ▸ k)
    have hu0 : (⟨u, hu⟩ : U) = 0 := e.injective (by rw [h0, LinearEquiv.map_zero])
    have hu' : u = 0 := congrArg Subtype.val hu0
    rw [hu']
  · have hne_fin : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let nrm : (Fin d → ℝ) → ℝ := fun v => weightedL1Cochain a (e.symm v).1
    let g : (Fin d → ℝ) → ℝ := fun v => weightedL1Cochain a ((e.symm v).1 - Y)
    have hcoord_cont : ∀ i j : Fin n, Continuous (fun v : Fin d → ℝ => (e.symm v).1.1 ![i, j]) := by
      intro i j
      have hlin : ∀ v : Fin d → ℝ, (e.symm v).1.1 ![i, j] = ∑ k : Fin d, v k * (b k).1.1 ![i, j] := by
        intro v
        have hrepr : e.symm v = ∑ k : Fin d, v k • b k := by
          apply e.injective
          change e.toLinearMap (e.symm v) = e.toLinearMap (∑ k : Fin d, v k • b k)
          rw [map_sum e.toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          funext r
          simp only [Finset.sum_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_smul,
            Pi.smul_apply, smul_eq_mul, e, Module.Basis.equivFun_self]
          simp
        rw [hrepr]
        have hval : (∑ k : Fin d, v k • b k : U).1 = ∑ k : Fin d, v k • (b k).1 := by
          exact map_sum U.subtype _ _
        rw [hval]
        have hval2 : (∑ k : Fin d, v k • (b k).1 : Cochain (cliqueComplex G) 1).1 =
            ∑ k : Fin d, v k • (b k).1.1 := by
          exact map_sum (Cochain (cliqueComplex G) 1).subtype _ _
        rw [hval2]
        simp [Finset.sum_apply, smul_eq_mul]
      simp_rw [hlin]
      exact continuous_sum_finset Finset.univ _ fun k _ => (continuous_apply k).mul continuous_const
    have hnrm_cont : Continuous nrm := by
      unfold nrm weightedL1Cochain
      exact continuous_const.mul (continuous_sum_finset Finset.univ _ fun i _ =>
        continuous_sum_finset Finset.univ _ fun j _ => continuous_const.mul (hcoord_cont i j).abs)
    have hg_cont : Continuous g := by
      unfold g weightedL1Cochain
      exact continuous_const.mul (continuous_sum_finset Finset.univ _ fun i _ =>
        continuous_sum_finset Finset.univ _ fun j _ => continuous_const.mul
          ((hcoord_cont i j).sub continuous_const).abs)
    have hS_ne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
      refine ⟨Function.const (Fin d) (1 : ℝ), ?_⟩
      simp
    have hS_comp : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨v_s, hv_s_mem, hv_s_min⟩ := hS_comp.exists_isMinOn hS_ne hnrm_cont.continuousOn
    have hv_s_ne : v_s ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, h0, dist_self] at hv_s_mem
      norm_num at hv_s_mem
    have hc_pos : 0 < nrm v_s := by
      refine lt_of_le_of_ne (weightedL1Cochain_nonneg a ha_nn _) ?_
      intro h0
      have hz := weightedL1Cochain_eq_zero G a ha_nn ha_pos _ h0.symm
      have he0 : e.symm v_s = 0 := Subtype.ext hz
      exact hv_s_ne (e.symm.injective (by rw [he0, map_zero]))
    set c := nrm v_s
    have hcoerc : ∀ v : Fin d → ℝ, c * ‖v‖ ≤ nrm v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        have : nrm 0 = 0 := by
          unfold nrm weightedL1Cochain
          simp
        rw [norm_zero, mul_zero, this]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hle : c ≤ nrm (‖v‖⁻¹ • v) := hv_s_min hunit
        have hsmul : nrm (‖v‖⁻¹ • v) = ‖v‖⁻¹ * nrm v := by
          unfold nrm
          rw [map_smul]
          exact weightedL1Cochain_smul a (inv_nonneg.mpr (le_of_lt hnorm_pos)) (e.symm v).1
        rw [hsmul] at hle
        have hle := mul_le_mul_of_nonneg_right hle (le_of_lt hnorm_pos)
        have heq : ‖v‖⁻¹ * nrm v * ‖v‖ = nrm v := by field_simp [ne_of_gt hnorm_pos]
        linarith
    set R := (2 * weightedL1Cochain a Y + 1) / c
    have hR_nn : 0 ≤ R := by
      apply div_nonneg
      · linarith [weightedL1Cochain_nonneg a ha_nn Y]
      · exact le_of_lt hc_pos
    have hB_ne : (Metric.closedBall (0 : Fin d → ℝ) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR_nn⟩
    have hB_comp : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
    obtain ⟨v_opt, hv_opt_mem, hv_opt_min⟩ := hB_comp.exists_isMinOn hB_ne hg_cont.continuousOn
    refine ⟨(e.symm v_opt).1, (e.symm v_opt).2, fun u hu => ?_⟩
    let v := e ⟨u, hu⟩
    have huv : (e.symm v).1 = u := congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)
    rw [← huv]
    change g v_opt ≤ g v
    by_cases hvB : v ∈ Metric.closedBall (0 : Fin d → ℝ) R
    · exact hv_opt_min hvB
    · have hgt : R < ‖v‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hvB
        exact lt_of_not_ge hvB
      have hmul : 2 * weightedL1Cochain a Y + 1 < c * ‖v‖ := by
        have := mul_lt_mul_of_pos_left hgt hc_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
      have htri : nrm v ≤ g v + weightedL1Cochain a Y := by
        have hdecomp : (e.symm v).1 = ((e.symm v).1 - Y) + Y := by abel
        calc nrm v = weightedL1Cochain a (((e.symm v).1 - Y) + Y) := by rw [← hdecomp]
          _ ≤ g v + weightedL1Cochain a Y := weightedL1Cochain_add a ha_nn _ _
      have hg0 : g 0 = weightedL1Cochain a Y := by
        unfold g
        rw [map_zero]
        change weightedL1Cochain a (0 - Y) = weightedL1Cochain a Y
        rw [zero_sub, weightedL1Cochain_neg]
      have hopt0 : g v_opt ≤ g 0 := hv_opt_min (Metric.mem_closedBall_self hR_nn)
      linarith [hcoerc v]

lemma strong_l1_duality {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_sym : ∀ i j, w i j = w j i)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_edge : ∀ i j, 0 < w i j ↔ G.Adj i j)
    (a : Fin n → Fin n → ℝ) (ha_sym : ∀ i j, a i j = a j i)
    (ha_nn : ∀ i j, 0 ≤ a i j) (ha_pos : ∀ i j, G.Adj i j → 0 < a i j)
    (U : Submodule ℝ (Cochain (cliqueComplex G) 1))
    (Y : Cochain (cliqueComplex G) 1) :
    let K := cliqueComplex G
    let ip1 := weightedInnerProd1 K w (by
      intro i j hmem
      classical
      simp only [SimplicialComplex.simplicesOfDim, K, cliqueComplex, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      have hne : i ≠ j := by intro h; subst h; simp at hmem
      exact (hw_edge i j).mpr (hmem.1.2 (by simp) (by simp) hne))
    ∃ u_opt ∈ U, ∃ X_opt : Cochain K 1,
      (∀ i j : Fin n, G.Adj i j → w i j * |X_opt.1 ![i, j]| ≤ a i j) ∧
      X_opt ∈ orthComp ip1 U ∧
      (∀ u ∈ U, weightedL1Cochain a (u_opt - Y) ≤ weightedL1Cochain a (u - Y)) ∧
      (∀ X : Cochain K 1,
        (∀ i j : Fin n, G.Adj i j → w i j * |X.1 ![i, j]| ≤ a i j) →
        X ∈ orthComp ip1 U →
        ip1.inner X Y ≤ ip1.inner X_opt Y) ∧
      weightedL1Cochain a (u_opt - Y) = ip1.inner X_opt Y := by
  intro K ip1
  obtain ⟨u_opt, hu_opt, hu_min⟩ := exists_min_weightedL1 G a ha_nn ha_pos U Y
  have hweak : ∀ X : Cochain K 1,
      (∀ i j : Fin n, G.Adj i j → w i j * |X.1 ![i, j]| ≤ a i j) →
      X ∈ orthComp ip1 U →
      ip1.inner X Y ≤ weightedL1Cochain a (u_opt - Y) := by
    intro X hX_bd hX_orth
    have hshift : ip1.inner X Y = ip1.inner X (Y - u_opt) := by
      rw [ip_sub_right, hX_orth u_opt hu_opt, sub_zero]
    rw [hshift]
    change (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n, w (t 0) (t 1) * X.1 t * (Y - u_opt).1 t ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * |(u_opt - Y).1 ![i, j]|
    rw [sum_fin2_eq_double]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    change w i j * X.1 ![i, j] * (Y - u_opt).1 ![i, j] ≤ a i j * |(u_opt - Y).1 ![i, j]|
    have habs_eq : |(Y - u_opt).1 ![i, j]| = |(u_opt - Y).1 ![i, j]| := by
      have : (Y - u_opt).1 ![i, j] = -((u_opt - Y).1 ![i, j]) := by
        change Y.1 ![i, j] - u_opt.1 ![i, j] = -(u_opt.1 ![i, j] - Y.1 ![i, j]); ring
      rw [this, abs_neg]
    by_cases hadj : G.Adj i j
    · have h1 : w i j * X.1 ![i, j] * (Y - u_opt).1 ![i, j] ≤
          |w i j * X.1 ![i, j] * (Y - u_opt).1 ![i, j]| := le_abs_self _
      have h2 : |w i j * X.1 ![i, j] * (Y - u_opt).1 ![i, j]| =
          (w i j * |X.1 ![i, j]|) * |(u_opt - Y).1 ![i, j]| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn i j), habs_eq]
      have h3 : (w i j * |X.1 ![i, j]|) * |(u_opt - Y).1 ![i, j]| ≤
          a i j * |(u_opt - Y).1 ![i, j]| :=
        mul_le_mul_of_nonneg_right (hX_bd i j hadj) (abs_nonneg _)
      linarith
    · have hw0 : w i j = 0 := le_antisymm (not_lt.mp (fun h => hadj ((hw_edge i j).mp h))) (hw_nn i j)
      rw [hw0, zero_mul, zero_mul]
      exact mul_nonneg (ha_nn i j) (abs_nonneg _)
  set d := weightedL1Cochain a (u_opt - Y)
  by_cases hd : d = 0
  · refine ⟨u_opt, hu_opt, 0, ?_, ?_, hu_min, ?_, ?_⟩
    · intro i j hadj; simp [le_of_lt (ha_pos i j hadj)]
    · intro u _; exact ip_zero_left ip1 u
    · intro X hXb hXo
      rw [ip_zero_left]
      exact le_trans (hweak X hXb hXo) (le_of_eq hd)
    · change d = ip1.inner 0 Y
      rw [hd, ip_zero_left]
  · have hd_pos : 0 < d := lt_of_le_of_ne (weightedL1Cochain_nonneg a ha_nn _) (Ne.symm hd)
    have hY_not_mem : Y ∉ U := by
      intro hY
      have hle := hu_min Y hY
      have h0 : weightedL1Cochain a (Y - Y) = 0 := by
        rw [sub_self]; unfold weightedL1Cochain; simp
      linarith
    let W := U ⊔ Submodule.span ℝ ({Y} : Set (Cochain K 1))
    let φ : U × ℝ →ₗ[ℝ] W :=
      { toFun := fun p => ⟨p.1.1 + p.2 • Y, Submodule.mem_sup.mpr
          ⟨p.1.1, p.1.2, p.2 • Y, Submodule.smul_mem _ p.2 (Submodule.subset_span rfl), rfl⟩⟩
        map_add' := fun p q => by
          apply Subtype.ext
          change (p.1.1 + q.1.1) + (p.2 + q.2) • Y = (p.1.1 + p.2 • Y) + (q.1.1 + q.2 • Y)
          rw [add_smul]; abel
        map_smul' := fun c p => by
          apply Subtype.ext; change c • p.1.1 + (c * p.2) • Y = c • (p.1.1 + p.2 • Y)
          rw [smul_add, mul_smul] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro p q hpq
        have hval : p.1.1 + p.2 • Y = q.1.1 + q.2 • Y := congrArg Subtype.val hpq
        have hdiff : (p.2 - q.2) • Y = q.1.1 - p.1.1 := by
          rw [sub_eq_add_neg, add_smul, neg_smul]
          calc p.2 • Y + -(q.2 • Y)
              = (p.1.1 + p.2 • Y) - p.1.1 - q.2 • Y := by abel
            _ = (q.1.1 + q.2 • Y) - p.1.1 - q.2 • Y := by rw [hval]
            _ = q.1.1 - p.1.1 := by abel
        have ht : p.2 = q.2 := by
          by_contra hne
          have hne' : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hne
          have hYmem : Y ∈ U := by
            have hmem : (p.2 - q.2) • Y ∈ U := by rw [hdiff]; exact U.sub_mem q.1.2 p.1.2
            have := U.smul_mem (p.2 - q.2)⁻¹ hmem
            rwa [inv_smul_smul₀ hne'] at this
          exact hY_not_mem hYmem
        have hu : p.1 = q.1 := by
          apply Subtype.ext
          rw [ht] at hval
          exact add_right_cancel hval
        exact Prod.ext hu ht
      · rintro ⟨z, hz⟩
        rcases Submodule.mem_sup.mp hz with ⟨u, hu, y, hy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
        exact ⟨(⟨u, hu⟩, t), rfl⟩
    let eW : (U × ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofBijective φ hbij
    let f0 : W →ₗ[ℝ] ℝ := d • ((LinearMap.snd ℝ U ℝ).comp eW.symm.toLinearMap)
    have hf0_eval : ∀ (u : U) (t : ℝ), f0 (eW (u, t)) = t * d := by
      intro u t
      change d * (LinearMap.snd ℝ U ℝ (eW.symm (eW (u, t)))) = t * d
      rw [eW.symm_apply_apply, LinearMap.snd_apply]
      ring
    have hf0_le : ∀ z : W, f0 z ≤ weightedL1Cochain a z.1 := by
      intro z
      obtain ⟨⟨u, t⟩, rfl⟩ := eW.surjective z
      rw [hf0_eval]
      change t * d ≤ weightedL1Cochain a (u.1 + t • Y)
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hneg : t * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) (le_of_lt hd_pos)
        exact le_trans hneg (weightedL1Cochain_nonneg a ha_nn _)
      · rw [zero_mul]
        exact weightedL1Cochain_nonneg a ha_nn _
      · have hrew : u.1 + t • Y = -(t • ((-t⁻¹ • u.1) - Y)) := by
          rw [smul_sub, ← mul_smul, mul_neg, mul_inv_cancel₀ (ne_of_gt ht), neg_one_smul]
          abel
        rw [hrew, weightedL1Cochain_neg, weightedL1Cochain_smul a (le_of_lt ht)]
        have hmem : -t⁻¹ • u.1 ∈ U := U.smul_mem (-t⁻¹) u.2
        exact mul_le_mul_of_nonneg_left (hu_min _ hmem) (le_of_lt ht)
    let f0_pmap : Cochain K 1 →ₗ.[ℝ] ℝ := { domain := W, toFun := f0 }
    obtain ⟨F, hF_ext, hF_le⟩ := exists_extension_of_le_sublinear f0_pmap (weightedL1Cochain a)
      (fun r hr x => weightedL1Cochain_smul a (le_of_lt hr) x)
      (fun x y => weightedL1Cochain_add a ha_nn x y) hf0_le
    let X_opt : Cochain K 1 := ip1.toDualEquiv.symm F
    have hX_inner : ∀ Z : Cochain K 1, ip1.inner Z X_opt = F Z := by
      intro Z
      change (ip1.toDualEquiv (ip1.toDualEquiv.symm F)) Z = F Z
      rw [LinearEquiv.apply_symm_apply]
    have hX_orth : X_opt ∈ orthComp ip1 U := by
      intro u hu
      rw [ip1.symm, hX_inner]
      have hz : (eW (⟨u, hu⟩, 0) : Cochain K 1) = u := by simp [eW, φ]
      rw [← hz, hF_ext]
      change f0 (eW (⟨u, hu⟩, 0)) = 0
      rw [hf0_eval, zero_mul]
    have hX_gap : d = ip1.inner X_opt Y := by
      rw [ip1.symm, hX_inner]
      have hz : (eW (0, 1) : Cochain K 1) = Y := by simp [eW, φ]
      rw [← hz, hF_ext]
      change d = f0 (eW (0, 1))
      rw [hf0_eval, one_mul]
    have hX_bd : ∀ i j : Fin n, G.Adj i j → w i j * |X_opt.1 ![i, j]| ≤ a i j := by
      intro i j hij
      have hpos_val : w i j * X_opt.1 ![i, j] ≤ a i j := by
        calc w i j * X_opt.1 ![i, j]
            = ip1.inner (edgeBasis G i j hij) X_opt := (inner_edgeBasis G w hw_sym _ i j hij X_opt).symm
          _ = F (edgeBasis G i j hij) := hX_inner _
          _ ≤ weightedL1Cochain a (edgeBasis G i j hij) := hF_le _
          _ = a i j := weightedL1_edgeBasis G a ha_sym i j hij
      have hneg_val : -(w i j * X_opt.1 ![i, j]) ≤ a i j := by
        calc -(w i j * X_opt.1 ![i, j])
            = -ip1.inner (edgeBasis G i j hij) X_opt := by rw [inner_edgeBasis G w hw_sym _ i j hij X_opt]
          _ = ip1.inner (-edgeBasis G i j hij) X_opt := (ip_neg_left ip1 _ _).symm
          _ = F (-edgeBasis G i j hij) := hX_inner _
          _ ≤ weightedL1Cochain a (-edgeBasis G i j hij) := hF_le _
          _ = weightedL1Cochain a (edgeBasis G i j hij) := weightedL1Cochain_neg a _
          _ = a i j := weightedL1_edgeBasis G a ha_sym i j hij
      have habs : |w i j * X_opt.1 ![i, j]| ≤ a i j := abs_le.mpr ⟨by linarith, hpos_val⟩
      rwa [abs_mul, abs_of_nonneg (hw_nn i j)] at habs
    refine ⟨u_opt, hu_opt, X_opt, hX_bd, hX_orth, hu_min, ?_, hX_gap⟩
    intro X hXb hXo
    rw [← hX_gap]
    exact hweak X hXb hXo

theorem prove_claim_9 : Audit.A5082.claim_9 := by
  intro n w hw_sym hw_pos Ybar
  dsimp only
  let G : SimpleGraph (Fin n) := ⊤
  let K := cliqueComplex G
  let ip := weightedGraphInnerProd G w (fun i j _ => hw_pos i j)
  let grad := coboundary K 0
  let div := divergence K ip
  let w0 : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else w i j
  have hw0_sym : ∀ i j, w0 i j = w0 j i := by
    intro i j; simp only [w0]; by_cases h : i = j <;> simp [h, Ne.symm, hw_sym]
  have hw0_nn : ∀ i j, 0 ≤ w0 i j := by
    intro i j; simp only [w0]; split_ifs
    · exact le_rfl
    · exact le_of_lt (hw_pos i j)
  have hw0_edge : ∀ i j, 0 < w0 i j ↔ G.Adj i j := by
    intro i j; simp only [w0, G, SimpleGraph.top_adj]
    by_cases h : i = j
    · simp [h]
    · simp [h, hw_pos i j]
  have hip_eq : ∀ X Y : Cochain K 1,
      (ip 1).inner X Y = (weightedInnerProd1 K w0 (by
        intro i j hmem; classical
        simp only [SimplicialComplex.simplicesOfDim, K, cliqueComplex, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        have hne : i ≠ j := by intro h; subst h; simp at hmem
        exact (hw0_edge i j).mpr (hmem.1.2 (by simp) (by simp) hne))).inner X Y := by
    intro X Y
    change (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n, w (t 0) (t 1) * X.1 t * Y.1 t =
      (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n, w0 (t 0) (t 1) * X.1 t * Y.1 t
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : t = ![t 0, t 1] := by funext a; fin_cases a <;> rfl
    by_cases h : t 0 = t 1
    · have hX0 : X.1 t = 0 := by rw [ht, h]; exact cochain1_diag X (t 1)
      simp [hX0]
    · simp [w0, h]
  have hl1_eq : ∀ Z : Cochain K 1, l1NormWeighted w Z.1 = weightedL1Cochain w0 Z := by
    intro Z
    unfold l1NormWeighted weightedL1Cochain
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [cochain1_diag Z i]
    · simp [w0, h]
  obtain ⟨u_opt, hu_opt, X_opt, hX_bd, hX_orth, hu_min, hX_max, hgap⟩ :=
    strong_l1_duality G w0 hw0_sym hw0_nn hw0_edge w0 hw0_sym hw0_nn
      (fun i j h => (hw0_edge i j).mpr h) (LinearMap.range grad) Ybar
  rcases hu_opt with ⟨s_opt, hs_opt⟩
  have horth_iff : ∀ X : Cochain K 1, div X = 0 ↔ X ∈ orthComp (ip 1) (LinearMap.range grad) := by
    intro X
    have hker : div X = 0 ↔ X ∈ LinearMap.ker (coboundaryAdjoint K ip 0) := by
      simp [div, divergence]
    rw [hker, coboundaryAdjoint, ker_adjoint_eq_orthComp_range]
  have hX_orth_ip : X_opt ∈ orthComp (ip 1) (LinearMap.range grad) := by
    intro u hu; rw [hip_eq]; exact hX_orth u hu
  refine ⟨s_opt, X_opt, ?_, (horth_iff X_opt).mpr hX_orth_ip, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; simp [cochain1_diag X_opt i]
    · have hadj : G.Adj i j := h
      have hbd := hX_bd i j hadj
      simp only [w0, h, ite_false] at hbd
      have hw_p := hw_pos i j
      nlinarith
  · intro s
    rw [hl1_eq, hl1_eq, hs_opt]
    exact hu_min (grad s) ⟨s, rfl⟩
  · intro X hX_bd' hdivX
    rw [hip_eq, hip_eq]
    refine hX_max X (fun i j hadj => ?_) (fun u hu => ?_)
    · have hne : i ≠ j := hadj
      simp only [w0, hne, ite_false]
      have h1 := hX_bd' i j
      nlinarith [hw_pos i j]
    · rw [← hip_eq]
      exact ((horth_iff X).mp hdivX) u hu
  · rw [hl1_eq, hs_opt, hip_eq]
    exact hgap

theorem helper_prove_claim_10 : Audit.A5082.claim_10 := by
  intro n G w hw_sym hw_nn hw_edge Rstar
  dsimp only
  let K := cliqueComplex G
  let ip := weightedGraphInnerProd G w (fun i j h => (hw_edge i j).mpr h)
  let curl := coboundary K 1
  let curl_adj := coboundaryAdjoint K ip 1
  let a : Fin n → Fin n → ℝ := fun _ _ => 1
  have hl1_eq : ∀ Z : Cochain K 1, l1NormUnweighted Z.1 = weightedL1Cochain a Z := by
    intro Z
    unfold l1NormUnweighted weightedL1Cochain
    simp [a]
  obtain ⟨u_opt, hu_opt, X_opt, hX_bd, hX_orth, hu_min, hX_max, hgap⟩ :=
    strong_l1_duality G w hw_sym hw_nn hw_edge a (fun _ _ => rfl) (fun _ _ => zero_le_one)
      (fun _ _ _ => zero_lt_one) (LinearMap.range curl_adj) Rstar
  rcases hu_opt with ⟨Φ_opt, hΦ_opt⟩
  have hcurl_iff : ∀ X : Cochain K 1, curl X = 0 ↔ X ∈ orthComp (ip 1) (LinearMap.range curl_adj) := by
    intro X
    have hker : LinearMap.ker curl = orthComp (ip 1) (LinearMap.range curl_adj) := by
      have h := ker_adjoint_eq_orthComp_range (ip 2) (ip 1) curl_adj
      have hadj : InnerProd.adjoint (ip 2) (ip 1) curl_adj = curl :=
        ip_adjoint_adjoint (ip 1) (ip 2) curl
      rw [hadj] at h
      exact h
    rw [← LinearMap.mem_ker, hker]
  refine ⟨Φ_opt, X_opt, ?_, (hcurl_iff X_opt).mpr hX_orth, ?_, ?_, ?_⟩
  · intro i j hadj
    have hbd := hX_bd i j hadj
    have hwp : 0 < w i j := (hw_edge i j).mpr hadj
    have hmul : |X_opt.1 ![i, j]| ≤ (w i j)⁻¹ * 1 := by
      rw [← mul_le_mul_iff_of_pos_left hwp, mul_inv_cancel_left₀ (ne_of_gt hwp)]
      simpa [a] using hbd
    simpa using hmul
  · intro Φ
    rw [hl1_eq, hl1_eq, hΦ_opt]
    exact hu_min (curl_adj Φ) ⟨Φ, rfl⟩
  · intro X hX_bd' hcurlX
    refine hX_max X (fun i j hadj => ?_) ((hcurl_iff X).mp hcurlX)
    have hwp : 0 < w i j := (hw_edge i j).mpr hadj
    have h1 := mul_le_mul_of_nonneg_left (hX_bd' i j hadj) (le_of_lt hwp)
    rwa [mul_inv_cancel₀ (ne_of_gt hwp)] at h1
  · rw [hl1_eq, hΦ_opt]
    exact hgap

-- ============================================================
-- Claim 8 (Theorem 5.3, Kahle 2006: FALSE as printed for p = n^{-3/4})
-- ============================================================

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def orderedTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)

lemma card_orderedPairs (n : ℕ) : (orderedPairs n).card = n.choose 2 := by
  have hbij : (orderedPairs n).card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
    · intro p hp q hq heq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hp; exact lt_asymm hp hq
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [orderedPairs, hlt], rfl⟩
      · exact ⟨(b, a), by simp [orderedPairs, hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_orderedTriples_le (n : ℕ) : (orderedTriples n).card ≤ n ^ 3 := by
  calc (orderedTriples n).card
      ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Fin n × Fin n × Fin n) := Finset.card_univ
    _ = n ^ 3 := by simp [pow_succ, mul_assoc]

noncomputable def graphEquivBool (n : ℕ) : SimpleGraph (Fin n) ≃ (orderedPairs n → Bool) where
  toFun G p := @decide (G.Adj p.1.1 p.1.2) (Classical.propDecidable _)
  invFun b :=
    { Adj := fun i j =>
        if h : i < j then b ⟨(i, j), by simp [orderedPairs, h]⟩ = true
        else if h' : j < i then b ⟨(j, i), by simp [orderedPairs, h']⟩ = true
        else False
      symm := ⟨fun i j hij => by
        by_cases h1 : i < j
        · have h2 : ¬ (j < i) := not_lt_of_gt h1
          simp only [h1, h2, dite_true, dite_false] at hij ⊢
          exact hij
        · by_cases h2 : j < i
          · simp only [h1, h2, dite_true, dite_false] at hij ⊢
            exact hij
          · simp [h1, h2] at hij⟩
      loopless := ⟨fun i => by simp⟩ }
  left_inv G := by
    ext i j
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, G.adj_comm]
      · have hij : i = j := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hij
        simp [G.loopless]
  right_inv b := by
    funext ⟨⟨i, j⟩, hp⟩
    have hlt : i < j := (Finset.mem_filter.mp hp).2
    simp [hlt]

lemma edgeFinset_card_eq_bool (n : ℕ) (G : SimpleGraph (Fin n)) :
    letI := Classical.decRel G.Adj
    G.edgeFinset.card =
      (Finset.univ.filter (fun p : orderedPairs n => graphEquivBool n G p = true)).card := by
  classical
  symm
  refine Finset.card_bij (fun p _ => s(p.1.1, p.1.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphEquivBool, Equiv.coe_fn_mk,
      decide_eq_true_eq] at hp
    exact G.mem_edgeFinset.mpr hp
  · intro p _ q _ heq
    have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
    have hq : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; rw [h1, h2] at hp; exact lt_asymm hp hq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      have hne : a ≠ b := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨(a, b), by simp [orderedPairs, hlt]⟩, ?_, rfl⟩
        simp [graphEquivBool, hadj]
      · refine ⟨⟨(b, a), by simp [orderedPairs, hgt]⟩, ?_, Sym2.eq_swap⟩
        simp [graphEquivBool, hadj.symm]

lemma sort_three_perm {n : ℕ} (t : Fin 3 → Fin n) (h01 : t 0 ≠ t 1) (h02 : t 0 ≠ t 2)
    (h12 : t 1 ≠ t 2) :
    ∃ σ : Equiv.Perm (Fin 3), (t ∘ σ) 0 < (t ∘ σ) 1 ∧ (t ∘ σ) 1 < (t ∘ σ) 2 := by
  rcases lt_or_gt_of_ne h01 with a01 | a10 <;>
  rcases lt_or_gt_of_ne h02 with a02 | a20 <;>
  rcases lt_or_gt_of_ne h12 with a12 | a21
  · exact ⟨1, a01, a12⟩
  · exact ⟨Equiv.swap 1 2, a02, a21⟩
  · exfalso; exact lt_asymm (lt_trans a01 a12) a20
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by
      simpa [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using And.intro a20 a01⟩
  · exact ⟨Equiv.swap 0 1, a10, a02⟩
  · exfalso; exact lt_asymm (lt_trans a10 a02) a21
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by
      simpa [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using And.intro a12 a20⟩
  · exact ⟨Equiv.swap 0 2, a21, a10⟩

lemma betti1_zero_imp_edges_le_tris_add_n {n : ℕ} (G : SimpleGraph (Fin n))
    (hβ : bettiNumber (cliqueComplex G) 1 = 0) :
    letI := Classical.decRel G.Adj
    G.edgeFinset.card ≤
      ((orderedTriples n).filter (fun q => G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2)).card + n := by
  classical
  let K := cliqueComplex G
  let E_G := (orderedPairs n).filter (fun p => G.Adj p.1 p.2)
  let T_G := (orderedTriples n).filter (fun q => G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2)
  have hE_card : G.edgeFinset.card = E_G.card := by
    rw [edgeFinset_card_eq_bool]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphEquivBool, Equiv.coe_fn_mk,
        decide_eq_true_eq] at hp
      exact Finset.mem_filter.mpr ⟨p.2, hp⟩
    · intro p _ q _ h; exact Subtype.ext h
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      exact ⟨⟨p, hp1⟩, by simp [graphEquivBool, hp2], rfl⟩
  have hdim0 : Module.finrank ℝ (Cochain K 0) ≤ n := by
    let ev0 : Cochain K 0 →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun f i => f.1 ![i]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev0 := by
      intro f g hfg
      apply Subtype.ext
      funext t
      have ht : t = ![t 0] := by funext a; fin_cases a; rfl
      rw [ht]
      exact congrFun hfg (t 0)
    calc Module.finrank ℝ (Cochain K 0)
        ≤ Module.finrank ℝ (Fin n → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = n := by simp
  have hdim2 : Module.finrank ℝ (Cochain K 2) ≤ T_G.card := by
    let ev2 : Cochain K 2 →ₗ[ℝ] (T_G → ℝ) :=
      { toFun := fun f q => f.1 ![q.1.1, q.1.2.1, q.1.2.2]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev2 := by
      intro f g hfg
      apply Subtype.ext
      funext t
      by_cases hmem : Finset.image t Finset.univ ∈ K.simplicesOfDim 2
      · rw [image_fin3_eq t] at hmem
        simp only [SimplicialComplex.simplicesOfDim, K, cliqueComplex, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        have h01 : t 0 ≠ t 1 := by
          intro h; rw [h] at hmem
          have hle : ({t 1, t 1, t 2} : Finset (Fin n)).card ≤ 2 := by
            simpa using Finset.card_insert_le (t 1) {t 2}
          omega
        have h02 : t 0 ≠ t 2 := by
          intro h; rw [h] at hmem
          have hle : ({t 2, t 1, t 2} : Finset (Fin n)).card ≤ 2 := by
            have : ({t 2, t 1, t 2} : Finset (Fin n)) = {t 1, t 2} := by ext x; simp
            rw [this]; exact Finset.card_insert_le (t 1) {t 2}
          omega
        have h12 : t 1 ≠ t 2 := by
          intro h; rw [h] at hmem
          have hle : ({t 0, t 2, t 2} : Finset (Fin n)).card ≤ 2 := by
            have : ({t 0, t 2, t 2} : Finset (Fin n)) = {t 0, t 2} := by ext x; simp
            rw [this]; exact Finset.card_insert_le (t 0) {t 2}
          omega
        obtain ⟨σ, hs1, hs2⟩ := sort_three_perm t h01 h02 h12
        have hclq := hmem.1.2
        have hmem_t : ∀ i : Fin 3, (t ∘ σ) i ∈ ({t 0, t 1, t 2} : Finset (Fin n)) := by
          intro i
          have hi : σ i = 0 ∨ σ i = 1 ∨ σ i = 2 := by
            match σ i with
            | ⟨0, _⟩ => left; rfl
            | ⟨1, _⟩ => right; left; rfl
            | ⟨2, _⟩ => right; right; rfl
          rcases hi with h | h | h <;> simp [Function.comp_apply, h]
        have hq_mem : ((t ∘ σ) 0, (t ∘ σ) 1, (t ∘ σ) 2) ∈ T_G := by
          simp only [T_G, orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨hs1, hs2⟩, ?_, ?_, ?_⟩
          · exact hclq (hmem_t 0) (hmem_t 1) (ne_of_lt hs1)
          · exact hclq (hmem_t 0) (hmem_t 2) (ne_of_lt (lt_trans hs1 hs2))
          · exact hclq (hmem_t 1) (hmem_t 2) (ne_of_lt hs2)
        have heq_t : ![((t ∘ σ) 0), ((t ∘ σ) 1), ((t ∘ σ) 2)] = t ∘ σ := by
          funext a; fin_cases a <;> rfl
        have hfg_q := congrFun hfg ⟨((t ∘ σ) 0, (t ∘ σ) 1, (t ∘ σ) 2), hq_mem⟩
        change f.1 ![((t ∘ σ) 0), ((t ∘ σ) 1), ((t ∘ σ) 2)] =
          g.1 ![((t ∘ σ) 0), ((t ∘ σ) 1), ((t ∘ σ) 2)] at hfg_q
        rw [heq_t, f.2.1 t σ, g.2.1 t σ] at hfg_q
        have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        exact mul_left_cancel₀ hsign_ne hfg_q
      · rw [f.2.2 t hmem, g.2.2 t hmem]
    calc Module.finrank ℝ (Cochain K 2)
        ≤ Module.finrank ℝ (T_G → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = T_G.card := by simp
  have hdim1 : E_G.card ≤ Module.finrank ℝ (Cochain K 1) := by
    let v : E_G → Cochain K 1 := fun p => edgeBasis G p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have heval : (∑ q : E_G, c q • v q).1 ![p.1.1, p.1.2] = 0 := by rw [hc]; rfl
      have hsum_val : (∑ q : E_G, c q • v q).1 ![p.1.1, p.1.2] =
          ∑ q : E_G, c q * (v q).1 ![p.1.1, p.1.2] := by
        have h1 : (∑ q : E_G, c q • v q : Cochain K 1).1 = ∑ q : E_G, c q • (v q).1 :=
          map_sum (Cochain K 1).subtype _ _
        rw [h1]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hsum_val] at heval
      have hp_lt : p.1.1 < p.1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
      have hterm : ∀ q : E_G, c q * (v q).1 ![p.1.1, p.1.2] = if q = p then c p else 0 := by
        intro q
        have hq_lt : q.1.1 < q.1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2
        by_cases hqp : q = p
        · subst hqp; simp [v, edgeBasis]
        · have hne1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
            rintro ⟨h1, h2⟩; exact hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
          have hne2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
            rintro ⟨h1, h2⟩; rw [h1, h2] at hp_lt; exact lt_asymm hp_lt hq_lt
          simp [v, edgeBasis, hqp, hne1, hne2]
      simp_rw [hterm] at heval
      simpa using heval
    have hle := hli.fintype_card_le_finrank
    simpa using hle
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (coboundary K 1)
  have hr0 : Module.finrank ℝ (LinearMap.range (coboundary K 0)) ≤ Module.finrank ℝ (Cochain K 0) :=
    LinearMap.finrank_range_le _
  have hr1 : Module.finrank ℝ (LinearMap.range (coboundary K 1)) ≤ Module.finrank ℝ (Cochain K 2) :=
    Submodule.finrank_le _
  have hβ' : Module.finrank ℝ (LinearMap.ker (coboundary K 1)) -
      Module.finrank ℝ (LinearMap.range (coboundary K 0)) = 0 := hβ
  rw [hE_card]
  change E_G.card ≤ T_G.card + n
  omega

lemma er_expect_subset {n : ℕ} (p : ℝ) (S : Finset (orderedPairs n)) :
    (∑ b : orderedPairs n → Bool,
      (∏ e : orderedPairs n, if b e then p else 1 - p) *
      (if ∀ e ∈ S, b e = true then (1 : ℝ) else 0)) = p ^ S.card := by
  have hrewrite : ∀ b : orderedPairs n → Bool,
      (∏ e : orderedPairs n, if b e then p else 1 - p) *
      (if ∀ e ∈ S, b e = true then (1 : ℝ) else 0) =
      ∏ e : orderedPairs n,
        if e ∈ S then (if b e then p else 0) else (if b e then p else 1 - p) := by
    intro b
    split_ifs with hS
    · rw [mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · rw [hS e he]; simp [he]
      · simp [he]
    · rw [mul_zero]
      push Not at hS
      rcases hS with ⟨e0, he0S, he0f⟩
      have he0b : b e0 = false := Bool.eq_false_iff.mpr he0f
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
      simp [he0S, he0b]
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun (e : orderedPairs n) (v : Bool) =>
    if e ∈ S then (if v then p else 0) else (if v then p else 1 - p))]
  have hfac : ∀ e : orderedPairs n,
      (∑ v : Bool, if e ∈ S then (if v then p else 0) else (if v then p else 1 - p)) =
        if e ∈ S then p else 1 := by
    intro e
    simp only [Fintype.sum_bool]
    by_cases he : e ∈ S <;> simp [he]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma erProb_eq_bool {n : ℕ} (p : ℝ) (P : SimpleGraph (Fin n) → Prop) :
    erProb n p P =
      ∑ b : orderedPairs n → Bool,
        letI := Classical.decPred P
        if P ((graphEquivBool n).symm b) then
          ∏ e : orderedPairs n, if b e then p else 1 - p
        else 0 := by
  unfold erProb
  refine Fintype.sum_equiv (graphEquivBool n) _ _ fun G => ?_
  rw [Equiv.symm_apply_apply]
  split_ifs
  · have hcard := edgeFinset_card_eq_bool n G
    have hM := card_orderedPairs n
    rw [hcard, ← hM]
    let b := graphEquivBool n G
    have hprod : (∏ e : orderedPairs n, if b e = true then p else 1 - p) =
        p ^ (Finset.univ.filter (fun e : orderedPairs n => b e = true)).card *
        (1 - p) ^ ((orderedPairs n).card - (Finset.univ.filter (fun e : orderedPairs n => b e = true)).card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      have hsum :
          (Finset.univ.filter (fun e : orderedPairs n => b e = true)).card +
          (Finset.univ.filter (fun e : orderedPairs n => ¬ b e = true)).card =
          (Finset.univ : Finset (orderedPairs n)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext e
        simp [em]
      have huniv : (Finset.univ : Finset (orderedPairs n)).card = (orderedPairs n).card := by
        rw [Finset.card_univ, Fintype.card_coe]
      omega
    simpa [b] using hprod.symm
  · rfl

lemma graphEquivBool_symm_adj_of_lt {n : ℕ} (b : orderedPairs n → Bool) {i j : Fin n} (hij : i < j) :
    ((graphEquivBool n).symm b).Adj i j ↔ b ⟨(i, j), by simp [orderedPairs, hij]⟩ = true := by
  change (if h : i < j then b ⟨(i, j), by simp [orderedPairs, h]⟩ = true
          else if h' : j < i then b ⟨(j, i), by simp [orderedPairs, h']⟩ = true
          else False) ↔ _
  simp [hij]

lemma er_point_ind_bound (n : ℕ) (μ : ℝ) (hμ_pos : 0 < μ) (hμ_ge : 4 * (n : ℝ) ≤ μ)
    (b : orderedPairs n → Bool) :
    (letI := Classical.decPred (fun G : SimpleGraph (Fin n) => bettiNumber (cliqueComplex G) 1 = 0)
     if bettiNumber (cliqueComplex ((graphEquivBool n).symm b)) 1 = 0 then (1 : ℝ) else 0) ≤
    4 / μ ^ 2 * ((∑ e : orderedPairs n, if b e = true then (1 : ℝ) else 0) - μ) ^ 2 +
    4 / μ * (∑ t : orderedTriples n,
      if b ⟨(t.1.1, t.1.2.1), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.1]⟩ = true ∧
         b ⟨(t.1.1, t.1.2.2), by
           simp [orderedPairs, lt_trans (Finset.mem_filter.mp t.2).2.1 (Finset.mem_filter.mp t.2).2.2]⟩ = true ∧
         b ⟨(t.1.2.1, t.1.2.2), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.2]⟩ = true
      then (1 : ℝ) else 0) := by
  classical
  set E_b : ℝ := ∑ e : orderedPairs n, if b e = true then (1 : ℝ) else 0
  set T_b : ℝ := ∑ t : orderedTriples n,
      if b ⟨(t.1.1, t.1.2.1), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.1]⟩ = true ∧
         b ⟨(t.1.1, t.1.2.2), by
           simp [orderedPairs, lt_trans (Finset.mem_filter.mp t.2).2.1 (Finset.mem_filter.mp t.2).2.2]⟩ = true ∧
         b ⟨(t.1.2.1, t.1.2.2), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.2]⟩ = true
      then (1 : ℝ) else 0
  have hTnn : 0 ≤ T_b := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hrhs_nn : 0 ≤ 4 / μ ^ 2 * (E_b - μ) ^ 2 + 4 / μ * T_b := by positivity
  split_ifs with hβ
  · set G := (graphEquivBool n).symm b
    have hdet := betti1_zero_imp_edges_le_tris_add_n G hβ
    have hEeq : (G.edgeFinset.card : ℝ) = E_b := by
      have hc := edgeFinset_card_eq_bool n G
      have hgb : graphEquivBool n G = b := Equiv.apply_symm_apply _ b
      rw [hc, hgb, Finset.card_filter]
      simp [E_b]
    have hTeq :
        (((orderedTriples n).filter (fun x => G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2)).card : ℝ) =
        T_b := by
      rw [Finset.card_filter]
      rw [← Finset.sum_coe_sort (orderedTriples n)]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht1 := (Finset.mem_filter.mp t.2).2.1
      have ht2 := (Finset.mem_filter.mp t.2).2.2
      have ht13 := lt_trans ht1 ht2
      have h1 := graphEquivBool_symm_adj_of_lt b ht1
      have h2 := graphEquivBool_symm_adj_of_lt b ht13
      have h3 := graphEquivBool_symm_adj_of_lt b ht2
      change (if G.Adj t.1.1 t.1.2.1 ∧ G.Adj t.1.1 t.1.2.2 ∧ G.Adj t.1.2.1 t.1.2.2 then (1 : ℝ) else 0) = _
      simp only [G, h1, h2, h3]
    have hle_real : E_b ≤ T_b + (n : ℝ) := by
      rw [← hEeq, ← hTeq]
      exact_mod_cast hdet
    by_cases hE_low : E_b < μ / 2
    · have hsq : μ ^ 2 / 4 ≤ (E_b - μ) ^ 2 := by nlinarith
      have h1 : 1 ≤ 4 / μ ^ 2 * (E_b - μ) ^ 2 := by
        have : 4 / μ ^ 2 * (μ ^ 2 / 4) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 / μ ^ 2)]
      have h2 : 0 ≤ 4 / μ * T_b := by positivity
      linarith
    · have hE_ge : μ / 2 ≤ E_b := le_of_not_gt hE_low
      have hT_ge : μ / 4 ≤ T_b := by linarith
      have h1 : 1 ≤ 4 / μ * T_b := by
        have : 4 / μ * (μ / 4) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hT_ge (by positivity : 0 ≤ 4 / μ)]
      have h2 : 0 ≤ 4 / μ ^ 2 * (E_b - μ) ^ 2 := by positivity
      linarith
  · exact hrhs_nn

theorem helper_refute_claim_8 : ¬ Audit.A5082.claim_8 := by
  intro h
  let p : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
  have hp_bd : ∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [p, hn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
      have hs2 : 1 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
      have hprod : 1 ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by nlinarith
      simp only [p, hn, ite_false]
      exact ⟨by positivity, div_le_one_of_le₀ hprod (by linarith)⟩
  have hnp_eq : ∀ n : ℕ, n ≠ 0 → (n : ℝ) * p n = Real.sqrt (Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
    have hsq2 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) :=
      Real.mul_self_sqrt hs0
    have hpos : 0 < Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
    simp only [p, hn, ite_false]
    rw [mul_one_div, div_eq_iff (ne_of_gt hpos)]
    calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := hsq1.symm
      _ = Real.sqrt (Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
          nlinarith
  have hnp_top : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨(Nat.ceil (max B 0)) ^ 4 + 1, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    rw [hnp_eq n hn0]
    let m := Nat.ceil (max B 0)
    have hBm : B ≤ (m : ℝ) := le_trans (le_max_left B 0) (Nat.le_ceil _)
    have hm4 : (m : ℝ) ^ 4 ≤ (n : ℝ) := by
      have : m ^ 4 ≤ n := by dsimp only [m]; omega
      exact_mod_cast this
    have hs1 : (m : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (sq_nonneg (m : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hs2 : (m : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
      exact Real.sqrt_le_sqrt hs1
    linarith
  have htend := h p hp_bd (Or.inr hnp_top)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 4 : ℝ) (by norm_num)
  let n := max N 160000
  have hn_ge_N : N ≤ n := le_max_left _ _
  have hn_big : 160000 ≤ n := le_max_right _ _
  have hnear := hN n hn_ge_N
  rw [Real.dist_eq] at hnear
  have hprob_gt : (3 / 4 : ℝ) < erProb n (p n) (fun G => bettiNumber (cliqueComplex G) 1 = 0) := by
    linarith [(abs_lt.mp hnear).1]
  -- Upper bound erProb n (p n) (β_1 = 0) ≤ 1 / 2
  set q := p n
  have hq0 : 0 ≤ q := (hp_bd n).1
  have hq1 : q ≤ 1 := (hp_bd n).2
  let W : (orderedPairs n → Bool) → ℝ := fun b => ∏ e : orderedPairs n, if b e then q else 1 - q
  have hW_nn : ∀ b : orderedPairs n → Bool, 0 ≤ W b := fun b =>
    Finset.prod_nonneg fun e _ => by split_ifs <;> linarith
  let Ecnt : (orderedPairs n → Bool) → ℝ := fun b =>
    ∑ e : orderedPairs n, if b e = true then (1 : ℝ) else 0
  let Tcnt : (orderedPairs n → Bool) → ℝ := fun b =>
    ∑ t : orderedTriples n,
      if b ⟨(t.1.1, t.1.2.1), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.1]⟩ = true ∧
         b ⟨(t.1.1, t.1.2.2), by
           simp [orderedPairs, lt_trans (Finset.mem_filter.mp t.2).2.1 (Finset.mem_filter.mp t.2).2.2]⟩ = true ∧
         b ⟨(t.1.2.1, t.1.2.2), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.2]⟩ = true
      then (1 : ℝ) else 0
  set M : ℝ := ((orderedPairs n).card : ℝ)
  set μ : ℝ := M * q
  have hE1 : ∑ b : orderedPairs n → Bool, W b = 1 := by
    have := er_expect_subset (n := n) q ∅
    simpa [W] using this
  have hEE : ∑ b : orderedPairs n → Bool, W b * Ecnt b = μ := by
    simp only [Ecnt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e : orderedPairs n,
        (∑ b : orderedPairs n → Bool, W b * if b e = true then (1 : ℝ) else 0) = q := by
      intro e
      have := er_expect_subset (n := n) q {e}
      simpa [W] using this
    simp_rw [hterm]
    simp [μ, M]
  have hEE2 : ∑ b : orderedPairs n → Bool, W b * (Ecnt b) ^ 2 = μ + M * (M - 1) * q ^ 2 := by
    have hsq : ∀ b : orderedPairs n → Bool,
        W b * (Ecnt b) ^ 2 =
          ∑ e1 : orderedPairs n, ∑ e2 : orderedPairs n,
            W b * if b e1 = true ∧ b e2 = true then (1 : ℝ) else 0 := by
      intro b
      rw [sq]
      simp only [Ecnt, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
      by_cases h1 : b e1 = true <;> by_cases h2 : b e2 = true <;> simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ e1 : orderedPairs n,
        (∑ b : orderedPairs n → Bool, ∑ e2 : orderedPairs n,
          W b * if b e1 = true ∧ b e2 = true then (1 : ℝ) else 0) =
        q + (M - 1) * q ^ 2 := by
      intro e1
      rw [Finset.sum_comm]
      have hpair : ∀ e2 : orderedPairs n,
          (∑ b : orderedPairs n → Bool, W b * if b e1 = true ∧ b e2 = true then (1 : ℝ) else 0) =
            if e1 = e2 then q else q ^ 2 := by
        intro e2
        have hS := er_expect_subset (n := n) q {e1, e2}
        have hiff : ∀ b : orderedPairs n → Bool,
            (∀ e ∈ ({e1, e2} : Finset (orderedPairs n)), b e = true) ↔ b e1 = true ∧ b e2 = true := by
          intro b; simp
        simp_rw [hiff] at hS
        rw [hS]
        by_cases heq : e1 = e2
        · subst heq; simp
        · simp [heq, Finset.card_pair heq]
      simp_rw [hpair]
      have hsplit : (∑ e2 : orderedPairs n, if e1 = e2 then q else q ^ 2) =
          q + ∑ e2 ∈ Finset.univ.erase e1, q ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1)]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun e2 he2 => ?_
        have hne : e1 ≠ e2 := Ne.symm (Finset.ne_of_mem_erase he2)
        simp [hne]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e1),
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hM1 : 1 ≤ (orderedPairs n).card := by
        rw [card_orderedPairs]
        have : 2 ≤ n := by omega
        exact Nat.choose_pos this
      rw [Nat.cast_sub hM1]
      simp [M]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, M, μ]
    ring
  have hVar : ∑ b : orderedPairs n → Bool, W b * (Ecnt b - μ) ^ 2 ≤ μ := by
    have hexp : ∀ b : orderedPairs n → Bool,
        W b * (Ecnt b - μ) ^ 2 = W b * (Ecnt b) ^ 2 - 2 * μ * (W b * Ecnt b) + μ ^ 2 * W b := by
      intro b; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hEE2, hEE, hE1]
    have hsimp : μ + M * (M - 1) * q ^ 2 - 2 * μ * μ + μ ^ 2 * 1 = μ - M * q ^ 2 := by
      simp only [μ]; ring
    rw [hsimp]
    have hnn : 0 ≤ M * q ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have hET : ∑ b : orderedPairs n → Bool, W b * Tcnt b ≤ (n : ℝ) ^ 3 * q ^ 3 := by
    simp only [Tcnt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ t : orderedTriples n,
        (∑ b : orderedPairs n → Bool, W b *
          if b ⟨(t.1.1, t.1.2.1), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.1]⟩ = true ∧
             b ⟨(t.1.1, t.1.2.2), by
               simp [orderedPairs, lt_trans (Finset.mem_filter.mp t.2).2.1 (Finset.mem_filter.mp t.2).2.2]⟩ = true ∧
             b ⟨(t.1.2.1, t.1.2.2), by simp [orderedPairs, (Finset.mem_filter.mp t.2).2.2]⟩ = true
          then (1 : ℝ) else 0) = q ^ 3 := by
      intro t
      have ht1 := (Finset.mem_filter.mp t.2).2.1
      have ht2 := (Finset.mem_filter.mp t.2).2.2
      let e1 : orderedPairs n := ⟨(t.1.1, t.1.2.1), by simp [orderedPairs, ht1]⟩
      let e2 : orderedPairs n := ⟨(t.1.1, t.1.2.2), by simp [orderedPairs, lt_trans ht1 ht2]⟩
      let e3 : orderedPairs n := ⟨(t.1.2.1, t.1.2.2), by simp [orderedPairs, ht2]⟩
      have h12 : e1 ≠ e2 := fun h => ne_of_lt ht2 (congrArg (fun x => x.1.2) h)
      have h13 : e1 ≠ e3 := fun h => ne_of_lt ht1 (congrArg (fun x => x.1.1) h)
      have h23 : e2 ≠ e3 := fun h => ne_of_lt ht1 (congrArg (fun x => x.1.1) h)
      let S : Finset (orderedPairs n) := {e1, e2, e3}
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      have hS := er_expect_subset (n := n) q S
      have hiff : ∀ b : orderedPairs n → Bool,
          (∀ e ∈ S, b e = true) ↔ b e1 = true ∧ b e2 = true ∧ b e3 = true := by
        intro b; simp [S]
      simp_rw [hiff] at hS
      rw [hScard] at hS
      exact hS
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hcle : ((orderedTriples n).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      exact_mod_cast card_orderedTriples_le n
    exact mul_le_mul_of_nonneg_right hcle (pow_nonneg hq0 3)
  -- Quantitative bounds for n ≥ 160000
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne0 : n ≠ 0 := by omega
  have hnr : (160000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hsqrt_ge : (400 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (400 : ℝ) = Real.sqrt 160000 by norm_num]
    exact Real.sqrt_le_sqrt hnr
  have hqsqrt_ge : (20 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [show (20 : ℝ) = Real.sqrt 400 by norm_num]
    exact Real.sqrt_le_sqrt hsqrt_ge
  have hM_ge : (n : ℝ) ^ 2 / 4 ≤ M := by
    have hMnat : (orderedPairs n).card = n.choose 2 := card_orderedPairs n
    have hchoose : n * (n - 1) = 2 * n.choose 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    have h1 : (n : ℝ) * ((n : ℝ) - 1) = 2 * M := by
      have hMeq : M = (n.choose 2 : ℝ) := by dsimp only [M]; rw [hMnat]
      have : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = 2 * M := by
        rw [hMeq]
        exact_mod_cast hchoose
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    nlinarith
  have hnq : (n : ℝ) * q = Real.sqrt (Real.sqrt (n : ℝ)) := hnp_eq n hn_ne0
  have hμ_ge : 5 * (n : ℝ) ≤ μ := by
    have h1 : (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) / 4 ≤ μ := by
      have := mul_le_mul_of_nonneg_right hM_ge hq0
      have hrew : (n : ℝ) ^ 2 / 4 * q = (n : ℝ) * ((n : ℝ) * q) / 4 := by ring
      rw [hrew, hnq] at this
      exact this
    nlinarith
  have hμ_pos : 0 < μ := by linarith
  have hμ_ge_20 : (800000 : ℝ) ≤ μ := by linarith
  have hpoint_ind : ∀ b : orderedPairs n → Bool,
      (letI := Classical.decPred (fun G : SimpleGraph (Fin n) => bettiNumber (cliqueComplex G) 1 = 0)
       if bettiNumber (cliqueComplex ((graphEquivBool n).symm b)) 1 = 0 then (1 : ℝ) else 0) ≤
      4 / μ ^ 2 * (Ecnt b - μ) ^ 2 + 4 / μ * Tcnt b :=
    fun b => er_point_ind_bound n μ hμ_pos (by linarith) b
  have her_le : erProb n q (fun G => bettiNumber (cliqueComplex G) 1 = 0) ≤
      4 / μ + 4 / μ * ((n : ℝ) ^ 3 * q ^ 3) := by
    rw [erProb_eq_bool]
    have hstep1 :
        (∑ b : orderedPairs n → Bool,
          letI := Classical.decPred (fun G : SimpleGraph (Fin n) => bettiNumber (cliqueComplex G) 1 = 0)
          if bettiNumber (cliqueComplex ((graphEquivBool n).symm b)) 1 = 0 then W b else 0) ≤
        ∑ b : orderedPairs n → Bool, W b * (4 / μ ^ 2 * (Ecnt b - μ) ^ 2 + 4 / μ * Tcnt b) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hpoint_ind b) (hW_nn b)
      by_cases hβ : bettiNumber (cliqueComplex ((graphEquivBool n).symm b)) 1 = 0
      · simp only [hβ, ite_true, mul_one] at hmul ⊢; exact hmul
      · simp only [hβ, ite_false, mul_zero] at hmul ⊢; exact hmul
    have hstep2 :
        (∑ b : orderedPairs n → Bool, W b * (4 / μ ^ 2 * (Ecnt b - μ) ^ 2 + 4 / μ * Tcnt b)) =
        4 / μ ^ 2 * (∑ b : orderedPairs n → Bool, W b * (Ecnt b - μ) ^ 2) +
        4 / μ * (∑ b : orderedPairs n → Bool, W b * Tcnt b) := by
      calc (∑ b : orderedPairs n → Bool, W b * (4 / μ ^ 2 * (Ecnt b - μ) ^ 2 + 4 / μ * Tcnt b))
          = ∑ b : orderedPairs n → Bool,
              (4 / μ ^ 2 * (W b * (Ecnt b - μ) ^ 2) + 4 / μ * (W b * Tcnt b)) :=
            Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ b : orderedPairs n → Bool, 4 / μ ^ 2 * (W b * (Ecnt b - μ) ^ 2)) +
            (∑ b : orderedPairs n → Bool, 4 / μ * (W b * Tcnt b)) := Finset.sum_add_distrib
        _ = 4 / μ ^ 2 * (∑ b : orderedPairs n → Bool, W b * (Ecnt b - μ) ^ 2) +
            4 / μ * (∑ b : orderedPairs n → Bool, W b * Tcnt b) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : 4 / μ ^ 2 * (∑ b : orderedPairs n → Bool, W b * (Ecnt b - μ) ^ 2) ≤ 4 / μ := by
      have hnn : 0 ≤ 4 / μ ^ 2 := div_nonneg (by norm_num) (sq_nonneg μ)
      have hle := mul_le_mul_of_nonneg_left hVar hnn
      have hsimp : 4 / μ ^ 2 * μ = 4 / μ := by field_simp [ne_of_gt hμ_pos]
      linarith
    have h2 : 4 / μ * (∑ b : orderedPairs n → Bool, W b * Tcnt b) ≤ 4 / μ * ((n : ℝ) ^ 3 * q ^ 3) :=
      mul_le_mul_of_nonneg_left hET (div_nonneg (by norm_num) (le_of_lt hμ_pos))
    exact le_trans hstep1 (by rw [hstep2]; exact add_le_add h1 h2)
  have hterm1 : 4 / μ ≤ 1 / 4 := by
    rw [div_le_iff₀ hμ_pos]; linarith
  have hterm2 : 4 / μ * ((n : ℝ) ^ 3 * q ^ 3) ≤ 1 / 4 := by
    have hq3 : (n : ℝ) ^ 3 * q ^ 3 = (Real.sqrt (Real.sqrt (n : ℝ))) ^ 3 := by
      rw [← mul_pow, hnq]
    have hμ_lb : (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) / 4 ≤ μ := by
      have := mul_le_mul_of_nonneg_right hM_ge hq0
      have hrew : (n : ℝ) ^ 2 / 4 * q = (n : ℝ) * ((n : ℝ) * q) / 4 := by ring
      rw [hrew, hnq] at this
      exact this
    have hprod_le : 16 * ((n : ℝ) ^ 3 * q ^ 3) ≤ μ := by
      rw [hq3]
      have hsq2 : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hcub : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 3 = Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
        rw [pow_succ, hsq2]
      rw [hcub]
      have h64 : 64 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have h1 : 64 ≤ Real.sqrt (n : ℝ) := by linarith
        nlinarith [hsq1]
      have h2 : 16 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) ≤
          (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) / 4 := by
        have hpos_r : 0 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_nonneg _
        nlinarith
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
    linarith
  linarith

end Sub.S5304
