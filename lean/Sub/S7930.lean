import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7930

open Audit.A7068

/- Solve part for 1105.2389 frozen claims. -/

noncomputable def s1105_sumZero (G : Type) [Fintype G] [DecidableEq G] :
    Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    erw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ha, mul_zero]

lemma s1105_mem_sumZero {G : Type} [Fintype G] [DecidableEq G] (f : EuclideanSpace ℂ G) :
    f ∈ s1105_sumZero G ↔ ∑ x, f x = 0 := Iff.rfl

noncomputable def s1105_permLE {G : Type} (e : G ≃ G) :
    EuclideanSpace ℂ G ≃ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x => f (e x))
  invFun f := WithLp.toLp 2 (fun x => f (e.symm x))
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

lemma s1105_permLE_apply {G : Type} (e : G ≃ G) (f : EuclideanSpace ℂ G) (x : G) :
    s1105_permLE e f x = f (e x) := rfl

lemma s1105_permLE_norm {G : Type} [Fintype G] (e : G ≃ G) (f : EuclideanSpace ℂ G) :
    ‖s1105_permLE e f‖ = ‖f‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact e.sum_comp (fun x => ‖f x‖ ^ 2)

lemma s1105_permLE_sum {G : Type} [Fintype G] (e : G ≃ G) (f : EuclideanSpace ℂ G) :
    (∑ x, s1105_permLE e f x) = ∑ x, f x := by
  simp only [s1105_permLE_apply]
  exact e.sum_comp (fun x => f x)

lemma s1105_mem_sumZero_perm {G : Type} [Fintype G] [DecidableEq G] (e : G ≃ G)
    (f : EuclideanSpace ℂ G) :
    s1105_permLE e f ∈ s1105_sumZero G ↔ f ∈ s1105_sumZero G := by
  rw [s1105_mem_sumZero, s1105_mem_sumZero, s1105_permLE_sum]

noncomputable def s1105_rho {G : Type} [Fintype G] [DecidableEq G] (e : G ≃ G) :
    s1105_sumZero G ≃ₗᵢ[ℂ] s1105_sumZero G where
  toFun f := ⟨s1105_permLE e f, (s1105_mem_sumZero_perm e f).mpr f.2⟩
  invFun f := ⟨s1105_permLE e.symm f, (s1105_mem_sumZero_perm e.symm f).mpr f.2⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp [s1105_permLE_apply]
  right_inv f := by
    apply Subtype.ext
    ext x
    simp [s1105_permLE_apply]
  map_add' f g := by
    apply Subtype.ext
    exact (s1105_permLE e).map_add f.1 g.1
  map_smul' c f := by
    apply Subtype.ext
    exact (s1105_permLE e).map_smul c f.1
  norm_map' f := s1105_permLE_norm e f.1

lemma s1105_rho_apply {G : Type} [Fintype G] [DecidableEq G] (e : G ≃ G)
    (f : s1105_sumZero G) (x : G) :
    (s1105_rho e f : EuclideanSpace ℂ G) x = (f : EuclideanSpace ℂ G) (e x) := rfl

noncomputable def s1105_rhoHom {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)] :
    Gamma →* (s1105_sumZero (Gamma ⧸ N) ≃ₗᵢ[ℂ] s1105_sumZero (Gamma ⧸ N)) where
  toFun g := s1105_rho (Equiv.mulRight (QuotientGroup.mk' N g))
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Subtype.ext
    ext x
    simp [s1105_rho_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Subtype.ext
    ext x
    simp only [s1105_rho_apply, Equiv.coe_mulRight, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, mul_assoc]
    rw [map_mul]

lemma s1105_fixed_eq_zero {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)]
    (f : s1105_sumZero (Gamma ⧸ N)) (hf : ∀ g, s1105_rhoHom N g f = f) : f = 0 := by
  have hconst : ∀ x y : Gamma ⧸ N, (f : EuclideanSpace ℂ (Gamma ⧸ N)) x =
      (f : EuclideanSpace ℂ (Gamma ⧸ N)) y := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hg : (s1105_rhoHom N (a⁻¹ * b)) f = f := hf _
    have h := congrArg (fun z : s1105_sumZero (Gamma ⧸ N) =>
      (z : EuclideanSpace ℂ (Gamma ⧸ N)) (QuotientGroup.mk' N a)) hg
    change (f : EuclideanSpace ℂ (Gamma ⧸ N)) (QuotientGroup.mk' N a * QuotientGroup.mk' N (a⁻¹ * b)) =
      (f : EuclideanSpace ℂ (Gamma ⧸ N)) (QuotientGroup.mk' N a) at h
    have hmul : QuotientGroup.mk' N a * QuotientGroup.mk' N (a⁻¹ * b) = QuotientGroup.mk' N b := by
      rw [← map_mul]
      congr 1
      group
    rw [hmul] at h
    exact h.symm
  have hsum : ∑ x, (f : EuclideanSpace ℂ (Gamma ⧸ N)) x = 0 := f.2
  have hzero : ∀ x, (f : EuclideanSpace ℂ (Gamma ⧸ N)) x = 0 := by
    intro x0
    have h1 : ∑ _x : Gamma ⧸ N, (f : EuclideanSpace ℂ (Gamma ⧸ N)) x0 = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun x _ => (hconst x x0).symm)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hcard : ((Fintype.card (Gamma ⧸ N) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h1).resolve_left hcard
  apply Subtype.ext
  ext x
  exact hzero x

noncomputable def s1105_ind {Q : Type} [DecidableEq Q] (Y : Finset Q) : Q → ℝ :=
  fun x => if x ∈ Y then 1 else 0

lemma s1105_sum_ind {Q : Type} [Fintype Q] [DecidableEq Q] (Y : Finset Q) :
    ∑ x, s1105_ind Y x = (Y.card : ℝ) := by
  classical
  simp only [s1105_ind]
  rw [Finset.sum_ite_mem]
  simp

noncomputable def s1105_fR {Q : Type} [Fintype Q] [DecidableEq Q] (Y : Finset Q) : Q → ℝ :=
  fun x => s1105_ind Y x - (Y.card : ℝ) / (Fintype.card Q : ℝ)

lemma s1105_sum_fR {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (Y : Finset Q) :
    ∑ x, s1105_fR Y x = 0 := by
  classical
  simp only [s1105_fR, Finset.sum_sub_distrib, s1105_sum_ind, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, div_mul_cancel₀ _ hQ, sub_self]

noncomputable def s1105_fVec (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] (Y : Finset Q) :
    s1105_sumZero Q :=
  ⟨WithLp.toLp 2 (fun x => ((s1105_fR Y x : ℝ) : ℂ)), by
    rw [s1105_mem_sumZero]
    change ∑ x, ((s1105_fR Y x : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, s1105_sum_fR, Complex.ofReal_zero]⟩

lemma s1105_fVec_apply {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (Y : Finset Q) (x : Q) :
    (s1105_fVec Q Y : EuclideanSpace ℂ Q) x = ((s1105_fR Y x : ℝ) : ℂ) := rfl

lemma s1105_ind_eq_zero_or_one {Q : Type} [DecidableEq Q] (Y : Finset Q) (x : Q) :
    s1105_ind Y x = 0 ∨ s1105_ind Y x = 1 := by
  by_cases h : x ∈ Y <;> simp [s1105_ind, h]

lemma s1105_norm_sq_fVec {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (Y : Finset Q) :
    ‖s1105_fVec Q Y‖ ^ 2 =
      (Y.card : ℝ) * (1 - (Y.card : ℝ) / (Fintype.card Q : ℝ)) := by
  have hnorm : ‖s1105_fVec Q Y‖ = ‖(s1105_fVec Q Y : EuclideanSpace ℂ Q)‖ := rfl
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  have h1 : ∀ x, ‖(s1105_fVec Q Y : EuclideanSpace ℂ Q) x‖ ^ 2 = (s1105_fR Y x) ^ 2 := by
    intro x
    rw [s1105_fVec_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
    ring
  simp_rw [h1]
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : ∑ x, (s1105_fR Y x) ^ 2 = ∑ x, ((s1105_ind Y x) ^ 2 - 2 *
      ((Y.card : ℝ) / (Fintype.card Q : ℝ)) * s1105_ind Y x +
      ((Y.card : ℝ) / (Fintype.card Q : ℝ)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [s1105_fR]
    ring
  rw [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsq : ∑ x, (s1105_ind Y x) ^ 2 = (Y.card : ℝ) := by
    rw [← s1105_sum_ind Y]
    apply Finset.sum_congr rfl
    intro x _
    rcases s1105_ind_eq_zero_or_one Y x with h | h <;> simp [h]
  have hc : ∑ _x : Q, ((Y.card : ℝ) / (Fintype.card Q : ℝ)) ^ 2 =
      (Fintype.card Q : ℝ) * ((Y.card : ℝ) / (Fintype.card Q : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsq, hc, ← Finset.mul_sum, s1105_sum_ind]
  field_simp
  ring

lemma s1105_norm_sq_lower {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (Y : Finset Q)
    (hY : 2 * Y.card ≤ Fintype.card Q) : (Y.card : ℝ) / 2 ≤ ‖s1105_fVec Q Y‖ ^ 2 := by
  rw [s1105_norm_sq_fVec]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have h1 : (Y.card : ℝ) ≤ (Fintype.card Q : ℝ) / 2 := by
    have h2 : (2 * Y.card : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hY
    linarith
  have h3 : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ (Y.card : ℝ) * ((Fintype.card Q : ℝ) - 2 * (Y.card : ℝ)) := by
    apply mul_nonneg h3
    linarith
  have hkey : (Y.card : ℝ) * (1 - (Y.card : ℝ) / (Fintype.card Q : ℝ)) - (Y.card : ℝ) / 2 =
      (Y.card : ℝ) * ((Fintype.card Q : ℝ) - 2 * (Y.card : ℝ)) / (2 * (Fintype.card Q : ℝ)) := by
    field_simp
    ring
  have h5 : 0 ≤ (Y.card : ℝ) * ((Fintype.card Q : ℝ) - 2 * (Y.card : ℝ)) /
      (2 * (Fintype.card Q : ℝ)) :=
    div_nonneg h4 (by linarith)
  linarith

lemma s1105_mem_image_mul_inv {Q : Type} [Group Q] [DecidableEq Q] (Y : Finset Q) (s : Q) (x : Q) :
    x ∈ Y.image (fun y => y * s⁻¹) ↔ x * s ∈ Y := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
    rw [← hxy]
    simpa [mul_assoc] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨x * s, h, by group⟩

lemma s1105_sum_mul_ind {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] (Y : Finset Q) (s : Q) :
    ∑ x, s1105_ind Y (x * s) * s1105_ind Y x =
      ((Y ∩ Y.image (fun y => y * s⁻¹)).card : ℝ) := by
  have h : ∀ x, s1105_ind Y (x * s) * s1105_ind Y x =
      s1105_ind (Y ∩ Y.image (fun y => y * s⁻¹)) x := by
    intro x
    have hmem := s1105_mem_image_mul_inv Y s x
    by_cases hx : x ∈ Y <;> by_cases hxs : x * s ∈ Y <;>
      simp [s1105_ind, hx, hxs, hmem]
  simp_rw [h]
  exact s1105_sum_ind _

lemma s1105_ind_pair_sq {Q : Type} [Group Q] [DecidableEq Q] (Y : Finset Q) (x s : Q) :
    (s1105_ind Y (x * s) - s1105_ind Y x) ^ 2 =
      s1105_ind Y (x * s) + s1105_ind Y x - 2 * (s1105_ind Y (x * s) * s1105_ind Y x) := by
  rcases s1105_ind_eq_zero_or_one Y (x * s) with h1 | h1 <;>
    rcases s1105_ind_eq_zero_or_one Y x with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma s1105_diff_norm_sq {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (Y : Finset Q) (s : Q) :
    ‖s1105_rho (Equiv.mulRight s) (s1105_fVec Q Y) - s1105_fVec Q Y‖ ^ 2 =
      2 * ((Y \ Y.image (fun y => y * s⁻¹)).card : ℝ) := by
  have hnorm : ‖s1105_rho (Equiv.mulRight s) (s1105_fVec Q Y) - s1105_fVec Q Y‖ =
      ‖((s1105_rho (Equiv.mulRight s) (s1105_fVec Q Y) - s1105_fVec Q Y) :
        EuclideanSpace ℂ Q)‖ := rfl
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  simp only [Submodule.coe_sub, PiLp.sub_apply]
  have h1 : ∀ x, ‖((s1105_rho (Equiv.mulRight s) (s1105_fVec Q Y) : s1105_sumZero Q) :
      EuclideanSpace ℂ Q) x - ((s1105_fVec Q Y : s1105_sumZero Q) : EuclideanSpace ℂ Q) x‖ ^ 2 =
      (s1105_ind Y (x * s) - s1105_ind Y x) ^ 2 := by
    intro x
    rw [s1105_rho_apply, s1105_fVec_apply, s1105_fVec_apply,
      Equiv.coe_mulRight, ← Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
    simp only [s1105_fR]
    ring
  have h0 : ∑ x, ‖((s1105_rho (Equiv.mulRight s) (s1105_fVec Q Y) : s1105_sumZero Q) :
      EuclideanSpace ℂ Q) x - ((s1105_fVec Q Y : s1105_sumZero Q) : EuclideanSpace ℂ Q) x‖ ^ 2 =
      ∑ x, (s1105_ind Y (x * s) - s1105_ind Y x) ^ 2 :=
    Finset.sum_congr rfl (fun x _ => h1 x)
  rw [h0]
  have h2 : ∑ x, (s1105_ind Y (x * s) - s1105_ind Y x) ^ 2 =
      ∑ x, (s1105_ind Y (x * s) + s1105_ind Y x -
        2 * (s1105_ind Y (x * s) * s1105_ind Y x)) :=
    Finset.sum_congr rfl (fun x _ => s1105_ind_pair_sq Y x s)
  rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum1 : ∑ x, s1105_ind Y (x * s) = (Y.card : ℝ) := by
    have h := (Equiv.sum_comp (Equiv.mulRight s) (s1105_ind Y)).trans (s1105_sum_ind Y)
    simpa [Equiv.coe_mulRight] using h
  have hmul : ∑ x, 2 * (s1105_ind Y (x * s) * s1105_ind Y x) =
      2 * ((Y ∩ Y.image (fun y => y * s⁻¹)).card : ℝ) := by
    rw [← Finset.mul_sum, s1105_sum_mul_ind]
  rw [hsum1, s1105_sum_ind Y, hmul]
  have hcard : ((Y \ Y.image (fun y => y * s⁻¹)).card : ℝ) =
      (Y.card : ℝ) - ((Y ∩ Y.image (fun y => y * s⁻¹)).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_comm,
      Nat.cast_sub (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)]
  rw [hcard]
  ring
lemma s1105_adj_ne_zero {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    (Sigma : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) {q1 q2 : Gamma ⧸ N}
    (h : ∃ s ∈ Sigma, q2 = q1 * QuotientGroup.mk' N s) :
    (egQuotCayley N Sigma hSigma).adj q1 q2 ≠ 0 := by
  classical
  have hunf : (egQuotCayley N Sigma hSigma).adj q1 q2 =
      (if ∃ t ∈ Sigma, q2 = q1 * QuotientGroup.mk' N t then 1 else 0) := rfl
  rw [hunf, if_pos h]
  exact one_ne_zero

lemma s1105_sdiff_card_le_boundary {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)]
    (Sigma : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma)
    (s : Gamma) (hs : s ∈ Sigma) (Y : Finset (Gamma ⧸ N)) :
    (Y \ Y.image (fun y => y * (QuotientGroup.mk' N s)⁻¹)).card ≤
      (egBoundary (egQuotCayley N Sigma hSigma) Y).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun x => x * QuotientGroup.mk' N s) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image] at hx
    obtain ⟨hxY, hximg⟩ := hx
    have hxnot : x * QuotientGroup.mk' N s ∉ Y := by
      intro hcon
      exact hximg ⟨x * QuotientGroup.mk' N s, hcon,
        by simp⟩
    simp only [egBoundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    refine ⟨hxnot, x, hxY, ?_⟩
    exact s1105_adj_ne_zero N Sigma hSigma ⟨s⁻¹, hSigma s hs,
      by simp⟩
  · intro x hx y hy hxy
    exact mul_right_cancel hxy

theorem s1105_kazhdan_expander {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)]
    (Sigma : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) (eps' : ℝ)
    (heps' : 0 < eps') (hK : egKazhdanConst Gamma Sigma eps') :
    egExpander (egQuotCayley N Sigma hSigma) (eps' ^ 2 / 4) := by
  classical
  intro Y hY
  haveI : CompleteSpace (s1105_sumZero (Gamma ⧸ N)) := FiniteDimensional.completeSpace ℂ _
  haveI : Nonempty (Gamma ⧸ N) := ⟨1⟩
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp [egBoundary]
  have hYpos : 0 < Y.card := Finset.card_pos.mpr hYne
  have hcardpos : 0 < Fintype.card (Gamma ⧸ N) := Fintype.card_pos
  have hYlt : Y.card < Fintype.card (Gamma ⧸ N) := by
    have h := hY
    nlinarith
  have hfne : s1105_fVec (Gamma ⧸ N) Y ≠ 0 := by
    intro hzero
    have hnorm : ‖s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 = 0 := by rw [hzero]; simp
    rw [s1105_norm_sq_fVec] at hnorm
    have h1 : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYpos
    have h2 : (0 : ℝ) < 1 - (Y.card : ℝ) / (Fintype.card (Gamma ⧸ N) : ℝ) := by
      rw [sub_pos, div_lt_one (by exact_mod_cast hcardpos)]
      exact_mod_cast hYlt
    nlinarith
  have hrep := hK (H := s1105_sumZero (Gamma ⧸ N)) (rho := s1105_rhoHom N)
  have hstep : ∃ s ∈ Sigma, eps' * ‖s1105_fVec (Gamma ⧸ N) Y‖ ≤
      ‖s1105_rhoHom N s (s1105_fVec (Gamma ⧸ N) Y) - s1105_fVec (Gamma ⧸ N) Y‖ :=
    hrep (s1105_fixed_eq_zero N) (s1105_fVec (Gamma ⧸ N) Y) hfne
  obtain ⟨s, hs, hsineq⟩ := hstep
  have hineq : eps' * ‖s1105_fVec (Gamma ⧸ N) Y‖ ≤
      ‖s1105_rho (Equiv.mulRight (QuotientGroup.mk' N s)) (s1105_fVec (Gamma ⧸ N) Y) -
        s1105_fVec (Gamma ⧸ N) Y‖ := hsineq
  have hsq := s1105_diff_norm_sq (Q := Gamma ⧸ N) Y (QuotientGroup.mk' N s)
  have hbound := s1105_sdiff_card_le_boundary N Sigma hSigma s hs Y
  have hnorm_nonneg : (0 : ℝ) ≤ ‖s1105_fVec (Gamma ⧸ N) Y‖ := norm_nonneg _
  have h1 : eps' ^ 2 * ‖s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 ≤
      ‖s1105_rho (Equiv.mulRight (QuotientGroup.mk' N s)) (s1105_fVec (Gamma ⧸ N) Y) -
        s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 := by
    have h2 : (eps' * ‖s1105_fVec (Gamma ⧸ N) Y‖) ^ 2 ≤
        ‖s1105_rho (Equiv.mulRight (QuotientGroup.mk' N s)) (s1105_fVec (Gamma ⧸ N) Y) -
          s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt heps') hnorm_nonneg) hineq 2
    rwa [mul_pow] at h2
  have hlow := s1105_norm_sq_lower (Q := Gamma ⧸ N) Y hY
  have h3 : eps' ^ 2 * ((Y.card : ℝ) / 2) ≤ eps' ^ 2 * ‖s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hlow (sq_nonneg eps')
  have h4 : 2 * ((Y \ Y.image (fun y => y * (QuotientGroup.mk' N s)⁻¹)).card : ℝ) ≤
      2 * ((egBoundary (egQuotCayley N Sigma hSigma) Y).card : ℝ) := by
    have h : ((Y \ Y.image (fun y => y * (QuotientGroup.mk' N s)⁻¹)).card : ℝ) ≤
        ((egBoundary (egQuotCayley N Sigma hSigma) Y).card : ℝ) := by exact_mod_cast hbound
    linarith
  have h5 : eps' ^ 2 * ((Y.card : ℝ) / 2) ≤
      2 * ((egBoundary (egQuotCayley N Sigma hSigma) Y).card : ℝ) := by
    calc eps' ^ 2 * ((Y.card : ℝ) / 2)
        ≤ eps' ^ 2 * ‖s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 := h3
      _ ≤ ‖s1105_rho (Equiv.mulRight (QuotientGroup.mk' N s)) (s1105_fVec (Gamma ⧸ N) Y) -
            s1105_fVec (Gamma ⧸ N) Y‖ ^ 2 := h1
      _ = 2 * ((Y \ Y.image (fun y => y * (QuotientGroup.mk' N s)⁻¹)).card : ℝ) := hsq
      _ ≤ 2 * ((egBoundary (egQuotCayley N Sigma hSigma) Y).card : ℝ) := h4
  nlinarith

theorem prove_claim_7 : Audit.A7068.claim_7 := by
  intro eps' heps'
  refine ⟨eps' ^ 2 / 4, by positivity, ?_⟩
  intro Gamma _ Sigma hSigma hK iota N hN hfin i
  letI : Fintype (Gamma ⧸ N i) := Fintype.ofFinite _
  letI : DecidableEq (Gamma ⧸ N i) := Classical.decEq _
  haveI : (N i).Normal := hN i
  exact s1105_kazhdan_expander (N i) Sigma hSigma eps' heps' hK

end Sub.S7930
