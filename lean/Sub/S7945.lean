import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7945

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

theorem s1105_rep_expander {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)]
    (Sigma : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) (eps' : ℝ)
    (heps' : 0 < eps')
    (hrep : ∀ v : s1105_sumZero (Gamma ⧸ N), v ≠ 0 →
      ∃ s ∈ Sigma, eps' * ‖v‖ ≤ ‖s1105_rhoHom N s v - v‖) :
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
  have hstep : ∃ s ∈ Sigma, eps' * ‖s1105_fVec (Gamma ⧸ N) Y‖ ≤
      ‖s1105_rhoHom N s (s1105_fVec (Gamma ⧸ N) Y) - s1105_fVec (Gamma ⧸ N) Y‖ :=
    hrep (s1105_fVec (Gamma ⧸ N) Y) hfne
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

theorem s1105_kazhdan_expander {Gamma : Type} [Group Gamma] (N : Subgroup Gamma) [N.Normal]
    [Fintype (Gamma ⧸ N)] [DecidableEq (Gamma ⧸ N)]
    (Sigma : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) (eps' : ℝ)
    (heps' : 0 < eps') (hK : egKazhdanConst Gamma Sigma eps') :
    egExpander (egQuotCayley N Sigma hSigma) (eps' ^ 2 / 4) := by
  have hrep := hK (H := s1105_sumZero (Gamma ⧸ N)) (rho := s1105_rhoHom N)
  exact s1105_rep_expander N Sigma hSigma eps' heps' (fun v hv =>
    hrep (s1105_fixed_eq_zero N) v hv)

lemma s1105_prod_map_inv_reverse {Gamma : Type} [Group Gamma] (l : List Gamma) :
    ((l.map (·⁻¹)).reverse).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.reverse_cons, List.prod_append, ih]
      simp [mul_inv_rev]

lemma s1105_word_exists {Gamma : Type} [Group Gamma] (Sigma : Finset Gamma)
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) :
    ∀ g ∈ Subgroup.closure (Sigma : Set Gamma), ∃ l : List Gamma,
      (∀ x ∈ l, x ∈ Sigma) ∧ l.prod = g := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y hx hy ihx ihy =>
      obtain ⟨lx, hlx, hpx⟩ := ihx
      obtain ⟨ly, hly, hpy⟩ := ihy
      refine ⟨lx ++ ly, ?_, by simp [hpx, hpy]⟩
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hlx z hz
      · exact hly z hz
  | inv x hx ih =>
      obtain ⟨l, hl, hp⟩ := ih
      refine ⟨(l.map (·⁻¹)).reverse, ?_, ?_⟩
      · intro y hy
        rw [List.mem_reverse, List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hSigma z (hl z hz)
      · rw [s1105_prod_map_inv_reverse, hp]

lemma s1105_word_norm {Gamma : Type} [Group Gamma]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (rho : Gamma →* (H ≃ₗᵢ[ℂ] H)) (Sigma : Finset Gamma) (v : H) (M : ℝ)
    (hM : ∀ t ∈ Sigma, ‖rho t v - v‖ ≤ M) :
    ∀ l : List Gamma, (∀ x ∈ l, x ∈ Sigma) → ‖rho l.prod v - v‖ ≤ (l.length : ℝ) * M := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
      intro hl
      have hx : x ∈ Sigma := hl x (by simp)
      have hl' : ∀ y ∈ l, y ∈ Sigma := fun y hy => hl y (by simp [hy])
      have hih := ih hl'
      have hsplit : rho (x :: l).prod v - v =
          (rho x (rho l.prod v) - rho x v) + (rho x v - v) := by
        rw [List.prod_cons, map_mul]
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
        abel
      calc ‖rho (x :: l).prod v - v‖
          = ‖(rho x (rho l.prod v) - rho x v) + (rho x v - v)‖ := by rw [hsplit]
        _ ≤ ‖rho x (rho l.prod v) - rho x v‖ + ‖rho x v - v‖ := norm_add_le _ _
        _ = ‖rho l.prod v - v‖ + ‖rho x v - v‖ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map]
        _ ≤ (l.length : ℝ) * M + M := by
            have hxM : ‖rho x v - v‖ ≤ M := hM x hx
            linarith
        _ = ((l.length + 1 : ℕ) : ℝ) * M := by push_cast; ring


lemma s1105_word_bound {Gamma : Type} [Group Gamma] (Sigma : Finset Gamma)
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma)
    (hgen : Subgroup.closure (Sigma : Set Gamma) = ⊤) (Sigma0 : Finset Gamma) :
    ∃ C : ℕ, ∀ s0 ∈ Sigma0, ∃ l : List Gamma,
      (∀ x ∈ l, x ∈ Sigma) ∧ l.prod = s0 ∧ l.length ≤ C := by
  classical
  have hword : ∀ g ∈ Subgroup.closure (Sigma : Set Gamma), ∃ l : List Gamma,
      (∀ x ∈ l, x ∈ Sigma) ∧ l.prod = g := s1105_word_exists Sigma hSigma
  induction Sigma0 using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨l, hl, hp⟩ := hword a (by rw [hgen]; exact Subgroup.mem_top a)
      refine ⟨C + l.length, ?_⟩
      intro s0 hs0
      rcases Finset.mem_insert.mp hs0 with rfl | hs0
      · exact ⟨l, hl, hp, by omega⟩
      · obtain ⟨l', hl', hp', hlen⟩ := hC s0 hs0
        exact ⟨l', hl', hp', by omega⟩

theorem s1105_kazhdan_of_generates {Gamma : Type} [Group Gamma]
    (Sigma Sigma0 : Finset Gamma) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma)
    (hgen : Subgroup.closure (Sigma : Set Gamma) = ⊤)
    (eps0 : ℝ) (heps0 : 0 < eps0) (hK0 : egKazhdanConst Gamma Sigma0 eps0) :
    ∃ eps : ℝ, 0 < eps ∧ egKazhdanConst Gamma Sigma eps := by
  classical
  obtain ⟨C, hC⟩ := s1105_word_bound Sigma hSigma hgen Sigma0
  have hKpos : (0 : ℝ) < ((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1) := by positivity
  refine ⟨eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)), by positivity, ?_⟩
  intro H _ _ _ rho hfix v hv
  by_contra hcon
  push_neg at hcon
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set M : ℝ := ∑ t ∈ Sigma, ‖rho t v - v‖ with hMdef
  have hM : ∀ t ∈ Sigma, ‖rho t v - v‖ ≤ M := fun t ht =>
    Finset.single_le_sum (f := fun t => ‖rho t v - v‖) (fun t _ => norm_nonneg _) ht
  have hMeps : M ≤ (Sigma.card : ℝ) *
      (eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖) := by
    rw [hMdef]
    calc ∑ t ∈ Sigma, ‖rho t v - v‖
        ≤ ∑ t ∈ Sigma, eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖ :=
          Finset.sum_le_sum (fun t ht => le_of_lt (hcon t ht))
      _ = (Sigma.card : ℝ) *
            (eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨s0, hs0, hs0ineq⟩ := hK0 H rho hfix v hv
  obtain ⟨l, hl, hp, hlen⟩ := hC s0 hs0
  have hle := s1105_word_norm rho Sigma v M hM l hl
  rw [hp] at hle
  have hlen' : (l.length : ℝ) ≤ (C : ℝ) := by exact_mod_cast hlen
  have hratio : (l.length : ℝ) * (Sigma.card : ℝ) /
      (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) < 1 := by
    rw [div_lt_one hKpos]
    have h1 : (l.length : ℝ) * (Sigma.card : ℝ) ≤ (C : ℝ) * (Sigma.card : ℝ) :=
      mul_le_mul_of_nonneg_right hlen' (Nat.cast_nonneg _)
    nlinarith [h1, hlen', Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) Sigma.card]
  have hkey : (l.length : ℝ) * M < eps0 * ‖v‖ := by
    have h2 : (l.length : ℝ) * M ≤ (l.length : ℝ) * ((Sigma.card : ℝ) *
        (eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hMeps (Nat.cast_nonneg _)
    have h3 : (l.length : ℝ) * ((Sigma.card : ℝ) *
        (eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖)) < eps0 * ‖v‖ := by
      have heq : (l.length : ℝ) * ((Sigma.card : ℝ) *
          (eps0 / (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1)) * ‖v‖)) =
          ((l.length : ℝ) * (Sigma.card : ℝ) /
            (((C : ℝ) + 1) * ((Sigma.card : ℝ) + 1))) * (eps0 * ‖v‖) := by
        field_simp
      rw [heq]
      exact mul_lt_of_lt_one_left (mul_pos heps0 hvn) hratio
    linarith
  linarith

theorem prove_claim_9 : Audit.A7068.claim_9 := by
  intro Gamma _ Sigma hSigma hgen hT
  obtain ⟨Sigma0, hSigma0, eps0, heps0, hK0⟩ := hT
  obtain ⟨eps, heps, hK⟩ :=
    s1105_kazhdan_of_generates Sigma Sigma0 hSigma hgen eps0 heps0 hK0
  refine ⟨eps ^ 2 / 4, by positivity, ?_⟩
  intro iota N hN hfin i
  letI : Fintype (Gamma ⧸ N i) := Fintype.ofFinite _
  letI : DecidableEq (Gamma ⧸ N i) := Classical.decEq _
  haveI : (N i).Normal := hN i
  exact s1105_kazhdan_expander (N i) Sigma hSigma eps heps hK

end Sub.S7945
