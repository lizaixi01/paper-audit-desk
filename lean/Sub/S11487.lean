import Mathlib
import Audit.A9075

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11487

open scoped Pointwise BigOperators

private lemma auditAdd_eq {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    Audit.A9075.auditAdd A B = A + B := by
  ext x
  simp only [Audit.A9075.auditAdd, Finset.product_eq_sprod, Finset.mem_image,
    Finset.mem_product, Finset.mem_add, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma auditMul_eq {G : Type*} [Mul G] [DecidableEq G] (A B : Finset G) :
    Audit.A9075.auditMul A B = A * B := by
  ext x
  simp only [Audit.A9075.auditMul, Finset.product_eq_sprod, Finset.mem_image,
    Finset.mem_product, Finset.mem_mul, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma card_smul_field {F : Type*} [Field F] [DecidableEq F]
    (c : F) (hc : c ≠ 0) (A : Finset F) : (c • A).card = A.card := by
  rw [Finset.smul_finset_def]
  exact Finset.card_image_of_injective A (fun _ _ h => mul_left_cancel₀ hc (by simpa [smul_eq_mul] using h))

private lemma overlap_cs {ι α : Type*} [DecidableEq α] (S : Finset ι) (U : Finset α)
    (D : ι → Finset α) (hsub : ∀ a ∈ S, D a ⊆ U) :
    (∑ a ∈ S, ((D a).card : ℝ)) ^ 2 ≤
      (U.card : ℝ) * ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
  let f (a : ι) (x : α) : ℝ := if x ∈ D a then 1 else 0
  let g (x : α) : ℝ := ∑ a ∈ S, f a x
  have hmass : ∑ x ∈ U, g x = ∑ a ∈ S, ((D a).card : ℝ) := by
    simp only [g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [f, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hsub a ha)]
  have henergy : ∑ x ∈ U, (g x) ^ 2 = ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
    simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum_eq : ∑ x ∈ U, f a x * f b x = ∑ x ∈ U, if x ∈ D a ∩ D b then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f, Finset.mem_inter]
      by_cases h1 : x ∈ D a <;> by_cases h2 : x ∈ D b <;> simp [h1, h2]
    calc ∑ x ∈ U, f b x * f a x
        = ∑ x ∈ U, f a x * f b x := Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = ∑ x ∈ U, if x ∈ D a ∩ D b then (1 : ℝ) else 0 := hsum_eq
      _ = ((D a ∩ D b).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (hsub a ha))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rwa [hmass, henergy] at hcs

private lemma anchor_subset {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (K : ℝ) (hA2 : 2 ≤ A.card) (hK : 1 ≤ K)
    (hmul : ((A * A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ a₀ ∈ A, a₀ ≠ 0 ∧ ∃ B ⊆ A.erase 0,
      (A.card : ℝ) ≤ 8 * K * (B.card : ℝ) ∧
      ∀ b ∈ B, (A.card : ℝ) ≤ 8 * K * (((a₀ • A) ∩ (b • A)).card : ℝ) := by
  classical
  let S := A.erase 0
  have hS : A.card ≤ 2 * S.card := by
    by_cases h0 : (0 : F) ∈ A
    · have := Finset.card_erase_of_mem h0
      dsimp only [S]; omega
    · have := Finset.erase_eq_of_notMem h0
      dsimp only [S]; rw [this]; omega
  have hSpos : 0 < S.card := by omega
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hSR : (A.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
  have hsub : ∀ a ∈ S, a • A ⊆ A * A := fun a ha x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    exact Finset.mul_mem_mul (Finset.mem_erase.mp ha).2 hy
  have hcard : ∀ a ∈ S, (a • A).card = A.card := fun a ha =>
    card_smul_field a (Finset.mem_erase.mp ha).1 A
  let row (a : F) : ℝ := ∑ b ∈ S, (((a • A) ∩ (b • A)).card : ℝ)
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image S row (Finset.card_pos.mp hSpos)
  have hcs := overlap_cs S (A * A) (fun a => a • A) hsub
  have hsum_card : ∑ a ∈ S, ((a • A).card : ℝ) = (S.card : ℝ) * (A.card : ℝ) := by
    rw [Finset.sum_congr rfl fun a ha => congrArg Nat.cast (hcard a ha),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_card] at hcs
  have hrow_sum : (∑ a ∈ S, row a) ≤ (S.card : ℝ) * row a₀ := by
    calc ∑ a ∈ S, row a ≤ ∑ _a ∈ S, row a₀ := Finset.sum_le_sum fun a ha => hmax a ha
      _ = (S.card : ℝ) * row a₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrow_ge : (S.card : ℝ) * (A.card : ℝ) ≤ K * row a₀ := by
    have h1 : ((S.card : ℝ) * (A.card : ℝ)) ^ 2 ≤ K * (A.card : ℝ) * ((S.card : ℝ) * row a₀) := by
      calc ((S.card : ℝ) * (A.card : ℝ)) ^ 2
          ≤ ((A * A).card : ℝ) * ∑ a ∈ S, row a := hcs
        _ ≤ (K * (A.card : ℝ)) * ((S.card : ℝ) * row a₀) :=
            mul_le_mul hmul hrow_sum
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (by positivity)
    nlinarith [mul_pos hSposR hApos]
  let B := S.filter fun b => (A.card : ℝ) ≤ 8 * K * (((a₀ • A) ∩ (b • A)).card : ℝ)
  refine ⟨a₀, (Finset.mem_erase.mp ha₀).2, (Finset.mem_erase.mp ha₀).1, B,
    Finset.filter_subset _ _, ?_, fun b hb => (Finset.mem_filter.mp hb).2⟩
  have hsplit : row a₀ =
      (∑ b ∈ B, (((a₀ • A) ∩ (b • A)).card : ℝ)) +
      (∑ b ∈ S \ B, (((a₀ • A) ∩ (b • A)).card : ℝ)) := by
    dsimp only [row]
    have hBS : B ⊆ S := Finset.filter_subset _ S
    rw [← Finset.sum_sdiff hBS, add_comm]
  have hpart1 : ∑ b ∈ B, (((a₀ • A) ∩ (b • A)).card : ℝ) ≤ (B.card : ℝ) * (A.card : ℝ) := by
    calc ∑ b ∈ B, (((a₀ • A) ∩ (b • A)).card : ℝ)
        ≤ ∑ _b ∈ B, (A.card : ℝ) := Finset.sum_le_sum fun b _ => by
          have : ((a₀ • A) ∩ (b • A)).card ≤ (a₀ • A).card := Finset.card_le_card Finset.inter_subset_left
          rw [hcard a₀ ha₀] at this
          exact_mod_cast this
      _ = (B.card : ℝ) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpart2 : ∑ b ∈ S \ B, (((a₀ • A) ∩ (b • A)).card : ℝ) ≤
      (S.card : ℝ) * ((A.card : ℝ) / (8 * K)) := by
    have hKpos : 0 < 8 * K := by linarith
    calc ∑ b ∈ S \ B, (((a₀ • A) ∩ (b • A)).card : ℝ)
        ≤ ∑ _b ∈ S \ B, ((A.card : ℝ) / (8 * K)) := Finset.sum_le_sum fun b hb => by
          have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
          have hbnot : b ∉ B := (Finset.mem_sdiff.mp hb).2
          have hlt : 8 * K * (((a₀ • A) ∩ (b • A)).card : ℝ) < (A.card : ℝ) := by
            by_contra hge
            exact hbnot (Finset.mem_filter.mpr ⟨hbS, le_of_not_gt hge⟩)
          exact (le_div_iff₀' hKpos).mpr hlt.le
      _ = ((S \ B).card : ℝ) * ((A.card : ℝ) / (8 * K)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * ((A.card : ℝ) / (8 * K)) := by
          gcongr
          exact Finset.sdiff_subset
  have hcomb : (S.card : ℝ) * (A.card : ℝ) ≤
      K * ((B.card : ℝ) * (A.card : ℝ) + (S.card : ℝ) * ((A.card : ℝ) / (8 * K))) := by
    calc (S.card : ℝ) * (A.card : ℝ) ≤ K * row a₀ := hrow_ge
      _ ≤ K * ((B.card : ℝ) * (A.card : ℝ) + (S.card : ℝ) * ((A.card : ℝ) / (8 * K))) := by
          rw [hsplit]; gcongr
  have hKne : K ≠ 0 := by linarith
  have hsimp : K * ((B.card : ℝ) * (A.card : ℝ) + (S.card : ℝ) * ((A.card : ℝ) / (8 * K))) =
      K * (B.card : ℝ) * (A.card : ℝ) + (S.card : ℝ) * (A.card : ℝ) / 8 := by
    field_simp
  rw [hsimp] at hcomb
  have h78 : (7 / 8 : ℝ) * (S.card : ℝ) ≤ K * (B.card : ℝ) := by nlinarith
  nlinarith

private def IsGood {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (M : ℝ) (x : F) : Prop :=
  ((A + x • A).card : ℝ) ≤ M * (A.card : ℝ)

private lemma isGood_mono {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {M₁ M₂ : ℝ} {x : F} (h : IsGood A M₁ x) (hle : M₁ ≤ M₂) :
    IsGood A M₂ x :=
  h.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

private lemma isGood_zero {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {M : ℝ} (hA : A.Nonempty) (hM : 1 ≤ M) : IsGood A M 0 := by
  unfold IsGood
  have h0 : (0 : F) • A = {0} := by
    ext z
    simp only [Finset.mem_smul_finset, smul_eq_mul, zero_mul, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨hA.choose, hA.choose_spec, h.symm⟩⟩
  have hA0 : A + {0} = A := by
    ext z
    simp [Finset.mem_add]
  rw [h0, hA0]
  nlinarith [show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _]

private lemma isGood_one {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K : ℝ} (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    IsGood A K 1 := by
  unfold IsGood
  simpa using hadd

private lemma isGood_from_overlap {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K : ℝ} {b : F} (hb : b ≠ 0) (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hov : (A.card : ℝ) ≤ 8 * K * ((A ∩ (b • A)).card : ℝ)) :
    IsGood A (8 * K ^ 3) b := by
  unfold IsGood
  let W := A ∩ (b • A)
  have htri : ((A + b • A).card : ℝ) * (W.card : ℝ) ≤
      ((A + W).card : ℝ) * ((W + b • A).card : ℝ) := by
    exact_mod_cast Finset.ruzsa_triangle_inequality_add_add_add A W (b • A)
  have hAW : ((A + W).card : ℝ) ≤ K * (A.card : ℝ) := by
    have : (A + W).card ≤ (A + A).card :=
      Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_left)
    exact le_trans (by exact_mod_cast this) hadd
  have hWbA : ((W + b • A).card : ℝ) ≤ K * (A.card : ℝ) := by
    have h1 : (W + b • A).card ≤ (b • A + b • A).card :=
      Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_right)
    have h2 : b • A + b • A = b • (A + A) := by
      ext z
      simp only [Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        exact ⟨b * u, ⟨u, hu, rfl⟩, b * v, ⟨v, hv, rfl⟩, by ring⟩
    rw [h2, card_smul_field b hb] at h1
    exact le_trans (by exact_mod_cast h1) hadd
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hKpos : 0 ≤ K := by
    have : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_add_right hA
    nlinarith
  have hmul_le : ((A + b • A).card : ℝ) * (W.card : ℝ) ≤ (K * (A.card : ℝ)) ^ 2 := by
    calc ((A + b • A).card : ℝ) * (W.card : ℝ)
        ≤ ((A + W).card : ℝ) * ((W + b • A).card : ℝ) := htri
      _ ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
          mul_le_mul hAW hWbA (Nat.cast_nonneg _) (by positivity)
      _ = (K * (A.card : ℝ)) ^ 2 := by ring
  have h2 : ((A + b • A).card : ℝ) * (A.card : ℝ) ≤ 8 * K ^ 3 * (A.card : ℝ) * (A.card : ℝ) := by
    calc ((A + b • A).card : ℝ) * (A.card : ℝ)
        ≤ ((A + b • A).card : ℝ) * (8 * K * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hov (Nat.cast_nonneg _)
      _ = 8 * K * (((A + b • A).card : ℝ) * (W.card : ℝ)) := by ring
      _ ≤ 8 * K * (K * (A.card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = 8 * K ^ 3 * (A.card : ℝ) * (A.card : ℝ) := by ring
  nlinarith

private lemma pluennecke_comb {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K : ℝ} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) (m n : ℕ) :
    ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n
  have hprR : ((m • A - n • A).card : ℝ) ≤
      (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hq : (((m • A - n • A).card : ℚ≥0) : ℝ) ≤
        ((((((A + A).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (m + n) * (A.card : ℚ≥0)) : ℚ≥0) : ℝ) :=
      NNRat.cast_le.mpr hpr
    push_cast at hq
    exact hq
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hdiv : ((A + A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hadd
  calc ((m • A - n • A).card : ℝ)
      ≤ (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := hprR
    _ ≤ K ^ (m + n) * (A.card : ℝ) := by gcongr

private lemma isGood_cover {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {M : ℝ} {x : F} (hA : A.Nonempty) (hx : IsGood A M x) :
    ∃ X : Finset F, (X.card : ℝ) ≤ M ∧ x • A ⊆ X + (A - A) := by
  have hcomm : ((x • A + A).card : ℝ) ≤ M * (A.card : ℝ) := by
    rw [add_comm]; exact hx
  obtain ⟨X, _, hXcard, hXcov⟩ := Finset.ruzsa_covering_add hA hcomm
  exact ⟨X, hXcard, hXcov⟩

private lemma card_add_le_mul {F : Type*} [Field F] [DecidableEq F] (X Y : Finset F) :
    ((X + Y).card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
  exact_mod_cast Finset.card_image₂_le (· + ·) X Y

private lemma isGood_add {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K M₁ M₂ : ℝ} {x y : F} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hx : IsGood A M₁ x) (hy : IsGood A M₂ y) :
    IsGood A (M₁ * M₂ * K ^ 5) (x + y) := by
  obtain ⟨X₁, hX₁, hcov₁⟩ := isGood_cover hA hx
  obtain ⟨X₂, hX₂, hcov₂⟩ := isGood_cover hA hy
  unfold IsGood
  have hsub : A + (x + y) • A ⊆ (X₁ + X₂) + (3 • A - 2 • A) := by
    intro z hz
    obtain ⟨a, ha, w, hw, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hw
    have hx' : x * b ∈ X₁ + (A - A) := hcov₁ (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
    have hy' : y * b ∈ X₂ + (A - A) := hcov₂ (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
    obtain ⟨u₁, hu₁, d₁, hd₁, h1⟩ := Finset.mem_add.mp hx'
    obtain ⟨u₂, hu₂, d₂, hd₂, h2⟩ := Finset.mem_add.mp hy'
    obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := Finset.mem_sub.mp hd₁
    obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := Finset.mem_sub.mp hd₂
    refine Finset.mem_add.mpr ⟨u₁ + u₂, Finset.add_mem_add hu₁ hu₂,
      (a + p₁ + p₂) - (q₁ + q₂), ?_, ?_⟩
    · refine Finset.mem_sub.mpr ⟨a + p₁ + p₂, ?_, q₁ + q₂, ?_, rfl⟩
      · have h3A : (3 : ℕ) • A = A + A + A := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [h3A]
        exact Finset.add_mem_add (Finset.add_mem_add ha hp₁) hp₂
      · rw [two_nsmul]
        exact Finset.add_mem_add hq₁ hq₂
    · simp only [smul_eq_mul]
      linear_combination h1 + h2
  have h1 : ((A + (x + y) • A).card : ℝ) ≤ (((X₁ + X₂) + (3 • A - 2 • A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_add_le_mul (X₁ + X₂) (3 • A - 2 • A)
  have h3 := card_add_le_mul X₁ X₂
  have h4 := pluennecke_comb hA hadd 3 2
  have hM₁ : 0 ≤ M₁ := le_trans (Nat.cast_nonneg _) hX₁
  have hM₂ : 0 ≤ M₂ := le_trans (Nat.cast_nonneg _) hX₂
  have hKnn : 0 ≤ K ^ 5 := by
    have : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_add_right hA
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hK0 : 0 ≤ K := by nlinarith
    positivity
  calc ((A + (x + y) • A).card : ℝ)
      ≤ ((X₁ + X₂).card : ℝ) * ((3 • A - 2 • A).card : ℝ) := h1.trans h2
    _ ≤ ((X₁.card : ℝ) * (X₂.card : ℝ)) * (K ^ (3 + 2) * (A.card : ℝ)) :=
        mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity)
    _ ≤ (M₁ * M₂) * (K ^ 5 * (A.card : ℝ)) := by
        have hmul : (X₁.card : ℝ) * (X₂.card : ℝ) ≤ M₁ * M₂ :=
          mul_le_mul hX₁ hX₂ (Nat.cast_nonneg _) hM₁
        exact mul_le_mul_of_nonneg_right hmul (mul_nonneg hKnn (Nat.cast_nonneg _))
    _ = M₁ * M₂ * K ^ 5 * (A.card : ℝ) := by ring

private lemma isGood_neg {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K M : ℝ} {x : F} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hx : IsGood A M x) :
    IsGood A (M * K ^ 3) (-x) := by
  obtain ⟨X, hX, hcov⟩ := isGood_cover hA hx
  unfold IsGood
  have hsub : A + (-x) • A ⊆ (-X) + (2 • A - 1 • A) := by
    intro z hz
    obtain ⟨a, ha, w, hw, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hw
    have hx' : x * b ∈ X + (A - A) := hcov (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
    obtain ⟨u, hu, d, hd, h1⟩ := Finset.mem_add.mp hx'
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_sub.mp hd
    refine Finset.mem_add.mpr ⟨-u, Finset.mem_neg.mpr (by simpa using hu),
      (a + q) - p, ?_, ?_⟩
    · refine Finset.mem_sub.mpr ⟨a + q, ?_, p, ?_, rfl⟩
      · rw [two_nsmul]
        exact Finset.add_mem_add ha hq
      · simpa using hp
    · simp only [smul_eq_mul]
      linear_combination -h1
  have h1 : ((A + (-x) • A).card : ℝ) ≤ (((-X) + (2 • A - 1 • A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_add_le_mul (-X) (2 • A - 1 • A)
  have h3 : ((-X).card : ℝ) = (X.card : ℝ) := by exact_mod_cast Finset.card_neg X
  have h4 := pluennecke_comb hA hadd 2 1
  calc ((A + (-x) • A).card : ℝ)
      ≤ (X.card : ℝ) * ((2 • A - 1 • A).card : ℝ) := by rw [← h3]; exact h1.trans h2
    _ ≤ M * (K ^ (2 + 1) * (A.card : ℝ)) :=
        mul_le_mul hX h4 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hX)
    _ = M * K ^ 3 * (A.card : ℝ) := by ring

private lemma isGood_sub {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K M₁ M₂ : ℝ} {x y : F} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hx : IsGood A M₁ x) (hy : IsGood A M₂ y) :
    IsGood A (M₁ * M₂ * K ^ 8) (x - y) := by
  rw [sub_eq_add_neg]
  have h := isGood_add hA hadd hx (isGood_neg hA hadd hy)
  convert h using 1
  ring

private lemma isGood_mul {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K M₁ M₂ : ℝ} {x y : F} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hx : IsGood A M₁ x) (hy : IsGood A M₂ y) :
    IsGood A (M₁ * M₂ ^ 2 * K ^ 5) (x * y) := by
  obtain ⟨X₁, hX₁, hcov₁⟩ := isGood_cover hA hx
  obtain ⟨X₂, hX₂, hcov₂⟩ := isGood_cover hA hy
  unfold IsGood
  have hsub : A + (x * y) • A ⊆ (y • X₁ + (X₂ - X₂)) + (3 • A - 2 • A) := by
    intro z hz
    obtain ⟨a, ha, w, hw, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hw
    have hx' : x * b ∈ X₁ + (A - A) := hcov₁ (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
    obtain ⟨u₁, hu₁, d₁, hd₁, h1⟩ := Finset.mem_add.mp hx'
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_sub.mp hd₁
    have hyp : y * p ∈ X₂ + (A - A) := hcov₂ (Finset.mem_smul_finset.mpr ⟨p, hp, rfl⟩)
    have hyq : y * q ∈ X₂ + (A - A) := hcov₂ (Finset.mem_smul_finset.mpr ⟨q, hq, rfl⟩)
    obtain ⟨v₁, hv₁, e₁, he₁, h2⟩ := Finset.mem_add.mp hyp
    obtain ⟨v₂, hv₂, e₂, he₂, h3⟩ := Finset.mem_add.mp hyq
    obtain ⟨r₁, hr₁, s₁, hs₁, rfl⟩ := Finset.mem_sub.mp he₁
    obtain ⟨r₂, hr₂, s₂, hs₂, rfl⟩ := Finset.mem_sub.mp he₂
    refine Finset.mem_add.mpr ⟨y * u₁ + (v₁ - v₂),
      Finset.add_mem_add (Finset.mem_smul_finset.mpr ⟨u₁, hu₁, rfl⟩)
        (Finset.sub_mem_sub hv₁ hv₂),
      (a + r₁ + s₂) - (s₁ + r₂), ?_, ?_⟩
    · refine Finset.mem_sub.mpr ⟨a + r₁ + s₂, ?_, s₁ + r₂, ?_, rfl⟩
      · have h3A : (3 : ℕ) • A = A + A + A := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [h3A]
        exact Finset.add_mem_add (Finset.add_mem_add ha hr₁) hs₂
      · rw [two_nsmul]
        exact Finset.add_mem_add hs₁ hr₂
    · simp only [smul_eq_mul]
      linear_combination y * h1 + h2 - h3
  have h1 : ((A + (x * y) • A).card : ℝ) ≤
      (((y • X₁ + (X₂ - X₂)) + (3 • A - 2 • A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_add_le_mul (y • X₁ + (X₂ - X₂)) (3 • A - 2 • A)
  have h3 := card_add_le_mul (y • X₁) (X₂ - X₂)
  have h4 : ((y • X₁).card : ℝ) ≤ (X₁.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have h5 : ((X₂ - X₂).card : ℝ) ≤ (X₂.card : ℝ) * (X₂.card : ℝ) := by
    exact_mod_cast Finset.card_image₂_le (· - ·) X₂ X₂
  have h6 := pluennecke_comb hA hadd 3 2
  have hM₁ : 0 ≤ M₁ := le_trans (Nat.cast_nonneg _) hX₁
  have hM₂ : 0 ≤ M₂ := le_trans (Nat.cast_nonneg _) hX₂
  have hprod : ((y • X₁ + (X₂ - X₂)).card : ℝ) ≤ M₁ * M₂ ^ 2 := by
    calc ((y • X₁ + (X₂ - X₂)).card : ℝ)
        ≤ ((y • X₁).card : ℝ) * ((X₂ - X₂).card : ℝ) := h3
      _ ≤ (X₁.card : ℝ) * ((X₂.card : ℝ) * (X₂.card : ℝ)) :=
          mul_le_mul h4 h5 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ M₁ * (M₂ * M₂) :=
          mul_le_mul hX₁ (mul_le_mul hX₂ hX₂ (Nat.cast_nonneg _) hM₂)
            (by positivity) hM₁
      _ = M₁ * M₂ ^ 2 := by ring
  calc ((A + (x * y) • A).card : ℝ)
      ≤ ((y • X₁ + (X₂ - X₂)).card : ℝ) * ((3 • A - 2 • A).card : ℝ) := h1.trans h2
    _ ≤ (M₁ * M₂ ^ 2) * (K ^ (3 + 2) * (A.card : ℝ)) :=
        mul_le_mul hprod h6 (Nat.cast_nonneg _) (by positivity)
    _ = M₁ * M₂ ^ 2 * K ^ 5 * (A.card : ℝ) := by ring

private lemma cs_dilate {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (U V : Finset E) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ ξ : E, ξ ≠ 0 ∧
      ((U.card : ℝ) * (V.card : ℝ)) ^ 2 ≤
        ((U + ξ • V).card : ℝ) *
          ((U.card : ℝ) * (V.card : ℝ) +
            ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) := by
  let S : Finset E := Finset.univ.erase 0
  have hScard : S.card = Fintype.card E - 1 := by
    simp [S, Finset.card_erase_of_mem]
  have hq2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
  have hSpos : 0 < S.card := by omega
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hSR : (S.card : ℝ) = (Fintype.card E : ℝ) - 1 := by
    rw [hScard]; exact Nat.cast_sub (by omega)
  let r (ξ x : E) : ℕ := ((U ×ˢ V).filter fun p => p.1 + ξ * p.2 = x).card
  have hsum_r : ∀ ξ : E, ∑ x ∈ U + ξ • V, (r ξ x : ℝ) = (U.card : ℝ) * (V.card : ℝ) := by
    intro ξ
    have hnat : ∑ x ∈ U + ξ • V, r ξ x = (U ×ˢ V).card := by
      have hmaps : ∀ p ∈ U ×ˢ V, p.1 + ξ * p.2 ∈ U + ξ • V := fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.add_mem_add h1 (Finset.mem_smul_finset.mpr ⟨p.2, h2, rfl⟩)
      rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    rw [← Nat.cast_sum, hnat, Finset.card_product, Nat.cast_mul]
  have hsum_r2 : ∀ ξ : E, (∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2) =
      (((U ×ˢ V) ×ˢ (U ×ˢ V)).filter
        fun q => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
    intro ξ
    have hnat : ∑ x ∈ U + ξ • V, (r ξ x) ^ 2 =
        (((U ×ˢ V) ×ˢ (U ×ˢ V)).filter
          fun q => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
      have hsq : ∀ x, (r ξ x) ^ 2 =
          (((U ×ˢ V).filter fun p => p.1 + ξ * p.2 = x) ×ˢ
           ((U ×ˢ V).filter fun p => p.1 + ξ * p.2 = x)).card := fun x => by
        rw [Finset.card_product, sq]
      simp_rw [hsq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨p₁, p₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨x, _, ⟨hp₁, h1⟩, ⟨hp₂, h2⟩⟩
          exact ⟨⟨hp₁, hp₂⟩, h1.trans h2.symm⟩
        · rintro ⟨⟨hp₁, hp₂⟩, heq⟩
          refine ⟨p₁.1 + ξ * p₁.2, ?_, ⟨hp₁, rfl⟩, ⟨hp₂, heq.symm⟩⟩
          exact Finset.add_mem_add hp₁.1 (Finset.mem_smul_finset.mpr ⟨p₁.2, hp₁.2, rfl⟩)
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨p₁, p₂⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hxy (h1.1.2.symm.trans h2.1.2)
    exact_mod_cast hnat
  have htot : (∑ ξ ∈ S, ∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2) ≤
      (S.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) +
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
    simp_rw [hsum_r2]
    have hswap : (∑ ξ ∈ S, (((U ×ˢ V) ×ˢ (U ×ˢ V)).filter
        fun q => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card) =
        ∑ q ∈ (U ×ˢ V) ×ˢ (U ×ˢ V),
          (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hbound : ∑ q ∈ (U ×ˢ V) ×ˢ (U ×ˢ V),
        (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card ≤
        S.card * (U.card * V.card) + (U.card * V.card) ^ 2 := by
      let P := U ×ˢ V
      have hdiag : (P ×ˢ P).filter (fun q => q.1 = q.2) = P.image (fun p => (p, p)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨p, hp, rfl, rfl⟩; exact ⟨⟨hp, hp⟩, rfl⟩
      have hsplit : ∑ q ∈ P ×ˢ P,
            (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card =
          (∑ q ∈ (P ×ˢ P).filter (fun q => q.1 = q.2),
            (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card) +
          (∑ q ∈ (P ×ˢ P).filter (fun q => q.1 ≠ q.2),
            (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have h1 : ∑ q ∈ (P ×ˢ P).filter (fun q => q.1 = q.2),
          (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card ≤
          S.card * (U.card * V.card) := by
        calc ∑ q ∈ (P ×ˢ P).filter (fun q => q.1 = q.2),
              (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card
            ≤ ∑ _q ∈ (P ×ˢ P).filter (fun q => q.1 = q.2), S.card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
          _ = ((P ×ˢ P).filter (fun q => q.1 = q.2)).card * S.card := by simp
          _ = P.card * S.card := by
              rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          _ = S.card * (U.card * V.card) := by rw [Finset.card_product, mul_comm]
      have h2 : ∑ q ∈ (P ×ˢ P).filter (fun q => q.1 ≠ q.2),
          (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card ≤
          (U.card * V.card) ^ 2 := by
        have hle1 : ∀ q ∈ (P ×ˢ P).filter (fun q => q.1 ≠ q.2),
            (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card ≤ 1 := by
          intro q hq
          have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
          rw [Finset.card_le_one]
          intro ξ₁ hξ₁ ξ₂ hξ₂
          have e1 := (Finset.mem_filter.mp hξ₁).2
          have e2 := (Finset.mem_filter.mp hξ₂).2
          by_cases hv : q.1.2 = q.2.2
          · exfalso
            have hu : q.1.1 = q.2.1 := by rw [hv] at e1; exact add_right_cancel e1
            exact hne (Prod.ext hu hv)
          · have hsub : (ξ₁ - ξ₂) * (q.1.2 - q.2.2) = 0 := by linear_combination e1 - e2
            rcases mul_eq_zero.mp hsub with h0 | h0
            · exact sub_eq_zero.mp h0
            · exact absurd (sub_eq_zero.mp h0) hv
        calc ∑ q ∈ (P ×ˢ P).filter (fun q => q.1 ≠ q.2),
              (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card
            ≤ ∑ _q ∈ (P ×ˢ P).filter (fun q => q.1 ≠ q.2), 1 := Finset.sum_le_sum hle1
          _ = ((P ×ˢ P).filter (fun q => q.1 ≠ q.2)).card := by simp
          _ ≤ (P ×ˢ P).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (U.card * V.card) ^ 2 := by rw [Finset.card_product, Finset.card_product, sq]
      omega
    rw [← Nat.cast_sum, hswap]
    exact_mod_cast hbound
  obtain ⟨ξ, hξS, hmin⟩ :=
    Finset.exists_min_image S (fun ξ => ∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2)
      (Finset.card_pos.mp hSpos)
  have hξne : ξ ≠ 0 := (Finset.mem_erase.mp hξS).1
  have havg : (S.card : ℝ) * (∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2) ≤
      (S.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) + ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
    calc (S.card : ℝ) * (∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2)
        = ∑ _η ∈ S, ∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ η ∈ S, ∑ x ∈ U + η • V, (r η x : ℝ) ^ 2 := Finset.sum_le_sum fun η hη => hmin η hη
      _ ≤ _ := htot
  have hE2 : (∑ x ∈ U + ξ • V, (r ξ x : ℝ) ^ 2) ≤
      (U.card : ℝ) * (V.card : ℝ) +
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) := by
    rw [← hSR]
    have := (le_div_iff₀' hSposR).mpr havg
    have hrhs : ((S.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) +
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2) / (S.card : ℝ) =
        (U.card : ℝ) * (V.card : ℝ) + ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / (S.card : ℝ) := by
      field_simp
    rwa [hrhs] at this
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U + ξ • V) (fun _ => (1 : ℝ)) (fun x => (r ξ x : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_r] at hcs
  refine ⟨ξ, hξne, hcs.trans (mul_le_mul_of_nonneg_left hE2 (Nat.cast_nonneg _))⟩

private def LinSurj {F : Type*} [Field F] (D : Finset F) (r : ℕ) : Prop :=
  ∃ v : Fin r → F, ∀ y : F, ∃ d : Fin r → F, (∀ i, d i ∈ D) ∧ ∑ i, d i * v i = y

private lemma surj_of_half {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U : Finset F) (hU : (Fintype.card F : ℝ) / 2 < (U.card : ℝ)) :
    U + U = Finset.univ := by
  ext y
  simp only [Finset.mem_univ, iff_true]
  let V := U.image (fun u => y - u)
  have hVcard : V.card = U.card :=
    Finset.card_image_of_injective _ (fun a b h => sub_right_injective h)
  have hnotdisj : ¬ Disjoint U V := by
    intro hdisj
    have hle : (U ∪ V).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hVcard] at hle
    have hleR : (U.card : ℝ) + (U.card : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨u, huU, huV⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨v, hvU, huv⟩ := Finset.mem_image.mp huV
  exact Finset.mem_add.mpr ⟨u, huU, v, hvU, by linear_combination -huv⟩

private lemma cs_dilate_lower {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (U V : Finset E) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ ξ : E, ξ ≠ 0 ∧
      min ((U.card : ℝ) * (V.card : ℝ) / 2) (((Fintype.card E : ℝ) - 1) / 2) ≤
        ((U + ξ • V).card : ℝ) := by
  obtain ⟨ξ, hξ, hcs⟩ := cs_dilate U V hU hV
  refine ⟨ξ, hξ, ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq1 : (0 : ℝ) < (Fintype.card E : ℝ) - 1 := by linarith
  have hUVpos : (0 : ℝ) < (U.card : ℝ) * (V.card : ℝ) := by
    have : 0 < U.card := hU.card_pos
    have : 0 < V.card := hV.card_pos
    positivity
  by_cases hle : (U.card : ℝ) * (V.card : ℝ) ≤ (Fintype.card E : ℝ) - 1
  · have hden : (U.card : ℝ) * (V.card : ℝ) +
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) ≤
        2 * ((U.card : ℝ) * (V.card : ℝ)) := by
      have : ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) ≤
          (U.card : ℝ) * (V.card : ℝ) := by
        rw [div_le_iff₀ hq1]; nlinarith
      linarith
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
    exact le_trans (min_le_left _ _) (by nlinarith)
  · push_neg at hle
    have hden : (U.card : ℝ) * (V.card : ℝ) +
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) ≤
        2 * (((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) := by
      have : (U.card : ℝ) * (V.card : ℝ) ≤
          ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) := by
        rw [le_div_iff₀ hq1]; nlinarith
      linarith
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
    have h2 : ((U.card : ℝ) * (V.card : ℝ)) ^ 2 * ((Fintype.card E : ℝ) - 1) ≤
        ((U + ξ • V).card : ℝ) * (2 * ((U.card : ℝ) * (V.card : ℝ)) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hq1.le
      have hsimp : 2 * (((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) *
          ((Fintype.card E : ℝ) - 1) = 2 * ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := by field_simp
      nlinarith
    exact le_trans (min_le_right _ _) (by nlinarith [sq_pos_of_pos hUVpos])

private lemma cs_dilate_boost {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (U V : Finset E) (hU : U.Nonempty) (hV : V.Nonempty)
    (hq : 16 ≤ Fintype.card E)
    (hbig : 3 * ((Fintype.card E : ℝ) - 1) ≤ (U.card : ℝ) * (V.card : ℝ)) :
    ∃ ξ : E, ξ ≠ 0 ∧ (Fintype.card E : ℝ) / 2 < ((U + ξ • V).card : ℝ) := by
  obtain ⟨ξ, hξ, hcs⟩ := cs_dilate U V hU hV
  refine ⟨ξ, hξ, ?_⟩
  have hqR : (16 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (Fintype.card E : ℝ) - 1 := by linarith
  have hUVpos : (0 : ℝ) < (U.card : ℝ) * (V.card : ℝ) := by linarith
  have hden : (U.card : ℝ) * (V.card : ℝ) +
      ((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1) ≤
      (4 / 3 : ℝ) * (((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) := by
    have : (U.card : ℝ) * (V.card : ℝ) ≤
        (1 / 3 : ℝ) * (((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hq1]; nlinarith
    linarith
  have h1 := hcs.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
  have h2 : ((U.card : ℝ) * (V.card : ℝ)) ^ 2 * ((Fintype.card E : ℝ) - 1) ≤
      ((U + ξ • V).card : ℝ) * ((4 / 3 : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h1 hq1.le
    have hsimp : (4 / 3 : ℝ) * (((U.card : ℝ) * (V.card : ℝ)) ^ 2 / ((Fintype.card E : ℝ) - 1)) *
        ((Fintype.card E : ℝ) - 1) = (4 / 3 : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
      field_simp
    nlinarith
  have h3 : (3 / 4 : ℝ) * ((Fintype.card E : ℝ) - 1) ≤ ((U + ξ • V).card : ℝ) := by
    nlinarith [sq_pos_of_pos hUVpos]
  linarith

private lemma build_initial_surj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset F) (δ : ℝ) (hδ0 : 0 < δ) (hB0 : 0 ∈ B)
    (hBcard : 64 ≤ B.card) (hFq : 16 ≤ Fintype.card F)
    (hBpow : 2 * (Fintype.card F : ℝ) ^ (δ / 4) ≤ (B.card : ℝ)) :
    LinSurj B (2 * (Nat.ceil (4 / δ) + 2)) := by
  have hqR : (16 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFq
  have hBR : (64 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
  have hBne : B.Nonempty := ⟨0, hB0⟩
  have hgrow : ∀ j : ℕ,
      ∃ (v : Fin (j + 1) → F) (U : Finset F),
        (∀ y ∈ U, ∃ d : Fin (j + 1) → F, (∀ i, d i ∈ B) ∧ ∑ i, d i * v i = y) ∧
        min (((Fintype.card F : ℝ) - 1) / 2)
          ((Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4))) ≤ (U.card : ℝ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => 1, B, fun y hy => ⟨fun _ => y, fun _ => hy, by simp⟩, ?_⟩
      refine le_trans (min_le_right _ _) ?_
      have : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (δ / 4) := by positivity
      simpa using (show (Fintype.card F : ℝ) ^ (δ / 4) ≤ (B.card : ℝ) by linarith)
    | succ j ih =>
      obtain ⟨v, U, hUrep, hUsize⟩ := ih
      have hUne : U.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.card_empty, Nat.cast_zero] at hUsize
        have h1 : (0 : ℝ) < ((Fintype.card F : ℝ) - 1) / 2 := by linarith
        have h2 : (0 : ℝ) < (Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4)) := by positivity
        exact absurd hUsize (not_le_of_gt (lt_min h1 h2))
      obtain ⟨ξ, _, hdil⟩ := cs_dilate_lower U B hUne hBne
      let v' : Fin (j + 2) → F := Fin.snoc v ξ
      let U' := U + ξ • B
      have hU'rep : ∀ y ∈ U', ∃ d : Fin (j + 2) → F, (∀ i, d i ∈ B) ∧ ∑ i, d i * v' i = y := by
        intro y hy
        obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hy
        obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hw
        obtain ⟨d, hd, hsum⟩ := hUrep u hu
        refine ⟨Fin.snoc d b, fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun k => ?_) i
          · simp [hb]
          · simp [hd k]
        · rw [Fin.sum_univ_castSucc]
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last, hsum, smul_eq_mul]
          ring
      have hUsub : U ⊆ U' := fun u hu =>
        Finset.mem_add.mpr ⟨u, hu, 0, Finset.mem_smul_finset.mpr ⟨0, hB0, by simp⟩, by simp⟩
      have hUleU' : (U.card : ℝ) ≤ (U'.card : ℝ) := by exact_mod_cast Finset.card_le_card hUsub
      refine ⟨v', U', hU'rep, ?_⟩
      by_cases halready : ((Fintype.card F : ℝ) - 1) / 2 ≤ (U.card : ℝ)
      · exact le_trans (min_le_left _ _) (halready.trans hUleU')
      · have hUge : (Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4)) ≤ (U.card : ℝ) := by
          rcases min_cases (((Fintype.card F : ℝ) - 1) / 2)
              ((Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4))) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm] at hUsize; exact absurd hUsize halready
          · rwa [hm] at hUsize
        rcases min_cases ((U.card : ℝ) * (B.card : ℝ) / 2)
            (((Fintype.card F : ℝ) - 1) / 2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hdil
          refine le_trans (min_le_right _ _) ?_
          have hexp : (Fintype.card F : ℝ) ^ (((j + 2 : ℕ) : ℝ) * (δ / 4)) =
              (Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4)) *
              (Fintype.card F : ℝ) ^ (δ / 4) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1; push_cast; ring
          rw [hexp]
          have hBhalf : (Fintype.card F : ℝ) ^ (δ / 4) ≤ (B.card : ℝ) / 2 := by linarith
          calc (Fintype.card F : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (δ / 4)) *
                  (Fintype.card F : ℝ) ^ (δ / 4)
              ≤ (U.card : ℝ) * ((B.card : ℝ) / 2) :=
                mul_le_mul hUge hBhalf (by positivity) (Nat.cast_nonneg _)
            _ = (U.card : ℝ) * (B.card : ℝ) / 2 := by ring
            _ ≤ (U'.card : ℝ) := hdil
        · rw [hm] at hdil
          exact le_trans (min_le_left _ _) hdil
  let m := Nat.ceil (4 / δ)
  obtain ⟨v₀, U₀, hU₀rep, hU₀size⟩ := hgrow m
  have hexp1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (δ / 4) := by
    have hm : 4 / δ ≤ (m : ℝ) := Nat.le_ceil (4 / δ)
    have hmul : (4 / δ) * (δ / 4) ≤ (m : ℝ) * (δ / 4) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have h1 : (4 / δ) * (δ / 4) = 1 := by field_simp
    have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hpow_ge : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (δ / 4)) := by
    calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Fintype.card F : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (δ / 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1
  have hU₀ge : ((Fintype.card F : ℝ) - 1) / 2 ≤ (U₀.card : ℝ) := by
    refine le_trans ?_ hU₀size
    exact le_min le_rfl (by linarith)
  have hU₀ne : U₀.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (U₀.card : ℝ) := by linarith
    exact_mod_cast this)
  have hbig : 3 * ((Fintype.card F : ℝ) - 1) ≤ (U₀.card : ℝ) * (B.card : ℝ) := by nlinarith
  obtain ⟨ξ₁, _, hU₁gt⟩ := cs_dilate_boost U₀ B hU₀ne hBne hFq hbig
  let v₁ : Fin (m + 2) → F := Fin.snoc v₀ ξ₁
  let U₁ := U₀ + ξ₁ • B
  have hU₁rep : ∀ y ∈ U₁, ∃ d : Fin (m + 2) → F, (∀ i, d i ∈ B) ∧ ∑ i, d i * v₁ i = y := by
    intro y hy
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hw
    obtain ⟨d, hd, hsum⟩ := hU₀rep u hu
    refine ⟨Fin.snoc d b, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [hb]
      · simp [hd k]
    · rw [Fin.sum_univ_castSucc]
      simp only [v₁, Fin.snoc_castSucc, Fin.snoc_last, hsum, smul_eq_mul]
      ring
  have hall : U₁ + U₁ = Finset.univ := surj_of_half U₁ hU₁gt
  let e : Fin (2 * (m + 2)) ≃ Fin (m + 2) ⊕ Fin (m + 2) :=
    (finCongr (two_mul (m + 2))).trans finSumFinEquiv.symm
  refine ⟨fun i => Sum.elim v₁ v₁ (e i), fun y => ?_⟩
  have hy : y ∈ U₁ + U₁ := by rw [hall]; exact Finset.mem_univ y
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hy
  obtain ⟨d₁, hd₁, hs₁⟩ := hU₁rep u₁ hu₁
  obtain ⟨d₂, hd₂, hs₂⟩ := hU₁rep u₂ hu₂
  refine ⟨fun i => Sum.elim d₁ d₂ (e i), fun i => ?_, ?_⟩
  · cases h : e i with
    | inl k => simpa [h] using hd₁ k
    | inr k => simpa [h] using hd₂ k
  · rw [Fintype.sum_equiv e _ (fun s => Sum.elim d₁ d₂ s * Sum.elim v₁ v₁ s) (fun _ => rfl)]
    simp [Fintype.sum_sum_type, hs₁, hs₂]

private def polyStep {F : Type*} [Field F] [DecidableEq F] (D : Finset F) : Finset F :=
  D * (D - D) - D * (D - D)

private lemma subset_polyStep {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} (h0 : 0 ∈ D) (h1 : 1 ∈ D) : D ⊆ polyStep D := by
  intro x hx
  unfold polyStep
  refine Finset.mem_sub.mpr ⟨x * (1 - 0),
    Finset.mul_mem_mul hx (Finset.sub_mem_sub h1 h0),
    0 * (0 - 0),
    Finset.mul_mem_mul h0 (Finset.sub_mem_sub h0 h0), by ring⟩

private lemma reduce_rank_of_not_inj {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {r : ℕ} (v : Fin (r + 1) → F)
    (hsurj : ∀ y : F, ∃ d : Fin (r + 1) → F, (∀ i, d i ∈ D) ∧ ∑ i, d i * v i = y)
    (hnotinj : ∃ d₁ d₂ : Fin (r + 1) → F, (∀ i, d₁ i ∈ D) ∧ (∀ i, d₂ i ∈ D) ∧
      d₁ ≠ d₂ ∧ ∑ i, d₁ i * v i = ∑ i, d₂ i * v i) :
    LinSurj (polyStep D) r := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hne, heq⟩ := hnotinj
  have hex : ∃ j : Fin (r + 1), d₁ j ≠ d₂ j := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hdiff : d₁ j - d₂ j ≠ 0 := sub_ne_zero.mpr hj
  have hrel : (d₁ j - d₂ j) * v j =
      - ∑ i ∈ Finset.univ.erase j, (d₁ i - d₂ i) * v i := by
    have h0 : ∑ i : Fin (r + 1), (d₁ i - d₂ i) * v i = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
    linear_combination h0
  refine ⟨fun k => v (j.succAbove k), fun y => ?_⟩
  obtain ⟨a, ha, hsum⟩ := hsurj (y / (d₁ j - d₂ j))
  refine ⟨fun k =>
      a (j.succAbove k) * (d₁ j - d₂ j) - a j * (d₁ (j.succAbove k) - d₂ (j.succAbove k)),
    fun k => ?_, ?_⟩
  · exact Finset.sub_mem_sub
      (Finset.mul_mem_mul (ha _) (Finset.sub_mem_sub (hd₁ j) (hd₂ j)))
      (Finset.mul_mem_mul (ha j) (Finset.sub_mem_sub (hd₁ _) (hd₂ _)))
  · have hmul : (d₁ j - d₂ j) * (y / (d₁ j - d₂ j)) = y := mul_div_cancel₀ y hdiff
    have h1 : y = (d₁ j - d₂ j) * ∑ i : Fin (r + 1), a i * v i := by
      rw [hsum, hmul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add,
      show (d₁ j - d₂ j) * (a j * v j) = a j * ((d₁ j - d₂ j) * v j) by ring,
      hrel, mul_neg, Finset.mul_sum, Finset.mul_sum]
    have hsum_succ : ∀ g : Fin (r + 1) → F,
        ∑ k : Fin r, g (j.succAbove k) = ∑ i ∈ Finset.univ.erase j, g i := fun g => by
      have h := Fin.sum_univ_succAbove g j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      exact (add_left_cancel h).symm
    change ∑ k : Fin r,
        (a (j.succAbove k) * (d₁ j - d₂ j) - a j * (d₁ (j.succAbove k) - d₂ (j.succAbove k))) *
          v (j.succAbove k) = _
    rw [hsum_succ (fun i => (a i * (d₁ j - d₂ j) - a j * (d₁ i - d₂ i)) * v i),
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma finset_to_subfield {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (h0 : 0 ∈ D) (h1 : 1 ∈ D)
    (hadd : D + D = D) (hmul : D * D = D) :
    ∃ G : Subfield F, ∀ x : F, x ∈ G ↔ x ∈ D := by
  have hadd_mem : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D := fun x hx y hy => by
    rw [← hadd]; exact Finset.add_mem_add hx hy
  have hmul_mem : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := fun x hx y hy => by
    rw [← hmul]; exact Finset.mul_mem_mul hx hy
  have hneg_mem : ∀ x ∈ D, -x ∈ D := by
    intro x hx
    have hmaps : Set.MapsTo (fun y => x + y) (D : Set F) (D : Set F) :=
      fun y hy => hadd_mem x hx y hy
    have hinj : Set.InjOn (fun y => x + y) (D : Set F) :=
      fun _ _ _ _ h => add_left_cancel h
    have hsurj : Set.SurjOn (fun y => x + y) (D : Set F) (D : Set F) :=
      Finset.surjOn_of_injOn_of_card_le (fun y => x + y) hmaps hinj le_rfl
    obtain ⟨y, hy, hxy⟩ := hsurj h0
    have hyx : y = -x := by linear_combination hxy
    rwa [← hyx]
  have hinv_mem : ∀ x ∈ D, x⁻¹ ∈ D := by
    intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using h0
    · have hmaps : Set.MapsTo (fun y => x * y) (D : Set F) (D : Set F) :=
        fun y hy => hmul_mem x hx y hy
      have hinj : Set.InjOn (fun y => x * y) (D : Set F) :=
        fun _ _ _ _ h => mul_left_cancel₀ hx0 h
      have hsurj : Set.SurjOn (fun y => x * y) (D : Set F) (D : Set F) :=
        Finset.surjOn_of_injOn_of_card_le (fun y => x * y) hmaps hinj le_rfl
      obtain ⟨y, hy, hxy⟩ := hsurj h1
      have hyx : y = x⁻¹ := by
        dsimp only at hxy
        calc y = x⁻¹ * (x * y) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
          _ = x⁻¹ := by rw [hxy, mul_one]
      rwa [← hyx]
  refine ⟨{
    carrier := (D : Set F)
    mul_mem' := fun {a b} ha hb => hmul_mem a ha b hb
    one_mem' := h1
    add_mem' := fun {a b} ha hb => hadd_mem a ha b hb
    zero_mem' := h0
    neg_mem' := fun {a} ha => hneg_mem a ha
    inv_mem' := fun {a} ha => hinv_mem a ha
  }, fun _ => Iff.rfl⟩

private lemma polyStep_good {F : Type*} [Field F] [DecidableEq F]
    {A D : Finset F} {K : ℝ} {e : ℕ} (hA : A.Nonempty)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hD : ∀ x ∈ D, IsGood A (K ^ e) x) :
    ∀ x ∈ polyStep D, IsGood A (K ^ (10 * e + 50)) x := by
  intro x hx
  unfold polyStep at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
  have hprod_good : ∀ z ∈ D * (D - D), IsGood A (K ^ (5 * e + 21)) z := by
    intro z hz
    obtain ⟨a, ha, w, hw, rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sub.mp hw
    have hbc := isGood_sub hA hadd (hD b hb) (hD c hc)
    have hm := isGood_mul hA hadd (hD a ha) hbc
    convert hm using 1
    ring
  have hsub := isGood_sub hA hadd (hprod_good u hu) (hprod_good v hv)
  convert hsub using 1
  ring

private def goodExp : ℕ → ℕ → ℕ
  | 0, e => e
  | r + 1, e => goodExp r (10 * (3 * e + 5) + 50)

private lemma goodExp_le_step (r e : ℕ) : e ≤ goodExp r e := by
  induction r generalizing e with
  | zero => exact le_rfl
  | succ r ih =>
    exact le_trans (by omega) (ih _)

private lemma extract_good_subfield {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A : Finset F} {K : ℝ} (hA : A.Nonempty) (hK : 1 ≤ K)
    (hadd : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∀ (r e : ℕ) (D : Finset F), 1 ≤ r → 0 ∈ D → 1 ∈ D →
      (∀ x ∈ D, IsGood A (K ^ e) x) → LinSurj D r →
      ∃ G : Subfield F, (∀ x ∈ D, x ∈ G) ∧ ∀ x ∈ G, IsGood A (K ^ goodExp r e) x := by
  intro r
  induction r with
  | zero => intro _ _ hr; omega
  | succ r ih =>
    intro e D _ h0 h1 hD hsurj
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨v, hv⟩ := hsurj
      have hDall : ∀ y : F, y ∈ D → y ∈ (⊤ : Subfield F) := fun _ _ => trivial
      have hv0 : v 0 ≠ 0 := by
        intro hz
        obtain ⟨d, _, hd⟩ := hv (1 : F)
        rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hd
        simp [hz] at hd
      have hgood_all : ∀ y : F, IsGood A (K ^ goodExp 1 e) y := by
        intro y
        obtain ⟨d, hd, hdy⟩ := hv (y * v 0)
        rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hdy
        have hyd : d 0 = y := mul_right_cancel₀ hv0 hdy
        have hdy_mem : y ∈ D := hyd ▸ hd 0
        have he_le : e ≤ goodExp 1 e := goodExp_le_step 1 e
        exact isGood_mono (hD y hdy_mem) (pow_le_pow_right₀ hK he_le)
      exact ⟨⊤, hDall, fun x _ => hgood_all x⟩
    · have hr1 : 1 ≤ r := by omega
      by_cases hclosed : D + D = D ∧ D * D = D
      · obtain ⟨G, hG⟩ := finset_to_subfield D h0 h1 hclosed.1 hclosed.2
        refine ⟨G, fun x hx => (hG x).mpr hx, fun x hx => ?_⟩
        exact isGood_mono (hD x ((hG x).mp hx)) (pow_le_pow_right₀ hK (goodExp_le_step (r + 1) e))
      · obtain ⟨v, hv⟩ := hsurj
        have hex_notinj : ∃ D₁ : Finset F, D ⊆ D₁ ∧ 0 ∈ D₁ ∧ 1 ∈ D₁ ∧
            (∀ x ∈ D₁, IsGood A (K ^ (3 * e + 5)) x) ∧
            (∃ d₁ d₂ : Fin (r + 1) → F, (∀ i, d₁ i ∈ D₁) ∧ (∀ i, d₂ i ∈ D₁) ∧
              d₁ ≠ d₂ ∧ ∑ i, d₁ i * v i = ∑ i, d₂ i * v i) := by
          by_cases hni : ∃ d₁ d₂ : Fin (r + 1) → F, (∀ i, d₁ i ∈ D) ∧ (∀ i, d₂ i ∈ D) ∧
              d₁ ≠ d₂ ∧ ∑ i, d₁ i * v i = ∑ i, d₂ i * v i
          · exact ⟨D, Finset.Subset.refl _, h0, h1,
              fun x hx => isGood_mono (hD x hx) (pow_le_pow_right₀ hK (by omega)), hni⟩
          · have hcard_eq : D.card ^ (r + 1) = Fintype.card F := by
              let f : (Fin (r + 1) → D) → F := fun d => ∑ i, (d i).1 * v i
              have hfinj : Function.Injective f := by
                intro a b hab
                by_contra hne
                refine hni ⟨fun i => (a i).1, fun i => (b i).1,
                  fun i => (a i).2, fun i => (b i).2, ?_, hab⟩
                intro heq
                exact hne (funext fun i => Subtype.ext (congrFun heq i))
              have hfsurj : Function.Surjective f := fun y => by
                obtain ⟨d, hd, hsum⟩ := hv y
                exact ⟨fun i => ⟨d i, hd i⟩, hsum⟩
              have hcard := Fintype.card_of_bijective ⟨hfinj, hfsurj⟩
              simpa using hcard
            have hnotboth : ¬ (D + D = D) ∨ ¬ (D * D = D) := not_and_or.mp hclosed
            rcases hnotboth with hna | hnm
            · have hsub : D ⊆ D + D := fun x hx =>
                Finset.mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩
              have hlt : D.card < (D + D).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hna he.symm⟩)
              have hlt_pow : Fintype.card F < (D + D).card ^ (r + 1) := by
                rw [← hcard_eq]
                exact Nat.pow_lt_pow_left hlt (by omega)
              have hcard_lt : Fintype.card F < Fintype.card (Fin (r + 1) → ↥(D + D)) := by
                simpa using hlt_pow
              obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
                (fun d : Fin (r + 1) → ↥(D + D) => ∑ i, (d i).1 * v i) hcard_lt
              refine ⟨D + D, hsub, hsub h0, hsub h1, ?_,
                fun i => (a i).1, fun i => (b i).1, fun i => (a i).2, fun i => (b i).2, ?_, hfeq⟩
              · intro x hx
                obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hx
                have hg := isGood_add hA hadd (hD u hu) (hD w hw)
                have hpow : K ^ e * K ^ e * K ^ 5 ≤ K ^ (3 * e + 5) := by
                  rw [← pow_add, ← pow_add]
                  exact pow_le_pow_right₀ hK (by omega)
                exact isGood_mono hg hpow
              · intro heq; exact hab (funext fun i => Subtype.ext (congrFun heq i))
            · have hsub : D ⊆ D * D := fun x hx =>
                Finset.mem_mul.mpr ⟨x, hx, 1, h1, mul_one x⟩
              have hlt : D.card < (D * D).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnm he.symm⟩)
              have hlt_pow : Fintype.card F < (D * D).card ^ (r + 1) := by
                rw [← hcard_eq]
                exact Nat.pow_lt_pow_left hlt (by omega)
              have hcard_lt : Fintype.card F < Fintype.card (Fin (r + 1) → ↥(D * D)) := by
                simpa using hlt_pow
              obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
                (fun d : Fin (r + 1) → ↥(D * D) => ∑ i, (d i).1 * v i) hcard_lt
              refine ⟨D * D, hsub, hsub h0, hsub h1, ?_,
                fun i => (a i).1, fun i => (b i).1, fun i => (a i).2, fun i => (b i).2, ?_, hfeq⟩
              · intro x hx
                obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_mul.mp hx
                have hg := isGood_mul hA hadd (hD u hu) (hD w hw)
                have hpow : K ^ e * (K ^ e) ^ 2 * K ^ 5 = K ^ (3 * e + 5) := by ring
                rwa [hpow] at hg
              · intro heq; exact hab (funext fun i => Subtype.ext (congrFun heq i))
        obtain ⟨D₁, hDD₁, h0₁, h1₁, hD₁good, hnotinj⟩ := hex_notinj
        have hsurj₁ : ∀ y : F, ∃ d : Fin (r + 1) → F, (∀ i, d i ∈ D₁) ∧ ∑ i, d i * v i = y := by
          intro y
          obtain ⟨d, hd, hs⟩ := hv y
          exact ⟨d, fun i => hDD₁ (hd i), hs⟩
        have hstep_surj : LinSurj (polyStep D₁) r := reduce_rank_of_not_inj v hsurj₁ hnotinj
        have hsub_step : D₁ ⊆ polyStep D₁ := subset_polyStep h0₁ h1₁
        have hstep_good : ∀ x ∈ polyStep D₁, IsGood A (K ^ (10 * (3 * e + 5) + 50)) x :=
          polyStep_good hA hadd hD₁good
        obtain ⟨G, hGsub, hGgood⟩ :=
          ih (10 * (3 * e + 5) + 50) (polyStep D₁) hr1 (hsub_step h0₁) (hsub_step h1₁)
            hstep_good hstep_surj
        exact ⟨G, fun x hx => hGsub x (hsub_step (hDD₁ hx)), hGgood⟩

private lemma coset_exception_bound {F : Type*} [Field F] [DecidableEq F]
    {A₀ B₀ : Finset F} {K : ℝ} (G : Subfield F)
    (hB₀subA : B₀ ⊆ A₀) (hB₀nz : ∀ b ∈ B₀, b ≠ 0) (hB₀G : ∀ b ∈ B₀, b ∈ G)
    (hB₀ne : B₀.Nonempty) (hK : 1 ≤ K)
    (hB₀size : (A₀.card : ℝ) ≤ 8 * K * (B₀.card : ℝ))
    (hadd : ((A₀ + A₀).card : ℝ) ≤ K * (A₀.card : ℝ))
    (hmul : ((A₀ * A₀).card : ℝ) ≤ K * (A₀.card : ℝ)) :
    ∃ X₀ : Finset F, (X₀.card : ℝ) ≤ 64 * K ^ 4 ∧
      ∀ a ∈ A₀, a ∈ G ∨ a ∈ X₀ := by
  classical
  have hAB : ((A₀ + B₀).card : ℝ) ≤ (8 * K ^ 2) * (B₀.card : ℝ) := by
    have h1 : (A₀ + B₀).card ≤ (A₀ + A₀).card :=
      Finset.card_le_card (Finset.add_subset_add_left hB₀subA)
    calc ((A₀ + B₀).card : ℝ) ≤ ((A₀ + A₀).card : ℝ) := by exact_mod_cast h1
      _ ≤ K * (A₀.card : ℝ) := hadd
      _ ≤ K * (8 * K * (B₀.card : ℝ)) := mul_le_mul_of_nonneg_left hB₀size (by linarith)
      _ = 8 * K ^ 2 * (B₀.card : ℝ) := by ring
  obtain ⟨Y, _, hYcard, hYcov⟩ := Finset.ruzsa_covering_add hB₀ne hAB
  let X₀ := A₀.filter fun a => a ∉ G
  refine ⟨X₀, ?_, fun a ha => ?_⟩
  · have hcoset_le : ∀ y ∈ Y, y ∉ G →
        ((A₀.filter fun a => a - y ∈ G).card : ℝ) ≤ 8 * K ^ 2 := by
      intro y _ hyG
      let Cy := A₀.filter fun a => a - y ∈ G
      have hdisj : Set.PairwiseDisjoint (Cy : Set F) (fun x => x • B₀) := by
        intro x₁ hx₁ x₂ hx₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_smul_finset.mp hz₁
        obtain ⟨b₂, hb₂, hbe⟩ := Finset.mem_smul_finset.mp hz₂
        have hx₁G : x₁ - y ∈ G := (Finset.mem_filter.mp hx₁).2
        have hx₂G : x₂ - y ∈ G := (Finset.mem_filter.mp hx₂).2
        have hdiffG : x₂ - x₁ ∈ G := by
          have : x₂ - x₁ = (x₂ - y) - (x₁ - y) := by ring
          rw [this]; exact G.sub_mem hx₂G hx₁G
        have hbne : b₁ ≠ b₂ := by
          intro hbb
          subst hbb
          exact hne (mul_right_cancel₀ (hB₀nz b₁ hb₁) hbe.symm)
        have hbdne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hbne
        have hbdG : b₁ - b₂ ∈ G := G.sub_mem (hB₀G b₁ hb₁) (hB₀G b₂ hb₂)
        have hx₁eq : x₁ = (x₂ - x₁) * b₂ * (b₁ - b₂)⁻¹ := by
          have h0 : x₁ * (b₁ - b₂) = (x₂ - x₁) * b₂ := by linear_combination -hbe
          calc x₁ = (x₁ * (b₁ - b₂)) * (b₁ - b₂)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hbdne, mul_one]
            _ = (x₂ - x₁) * b₂ * (b₁ - b₂)⁻¹ := by rw [h0]
        have hx₁inG : x₁ ∈ G := by
          rw [hx₁eq]
          exact G.mul_mem (G.mul_mem hdiffG (hB₀G b₂ hb₂)) (G.inv_mem hbdG)
        have hyinG : y ∈ G := by
          have : y = x₁ - (x₁ - y) := by ring
          rw [this]; exact G.sub_mem hx₁inG hx₁G
        exact hyG hyinG
      have hsub_mul : Cy.biUnion (fun x => x • B₀) ⊆ A₀ * A₀ := by
        intro z hz
        obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hzx
        exact Finset.mul_mem_mul (Finset.mem_filter.mp hx).1 (hB₀subA hb)
      have hcard_bi : (Cy.biUnion (fun x => x • B₀)).card = Cy.card * B₀.card := by
        rw [Finset.card_biUnion hdisj]
        have hcx : ∀ x ∈ Cy, (x • B₀).card = B₀.card := fun x hx => by
          have hxne : x ≠ 0 := by
            intro hx0
            have h1 : x - y ∈ G := (Finset.mem_filter.mp hx).2
            rw [hx0, zero_sub] at h1
            exact hyG (by simpa using G.neg_mem h1)
          exact card_smul_field x hxne B₀
        rw [Finset.sum_congr rfl hcx, Finset.sum_const, smul_eq_mul]
      have hle_mul : (Cy.card : ℝ) * (B₀.card : ℝ) ≤ 8 * K ^ 2 * (B₀.card : ℝ) := by
        calc (Cy.card : ℝ) * (B₀.card : ℝ)
            = ((Cy.biUnion (fun x => x • B₀)).card : ℝ) := by exact_mod_cast hcard_bi.symm
          _ ≤ ((A₀ * A₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_mul
          _ ≤ K * (A₀.card : ℝ) := hmul
          _ ≤ K * (8 * K * (B₀.card : ℝ)) := mul_le_mul_of_nonneg_left hB₀size (by linarith)
          _ = 8 * K ^ 2 * (B₀.card : ℝ) := by ring
      have hBpos : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast hB₀ne.card_pos
      nlinarith
    have hXsub : X₀ ⊆ (Y.filter fun y => y ∉ G).biUnion (fun y => A₀.filter fun a => a - y ∈ G) := by
      intro a ha
      obtain ⟨haA, haG⟩ := Finset.mem_filter.mp ha
      obtain ⟨y, hyY, d, hd, rfl⟩ := Finset.mem_add.mp (hYcov haA)
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
      have hdG : b₁ - b₂ ∈ G := G.sub_mem (hB₀G b₁ hb₁) (hB₀G b₂ hb₂)
      have hyG : y ∉ G := by
        intro hyin
        exact haG (G.add_mem hyin hdG)
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hyG⟩,
        Finset.mem_filter.mpr ⟨haA, by simpa [add_sub_cancel_left] using hdG⟩⟩
    calc (X₀.card : ℝ)
        ≤ (((Y.filter fun y => y ∉ G).biUnion
            (fun y => A₀.filter fun a => a - y ∈ G)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hXsub
      _ ≤ ∑ y ∈ Y.filter fun y => y ∉ G,
            ((A₀.filter fun a => a - y ∈ G).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y.filter fun y => y ∉ G, (8 * K ^ 2) :=
          Finset.sum_le_sum fun y hy =>
            hcoset_le y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
      _ = ((Y.filter fun y => y ∉ G).card : ℝ) * (8 * K ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y.card : ℝ) * (8 * K ^ 2) := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (8 * K ^ 2) * (8 * K ^ 2) := by gcongr
      _ = 64 * K ^ 4 := by ring
  · by_cases h : a ∈ G
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h⟩)

theorem prove_claim_1 : Audit.A9075.claim_1 := by
  intro δ hδ0 hδ1
  let r₀ : ℕ := 2 * (Nat.ceil (4 / δ) + 2)
  let E : ℕ := goodExp r₀ 6
  let C : ℝ := max (24 / δ) (max (((E : ℝ) + 12) / δ) (max ((E : ℝ) + 3) 10))
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, 2, hCpos, by norm_num, ?_⟩
  intro F _ _ _ A K hK2 hAgt hadd0 hmul0
  classical
  rw [auditAdd_eq] at hadd0
  rw [auditMul_eq] at hmul0
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
  have hFpow_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) ^ δ :=
    Real.one_lt_rpow (by linarith) hδ0
  have hA2 : 2 ≤ A.card := by
    by_contra hlt
    have : (A.card : ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAposR : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  -- Helper for trivial full-field closure whenever |F| <= K^C
  have htriv : (Fintype.card F : ℝ) ≤ K ^ C →
      ∃ (G : Subfield F) (ξ : F) (X : Finset F),
        (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) ∧ ξ ≠ 0 ∧
        (X.card : ℝ) ≤ K ^ C ∧
        ∀ a ∈ A, (∃ g : F, g ∈ G ∧ ξ * g = a) ∨ a ∈ X := by
    intro hFle
    refine ⟨⊤, 1, ∅, ?_, one_ne_zero, ?_, fun a _ => Or.inl ⟨a, trivial, one_mul a⟩⟩
    · have hcard : Nat.card (⊤ : Subfield F) = Fintype.card F := by
        rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective
          (f := fun x : (⊤ : Subfield F) => x.1)
          ⟨fun _ _ h => Subtype.ext h, fun y => ⟨⟨y, trivial⟩, rfl⟩⟩]
      rw [hcard]
      calc (Fintype.card F : ℝ) ≤ K ^ C := hFle
        _ = K ^ C * 1 := (mul_one _).symm
        _ ≤ K ^ C * (A.card : ℝ) := mul_le_mul_of_nonneg_left hAposR (by positivity)
    · simp; positivity
  by_cases hFsmall : (Fintype.card F : ℝ) ≤ (16 * K) ^ (4 / δ)
  · apply htriv
    have h16K : 16 * K ≤ K ^ (5 : ℝ) := by
      have h1 : (16 : ℝ) ≤ K ^ (4 : ℕ) := by
        have : (2 : ℝ) ^ (4 : ℕ) ≤ K ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hK2 4
        norm_num at this; exact this
      have h2 : 16 * K ≤ K ^ (5 : ℕ) := by
        calc 16 * K ≤ K ^ (4 : ℕ) * K := mul_le_mul_of_nonneg_right h1 hKpos.le
          _ = K ^ (5 : ℕ) := by ring
      simpa [Real.rpow_natCast] using h2
    calc (Fintype.card F : ℝ) ≤ (16 * K) ^ (4 / δ) := hFsmall
      _ ≤ (K ^ (5 : ℝ)) ^ (4 / δ) := Real.rpow_le_rpow (by positivity) h16K (by positivity)
      _ = K ^ ((5 : ℝ) * (4 / δ)) := (Real.rpow_mul hKpos.le _ _).symm
      _ ≤ K ^ C := Real.rpow_le_rpow_of_exponent_le hK1 (by
          have hC1 : 24 / δ ≤ C := le_max_left _ _
          have h5 : (5 : ℝ) * (4 / δ) = 20 / δ := by ring
          have h20 : (20 : ℝ) / δ ≤ 24 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
          linarith)
  · push_neg at hFsmall
    have hF_d4 : 16 * K < (Fintype.card F : ℝ) ^ (δ / 4) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hFsmall (by positivity : (0 : ℝ) < δ / 4)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hexp : (4 / δ) * (δ / 4) = 1 := by field_simp
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hFq16 : 16 ≤ Fintype.card F := by
      have h2 : (32 : ℝ) < (Fintype.card F : ℝ) ^ (δ / 4) := by linarith
      have hle : (Fintype.card F : ℝ) ^ (δ / 4) ≤ (Fintype.card F : ℝ) := by
        calc (Fintype.card F : ℝ) ^ (δ / 4) ≤ (Fintype.card F : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (Fintype.card F : ℝ) := Real.rpow_one _
      have : (16 : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨a₀, ha₀A, ha₀ne, B, hBsub, hBsize, hBov⟩ := anchor_subset A K hA2 hK1 hmul0
    let A₀ : Finset F := a₀⁻¹ • A
    let B₀ : Finset F := a₀⁻¹ • B
    have hA₀card : A₀.card = A.card := card_smul_field a₀⁻¹ (inv_ne_zero ha₀ne) A
    have hB₀card : B₀.card = B.card := card_smul_field a₀⁻¹ (inv_ne_zero ha₀ne) B
    have hA₀ne : A₀.Nonempty := Finset.card_pos.mp (by rw [hA₀card]; omega)
    have hA₀add : ((A₀ + A₀).card : ℝ) ≤ K * (A₀.card : ℝ) := by
      have h1 : A₀ + A₀ = a₀⁻¹ • (A + A) := by
        ext z
        simp only [A₀, Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
          exact ⟨a₀⁻¹ * u, ⟨u, hu, rfl⟩, a₀⁻¹ * v, ⟨v, hv, rfl⟩, by ring⟩
      rw [h1, card_smul_field a₀⁻¹ (inv_ne_zero ha₀ne), hA₀card]
      exact hadd0
    have hA₀mul : ((A₀ * A₀).card : ℝ) ≤ K * (A₀.card : ℝ) := by
      have h1 : A₀ * A₀ = (a₀⁻¹ * a₀⁻¹) • (A * A) := by
        ext z
        simp only [A₀, Finset.mem_mul, Finset.mem_smul_finset, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
          exact ⟨a₀⁻¹ * u, ⟨u, hu, rfl⟩, a₀⁻¹ * v, ⟨v, hv, rfl⟩, by ring⟩
      rw [h1, card_smul_field _ (mul_ne_zero (inv_ne_zero ha₀ne) (inv_ne_zero ha₀ne)), hA₀card]
      exact hmul0
    have hB₀subA₀ : B₀ ⊆ A₀ := fun x hx => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hx
      exact Finset.mem_smul_finset.mpr ⟨b, (Finset.mem_erase.mp (hBsub hb)).2, rfl⟩
    have hB₀nz : ∀ b ∈ B₀, b ≠ 0 := fun x hx => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hx
      exact mul_ne_zero (inv_ne_zero ha₀ne) (Finset.mem_erase.mp (hBsub hb)).1
    have hB₀good : ∀ b ∈ B₀, IsGood A₀ (K ^ 6) b := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hx
      have hbne : b ≠ 0 := (Finset.mem_erase.mp (hBsub hb)).1
      have hbi : a₀⁻¹ * b ≠ 0 := mul_ne_zero (inv_ne_zero ha₀ne) hbne
      have hov0 := hBov b hb
      have hinter : ((a₀ • A) ∩ (b • A)).card = (A₀ ∩ ((a₀⁻¹ * b) • A₀)).card := by
        have heq : (a₀⁻¹ * a₀⁻¹) • ((a₀ • A) ∩ (b • A)) = A₀ ∩ ((a₀⁻¹ * b) • A₀) := by
          ext z
          simp only [A₀, Finset.mem_inter, Finset.mem_smul_finset, smul_eq_mul]
          constructor
          · rintro ⟨w, ⟨⟨u, hu, rfl⟩, ⟨v, hv, hv_eq⟩⟩, rfl⟩
            refine ⟨⟨u, hu, ?_⟩, a₀⁻¹ * v, ⟨v, hv, rfl⟩, ?_⟩
            · field_simp [ha₀ne]
            · calc (a₀⁻¹ * b) * (a₀⁻¹ * v) = (a₀⁻¹ * a₀⁻¹) * (b * v) := by ring
                _ = (a₀⁻¹ * a₀⁻¹) * (a₀ * u) := by rw [hv_eq]
          · rintro ⟨⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hveq⟩
            refine ⟨a₀ * u, ⟨⟨u, hu, rfl⟩, ⟨v, hv, ?_⟩⟩, ?_⟩
            · have : a₀⁻¹ * (a₀⁻¹ * (b * v)) = a₀⁻¹ * (a₀⁻¹ * (a₀ * u)) := by
                calc a₀⁻¹ * (a₀⁻¹ * (b * v)) = (a₀⁻¹ * b) * (a₀⁻¹ * v) := by ring
                  _ = a₀⁻¹ * u := hveq
                  _ = a₀⁻¹ * (a₀⁻¹ * (a₀ * u)) := by field_simp [ha₀ne]
              exact mul_left_cancel₀ (inv_ne_zero ha₀ne)
                (mul_left_cancel₀ (inv_ne_zero ha₀ne) this)
            · field_simp [ha₀ne]
        rw [← heq, card_smul_field _ (mul_ne_zero (inv_ne_zero ha₀ne) (inv_ne_zero ha₀ne))]
      rw [hinter, ← hA₀card] at hov0
      have hg := isGood_from_overlap hbi hA₀ne hA₀add hov0
      have h8K : 8 * K ^ 3 ≤ K ^ 6 := by
        have h8 : (8 : ℝ) ≤ K ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 3
          norm_num at this; exact this
        calc 8 * K ^ 3 ≤ K ^ 3 * K ^ 3 := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = K ^ 6 := by ring
      exact isGood_mono hg h8K
    let B₁ : Finset F := insert 0 (insert 1 B₀)
    have hB₁good : ∀ b ∈ B₁, IsGood A₀ (K ^ 6) b := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact isGood_zero hA₀ne (one_le_pow₀ hK1)
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact isGood_mono (isGood_one hA₀add) (by
            simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 6 by omega))
        · exact hB₀good b hb''
    have hB₀subB₁ : B₀ ⊆ B₁ := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hB₀pow : 2 * (Fintype.card F : ℝ) ^ (δ / 4) ≤ (B₀.card : ℝ) := by
      have h1 : (Fintype.card F : ℝ) ^ δ =
          (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) *
          (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
          ← Real.rpow_add (by linarith)]
        congr 1; ring
      have h16gt : (16 * K) * (Fintype.card F : ℝ) ^ (δ / 4) ≤ (Fintype.card F : ℝ) ^ δ := by
        have hpos : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (δ / 4) := by linarith
        calc (16 * K) * (Fintype.card F : ℝ) ^ (δ / 4)
            ≤ (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) := by nlinarith
          _ ≤ (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) *
              (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) := by nlinarith
          _ = (Fintype.card F : ℝ) ^ δ := h1.symm
      rw [hB₀card]
      nlinarith
    have hB₁pow : 2 * (Fintype.card F : ℝ) ^ (δ / 4) ≤ (B₁.card : ℝ) :=
      hB₀pow.trans (by exact_mod_cast Finset.card_le_card hB₀subB₁)
    have hB₀64 : 64 ≤ B₀.card := by
      have : (64 : ℝ) ≤ (B₀.card : ℝ) := by linarith
      exact_mod_cast this
    have hB₁64 : 64 ≤ B₁.card := le_trans hB₀64 (Finset.card_le_card hB₀subB₁)
    have hsurj0 : LinSurj B₁ r₀ :=
      build_initial_surj B₁ δ hδ0 (Finset.mem_insert_self _ _) hB₁64 hFq16 hB₁pow
    have hr₀ge : 1 ≤ r₀ := by dsimp only [r₀]; omega
    obtain ⟨G, hGsub, hGgood⟩ := extract_good_subfield hA₀ne hK1 hA₀add r₀ 6 B₁ hr₀ge
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      hB₁good hsurj0
    -- Bound |G| via cs_dilate inside the finite subfield G
    letI : Fintype G := Fintype.ofFinite G
    let fBG : {x // x ∈ B₀} → G := fun x => ⟨x.1, hGsub x.1 (hB₀subB₁ x.2)⟩
    let BG : Finset G := B₀.attach.image fBG
    have hBGcard : BG.card = B₀.card := by
      have hinj : Function.Injective fBG := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : G → F) h)
      dsimp only [BG]
      rw [Finset.card_image_of_injective B₀.attach hinj, Finset.card_attach]
    have hBGne : BG.Nonempty := Finset.card_pos.mp (by rw [hBGcard]; omega)
    obtain ⟨xg, hxgne, hGcs⟩ := cs_dilate_lower BG BG hBGne hBGne
    have hGsum_le : ((BG + xg • BG).card : ℝ) ≤ K ^ E * (A₀.card : ℝ) := by
      have hinj : Function.Injective (Subtype.val : G → F) := Subtype.val_injective
      have hcard_img : ((BG + xg • BG).image (Subtype.val : G → F)).card = (BG + xg • BG).card :=
        Finset.card_image_of_injective _ hinj
      have hsub_A₀ : (BG + xg • BG).image (Subtype.val : G → F) ⊆ A₀ + xg.1 • A₀ := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
        obtain ⟨v', hv', rfl⟩ := Finset.mem_smul_finset.mp hv
        obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hv'
        exact Finset.mem_add.mpr ⟨u₀.1, hB₀subA₀ u₀.2, xg.1 * v₀.1,
          Finset.mem_smul_finset.mpr ⟨v₀.1, hB₀subA₀ v₀.2, rfl⟩, rfl⟩
      calc ((BG + xg • BG).card : ℝ)
          = (((BG + xg • BG).image (Subtype.val : G → F)).card : ℝ) := by
            exact_mod_cast hcard_img.symm
        _ ≤ ((A₀ + xg.1 • A₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_A₀
        _ ≤ K ^ E * (A₀.card : ℝ) := hGgood xg.1 xg.2
    have hGcard_eq : (Nat.card G : ℝ) = (Fintype.card G : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    have hG64 : 64 ≤ Fintype.card G := by
      have : BG.card ≤ Fintype.card G := Finset.card_le_univ BG
      omega
    have hGR : (64 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG64
    by_cases hGcase : ((Fintype.card G : ℝ) - 1) / 2 ≤ (BG.card : ℝ) * (BG.card : ℝ) / 2
    · have hGle : ((Fintype.card G : ℝ) - 1) / 2 ≤ K ^ E * (A₀.card : ℝ) := by
        have hmin : ((Fintype.card G : ℝ) - 1) / 2 =
            min ((BG.card : ℝ) * (BG.card : ℝ) / 2) (((Fintype.card G : ℝ) - 1) / 2) :=
          (min_eq_right hGcase).symm
        rw [hmin]
        exact hGcs.trans hGsum_le
      have hGbound : (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) := by
        rw [hGcard_eq]
        rw [hA₀card] at hGle
        have h4 : (Fintype.card G : ℝ) ≤ 4 * (K ^ E * (A.card : ℝ)) := by linarith
        have h4le : 4 * K ^ E ≤ K ^ (E + 3) := by
          have : (4 : ℝ) ≤ K ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 3
            norm_num at this; linarith
          calc 4 * K ^ E ≤ K ^ 3 * K ^ E := mul_le_mul_of_nonneg_right this (by positivity)
            _ = K ^ (E + 3) := by rw [← pow_add, add_comm]
        have hpowC : K ^ (E + 3) ≤ K ^ C := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
          have : ((E : ℝ) + 3) ≤ C :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          push_cast; exact this
        calc (Fintype.card G : ℝ) ≤ 4 * (K ^ E * (A.card : ℝ)) := h4
          _ = (4 * K ^ E) * (A.card : ℝ) := by ring
          _ ≤ K ^ (E + 3) * (A.card : ℝ) := mul_le_mul_of_nonneg_right h4le (Nat.cast_nonneg _)
          _ ≤ K ^ C * (A.card : ℝ) := mul_le_mul_of_nonneg_right hpowC (Nat.cast_nonneg _)
      have hB₀ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
      have hB₀sizeA₀ : (A₀.card : ℝ) ≤ 8 * K * (B₀.card : ℝ) := by
        rw [hA₀card, hB₀card]; exact hBsize
      obtain ⟨X₀, hX₀card, hX₀cov⟩ :=
        coset_exception_bound G hB₀subA₀ hB₀nz (fun b hb => hGsub b (hB₀subB₁ hb))
          hB₀ne hK1 hB₀sizeA₀ hA₀add hA₀mul
      let X := a₀ • X₀
      refine ⟨G, a₀, X, hGbound, ha₀ne, ?_, ?_⟩
      · rw [card_smul_field a₀ ha₀ne X₀]
        have h64 : 64 * K ^ 4 ≤ K ^ (10 : ℝ) := by
          have h1 : (64 : ℝ) ≤ K ^ (6 : ℕ) := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 6
            norm_num at this; exact this
          have h2 : 64 * K ^ 4 ≤ K ^ (10 : ℕ) := by
            calc 64 * K ^ 4 ≤ K ^ 6 * K ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = K ^ 10 := by ring
          simpa [Real.rpow_natCast] using h2
        calc (X₀.card : ℝ) ≤ 64 * K ^ 4 := hX₀card
          _ ≤ K ^ (10 : ℝ) := h64
          _ ≤ K ^ C := Real.rpow_le_rpow_of_exponent_le hK1
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · intro a ha
        have ha₀inv : a₀⁻¹ * a ∈ A₀ := Finset.mem_smul_finset.mpr ⟨a, ha, rfl⟩
        rcases hX₀cov (a₀⁻¹ * a) ha₀inv with hGmem | hXmem
        · exact Or.inl ⟨a₀⁻¹ * a, hGmem, mul_inv_cancel_left₀ ha₀ne a⟩
        · exact Or.inr (Finset.mem_smul_finset.mpr ⟨a₀⁻¹ * a, hXmem, mul_inv_cancel_left₀ ha₀ne a⟩)
    · push_neg at hGcase
      have hBGle : (BG.card : ℝ) * (BG.card : ℝ) / 2 ≤ K ^ E * (A₀.card : ℝ) := by
        have hmin : (BG.card : ℝ) * (BG.card : ℝ) / 2 =
            min ((BG.card : ℝ) * (BG.card : ℝ) / 2) (((Fintype.card G : ℝ) - 1) / 2) :=
          (min_eq_left hGcase.le).symm
        rw [hmin]
        exact hGcs.trans hGsum_le
      rw [hBGcard, hB₀card, hA₀card] at hBGle
      have hBposR : (0 : ℝ) < (B.card : ℝ) := by rw [← hB₀card]; exact_mod_cast (by omega : 0 < B₀.card)
      have hBle : (B.card : ℝ) ≤ 16 * K ^ (E + 1) := by
        have h1 : (B.card : ℝ) * (B.card : ℝ) ≤ 2 * K ^ E * (8 * K * (B.card : ℝ)) := by
          calc (B.card : ℝ) * (B.card : ℝ) ≤ 2 * (K ^ E * (A.card : ℝ)) := by linarith
            _ ≤ 2 * (K ^ E * (8 * K * (B.card : ℝ))) := by
                gcongr
            _ = 2 * K ^ E * (8 * K * (B.card : ℝ)) := by ring
        have h2 : 2 * K ^ E * (8 * K * (B.card : ℝ)) = (16 * K ^ (E + 1)) * (B.card : ℝ) := by
          rw [pow_succ]; ring
        rw [h2] at h1
        nlinarith
      have hAle : (A.card : ℝ) ≤ K ^ (E + 12) := by
        have h128 : (128 : ℝ) ≤ K ^ 10 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 10
          norm_num at this; linarith
        calc (A.card : ℝ) ≤ 8 * K * (B.card : ℝ) := hBsize
          _ ≤ 8 * K * (16 * K ^ (E + 1)) := mul_le_mul_of_nonneg_left hBle (by positivity)
          _ = 128 * K ^ (E + 2) := by rw [pow_succ (n := E + 1)]; ring
          _ ≤ K ^ 10 * K ^ (E + 2) := mul_le_mul_of_nonneg_right h128 (by positivity)
          _ = K ^ (E + 12) := by rw [← pow_add]; congr 1; omega
      have hFpow : (Fintype.card F : ℝ) ^ δ ≤ K ^ ((E + 12 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact hAgt.le.trans hAle
      have hFle : (Fintype.card F : ℝ) ≤ K ^ C := by
        have h1 := Real.rpow_le_rpow (by positivity) hFpow (by positivity : (0 : ℝ) ≤ 1 / δ)
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hKpos.le] at h1
        have hmul1 : δ * (1 / δ) = 1 := by field_simp
        rw [hmul1, Real.rpow_one] at h1
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le hK1 ?_)
        have hC2 : ((E : ℝ) + 12) / δ ≤ C :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have : ((E + 12 : ℕ) : ℝ) * (1 / δ) = ((E : ℝ) + 12) / δ := by push_cast; ring
        linarith
      exact htriv hFle

end Sub.S11487
