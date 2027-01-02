import Mathlib
import Audit.A9080

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11519

open scoped BigOperators Topology MeasureTheory ENNReal NNReal
open Finset MeasureTheory Filter Audit.A9080


abbrev MI := ℕ →₀ ℕ

noncomputable def kern (t : ℕ → ℝ) (α β : MI) : ℝ :=
  ∏ j ∈ α.support ∪ β.support, (t j) ^ (Nat.dist (α j) (β j))

lemma kern_eq_prod_of_subset (t : ℕ → ℝ) (α β : MI) {s : Finset ℕ}
    (hs : α.support ∪ β.support ⊆ s) :
    kern t α β = ∏ j ∈ s, (t j) ^ (Nat.dist (α j) (β j)) := by
  unfold kern
  apply Finset.prod_subset hs
  intro j _ hj
  have h1 : α j = 0 := Finsupp.notMem_support_iff.mp fun h => hj (mem_union_left _ h)
  have h2 : β j = 0 := Finsupp.notMem_support_iff.mp fun h => hj (mem_union_right _ h)
  simp [h1, h2]

lemma kern_symm (t : ℕ → ℝ) (α β : MI) : kern t α β = kern t β α := by
  unfold kern
  rw [Finset.union_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.dist_comm]

lemma kern_nonneg {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (α β : MI) : 0 ≤ kern t α β :=
  Finset.prod_nonneg fun j _ => pow_nonneg (ht j) _

lemma kern_le_one {t : ℕ → ℝ} (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1) (α β : MI) :
    kern t α β ≤ 1 := by
  unfold kern
  induction (α.support ∪ β.support) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h1 : (t j) ^ Nat.dist (α j) (β j) ≤ 1 := pow_le_one₀ (ht0 j) (ht1 j)
    have h2 : 0 ≤ ∏ k ∈ s, (t k) ^ Nat.dist (α k) (β k) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (ht0 k) _
    nlinarith

lemma kern_mono {t u : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (hle : ∀ j, t j ≤ u j) (α β : MI) :
    kern t α β ≤ kern u α β := by
  unfold kern
  induction (α.support ∪ β.support) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact mul_le_mul (pow_le_pow_left₀ (ht j) (hle j) _) ih
      (Finset.prod_nonneg fun k _ => pow_nonneg (ht k) _)
      (pow_nonneg ((ht j).trans (hle j)) _)

/-! ### 1D Cholesky factorization of `t ^ |a - b|` -/

def cholW (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 - t ^ 2

def cholF (t : ℝ) (k a : ℕ) : ℝ :=
  if k ≤ a then t ^ (a - k) else 0

lemma cholW_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) : 0 ≤ cholW t k := by
  unfold cholW
  split_ifs
  · norm_num
  · nlinarith

lemma chol_sum_1d_le (t : ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.range (a + 1), cholW t k * cholF t k a * cholF t k b = t ^ (b - a) := by
  induction a with
  | zero =>
    simp [cholW, cholF]
  | succ a ih =>
    have hab' : a ≤ b := Nat.le_of_succ_le hab
    rw [Finset.sum_range_succ]
    have hprev :
        ∑ k ∈ Finset.range (a + 1), cholW t k * cholF t k (a + 1) * cholF t k b =
        t * ∑ k ∈ Finset.range (a + 1), cholW t k * cholF t k a * cholF t k b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hka1 : k ≤ a + 1 := Nat.le_succ_of_le hka
      have hkb : k ≤ b := hka.trans hab'
      simp only [cholF, hka, hka1, hkb, ↓reduceIte]
      have hsub : a + 1 - k = (a - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hprev, ih hab']
    have ha1b : a + 1 ≤ b := hab
    simp only [cholW, cholF, Nat.succ_ne_zero, ↓reduceIte, le_refl, ha1b, Nat.sub_self, pow_zero]
    have hba : b - a = (b - (a + 1)) + 1 := by omega
    rw [hba, pow_succ]
    ring

lemma chol_sum_1d (t : ℝ) {D a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) :
    ∑ k ∈ Finset.range (D + 1), cholW t k * cholF t k a * cholF t k b = t ^ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    have hsub : Finset.range (a + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (Nat.succ_le_succ ha)
    rw [← Finset.sum_subset hsub]
    · exact chol_sum_1d_le t a b hab
    · intro k _ hk
      have hgt : ¬ k ≤ a := by
        simp only [Finset.mem_range] at hk
        omega
      simp [cholF, hgt]
  · rw [Nat.dist_eq_sub_of_le_right hba]
    have hsub : Finset.range (b + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (Nat.succ_le_succ hb)
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ k ∈ Finset.range (b + 1), cholW t k * cholF t k a * cholF t k b
            = ∑ k ∈ Finset.range (b + 1), cholW t k * cholF t k b * cholF t k a := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = t ^ (a - b) := chol_sum_1d_le t b a hba
    · intro k _ hk
      have hgt : ¬ k ≤ b := by
        simp only [Finset.mem_range] at hk
        omega
      simp [cholF, hgt]

lemma kern_eq_cholesky (t : ℕ → ℝ) (K D : ℕ) (α β : MI)
    (hαs : α.support ⊆ Finset.range K) (hβs : β.support ⊆ Finset.range K)
    (hαD : ∀ j, α j ≤ D) (hβD : ∀ j, β j ≤ D) :
    kern t α β =
      ∑ κ : Fin K → Fin (D + 1),
        (∏ j : Fin K, cholW (t j) (κ j)) *
        (∏ j : Fin K, cholF (t j) (κ j) (α j)) *
        (∏ j : Fin K, cholF (t j) (κ j) (β j)) := by
  have hs : α.support ∪ β.support ⊆ Finset.range K := Finset.union_subset hαs hβs
  rw [kern_eq_prod_of_subset t α β hs, Finset.prod_range]
  have h1 :
      ∏ j : Fin K, (t j) ^ Nat.dist (α j) (β j) =
      ∏ j : Fin K, ∑ k : Fin (D + 1),
        cholW (t j) k * cholF (t j) k (α j) * cholF (t j) k (β j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => cholW (t j) k * cholF (t j) k (α j) * cholF (t j) k (β j))]
    exact (chol_sum_1d (t j) (hαD j) (hβD j)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [← Finset.prod_mul_distrib]

/-- Bucket Cauchy-Schwarz for the positive semidefinite kernel `kern t`. -/
lemma kern_bucket_cs {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    {t : ℕ → ℝ} (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1)
    (S : Finset ι) (β : ι → MI) (c : ι → ℝ)
    (R : Finset γ) (P : γ → Finset ι)
    (hdisj : (R : Set γ).PairwiseDisjoint P)
    (hcov : R.biUnion P = S) :
    ∑ i ∈ S, ∑ j ∈ S, c i * c j * kern t (β i) (β j) ≤
      (R.card : ℝ) * ∑ r ∈ R, ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j) := by
  let U : Finset ℕ := S.biUnion fun i => (β i).support
  let K : ℕ := (U.sup id) + 1
  let D : ℕ := S.sup fun i => (β i).support.sup (β i)
  have hsupp : ∀ i ∈ S, (β i).support ⊆ Finset.range K := by
    intro i hi j hj
    rw [Finset.mem_range]
    have hjU : j ∈ U := Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
    have hle : j ≤ U.sup id := Finset.le_sup (f := id) hjU
    omega
  have hval : ∀ i ∈ S, ∀ j, β i j ≤ D := by
    intro i hi j
    by_cases hj : j ∈ (β i).support
    · exact (Finset.le_sup (f := β i) hj).trans (Finset.le_sup (f := fun i => (β i).support.sup (β i)) hi)
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact Nat.zero_le _
  let W : (Fin K → Fin (D + 1)) → ℝ := fun κ => ∏ j : Fin K, cholW (t j) (κ j)
  let F : (Fin K → Fin (D + 1)) → MI → ℝ := fun κ μ => ∏ j : Fin K, cholF (t j) (κ j) (μ j)
  have hW : ∀ κ, 0 ≤ W κ := fun κ => Finset.prod_nonneg fun j _ => cholW_nonneg (ht0 j) (ht1 j) _
  have hquad : ∀ A ⊆ S,
      ∑ i ∈ A, ∑ j ∈ A, c i * c j * kern t (β i) (β j) =
      ∑ κ : Fin K → Fin (D + 1), W κ * (∑ i ∈ A, c i * F κ (β i)) ^ 2 := by
    intro A hAS
    calc
      ∑ i ∈ A, ∑ j ∈ A, c i * c j * kern t (β i) (β j)
          = ∑ i ∈ A, ∑ j ∈ A, ∑ κ : Fin K → Fin (D + 1),
              W κ * (c i * F κ (β i)) * (c j * F κ (β j)) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            rw [kern_eq_cholesky t K D (β i) (β j) (hsupp i (hAS hi)) (hsupp j (hAS hj))
              (hval i (hAS hi)) (hval j (hAS hj)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ => by dsimp [W, F]; ring
      _ = ∑ κ : Fin K → Fin (D + 1), W κ * (∑ i ∈ A, c i * F κ (β i)) ^ 2 := by
            calc
              ∑ i ∈ A, ∑ j ∈ A, ∑ κ : Fin K → Fin (D + 1),
                  W κ * (c i * F κ (β i)) * (c j * F κ (β j))
                  = ∑ i ∈ A, ∑ κ : Fin K → Fin (D + 1), ∑ j ∈ A,
                      W κ * (c i * F κ (β i)) * (c j * F κ (β j)) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ κ : Fin K → Fin (D + 1), ∑ i ∈ A, ∑ j ∈ A,
                    W κ * (c i * F κ (β i)) * (c j * F κ (β j)) := Finset.sum_comm
              _ = ∑ κ : Fin K → Fin (D + 1), W κ * (∑ i ∈ A, c i * F κ (β i)) ^ 2 := by
                    refine Finset.sum_congr rfl fun κ _ => ?_
                    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad S Subset.rfl]
  have hsub : ∀ r ∈ R, P r ⊆ S := by
    intro r hr
    rw [← hcov]
    exact Finset.subset_biUnion_of_mem P hr
  have hrhs :
      ∑ r ∈ R, ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j) =
      ∑ κ : Fin K → Fin (D + 1), W κ * ∑ r ∈ R, (∑ i ∈ P r, c i * F κ (β i)) ^ 2 := by
    calc
      ∑ r ∈ R, ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j)
          = ∑ r ∈ R, ∑ κ : Fin K → Fin (D + 1), W κ * (∑ i ∈ P r, c i * F κ (β i)) ^ 2 :=
            Finset.sum_congr rfl fun r hr => hquad (P r) (hsub r hr)
      _ = ∑ κ : Fin K → Fin (D + 1), ∑ r ∈ R, W κ * (∑ i ∈ P r, c i * F κ (β i)) ^ 2 :=
            Finset.sum_comm
      _ = ∑ κ : Fin K → Fin (D + 1), W κ * ∑ r ∈ R, (∑ i ∈ P r, c i * F κ (β i)) ^ 2 :=
            Finset.sum_congr rfl fun κ _ => (Finset.mul_sum ..).symm
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  have hsplit : ∑ i ∈ S, c i * F κ (β i) = ∑ r ∈ R, ∑ i ∈ P r, c i * F κ (β i) := by
    rw [← hcov, Finset.sum_biUnion hdisj]
  rw [hsplit]
  have hcs := sq_sum_le_card_mul_sum_sq (s := R) (f := fun r => ∑ i ∈ P r, c i * F κ (β i))
  calc
    W κ * (∑ r ∈ R, ∑ i ∈ P r, c i * F κ (β i)) ^ 2
        ≤ W κ * ((R.card : ℝ) * ∑ r ∈ R, (∑ i ∈ P r, c i * F κ (β i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hW κ)
    _ = (R.card : ℝ) * (W κ * ∑ r ∈ R, (∑ i ∈ P r, c i * F κ (β i)) ^ 2) := by ring

/-- Dyadic bucket reduction from constant-weight GCD sums `Γ_t` to spectral norm `Λ_t`. -/
lemma spectral_le_dyadic {ι : Type*} [DecidableEq ι]
    {t : ℕ → ℝ} (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1)
    (S : Finset ι) (β : ι → MI) (b : ι → ℝ) (B_bound : ℝ)
    (hB1 : 1 ≤ B_bound)
    (hb : ∑ i ∈ S, (b i) ^ 2 ≤ 1)
    (hΓ : ∀ A ⊆ S, ∑ i ∈ A, ∑ j ∈ A, kern t (β i) (β j) ≤ (A.card : ℝ) * B_bound) :
    ∑ i ∈ S, ∑ j ∈ S, b i * b j * kern t (β i) (β j) ≤
      5 * ((Nat.clog 2 S.card : ℝ) + 2) * B_bound := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.clog_zero_right, Nat.cast_zero, zero_add]
    positivity
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS
  let c : ι → ℝ := fun i => |b i|
  have hstep1 :
      ∑ i ∈ S, ∑ j ∈ S, b i * b j * kern t (β i) (β j) ≤
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * kern t (β i) (β j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hk := kern_nonneg ht0 (β i) (β j)
    have hmul : b i * b j ≤ |b i| * |b j| := by
      rw [← abs_mul]
      exact le_abs_self _
    exact mul_le_mul_of_nonneg_right hmul hk
  let L : ℕ := Nat.clog 2 S.card + 1
  have hpowL : (S.card : ℝ) ≤ (2 : ℝ) ^ L := by
    have hnat : S.card ≤ 2 ^ L :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) S.card).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact_mod_cast hnat
  let P : ℕ → Finset ι := fun r =>
    if r < L then
      S.filter fun i => (2 : ℝ) ^ (-(r + 1 : ℤ)) < c i ∧ c i ≤ (2 : ℝ) ^ (-(r : ℤ))
    else
      S.filter fun i => c i ≤ (2 : ℝ) ^ (-(L : ℤ))
  have hdisj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint P := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    change Disjoint (P r₁) (P r₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    dsimp only [P] at hi₁ hi₂
    split_ifs at hi₁ hi₂ with h1 h2
    · obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hi₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (-(r₂ : ℤ)) ≤ -(r₁ + 1 : ℤ) := by omega
        have hpow : (2 : ℝ) ^ (-(r₂ : ℤ)) ≤ (2 : ℝ) ^ (-(r₁ + 1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        linarith
      · have hle : (-(r₁ : ℤ)) ≤ -(r₂ + 1 : ℤ) := by omega
        have hpow : (2 : ℝ) ^ (-(r₁ : ℤ)) ≤ (2 : ℝ) ^ (-(r₂ + 1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        linarith
    · obtain ⟨_, hlo1, _⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, hhi2⟩ := Finset.mem_filter.mp hi₂
      have hle : (-(L : ℤ)) ≤ -(r₁ + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(L : ℤ)) ≤ (2 : ℝ) ^ (-(r₁ + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      linarith
    · obtain ⟨_, hhi1⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, hlo2, _⟩ := Finset.mem_filter.mp hi₂
      have hle : (-(L : ℤ)) ≤ -(r₂ + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(L : ℤ)) ≤ (2 : ℝ) ^ (-(r₂ + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      linarith
    · omega
  have hcov : (Finset.range (L + 1)).biUnion P = S := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨r, _, hir⟩
      dsimp only [P] at hir
      split_ifs at hir <;> exact (Finset.mem_filter.mp hir).1
    · intro hi
      by_cases hsmall : c i ≤ (2 : ℝ) ^ (-(L : ℤ))
      · refine ⟨L, Nat.lt_succ_self L, ?_⟩
        dsimp only [P]
        rw [ite_eq_right (lt_irrefl L)]
        exact Finset.mem_filter.mpr ⟨hi, hsmall⟩
      · push Not at hsmall
        have hc1 : c i ≤ 1 := by
          have hsq : (c i) ^ 2 ≤ 1 := by
            calc
              (c i) ^ 2 = (b i) ^ 2 := sq_abs (b i)
              _ ≤ ∑ j ∈ S, (b j) ^ 2 :=
                Finset.single_le_sum (fun j _ => sq_nonneg (b j)) hi
              _ ≤ 1 := hb
          nlinarith [abs_nonneg (b i)]
        have hex : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < c i →
            ∃ r < m, (2 : ℝ) ^ (-(r + 1 : ℤ)) < c i ∧ c i ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
          intro m
          induction m with
          | zero =>
            intro h0
            norm_num at h0
            linarith
          | succ m ihm =>
            intro hsm
            by_cases hm : c i ≤ (2 : ℝ) ^ (-(m : ℤ))
            · refine ⟨m, Nat.lt_succ_self m, ?_, hm⟩
              have hcast : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by omega
              rw [hcast]
              exact hsm
            · push Not at hm
              obtain ⟨r, hr, hlo, hhi⟩ := ihm hm
              exact ⟨r, Nat.lt_succ_of_lt hr, hlo, hhi⟩
        obtain ⟨r, hrL, hlo, hhi⟩ := hex L hsmall
        refine ⟨r, Nat.lt_succ_of_lt hrL, ?_⟩
        dsimp only [P]
        rw [ite_eq_left hrL]
        exact Finset.mem_filter.mpr ⟨hi, hlo, hhi⟩
  have hcs := kern_bucket_cs ht0 ht1 S β c (Finset.range (L + 1)) P hdisj hcov
  have htail :
      ∑ i ∈ P L, ∑ j ∈ P L, c i * c j * kern t (β i) (β j) ≤ B_bound := by
    have hPsub : P L ⊆ S := by
      intro i hi
      dsimp only [P] at hi
      rw [ite_eq_right (lt_irrefl L)] at hi
      exact (Finset.mem_filter.mp hi).1
    have hcard : ((P L).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hPsub
    have hbound : ∀ i ∈ P L, c i ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
      intro i hi
      dsimp only [P] at hi
      rw [ite_eq_right (lt_irrefl L)] at hi
      exact (Finset.mem_filter.mp hi).2
    have h2L : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    calc
      ∑ i ∈ P L, ∑ j ∈ P L, c i * c j * kern t (β i) (β j)
          ≤ ∑ i ∈ P L, ∑ j ∈ P L, ((2 : ℝ) ^ (-(L : ℤ))) * ((2 : ℝ) ^ (-(L : ℤ))) * 1 := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            have hci : 0 ≤ c i := abs_nonneg _
            have hcj : 0 ≤ c j := abs_nonneg _
            have hk0 := kern_nonneg ht0 (β i) (β j)
            have hk1 := kern_le_one ht0 ht1 (β i) (β j)
            exact mul_le_mul (mul_le_mul (hbound i hi) (hbound j hj) hcj (by positivity))
              hk1 hk0 (by positivity)
      _ = ((P L).card : ℝ) ^ 2 * ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 := by
            have h1 : ∀ i ∈ P L,
                ∑ _j ∈ P L, ((2 : ℝ) ^ (-(L : ℤ))) * ((2 : ℝ) ^ (-(L : ℤ))) * 1 =
                  ((P L).card : ℝ) * (((2 : ℝ) ^ (-(L : ℤ))) ^ 2) := by
              intro _ _
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ((2 : ℝ) ^ L) ^ 2 * (((2 : ℝ) ^ L)⁻¹) ^ 2 := by
            rw [h2L]
            have h1 : ((P L).card : ℝ) ≤ (2 : ℝ) ^ L := hcard.trans hpowL
            have h2 : ((P L).card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ L) ≠ 0), one_pow]
      _ ≤ B_bound := hB1
  have hmid :
      ∀ r ∈ Finset.range L,
        ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j) ≤
          4 * (∑ i ∈ P r, (c i) ^ 2) * B_bound := by
    intro r hr
    have hrL : r < L := Finset.mem_range.mp hr
    have hPsub : P r ⊆ S := by
      intro i hi
      dsimp only [P] at hi
      rw [ite_eq_left hrL] at hi
      exact (Finset.mem_filter.mp hi).1
    have hhi : ∀ i ∈ P r, c i ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      intro i hi
      dsimp only [P] at hi
      rw [ite_eq_left hrL] at hi
      exact (Finset.mem_filter.mp hi).2.2
    have hlo : ∀ i ∈ P r, (2 : ℝ) ^ (-(r + 1 : ℤ)) ≤ c i := by
      intro i hi
      dsimp only [P] at hi
      rw [ite_eq_left hrL] at hi
      exact (Finset.mem_filter.mp hi).2.1.le
    have h4 : ((2 : ℝ) ^ (-(r : ℤ))) ^ 2 = 4 * ((2 : ℝ) ^ (-(r + 1 : ℤ))) ^ 2 := by
      have hsub : (-(r : ℤ)) = (-(r + 1 : ℤ)) + 1 := by omega
      rw [hsub, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hsum_sq : ((P r).card : ℝ) * ((2 : ℝ) ^ (-(r + 1 : ℤ))) ^ 2 ≤ ∑ i ∈ P r, (c i) ^ 2 := by
      calc
        ((P r).card : ℝ) * ((2 : ℝ) ^ (-(r + 1 : ℤ))) ^ 2
            = ∑ _i ∈ P r, ((2 : ℝ) ^ (-(r + 1 : ℤ))) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ P r, (c i) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have := hlo i hi
              gcongr
    calc
      ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j)
          ≤ ∑ i ∈ P r, ∑ j ∈ P r, ((2 : ℝ) ^ (-(r : ℤ))) ^ 2 * kern t (β i) (β j) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            have hk0 := kern_nonneg ht0 (β i) (β j)
            have hmul : c i * c j ≤ ((2 : ℝ) ^ (-(r : ℤ))) ^ 2 := by
              rw [sq]
              exact mul_le_mul (hhi i hi) (hhi j hj) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hmul hk0
      _ = ((2 : ℝ) ^ (-(r : ℤ))) ^ 2 * ∑ i ∈ P r, ∑ j ∈ P r, kern t (β i) (β j) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ (-(r : ℤ))) ^ 2 * (((P r).card : ℝ) * B_bound) :=
            mul_le_mul_of_nonneg_left (hΓ (P r) hPsub) (by positivity)
      _ = 4 * (((P r).card : ℝ) * ((2 : ℝ) ^ (-(r + 1 : ℤ))) ^ 2) * B_bound := by
            rw [h4]; ring
      _ ≤ 4 * (∑ i ∈ P r, (c i) ^ 2) * B_bound := by
            have hB0 : 0 ≤ B_bound := by linarith
            gcongr
  have hsum_all :
      ∑ r ∈ Finset.range (L + 1), ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j) ≤
        5 * B_bound := by
    rw [Finset.sum_range_succ]
    have hdisjL : (Finset.range L : Set ℕ).PairwiseDisjoint P :=
      hdisj.subset (by intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr ⊢; omega)
    have hbiUnion_sub : (Finset.range L).biUnion P ⊆ S := by
      rw [← hcov]
      exact Finset.biUnion_subset_biUnion_of_subset_left P (Finset.range_mono (Nat.le_succ L))
    have hsq_sum : ∑ r ∈ Finset.range L, ∑ i ∈ P r, (c i) ^ 2 ≤ 1 := by
      rw [← Finset.sum_biUnion hdisjL]
      calc
        ∑ i ∈ (Finset.range L).biUnion P, (c i) ^ 2
            ≤ ∑ i ∈ S, (c i) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub
              (fun _ _ _ => sq_nonneg _)
        _ = ∑ i ∈ S, (b i) ^ 2 := Finset.sum_congr rfl fun i _ => sq_abs (b i)
        _ ≤ 1 := hb
    calc
      (∑ r ∈ Finset.range L, ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j)) +
          ∑ i ∈ P L, ∑ j ∈ P L, c i * c j * kern t (β i) (β j)
          ≤ (∑ r ∈ Finset.range L, 4 * (∑ i ∈ P r, (c i) ^ 2) * B_bound) + B_bound :=
            add_le_add (Finset.sum_le_sum hmid) htail
      _ = 4 * (∑ r ∈ Finset.range L, ∑ i ∈ P r, (c i) ^ 2) * B_bound + B_bound := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 4 * 1 * B_bound + B_bound := by
            have hB0 : 0 ≤ B_bound := by linarith
            nlinarith
      _ = 5 * B_bound := by ring
  have hcardR : ((Finset.range (L + 1)).card : ℝ) = (Nat.clog 2 S.card : ℝ) + 2 := by
    rw [Finset.card_range]
    dsimp only [L]
    push_cast
    ring
  calc
    ∑ i ∈ S, ∑ j ∈ S, b i * b j * kern t (β i) (β j)
        ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * kern t (β i) (β j) := hstep1
    _ ≤ ((Finset.range (L + 1)).card : ℝ) *
          ∑ r ∈ Finset.range (L + 1), ∑ i ∈ P r, ∑ j ∈ P r, c i * c j * kern t (β i) (β j) := hcs
    _ ≤ ((Finset.range (L + 1)).card : ℝ) * (5 * B_bound) :=
          mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
    _ = 5 * ((Nat.clog 2 S.card : ℝ) + 2) * B_bound := by
          rw [hcardR]; ring


/-! ## Elementary Chebyshev prime lower bound and Bondarenko-Seip telescoping sums -/

/-- For all sufficiently large `j`, `Nat.nth Nat.Prime j ≥ (1 / 3) * j * log j`. -/
lemma eventually_nth_prime_ge :
    ∃ J₀ : ℕ, 4 ≤ J₀ ∧ ∀ j : ℕ, J₀ ≤ j →
      (1 / 3 : ℝ) * (j : ℝ) * Real.log (j : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) one_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨max 4 (Nat.ceil X + 1), le_max_left _ _, fun j hj => ?_⟩
  have hj4 : 4 ≤ j := (le_max_left _ _).trans hj
  have hjX : X ≤ (j : ℝ) := by
    have h1 : Nat.ceil X ≤ j := by
      have := (le_max_right 4 (Nat.ceil X + 1)).trans hj
      omega
    exact (Nat.le_ceil X).trans (by exact_mod_cast h1)
  set p : ℕ := Nat.nth Nat.Prime j
  have hp_ge : j + 2 ≤ p := Nat.add_two_le_nth_prime j
  have hpX : X ≤ (p : ℝ) := hjX.trans (by exact_mod_cast (by omega : j ≤ p))
  have hpi := hX (p : ℝ) hpX
  rw [Nat.floor_natCast] at hpi
  have hpi_ge : (j : ℝ) ≤ (Nat.primeCounting p : ℝ) := by
    have h1 : Nat.primeCounting' p = j := Nat.primeCounting'_nth_eq j
    have h2 : Nat.primeCounting' p ≤ Nat.primeCounting p := by
      rw [Nat.primeCounting]
      exact Nat.monotone_primeCounting' (Nat.le_succ p)
    exact_mod_cast h1.symm.trans_le h2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
    linarith
  have hlogj_le : Real.log (j : ℝ) ≤ Real.log (p : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast (by omega : j ≤ p)
  have hmul : (j : ℝ) * Real.log (p : ℝ) ≤ (Real.log 4 + 1) * (p : ℝ) := by
    have h1 : (j : ℝ) ≤ (Real.log 4 + 1) * (p : ℝ) / Real.log (p : ℝ) := hpi_ge.trans hpi
    rwa [le_div_iff₀ hlogp_pos] at h1
  have hlog4 : Real.log 4 + 1 ≤ 3 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : ((2 : ℝ)) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      exact hsq
    have hl : Real.log 4 ≤ 2 := by
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    linarith
  have h1 : (j : ℝ) * Real.log (j : ℝ) ≤ (j : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_left hlogj_le (Nat.cast_nonneg j)
  have h2 : (Real.log 4 + 1) * (p : ℝ) ≤ 3 * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hlog4 hp_pos.le
  linarith

/-- Telescoping bound `∑_{j=1}^{T} 1 / √j ≤ 2 √T`. -/
lemma sum_inv_sqrt_le (T : ℕ) :
    ∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

/-- Small-index sum of `1 / √(p_j)` bounded by `C * √(T / log T)`. -/
lemma sum_inv_sqrt_nth_prime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 4 ≤ T →
      ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
        C * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
  obtain ⟨J₀, hJ₀4, hJ₀⟩ := eventually_nth_prime_ge
  refine ⟨(J₀ : ℝ) + 20, by positivity, fun T hT => ?_⟩
  let M : ℕ := max J₀ (Nat.sqrt (Nat.sqrt T) + 1)
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hratio_ge_one : 1 ≤ Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
    rw [Real.one_le_sqrt, one_le_div hlogT_pos]
    have h1 := Real.log_le_sub_one_of_pos hTpos
    linarith
  have h1 : ∀ j, (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤ 1 := fun j => by
    have hp : (1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
      have := Nat.add_two_le_nth_prime j
      exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime j)
    have hs : 1 ≤ Real.sqrt (Nat.nth Nat.Prime j : ℝ) := Real.one_le_sqrt.mpr hp
    exact div_le_one_of_le₀ hs (by positivity)
  by_cases hTM : T + 1 ≤ M
  · have hT_le_J0 : T + 1 ≤ J₀ := by
      have hsq1 : Nat.sqrt T ≤ T := Nat.sqrt_le_self T
      have hsq2 : Nat.sqrt (Nat.sqrt T) < T := by
        have h1 : Nat.sqrt (Nat.sqrt T) * Nat.sqrt (Nat.sqrt T) ≤ Nat.sqrt T := Nat.sqrt_le _
        have h2 : Nat.sqrt T * Nat.sqrt T ≤ T := Nat.sqrt_le T
        nlinarith
      dsimp only [M] at hTM
      omega
    calc
      ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)
          ≤ ∑ _j ∈ Finset.range (T + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
      _ = ((T + 1 : ℕ) : ℝ) := by simp
      _ ≤ (J₀ : ℝ) := by exact_mod_cast hT_le_J0
      _ ≤ ((J₀ : ℝ) + 20) * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by nlinarith
  · push Not at hTM
    have hsplit : Finset.range (T + 1) = Finset.range M ∪ Finset.Icc M T := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Icc M T) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hq_le : (Nat.sqrt (Nat.sqrt T) : ℝ) ≤ 2 * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
      have hnat : (Nat.sqrt (Nat.sqrt T)) ^ 4 ≤ T := by
        have h1 : Nat.sqrt (Nat.sqrt T) * Nat.sqrt (Nat.sqrt T) ≤ Nat.sqrt T := Nat.sqrt_le _
        have h2 : Nat.sqrt T * Nat.sqrt T ≤ T := Nat.sqrt_le T
        have h3 : (Nat.sqrt (Nat.sqrt T)) ^ 4 =
            (Nat.sqrt (Nat.sqrt T) * Nat.sqrt (Nat.sqrt T)) *
            (Nat.sqrt (Nat.sqrt T) * Nat.sqrt (Nat.sqrt T)) := by ring
        rw [h3]
        exact (Nat.mul_le_mul h1 h1).trans h2
      have hreal : ((Nat.sqrt (Nat.sqrt T) : ℝ) ^ 2) ^ 2 ≤ (T : ℝ) := by
        have : (Nat.sqrt (Nat.sqrt T) : ℝ) ^ 4 ≤ (T : ℝ) := by exact_mod_cast hnat
        linarith
      have hsq : (Nat.sqrt (Nat.sqrt T) : ℝ) ^ 2 ≤ Real.sqrt (T : ℝ) := by
        rw [Real.le_sqrt (sq_nonneg _) hTpos.le]
        exact hreal
      have hlog : Real.log (T : ℝ) ≤ 4 * Real.sqrt (T : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTpos)
        have h2 : Real.log (Real.sqrt (T : ℝ)) = Real.log (T : ℝ) / 2 := Real.log_sqrt hTpos.le
        linarith
      have hmul : (Nat.sqrt (Nat.sqrt T) : ℝ) ^ 2 * Real.log (T : ℝ) ≤ 4 * (T : ℝ) := by
        calc
          (Nat.sqrt (Nat.sqrt T) : ℝ) ^ 2 * Real.log (T : ℝ)
              ≤ Real.sqrt (T : ℝ) * (4 * Real.sqrt (T : ℝ)) :=
                mul_le_mul hsq hlog hlogT_pos.le (Real.sqrt_nonneg _)
          _ = 4 * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by ring
          _ = 4 * (T : ℝ) := by rw [Real.mul_self_sqrt hTpos.le]
      have hdiv : (Nat.sqrt (Nat.sqrt T) : ℝ) ^ 2 ≤ 4 * ((T : ℝ) / Real.log (T : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlogT_pos]
        exact hmul
      have hsq2 : ((Nat.sqrt (Nat.sqrt T) : ℝ)) ^ 2 ≤
          (2 * Real.sqrt ((T : ℝ) / Real.log (T : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hTpos.le hlogT_pos.le)]
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (Nat.sqrt T)),
        Real.sqrt_nonneg ((T : ℝ) / Real.log (T : ℝ))]
    have hpart1 :
        ∑ j ∈ Finset.range M, (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
          ((J₀ : ℝ) + 3) * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
      have hM_le : (M : ℝ) ≤ (J₀ : ℝ) + (Nat.sqrt (Nat.sqrt T) : ℝ) + 1 := by
        have hnat : M ≤ J₀ + (Nat.sqrt (Nat.sqrt T) + 1) :=
          max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        have hcast : (M : ℝ) ≤ ((J₀ + (Nat.sqrt (Nat.sqrt T) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        linarith
      calc
        ∑ j ∈ Finset.range M, (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)
            ≤ ∑ _j ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
        _ = (M : ℝ) := by simp
        _ ≤ (J₀ : ℝ) + (Nat.sqrt (Nat.sqrt T) : ℝ) + 1 := hM_le
        _ ≤ ((J₀ : ℝ) + 3) * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by nlinarith
    have hpart2 :
        ∑ j ∈ Finset.Icc M T, (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
          17 * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
      have hlogM : Real.log (T : ℝ) / 4 ≤ Real.log (M : ℝ) := by
        have hM4 : (T : ℝ) ≤ ((M : ℝ)) ^ 4 := by
          have h1 : Nat.sqrt T < (Nat.sqrt (Nat.sqrt T) + 1) * (Nat.sqrt (Nat.sqrt T) + 1) :=
            Nat.lt_succ_sqrt (Nat.sqrt T)
          have h2 : T < (Nat.sqrt T + 1) * (Nat.sqrt T + 1) := Nat.lt_succ_sqrt T
          have h3 : Nat.sqrt T + 1 ≤ (Nat.sqrt (Nat.sqrt T) + 1) ^ 2 := by nlinarith
          have h4 : T ≤ (Nat.sqrt (Nat.sqrt T) + 1) ^ 4 := by nlinarith
          have h5 : Nat.sqrt (Nat.sqrt T) + 1 ≤ M := le_max_right _ _
          have h6 : T ≤ M ^ 4 := h4.trans (Nat.pow_le_pow_left h5 4)
          exact_mod_cast h6
        have hMpos : (0 : ℝ) < (M : ℝ) := by
          have : 4 ≤ M := hJ₀4.trans (le_max_left _ _)
          positivity
        have hlog1 : Real.log (T : ℝ) ≤ Real.log ((M : ℝ) ^ 4) := Real.log_le_log hTpos hM4
        rw [Real.log_pow] at hlog1
        push_cast at hlog1
        linarith
      have hterm : ∀ j ∈ Finset.Icc M T,
          (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
            Real.sqrt (12 / Real.log (T : ℝ)) * ((1 : ℝ) / Real.sqrt (j : ℝ)) := by
        intro j hj
        obtain ⟨hjM, _⟩ := Finset.mem_Icc.mp hj
        have hjJ0 : J₀ ≤ j := (le_max_left _ _).trans hjM
        have hjp := hJ₀ j hjJ0
        have hjpos : (0 : ℝ) < (j : ℝ) := by
          have : 4 ≤ j := hJ₀4.trans hjJ0
          positivity
        have hMpos : (0 : ℝ) < (M : ℝ) := by
          have : 4 ≤ M := hJ₀4.trans (le_max_left _ _)
          positivity
        have hlogj : Real.log (T : ℝ) / 4 ≤ Real.log (j : ℝ) :=
          hlogM.trans (Real.log_le_log hMpos (by exact_mod_cast hjM))
        have hlow : (j : ℝ) * (Real.log (T : ℝ) / 12) ≤ (Nat.nth Nat.Prime j : ℝ) := by
          have h1 : (1 / 3 : ℝ) * (j : ℝ) * (Real.log (T : ℝ) / 4) ≤
              (1 / 3 : ℝ) * (j : ℝ) * Real.log (j : ℝ) :=
            mul_le_mul_of_nonneg_left hlogj (by positivity)
          linarith
        have hsq : Real.sqrt ((j : ℝ) * (Real.log (T : ℝ) / 12)) ≤
            Real.sqrt (Nat.nth Nat.Prime j : ℝ) := Real.sqrt_le_sqrt hlow
        have hpos_lhs : 0 < Real.sqrt ((j : ℝ) * (Real.log (T : ℝ) / 12)) :=
          Real.sqrt_pos.mpr (by positivity)
        have hinv : (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
            (1 : ℝ) / Real.sqrt ((j : ℝ) * (Real.log (T : ℝ) / 12)) :=
          one_div_le_one_div_of_le hpos_lhs hsq
        refine hinv.trans_eq ?_
        rw [Real.sqrt_mul hjpos.le, Real.sqrt_div hlogT_pos.le, Real.sqrt_div (by norm_num)]
        have hsj : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
        have hsl : Real.sqrt (Real.log (T : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogT_pos).ne'
        have hs12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsj, hsl, hs12]
      have hsub : Finset.Icc M T ⊆ Finset.Icc 1 T := by
        intro j hj
        obtain ⟨hjM, hjT⟩ := Finset.mem_Icc.mp hj
        have h1 : 1 ≤ M := by have := hJ₀4.trans (le_max_left J₀ (Nat.sqrt (Nat.sqrt T) + 1)); omega
        exact Finset.mem_Icc.mpr ⟨h1.trans hjM, hjT⟩
      have hsum_j :
          ∑ j ∈ Finset.Icc M T, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (T : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_sqrt_le T)
      calc
        ∑ j ∈ Finset.Icc M T, (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)
            ≤ ∑ j ∈ Finset.Icc M T,
                Real.sqrt (12 / Real.log (T : ℝ)) * ((1 : ℝ) / Real.sqrt (j : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = Real.sqrt (12 / Real.log (T : ℝ)) *
              ∑ j ∈ Finset.Icc M T, (1 : ℝ) / Real.sqrt (j : ℝ) := (Finset.mul_sum ..).symm
        _ ≤ Real.sqrt (12 / Real.log (T : ℝ)) * (2 * Real.sqrt (T : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_j (Real.sqrt_nonneg _)
        _ = (2 * Real.sqrt 12) * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_div hTpos.le]
              ring
        _ ≤ 17 * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
              have h12 : Real.sqrt 12 ≤ 4 := by
                rw [Real.sqrt_le_iff]
                norm_num
              have hrr : 0 ≤ Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := Real.sqrt_nonneg _
              nlinarith
    linarith

/-- MVT telescoping bound for the Bondarenko-Seip tail sum:
    `∑_{j ∈ Icc (T₀ + 1) K} 1 / (j * log j * (log j - L)) ≤ (1 / L) * log (log T₀ / (log T₀ - L))`. -/
lemma sum_tail_log_le (L : ℝ) (hL : 0 < L) (T₀ K : ℕ) (hT0 : Real.exp L < (T₀ : ℝ)) :
    ∑ j ∈ Finset.Icc (T₀ + 1) K,
      (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) * (Real.log (j : ℝ) - L)) ≤
      (1 / L) * Real.log (Real.log (T₀ : ℝ) / (Real.log (T₀ : ℝ) - L)) := by
  let F : ℝ → ℝ := fun x => (1 / L) * Real.log (Real.log x / (Real.log x - L))
  have hT0_pos : (0 : ℝ) < (T₀ : ℝ) := (Real.exp_pos L).trans hT0
  have hlog_gt : ∀ x : ℝ, (T₀ : ℝ) ≤ x → L < Real.log x := fun x hx => by
    have h1 : Real.exp L < x := hT0.trans_le hx
    calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos L) h1
  have hF_nonneg : ∀ x : ℝ, (T₀ : ℝ) ≤ x → 0 ≤ F x := fun x hx => by
    dsimp only [F]
    have hlg : L < Real.log x := hlog_gt x hx
    have hsub_pos : 0 < Real.log x - L := sub_pos.mpr hlg
    have hge1 : 1 ≤ Real.log x / (Real.log x - L) := by
      rw [one_le_div hsub_pos]
      linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
  have hderiv : ∀ x : ℝ, (T₀ : ℝ) ≤ x →
      HasDerivAt F (-(1 / (x * Real.log x * (Real.log x - L)))) x := by
    intro x hx
    have hxpos : 0 < x := hT0_pos.trans_le hx
    have hlg : L < Real.log x := hlog_gt x hx
    have hlogpos : 0 < Real.log x := hL.trans hlg
    have hsubpos : 0 < Real.log x - L := sub_pos.mpr hlg
    have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
    have hd2 : HasDerivAt (fun y => Real.log y - L) x⁻¹ x := hd1.sub_const L
    have hd3 : HasDerivAt (fun y => Real.log y / (Real.log y - L))
        ((x⁻¹ * (Real.log x - L) - Real.log x * x⁻¹) / (Real.log x - L) ^ 2) x :=
      hd1.div hd2 hsubpos.ne'
    have hq_ne : Real.log x / (Real.log x - L) ≠ 0 := (div_pos hlogpos hsubpos).ne'
    have hd4 : HasDerivAt (fun y => Real.log (Real.log y / (Real.log y - L)))
        (((x⁻¹ * (Real.log x - L) - Real.log x * x⁻¹) / (Real.log x - L) ^ 2) /
          (Real.log x / (Real.log x - L))) x :=
      hd3.log hq_ne
    have hd5 := hd4.const_mul (1 / L)
    convert hd5 using 1
    field_simp [hL.ne', hxpos.ne', hlogpos.ne', hsubpos.ne']
    ring
  have hstep : ∀ j : ℕ, T₀ + 1 ≤ j →
      (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) * (Real.log (j : ℝ) - L)) ≤
        F ((j - 1 : ℕ) : ℝ) - F (j : ℝ) := by
    intro j hj
    have hjm1 : T₀ ≤ j - 1 := by omega
    have ha : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : j - 1 < j)
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have : (j - 1) + 1 = j := by omega
      have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
      linarith
    have hcont : ContinuousOn F (Set.Icc ((j - 1 : ℕ) : ℝ) (j : ℝ)) := by
      intro x hx
      have hxT : (T₀ : ℝ) ≤ x := (by exact_mod_cast hjm1 : (T₀ : ℝ) ≤ ((j - 1 : ℕ) : ℝ)).trans hx.1
      exact (hderiv x hxT).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((j - 1 : ℕ) : ℝ) (j : ℝ),
        HasDerivAt F (-(1 / (x * Real.log x * (Real.log x - L)))) x := by
      intro x hx
      have hxT : (T₀ : ℝ) ≤ x :=
        (by exact_mod_cast hjm1 : (T₀ : ℝ) ≤ ((j - 1 : ℕ) : ℝ)).trans hx.1.le
      exact hderiv x hxT
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F _ ha hcont hdiff
    rw [hcast, div_one] at hslope
    have hcT : (T₀ : ℝ) ≤ c := (by exact_mod_cast hjm1 : (T₀ : ℝ) ≤ ((j - 1 : ℕ) : ℝ)).trans hc.1.le
    have hcpos : 0 < c := hT0_pos.trans_le hcT
    have hclg : L < Real.log c := hlog_gt c hcT
    have hclog_pos : 0 < Real.log c := hL.trans hclg
    have hcsub_pos : 0 < Real.log c - L := sub_pos.mpr hclg
    have hcj : c ≤ (j : ℝ) := hc.2.le
    have hlog_le : Real.log c ≤ Real.log (j : ℝ) := Real.log_le_log hcpos hcj
    have hsub_le : Real.log c - L ≤ Real.log (j : ℝ) - L := by linarith
    have hdenom : c * Real.log c * (Real.log c - L) ≤
        (j : ℝ) * Real.log (j : ℝ) * (Real.log (j : ℝ) - L) := by
      have h1 : c * Real.log c ≤ (j : ℝ) * Real.log (j : ℝ) :=
        mul_le_mul hcj hlog_le hclog_pos.le (hcpos.le.trans hcj)
      exact mul_le_mul h1 hsub_le hcsub_pos.le (mul_nonneg (hcpos.le.trans hcj) (hclog_pos.le.trans hlog_le))
    have hinv : (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) * (Real.log (j : ℝ) - L)) ≤
        (1 : ℝ) / (c * Real.log c * (Real.log c - L)) :=
      one_div_le_one_div_of_le (by positivity) hdenom
    linarith
  by_cases hKT : K ≤ T₀
  · have hempty : Finset.Icc (T₀ + 1) K = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    exact hF_nonneg (T₀ : ℝ) le_rfl
  · push Not at hKT
    have htel :
        ∀ m : ℕ, ∑ j ∈ Finset.Icc (T₀ + 1) (T₀ + m),
          (F ((j - 1 : ℕ) : ℝ) - F (j : ℝ)) = F (T₀ : ℝ) - F ((T₀ + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        have hempty : Finset.Icc (T₀ + 1) (T₀ + 0) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, add_zero, sub_self]
      | succ m ih =>
        rw [show Finset.Icc (T₀ + 1) (T₀ + (m + 1)) =
              insert (T₀ + m + 1) (Finset.Icc (T₀ + 1) (T₀ + m)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have hsub : T₀ + m + 1 - 1 = T₀ + m := by omega
        rw [hsub]
        have hadd : T₀ + (m + 1) = T₀ + m + 1 := by omega
        rw [hadd]
        ring
    have hKeq : K = T₀ + (K - T₀) := by omega
    calc
      ∑ j ∈ Finset.Icc (T₀ + 1) K,
          (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) * (Real.log (j : ℝ) - L))
          ≤ ∑ j ∈ Finset.Icc (T₀ + 1) K, (F ((j - 1 : ℕ) : ℝ) - F (j : ℝ)) :=
            Finset.sum_le_sum fun j hj => hstep j (Finset.mem_Icc.mp hj).1
      _ = F (T₀ : ℝ) - F (K : ℝ) := by
            conv_lhs => rw [hKeq]
            rw [htel (K - T₀), ← hKeq]
      _ ≤ F (T₀ : ℝ) := sub_le_self _ (hF_nonneg (K : ℝ) (by exact_mod_cast hKT.le))


/-! ## Part 3: Square-free GCD sums, Gál divisor-closed reduction, and Bondarenko-Seip completeness -/

noncomputable def sfKern (t : ℕ → ℝ) (s₁ s₂ : Finset ℕ) : ℝ :=
  ∏ j ∈ symmDiff s₁ s₂, t j

noncomputable def sfS (t : ℕ → ℝ) (B : Finset (Finset ℕ)) : ℝ :=
  ∑ s₁ ∈ B, ∑ s₂ ∈ B, sfKern t s₁ s₂

def sfDivClosed (B : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ B, ∀ j ∈ s, s.erase j ∈ B

def sfComplete (B : Finset (Finset ℕ)) : Prop :=
  sfDivClosed B ∧ ∀ s ∈ B, ∀ j ∈ s, ∀ i < j, i ∉ s → insert i (s.erase j) ∈ B

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := hfg a (Finset.mem_insert_self a s)
    have h3 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have h4 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul h2 h3 h4 (h1.trans h2)

lemma sfKern_symm (t : ℕ → ℝ) (s₁ s₂ : Finset ℕ) : sfKern t s₁ s₂ = sfKern t s₂ s₁ := by
  unfold sfKern
  rw [symmDiff_comm]

lemma sfKern_nonneg {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (s₁ s₂ : Finset ℕ) : 0 ≤ sfKern t s₁ s₂ :=
  Finset.prod_nonneg fun j _ => ht j

lemma sfKern_pos {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) (s₁ s₂ : Finset ℕ) : 0 < sfKern t s₁ s₂ :=
  Finset.prod_pos fun j _ => ht j

lemma sfKern_erase_both (t : ℕ → ℝ) (j : ℕ) {s₁ s₂ : Finset ℕ} (h1 : j ∈ s₁) (h2 : j ∈ s₂) :
    sfKern t (s₁.erase j) (s₂.erase j) = sfKern t s₁ s₂ := by
  unfold sfKern
  congr 1
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_erase]
  by_cases hx : x = j
  · subst hx; simp [h1, h2]
  · simp [hx]

lemma sfKern_erase_left_of_notMem (t : ℕ → ℝ) (j : ℕ) {s₁ s₂ : Finset ℕ}
    (h1 : j ∈ s₁) (h2 : j ∉ s₂) :
    sfKern t s₁ s₂ = t j * sfKern t (s₁.erase j) s₂ := by
  unfold sfKern
  have hmem : j ∈ symmDiff s₁ s₂ := Finset.mem_symmDiff.mpr (Or.inl ⟨h1, h2⟩)
  have heq : (symmDiff s₁ s₂).erase j = symmDiff (s₁.erase j) s₂ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_symmDiff]
    by_cases hx : x = j
    · subst hx; simp [h2]
    · simp [hx]
  rw [← Finset.mul_prod_erase _ _ hmem, heq]

lemma sfKern_erase_insert_swap (t : ℕ → ℝ) (j : ℕ) {s₁ s₂ : Finset ℕ}
    (h1 : j ∈ s₁) (h2 : j ∉ s₂) :
    sfKern t (s₁.erase j) (insert j s₂) = sfKern t s₁ s₂ := by
  unfold sfKern
  congr 1
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert]
  by_cases hx : x = j
  · subst hx; simp [h1, h2]
  · simp [hx]

lemma sfKern_insert_both (t : ℕ → ℝ) (i : ℕ) {s₁ s₂ : Finset ℕ} (h1 : i ∉ s₁) (h2 : i ∉ s₂) :
    sfKern t (insert i s₁) (insert i s₂) = sfKern t s₁ s₂ := by
  unfold sfKern
  congr 1
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hx : x = i
  · subst hx; simp [h1, h2]
  · simp [hx]

lemma sfKern_insert_left_of_notMem (t : ℕ → ℝ) (i : ℕ) {s₁ s₂ : Finset ℕ}
    (h1 : i ∉ s₁) (h2 : i ∉ s₂) :
    sfKern t (insert i s₁) s₂ = t i * sfKern t s₁ s₂ := by
  unfold sfKern
  have hmem : i ∈ symmDiff (insert i s₁) s₂ :=
    Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_insert_self i s₁, h2⟩)
  have heq : (symmDiff (insert i s₁) s₂).erase i = symmDiff s₁ s₂ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_insert]
    by_cases hx : x = i
    · subst hx; simp [h1, h2]
    · simp [hx]
  rw [← Finset.mul_prod_erase _ _ hmem, heq]

/-! ### Step 3a: Single-coordinate Gál drop `dropJ` -/

def dropMap (j : ℕ) (B : Finset (Finset ℕ)) (s : Finset ℕ) : Finset ℕ :=
  if j ∈ s ∧ s.erase j ∉ B then s.erase j else s

def dropJ (j : ℕ) (B : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  B.image (dropMap j B)

lemma dropMap_injOn (j : ℕ) (B : Finset (Finset ℕ)) :
    Set.InjOn (dropMap j B) (B : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ h
  simp only [Finset.mem_coe] at hs₁ hs₂
  unfold dropMap at h
  split_ifs at h with h1 h2 h2
  · have := congrArg (insert j) h
    rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at this
  · exact absurd (h ▸ hs₂) h1.2
  · exact absurd (h.symm ▸ hs₁) h2.2
  · exact h

lemma dropJ_card (j : ℕ) (B : Finset (Finset ℕ)) : (dropJ j B).card = B.card :=
  Finset.card_image_of_injOn (dropMap_injOn j B)

lemma dropJ_closed_self (j : ℕ) (B : Finset (Finset ℕ)) :
    ∀ u ∈ dropJ j B, j ∈ u → u.erase j ∈ dropJ j B := by
  intro u hu hju
  obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hu
  unfold dropMap at hju ⊢
  split_ifs at hju with h1
  · exact absurd hju (Finset.notMem_erase j s)
  · rw [ite_eq_right h1]
    have her : s.erase j ∈ B := by
      by_contra hnot
      exact h1 ⟨hju, hnot⟩
    refine Finset.mem_image.mpr ⟨s.erase j, her, ?_⟩
    unfold dropMap
    rw [ite_eq_right (fun h => Finset.notMem_erase j s h.1)]

lemma dropJ_preserves_closed (j k : ℕ) (hjk : k ≠ j) (B : Finset (Finset ℕ))
    (hk : ∀ s ∈ B, k ∈ s → s.erase k ∈ B) :
    ∀ u ∈ dropJ j B, k ∈ u → u.erase k ∈ dropJ j B := by
  intro u hu hku
  obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hu
  unfold dropMap at hku ⊢
  split_ifs at hku with h1
  · rw [ite_eq_left h1]
    have hks : k ∈ s := Finset.mem_of_mem_erase hku
    have hskB : s.erase k ∈ B := hk s hsB hks
    have hjsk : j ∈ s.erase k := Finset.mem_erase.mpr ⟨hjk.symm, h1.1⟩
    by_cases hskj : (s.erase k).erase j ∈ B
    · refine Finset.mem_image.mpr ⟨(s.erase k).erase j, hskj, ?_⟩
      unfold dropMap
      rw [ite_eq_right (fun h => Finset.notMem_erase j _ h.1)]
      exact Finset.erase_right_comm
    · refine Finset.mem_image.mpr ⟨s.erase k, hskB, ?_⟩
      unfold dropMap
      rw [ite_eq_left ⟨hjsk, hskj⟩]
      exact Finset.erase_right_comm
  · rw [ite_eq_right h1]
    have hskB : s.erase k ∈ B := hk s hsB hku
    refine Finset.mem_image.mpr ⟨s.erase k, hskB, ?_⟩
    unfold dropMap
    by_cases hjs : j ∈ s
    · have hsjB : s.erase j ∈ B := by
        by_contra hnot
        exact h1 ⟨hjs, hnot⟩
      have hksj : k ∈ s.erase j := Finset.mem_erase.mpr ⟨hjk, hku⟩
      have hcomm : (s.erase k).erase j ∈ B := by
        rw [Finset.erase_right_comm]
        exact hk (s.erase j) hsjB hksj
      rw [ite_eq_right (fun h => h.2 hcomm)]
    · have hjnsk : j ∉ s.erase k := fun h => hjs (Finset.mem_of_mem_erase h)
      rw [ite_eq_right (fun h => hjnsk h.1)]

lemma sfS_le_dropJ {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j) (ht1 : ∀ j, t j ≤ 1)
    (j : ℕ) (B : Finset (Finset ℕ)) :
    sfS t B ≤ sfS t (dropJ j B) := by
  unfold sfS dropJ
  rw [Finset.sum_image (dropMap_injOn j B)]
  simp_rw [Finset.sum_image (dropMap_injOn j B)]
  let M := B.filter fun s => j ∈ s ∧ s.erase j ∉ B
  let S := B \ M
  have hMsub : M ⊆ B := Finset.filter_subset _ _
  have hdisj : Disjoint M S := Finset.disjoint_sdiff
  have hunion : M ∪ S = B := Finset.union_sdiff_of_subset hMsub
  have hsplit : ∀ f : Finset ℕ → Finset ℕ → ℝ,
      ∑ u ∈ B, ∑ v ∈ B, f u v =
      (∑ u ∈ M, ∑ v ∈ M, f u v) + (∑ u ∈ M, ∑ v ∈ S, f u v) +
      (∑ u ∈ S, ∑ v ∈ M, f u v) + (∑ u ∈ S, ∑ v ∈ S, f u v) := by
    intro f
    rw [← hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    ring
  rw [hsplit (fun u v => sfKern t u v), hsplit (fun u v => sfKern t (dropMap j B u) (dropMap j B v))]
  have hMM : ∑ u ∈ M, ∑ v ∈ M, sfKern t u v =
      ∑ u ∈ M, ∑ v ∈ M, sfKern t (dropMap j B u) (dropMap j B v) := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    unfold dropMap
    rw [ite_eq_left hu', ite_eq_left hv', sfKern_erase_both t j hu'.1 hv'.1]
  have hSS : ∑ u ∈ S, ∑ v ∈ S, sfKern t u v =
      ∑ u ∈ S, ∑ v ∈ S, sfKern t (dropMap j B u) (dropMap j B v) := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hu' : ¬ (j ∈ u ∧ u.erase j ∉ B) := by
      intro h; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
    have hv' : ¬ (j ∈ v ∧ v.erase j ∉ B) := by
      intro h; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
    unfold dropMap
    rw [ite_eq_right hu', ite_eq_right hv']
  have hMS : ∀ u ∈ M,
      ∑ v ∈ S, sfKern t u v ≤ ∑ v ∈ S, sfKern t (dropMap j B u) (dropMap j B v) := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    have hdu : dropMap j B u = u.erase j := by unfold dropMap; rw [ite_eq_left hu']
    have hdv : ∀ v ∈ S, dropMap j B v = v := by
      intro v hv
      have hv' : ¬ (j ∈ v ∧ v.erase j ∉ B) := by
        intro h; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
      unfold dropMap; rw [ite_eq_right hv']
    rw [hdu]
    trans ∑ v ∈ S, sfKern t (u.erase j) v
    · let S0 := S.image fun v => v.erase j
      have hmaps : ∀ v ∈ S, v.erase j ∈ S0 := fun v hv => Finset.mem_image_of_mem _ hv
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun v₀ hv₀ => ?_
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv₀
      set v₀ := w.erase j
      have hjv₀ : j ∉ v₀ := Finset.notMem_erase j w
      have hv₀B : v₀ ∈ B := by
        have hwB := (Finset.mem_sdiff.mp hwS).1
        by_cases hjw : j ∈ w
        · by_contra hnot
          exact (Finset.mem_sdiff.mp hwS).2 (Finset.mem_filter.mpr ⟨hwB, hjw, hnot⟩)
        · dsimp only [v₀]
          rwa [Finset.erase_eq_of_notMem hjw]
      have hv₀S : v₀ ∈ S := by
        refine Finset.mem_sdiff.mpr ⟨hv₀B, ?_⟩
        intro hmem; exact hjv₀ (Finset.mem_filter.mp hmem).2.1
      by_cases hins : insert j v₀ ∈ S
      · have hfib : S.filter (fun v => v.erase j = v₀) = {v₀, insert j v₀} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvS, heq⟩
            by_cases hjv : j ∈ v
            · right; rw [← heq, Finset.insert_erase hjv]
            · left; rw [← heq, Finset.erase_eq_of_notMem hjv]
          · rintro (rfl | rfl)
            · exact ⟨hv₀S, Finset.erase_eq_of_notMem hjv₀⟩
            · exact ⟨hins, Finset.erase_insert hjv₀⟩
        have hne : v₀ ≠ insert j v₀ := fun h => hjv₀ (h ▸ Finset.mem_insert_self j v₀)
        rw [hfib, Finset.sum_pair hne, Finset.sum_pair hne]
        have he1 : sfKern t (u.erase j) (insert j v₀) = sfKern t u v₀ :=
          sfKern_erase_insert_swap t j hu'.1 hjv₀
        have he2 : sfKern t u (insert j v₀) = sfKern t (u.erase j) v₀ := by
          rw [← sfKern_erase_both t j hu'.1 (Finset.mem_insert_self j v₀), Finset.erase_insert hjv₀]
        linarith
      · have hfib : S.filter (fun v => v.erase j = v₀) = {v₀} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hvS, heq⟩
            by_cases hjv : j ∈ v
            · have : insert j v₀ = v := by rw [← heq, Finset.insert_erase hjv]
              exact absurd (this ▸ hvS) hins
            · rw [← heq, Finset.erase_eq_of_notMem hjv]
          · rintro rfl
            exact ⟨hv₀S, Finset.erase_eq_of_notMem hjv₀⟩
        rw [hfib, Finset.sum_singleton, Finset.sum_singleton]
        rw [sfKern_erase_left_of_notMem t j hu'.1 hjv₀]
        have hpos : 0 ≤ sfKern t (u.erase j) v₀ := (sfKern_pos ht0 _ _).le
        nlinarith [ht1 j]
    · exact le_of_eq (Finset.sum_congr rfl fun v hv => by rw [hdv v hv])
  have hMS_sum : ∑ u ∈ M, ∑ v ∈ S, sfKern t u v ≤
      ∑ u ∈ M, ∑ v ∈ S, sfKern t (dropMap j B u) (dropMap j B v) :=
    Finset.sum_le_sum hMS
  have hSM_sum : ∑ u ∈ S, ∑ v ∈ M, sfKern t u v ≤
      ∑ u ∈ S, ∑ v ∈ M, sfKern t (dropMap j B u) (dropMap j B v) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    refine Finset.sum_le_sum fun u hu => ?_
    simp_rw [sfKern_symm t _ u, sfKern_symm t _ (dropMap j B u)]
    exact hMS u hu
  linarith

/-- Any `B` can be made divisor-closed without decreasing `sfS t B` or changing `card`. -/
lemma sf_exists_divClosed {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j) (ht1 : ∀ j, t j ≤ 1)
    (B : Finset (Finset ℕ)) :
    ∃ B' : Finset (Finset ℕ), B'.card = B.card ∧ sfDivClosed B' ∧ sfS t B ≤ sfS t B' := by
  have hgen : ∀ (J : Finset ℕ) (A : Finset (Finset ℕ)),
      (∀ s ∈ A, ∀ k ∉ J, k ∈ s → s.erase k ∈ A) →
      ∃ A' : Finset (Finset ℕ), A'.card = A.card ∧ sfDivClosed A' ∧ sfS t A ≤ sfS t A' := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro A hA
      exact ⟨A, rfl, fun s hs k hk => hA s hs k (Finset.notMem_empty k) hk, le_rfl⟩
    | @insert j J hj ih =>
      intro A hA
      let A1 := dropJ j A
      have hA1 : ∀ s ∈ A1, ∀ k ∉ J, k ∈ s → s.erase k ∈ A1 := by
        intro s hs k hk hks
        by_cases hkj : k = j
        · subst hkj; exact dropJ_closed_self k A s hs hks
        · exact dropJ_preserves_closed j k hkj A
            (fun u hu hku => hA u hu k (fun h => by
              rcases Finset.mem_insert.mp h with rfl | h'
              · exact hkj rfl
              · exact hk h') hku)
            s hs hks
      obtain ⟨A', hcard, hdiv, hle⟩ := ih A1 hA1
      exact ⟨A', hcard.trans (dropJ_card j A), hdiv, (sfS_le_dropJ ht0 ht1 j A).trans hle⟩
  refine hgen (B.biUnion id) B ?_
  intro s hs k hk hks
  exact absurd (Finset.mem_biUnion.mpr ⟨s, hs, hks⟩) hk

/-- In a divisor-closed set `B`, every subset of any `s ∈ B` is in `B`. -/
lemma sfDivClosed_subset {B : Finset (Finset ℕ)} (hB : sfDivClosed B)
    {s u : Finset ℕ} (hs : s ∈ B) (hus : u ⊆ s) : u ∈ B := by
  have hgen : ∀ (d : Finset ℕ), ∀ s ∈ B, s \ d ∈ B := by
    intro d
    induction d using Finset.induction_on with
    | empty => intro s hs; simpa using hs
    | @insert j d hj ih =>
      intro s hs
      have h1 : s \ insert j d = (s \ d).erase j := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [h1]
      by_cases hjm : j ∈ s \ d
      · exact hB (s \ d) (ih s hs) j hjm
      · rw [Finset.erase_eq_of_notMem hjm]
        exact ih s hs
  have heq : s \ (s \ u) = u := Finset.sdiff_sdiff_eq_self hus
  rw [← heq]
  exact hgen (s \ u) s hs

lemma sfDivClosed_biUnion_card_lt {B : Finset (Finset ℕ)} (hB : sfDivClosed B) (hBne : B.Nonempty) :
    (B.biUnion id).card < B.card := by
  obtain ⟨s₀, hs₀⟩ := hBne
  have hemp : ∅ ∈ B := sfDivClosed_subset hB hs₀ (Finset.empty_subset s₀)
  have hsing : ∀ j ∈ B.biUnion id, ({j} : Finset ℕ) ∈ B.erase ∅ := by
    intro j hj
    obtain ⟨s, hsB, hjs⟩ := Finset.mem_biUnion.mp hj
    refine Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty j, ?_⟩
    exact sfDivClosed_subset hB hsB (Finset.singleton_subset_iff.mpr hjs)
  have hle : (B.biUnion id).card ≤ (B.erase ∅).card := by
    refine Finset.card_le_card_of_injOn (fun j => ({j} : Finset ℕ)) (fun j hj => hsing j hj) ?_
    intro a _ b _ h
    exact Finset.singleton_injective h
  have hcard_er : (B.erase ∅).card + 1 = B.card := Finset.card_erase_add_one hemp
  omega

/-- Compressing the coordinate support of a divisor-closed set into `range N` increases `sfS t`. -/
lemma sf_compress_range {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j) (htanti : StrictAnti t)
    {B : Finset (Finset ℕ)} (hB : sfDivClosed B) (hBne : B.Nonempty) :
    ∃ B' : Finset (Finset ℕ),
      B'.card = B.card ∧ sfDivClosed B' ∧
      (∀ s ∈ B', s ⊆ Finset.range B.card) ∧ sfS t B ≤ sfS t B' := by
  let U := B.biUnion id
  let idx (j : ℕ) : ℕ := (U.filter (· < j)).card
  have hidx_le : ∀ j ∈ U, idx j ≤ j := by
    intro j _
    calc
      idx j = (U.filter (· < j)).card := rfl
      _ ≤ (Finset.range j).card := Finset.card_le_card fun x hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = j := Finset.card_range j
  have hidx_lt : ∀ j ∈ U, idx j < B.card := by
    intro j hj
    have hlt1 : idx j < U.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)
    exact hlt1.trans (sfDivClosed_biUnion_card_lt hB hBne)
  have hidx_inj : Set.InjOn idx (U : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.mem_coe] at ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exfalso
      have hss : U.filter (· < a) ⊂ U.filter (· < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hab⟩, ?_⟩
        intro heq
        have ha_mem : a ∈ U.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
        rw [← heq] at ha_mem
        exact lt_irrefl a (Finset.mem_filter.mp ha_mem).2
      exact (Finset.card_lt_card hss).ne h
    · rfl
    · exfalso
      have hss : U.filter (· < b) ⊂ U.filter (· < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hba⟩, ?_⟩
        intro heq
        have hb_mem : b ∈ U.filter (· < a) := Finset.mem_filter.mpr ⟨hb, hba⟩
        rw [← heq] at hb_mem
        exact lt_irrefl b (Finset.mem_filter.mp hb_mem).2
      exact (Finset.card_lt_card hss).ne h.symm
  let mapS (s : Finset ℕ) : Finset ℕ := s.image idx
  have hmapS_inj : Set.InjOn mapS (B : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_coe] at hs₁ hs₂
    dsimp only [mapS] at h
    ext x
    constructor
    · intro hx
      have hxm : idx x ∈ s₂.image idx := h ▸ Finset.mem_image_of_mem idx hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxm
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨s₁, hs₁, hx⟩
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨s₂, hs₂, hy⟩
      rwa [hidx_inj hyU hxU hyx] at hy
    · intro hx
      have hxm : idx x ∈ s₁.image idx := h.symm ▸ Finset.mem_image_of_mem idx hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxm
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨s₂, hs₂, hx⟩
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨s₁, hs₁, hy⟩
      rwa [hidx_inj hyU hxU hyx] at hy
  refine ⟨B.image mapS, Finset.card_image_of_injOn hmapS_inj, ?_, ?_, ?_⟩
  · intro u hu k hk
    obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_image.mpr ⟨s.erase j, hB s hsB j hjs, ?_⟩
    ext y
    simp only [mapS, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hxj, hxs⟩, rfl⟩
      refine ⟨?_, x, hxs, rfl⟩
      intro heq
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨s, hsB, hxs⟩
      have hjU : j ∈ U := Finset.mem_biUnion.mpr ⟨s, hsB, hjs⟩
      exact hxj (hidx_inj hxU hjU heq)
    · rintro ⟨hneq, x, hxs, rfl⟩
      exact ⟨x, ⟨fun h => hneq (congrArg idx h), hxs⟩, rfl⟩
  · intro u hu k hk
    obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hidx_lt j (Finset.mem_biUnion.mpr ⟨s, hsB, hjs⟩))
  · unfold sfS
    rw [Finset.sum_image hmapS_inj]
    simp_rw [Finset.sum_image hmapS_inj]
    refine Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₂ hs₂ => ?_
    unfold sfKern
    have hsymm : symmDiff (mapS s₁) (mapS s₂) = (symmDiff s₁ s₂).image idx := by
      ext y
      simp only [mapS, Finset.mem_symmDiff, Finset.mem_image]
      constructor
      · rintro (⟨⟨x, hx1, rfl⟩, hnot⟩ | ⟨⟨x, hx2, rfl⟩, hnot⟩)
        · exact ⟨x, Or.inl ⟨hx1, fun hx2 => hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hx2, fun hx1 => hnot ⟨x, hx1, rfl⟩⟩, rfl⟩
      · rintro ⟨x, (⟨hx1, hx2⟩ | ⟨hx2, hx1⟩), rfl⟩
        · left
          refine ⟨⟨x, hx1, rfl⟩, ?_⟩
          rintro ⟨z, hz2, hzx⟩
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨s₁, hs₁, hx1⟩
          have hzU : z ∈ U := Finset.mem_biUnion.mpr ⟨s₂, hs₂, hz2⟩
          exact hx2 (hidx_inj hzU hxU hzx ▸ hz2)
        · right
          refine ⟨⟨x, hx2, rfl⟩, ?_⟩
          rintro ⟨z, hz1, hzx⟩
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨s₂, hs₂, hx2⟩
          have hzU : z ∈ U := Finset.mem_biUnion.mpr ⟨s₁, hs₁, hz1⟩
          exact hx1 (hidx_inj hzU hxU hzx ▸ hz1)
    rw [hsymm, Finset.prod_image]
    · refine prod_le_prod_nonneg (fun j _ => (ht0 j).le) fun j hj => ?_
      have hjU : j ∈ U := by
        rcases Finset.mem_symmDiff.mp hj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.mem_biUnion.mpr ⟨s₁, hs₁, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨s₂, hs₂, h2⟩
      exact htanti.antitone (hidx_le j hjU)
    · intro a ha b hb h
      have haU : a ∈ U := by
        rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.mem_biUnion.mpr ⟨s₁, hs₁, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨s₂, hs₂, h2⟩
      have hbU : b ∈ U := by
        rcases Finset.mem_symmDiff.mp hb with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.mem_biUnion.mpr ⟨s₁, hs₁, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨s₂, hs₂, h2⟩
      exact hidx_inj haU hbU h

/-- Existence of a divisor-closed extremal set of size `N ≥ 1` (Bondarenko-Seip Lemma 1). -/
lemma sf_exists_extremal {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j) (ht1 : ∀ j, t j < 1)
    (htanti : StrictAnti t) (N : ℕ) (hN : 1 ≤ N) :
    ∃ B₀ : Finset (Finset ℕ),
      B₀.card = N ∧ sfDivClosed B₀ ∧
      ∀ B : Finset (Finset ℕ), B.card = N → sfS t B ≤ sfS t B₀ := by
  classical
  let Ω : Finset (Finset (Finset ℕ)) :=
    ((Finset.range N).powerset.powerset).filter fun B => B.card = N ∧ sfDivClosed B
  have hΩne : Ω.Nonempty := by
    let Binit : Finset (Finset ℕ) :=
      insert ∅ ((Finset.range (N - 1)).image fun j => ({j} : Finset ℕ))
    have hemp_not : (∅ : Finset ℕ) ∉ (Finset.range (N - 1)).image (fun j => ({j} : Finset ℕ)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _ h; exact Finset.singleton_ne_empty j h
    have hcard : Binit.card = N := by
      rw [Finset.card_insert_of_notMem hemp_not,
        Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_range]
      omega
    have hsub : Binit ∈ (Finset.range N).powerset.powerset := by
      rw [Finset.mem_powerset]
      intro s hs
      rw [Finset.mem_powerset]
      rcases Finset.mem_insert.mp hs with rfl | hmem
      · exact Finset.empty_subset _
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega))
    have hdiv : sfDivClosed Binit := by
      intro s hs j hjs
      rcases Finset.mem_insert.mp hs with rfl | hmem
      · exact absurd hjs (Finset.notMem_empty j)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
        have hjk : j = k := Finset.mem_singleton.mp hjs
        subst hjk
        rw [Finset.erase_singleton]
        exact Finset.mem_insert_self _ _
    exact ⟨Binit, Finset.mem_filter.mpr ⟨hsub, hcard, hdiv⟩⟩
  obtain ⟨B₀, hB₀mem, hB₀max⟩ := Ω.exists_max_image (sfS t) hΩne
  obtain ⟨_, hB₀card, hB₀div⟩ := Finset.mem_filter.mp hB₀mem
  refine ⟨B₀, hB₀card, hB₀div, fun B hBcard => ?_⟩
  obtain ⟨B1, hB1card, hB1div, hle1⟩ := sf_exists_divClosed ht0 (fun j => (ht1 j).le) B
  have hB1ne : B1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B2, hB2card, hB2div, hB2rng, hle2⟩ := sf_compress_range ht0 htanti hB1div hB1ne
  have hB2mem : B2 ∈ Ω := by
    refine Finset.mem_filter.mpr ⟨?_, hB2card.trans (hB1card.trans hBcard), hB2div⟩
    rw [Finset.mem_powerset]
    intro s hs
    rw [Finset.mem_powerset]
    have hsub := hB2rng s hs
    rwa [hB1card, hBcard] at hsub
  exact (hle1.trans hle2).trans (hB₀max B2 hB2mem)

private lemma erase_ij_eq_iff (i j : ℕ) (hne : i ≠ j) {ν ν₀ : Finset ℕ}
    (hi0 : i ∉ ν₀) (hj0 : j ∉ ν₀) :
    (ν.erase i).erase j = ν₀ ↔
      ν = ν₀ ∨ ν = insert i ν₀ ∨ ν = insert j ν₀ ∨ ν = insert i (insert j ν₀) := by
  constructor
  · intro hbase
    by_cases hi : i ∈ ν <;> by_cases hj : j ∈ ν
    · right; right; right
      ext x
      have hbx := Finset.ext_iff.mp hbase x
      simp only [Finset.mem_erase] at hbx
      simp only [Finset.mem_insert]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · by_cases hxj : x = j
        · subst hxj; simp [hj]
        · simp [hxi, hxj] at hbx ⊢; exact hbx
    · right; left
      ext x
      have hbx := Finset.ext_iff.mp hbase x
      simp only [Finset.mem_erase] at hbx
      simp only [Finset.mem_insert]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hne.symm, hj0]
        · simp [hxi, hxj] at hbx ⊢; exact hbx
    · right; right; left
      ext x
      have hbx := Finset.ext_iff.mp hbase x
      simp only [Finset.mem_erase] at hbx
      simp only [Finset.mem_insert]
      by_cases hxj : x = j
      · subst hxj; simp [hj]
      · by_cases hxi : x = i
        · subst hxi; simp [hi, hne, hi0]
        · simp [hxi, hxj] at hbx ⊢; exact hbx
    · left
      ext x
      have hbx := Finset.ext_iff.mp hbase x
      simp only [Finset.mem_erase] at hbx
      by_cases hxi : x = i
      · subst hxi; simp [hi, hi0]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hj0]
        · simp [hxi, hxj] at hbx ⊢; exact hbx
  · rintro (rfl | rfl | rfl | rfl)
    · rw [Finset.erase_eq_of_notMem hi0, Finset.erase_eq_of_notMem hj0]
    · rw [Finset.erase_insert hi0, Finset.erase_eq_of_notMem hj0]
    · have hi' : i ∉ insert j ν₀ := by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hi0⟩
      rw [Finset.erase_eq_of_notMem hi', Finset.erase_insert hj0]
    · have hi' : i ∉ insert j ν₀ := by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hi0⟩
      rw [Finset.erase_insert hi', Finset.erase_insert hj0]

/-- An extremal divisor-closed square-free set is complete (Bondarenko-Seip Lemma 2). -/
lemma sf_extremal_complete {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j) (ht1 : ∀ j, t j < 1)
    (htanti : StrictAnti t) {B : Finset (Finset ℕ)}
    (hdiv : sfDivClosed B)
    (hmax : ∀ B' : Finset (Finset ℕ), B'.card = B.card → sfS t B' ≤ sfS t B) :
    sfComplete B := by
  refine ⟨hdiv, ?_⟩
  intro β hβ j hjβ i hij hiβ
  by_contra hnot
  let B₀ : Finset (Finset ℕ) :=
    B.filter fun μ => j ∈ μ ∧ i ∉ μ ∧ insert i (μ.erase j) ∉ B
  have hβ0 : β ∈ B₀ := Finset.mem_filter.mpr ⟨hβ, hjβ, hiβ, hnot⟩
  let swap (μ : Finset ℕ) : Finset ℕ := insert i (μ.erase j)
  have hswap_inj : Set.InjOn swap (B₀ : Set (Finset ℕ)) := by
    intro μ₁ h₁ μ₂ h₂ heq
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    have hi1 : i ∉ μ₁.erase j := fun h => h1.2.1 (Finset.mem_of_mem_erase h)
    have hi2 : i ∉ μ₂.erase j := fun h => h2.2.1 (Finset.mem_of_mem_erase h)
    have her : μ₁.erase j = μ₂.erase j := by
      have := congrArg (fun s => s.erase i) heq
      simpa [swap, Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    have := congrArg (insert j) her
    rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at this
  let B₀' : Finset (Finset ℕ) := B₀.image swap
  let R : Finset (Finset ℕ) := B \ B₀
  have hdisj : Disjoint R B₀' := by
    rw [Finset.disjoint_left]
    intro s hsR hs'
    obtain ⟨μ, hμ0, rfl⟩ := Finset.mem_image.mp hs'
    exact (Finset.mem_filter.mp hμ0).2.2.2 (Finset.mem_sdiff.mp hsR).1
  let B' : Finset (Finset ℕ) := R ∪ B₀'
  have hB'card : B'.card = B.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hswap_inj]
    have hsub : B₀ ⊆ B := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hswap_pair : ∀ μ₁ ∈ B₀, ∀ μ₂ ∈ B₀, sfKern t (swap μ₁) (swap μ₂) = sfKern t μ₁ μ₂ := by
    intro μ₁ h₁ μ₂ h₂
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    have hi1 : i ∉ μ₁.erase j := fun h => h1.2.1 (Finset.mem_of_mem_erase h)
    have hi2 : i ∉ μ₂.erase j := fun h => h2.2.1 (Finset.mem_of_mem_erase h)
    rw [sfKern_insert_both t i hi1 hi2, sfKern_erase_both t j h1.1 h2.1]
  -- Compare cross-terms on `R` fiberwise over `base ν = (ν.erase i).erase j`
  let base (ν : Finset ℕ) : Finset ℕ := (ν.erase i).erase j
  let R0 : Finset (Finset ℕ) := R.image base
  have hmaps : ∀ ν ∈ R, base ν ∈ R0 := fun ν hν => Finset.mem_image_of_mem base hν
  have hbase_mem : ∀ ν₀ ∈ R0, ν₀ ∈ R ∧ i ∉ ν₀ ∧ j ∉ ν₀ := by
    intro ν₀ hν₀
    obtain ⟨ν, hνR, rfl⟩ := Finset.mem_image.mp hν₀
    have hνB : ν ∈ B := (Finset.mem_sdiff.mp hνR).1
    have h1 : ν.erase i ∈ B := by
      by_cases hi : i ∈ ν
      · exact hdiv ν hνB i hi
      · rwa [Finset.erase_eq_of_notMem hi]
    have h2 : (ν.erase i).erase j ∈ B := by
      by_cases hj : j ∈ ν.erase i
      · exact hdiv (ν.erase i) h1 j hj
      · rwa [Finset.erase_eq_of_notMem hj]
    have hj_not : j ∉ (ν.erase i).erase j := Finset.notMem_erase j _
    have hi_not : i ∉ (ν.erase i).erase j := fun h =>
      Finset.notMem_erase i ν (Finset.mem_of_mem_erase h)
    refine ⟨Finset.mem_sdiff.mpr ⟨h2, fun h => hj_not (Finset.mem_filter.mp h).2.1⟩, hi_not, hj_not⟩
  have htij : t j < t i := htanti hij
  have hfib_le : ∀ μ ∈ B₀, ∀ ν₀ ∈ R0,
      ∑ ν ∈ R.filter (fun ν => base ν = ν₀), sfKern t μ ν ≤
      ∑ ν ∈ R.filter (fun ν => base ν = ν₀), sfKern t (swap μ) ν := by
    intro μ hμ0 ν₀ hν₀
    have hμ := (Finset.mem_filter.mp hμ0).2
    obtain ⟨hν₀R, hiν₀, hjν₀⟩ := hbase_mem ν₀ hν₀
    have hν₀B : ν₀ ∈ B := (Finset.mem_sdiff.mp hν₀R).1
    have hiμ' : i ∉ μ.erase j := fun h => hμ.2.1 (Finset.mem_of_mem_erase h)
    have hjμ' : j ∉ μ.erase j := Finset.notMem_erase j μ
    set d := sfKern t (μ.erase j) ν₀
    have hd_pos : 0 < d := sfKern_pos ht0 _ _
    have hne_ij : i ≠ j := hij.ne
    -- Evaluate `sfKern t μ` and `sfKern t (swap μ)` on the 4 candidate points above `ν₀`
    have hk_0_old : sfKern t μ ν₀ = t j * d :=
      sfKern_erase_left_of_notMem t j hμ.1 hjν₀
    have hk_0_new : sfKern t (swap μ) ν₀ = t i * d :=
      sfKern_insert_left_of_notMem t i hiμ' hiν₀
    have hk_i_old : sfKern t μ (insert i ν₀) = t i * t j * d := by
      have hj_in : j ∉ insert i ν₀ := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne_ij.symm, hjν₀⟩
      rw [sfKern_erase_left_of_notMem t j hμ.1 hj_in, sfKern_symm,
        sfKern_insert_left_of_notMem t i hiν₀ hiμ', sfKern_symm]
      ring
    have hk_i_new : sfKern t (swap μ) (insert i ν₀) = d :=
      sfKern_insert_both t i hiμ' hiν₀
    have hk_j_old : sfKern t μ (insert j ν₀) = d := by
      rw [← sfKern_erase_both t j hμ.1 (Finset.mem_insert_self j ν₀), Finset.erase_insert hjν₀]
    have hk_j_new : sfKern t (swap μ) (insert j ν₀) = t i * t j * d := by
      have hi_jn : i ∉ insert j ν₀ := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne_ij, hiν₀⟩
      rw [sfKern_insert_left_of_notMem t i hiμ' hi_jn, sfKern_symm,
        sfKern_insert_left_of_notMem t j hjν₀ hjμ', sfKern_symm]
      ring
    have hk_ij_old : sfKern t μ (insert i (insert j ν₀)) = t i * d := by
      have hji : j ∈ insert i (insert j ν₀) := Finset.mem_insert_of_mem (Finset.mem_insert_self j ν₀)
      have her : (insert i (insert j ν₀)).erase j = insert i ν₀ := by
        rw [Finset.erase_insert_of_ne hne_ij, Finset.erase_insert hjν₀]
      rw [← sfKern_erase_both t j hμ.1 hji, her, sfKern_symm,
        sfKern_insert_left_of_notMem t i hiν₀ hiμ', sfKern_symm]
    have hk_ij_new : sfKern t (swap μ) (insert i (insert j ν₀)) = t j * d := by
      have hii : i ∉ insert j ν₀ := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne_ij, hiν₀⟩
      rw [sfKern_insert_both t i hiμ' hii, sfKern_symm,
        sfKern_insert_left_of_notMem t j hjν₀ hjμ', sfKern_symm]
    have hmem_fib : ∀ ν, ν ∈ R.filter (fun ν => base ν = ν₀) ↔
        ν ∈ R ∧ (ν = ν₀ ∨ ν = insert i ν₀ ∨ ν = insert j ν₀ ∨ ν = insert i (insert j ν₀)) := by
      intro ν
      rw [Finset.mem_filter]
      exact and_congr_right fun _ => erase_ij_eq_iff i j hne_ij hiν₀ hjν₀
    -- If `insert i ν₀ ∉ B`, then `insert j ν₀ ∉ R` and `insert i (insert j ν₀) ∉ R`!
    -- Wait: check all 4 combinations of `insert i ν₀ ∈ R`, `insert j ν₀ ∈ R`, `insert i (insert j ν₀) ∈ R`:
    -- Note if `insert j ν₀ ∈ R`, then `insert j ν₀ ∈ B` and `insert j ν₀ ∉ B₀`, so `insert i ν₀ ∈ B`,
    -- and since `j ∉ insert i ν₀`, `insert i ν₀ ∈ R`!
    -- And if `insert i (insert j ν₀) ∈ R`, then by `hdiv` both `insert i ν₀ ∈ B` and `insert j ν₀ ∈ B`,
    -- hence BOTH are in `R`!
    have himp_j : insert j ν₀ ∈ R → insert i ν₀ ∈ R := by
      intro hjR
      have hjB := (Finset.mem_sdiff.mp hjR).1
      have hjnot0 := (Finset.mem_sdiff.mp hjR).2
      have hiB : insert i ν₀ ∈ B := by
        by_contra hni
        apply hjnot0
        refine Finset.mem_filter.mpr ⟨hjB, Finset.mem_insert_self j ν₀, ?_, ?_⟩
        · simp only [Finset.mem_insert, not_or]; exact ⟨hne_ij, hiν₀⟩
        · rwa [Finset.erase_insert hjν₀]
      refine Finset.mem_sdiff.mpr ⟨hiB, fun h => ?_⟩
      have := (Finset.mem_filter.mp h).2.1
      simp only [Finset.mem_insert] at this
      rcases this with rfl | h'
      · exact hne_ij rfl
      · exact hjν₀ h'
    have himp_ij : insert i (insert j ν₀) ∈ R → insert i ν₀ ∈ R ∧ insert j ν₀ ∈ R := by
      intro hijR
      have hijB := (Finset.mem_sdiff.mp hijR).1
      have hjB : insert j ν₀ ∈ B := by
        have := hdiv _ hijB i (Finset.mem_insert_self i _)
        have hni : i ∉ insert j ν₀ := by simp only [Finset.mem_insert, not_or]; exact ⟨hne_ij, hiν₀⟩
        rwa [Finset.erase_insert hni] at this
      have hiB : insert i ν₀ ∈ B := by
        have := hdiv _ hijB j (Finset.mem_insert_of_mem (Finset.mem_insert_self j ν₀))
        have her : (insert i (insert j ν₀)).erase j = insert i ν₀ := by
          rw [Finset.erase_insert_of_ne hne_ij, Finset.erase_insert hjν₀]
        rwa [her] at this
      have hjR : insert j ν₀ ∈ R := by
        refine Finset.mem_sdiff.mpr ⟨hjB, fun h => ?_⟩
        have hnot := (Finset.mem_filter.mp h).2.2.2
        rw [Finset.erase_insert hjν₀] at hnot
        exact hnot hiB
      exact ⟨himp_j hjR, hjR⟩
    -- Now the 4 distinct elements:
    have hd0i : ν₀ ≠ insert i ν₀ := fun h => hiν₀ (h ▸ Finset.mem_insert_self i ν₀)
    have hd0j : ν₀ ≠ insert j ν₀ := fun h => hjν₀ (h ▸ Finset.mem_insert_self j ν₀)
    have hd0ij : ν₀ ≠ insert i (insert j ν₀) := fun h => hiν₀ (h ▸ Finset.mem_insert_self i _)
    have hdij : insert i ν₀ ≠ insert j ν₀ := fun h =>
      hjν₀ (by have := h ▸ Finset.mem_insert_self j ν₀; simp only [Finset.mem_insert] at this; rcases this with rfl | h'; exact absurd rfl hne_ij; exact h')
    have hdi_ij : insert i ν₀ ≠ insert i (insert j ν₀) := fun h =>
      hjν₀ (by have := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j ν₀); simp only [Finset.mem_insert] at this; rcases this with rfl | h'; exact absurd rfl hne_ij; exact h')
    have hdj_ij : insert j ν₀ ≠ insert i (insert j ν₀) := fun h =>
      hiν₀ (by have := h ▸ Finset.mem_insert_self i _; simp only [Finset.mem_insert] at this; rcases this with rfl | h'; exact absurd rfl hne_ij; exact h')
    by_cases h4 : insert i (insert j ν₀) ∈ R
    · obtain ⟨h2, h3⟩ := himp_ij h4
      have hfib : R.filter (fun ν => base ν = ν₀) =
          {ν₀, insert i ν₀, insert j ν₀, insert i (insert j ν₀)} := by
        ext ν; rw [hmem_fib]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl | rfl | rfl) <;> simp [hν₀R, h2, h3, h4]
      rw [hfib]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
        hd0i, hd0j, hd0ij, hdij, hdi_ij, hdj_ij, not_false_eq_true, and_self,
        Finset.sum_singleton, hk_0_old, hk_i_old, hk_j_old, hk_ij_old,
        hk_0_new, hk_i_new, hk_j_new, hk_ij_new]
      linarith
    · by_cases h3 : insert j ν₀ ∈ R
      · have h2 := himp_j h3
        have hfib : R.filter (fun ν => base ν = ν₀) = {ν₀, insert i ν₀, insert j ν₀} := by
          ext ν; rw [hmem_fib]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hνR, rfl | rfl | rfl | rfl⟩
            · left; rfl
            · right; left; rfl
            · right; right; rfl
            · exact absurd hνR h4
          · rintro (rfl | rfl | rfl) <;> simp [hν₀R, h2, h3]
        rw [hfib]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          hd0i, hd0j, hdij, not_false_eq_true, and_self, Finset.sum_singleton,
          hk_0_old, hk_i_old, hk_j_old, hk_0_new, hk_i_new, hk_j_new]
        nlinarith [htij, hd_pos]
      · by_cases h2 : insert i ν₀ ∈ R
        · have hfib : R.filter (fun ν => base ν = ν₀) = {ν₀, insert i ν₀} := by
            ext ν; rw [hmem_fib]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hνR, rfl | rfl | rfl | rfl⟩
              · left; rfl
              · right; rfl
              · exact absurd hνR h3
              · exact absurd hνR h4
            · rintro (rfl | rfl) <;> simp [hν₀R, h2]
          rw [hfib]
          simp only [Finset.sum_pair hd0i, hk_0_old, hk_i_old, hk_0_new, hk_i_new]
          have hti0 := ht0 i
          have htj1 := ht1 j
          have hdiff : 0 < (1 - t j) * (1 + t i) * d := by
            have h1 : 0 < 1 - t j := sub_pos.mpr htj1
            have h2 : 0 < 1 + t i := by linarith
            positivity
          linarith
        · have hfib : R.filter (fun ν => base ν = ν₀) = {ν₀} := by
            ext ν; rw [hmem_fib]; simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hνR, rfl | rfl | rfl | rfl⟩
              · rfl
              · exact absurd hνR h2
              · exact absurd hνR h3
              · exact absurd hνR h4
            · rintro rfl; exact ⟨hν₀R, Or.inl rfl⟩
          rw [hfib, Finset.sum_singleton, Finset.sum_singleton, hk_0_old, hk_0_new]
          nlinarith
  -- Strict inequality for `μ = β` at `ν₀ = β.erase j`
  have hβ_strict :
      ∑ ν ∈ R, sfKern t β ν < ∑ ν ∈ R, sfKern t (swap β) ν := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_lt_sum (fun ν₀ hν₀ => hfib_le β hβ0 ν₀ hν₀) ?_
    let ν₀ := β.erase j
    have hν₀B : ν₀ ∈ B := hdiv β hβ j hjβ
    have hjν₀ : j ∉ ν₀ := Finset.notMem_erase j β
    have hiν₀ : i ∉ ν₀ := fun h => hiβ (Finset.mem_of_mem_erase h)
    have hν₀R : ν₀ ∈ R := Finset.mem_sdiff.mpr ⟨hν₀B, fun h => hjν₀ (Finset.mem_filter.mp h).2.1⟩
    have hbase_eq : base ν₀ = ν₀ := by
      unfold base
      rw [Finset.erase_eq_of_notMem hiν₀, Finset.erase_eq_of_notMem hjν₀]
    have hν₀R0 : ν₀ ∈ R0 := Finset.mem_image.mpr ⟨ν₀, hν₀R, hbase_eq⟩
    refine ⟨ν₀, hν₀R0, ?_⟩
    have hniB : insert i ν₀ ∉ B := hnot
    have hfib : R.filter (fun ν => base ν = ν₀) = {ν₀} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hνR, hbase⟩
        have hνB := (Finset.mem_sdiff.mp hνR).1
        by_cases hi : i ∈ ν
        · exfalso
          have h1 : ν.erase j ∈ B := by
            by_cases hj : j ∈ ν
            · exact hdiv ν hνB j hj
            · rwa [Finset.erase_eq_of_notMem hj]
          have heq : ν.erase j = insert i ν₀ := by
            ext x
            have hbx := Finset.ext_iff.mp hbase x
            simp only [base, Finset.mem_erase] at hbx
            simp only [Finset.mem_erase, Finset.mem_insert]
            by_cases hxj : x = j
            · subst hxj; simp [hij.ne', hjν₀]
            · by_cases hxi : x = i
              · subst hxi; simp [hij.ne, hi]
              · simp [hxj, hxi] at hbx ⊢; exact hbx
          exact hniB (heq ▸ h1)
        · by_cases hj : j ∈ ν
          · exfalso
            have heq : ν = insert j ν₀ := by
              ext x
              have hbx := Finset.ext_iff.mp hbase x
              simp only [base, Finset.mem_erase] at hbx
              simp only [Finset.mem_insert]
              by_cases hxj : x = j
              · subst hxj; simp [hj]
              · by_cases hxi : x = i
                · subst hxi; simp [hi, hij.ne, hiν₀]
                · simp [hxj, hxi] at hbx ⊢; exact hbx
            apply (Finset.mem_sdiff.mp hνR).2
            refine Finset.mem_filter.mpr ⟨hνB, hj, hi, ?_⟩
            rw [heq, Finset.erase_insert hjν₀]
            exact hniB
          · rw [← hbase]; unfold base
            rw [Finset.erase_eq_of_notMem hi, Finset.erase_eq_of_notMem hj]
      · rintro rfl; exact ⟨hν₀R, hbase_eq⟩
    rw [hfib, Finset.sum_singleton, Finset.sum_singleton]
    have h1 : sfKern t β ν₀ = t j * sfKern t ν₀ ν₀ :=
      sfKern_erase_left_of_notMem t j hjβ hjν₀
    have h2 : sfKern t (swap β) ν₀ = t i * sfKern t ν₀ ν₀ :=
      sfKern_insert_left_of_notMem t i hiν₀ hiν₀
    have hd : 0 < sfKern t ν₀ ν₀ := sfKern_pos ht0 _ _
    rw [h1, h2]
    nlinarith
  have hcross_lt :
      ∑ μ ∈ B₀, ∑ ν ∈ R, sfKern t μ ν < ∑ μ ∈ B₀, ∑ ν ∈ R, sfKern t (swap μ) ν := by
    refine Finset.sum_lt_sum (fun μ hμ => ?_) ⟨β, hβ0, hβ_strict⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_le_sum fun ν₀ hν₀ => hfib_le μ hμ ν₀ hν₀
  -- Assemble `sfS t B < sfS t B'`
  have hdisjB : Disjoint R B₀ := Finset.sdiff_disjoint
  have hunionB : R ∪ B₀ = B := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hexpand : ∀ (A X : Finset (Finset ℕ)), Disjoint R A → X = R ∪ A →
      sfS t X = (∑ u ∈ R, ∑ v ∈ R, sfKern t u v) +
        (∑ u ∈ A, ∑ v ∈ A, sfKern t u v) +
        2 * (∑ u ∈ A, ∑ v ∈ R, sfKern t u v) := by
    intro A X hdisjA hX
    unfold sfS
    rw [hX, Finset.sum_union hdisjA]
    simp_rw [Finset.sum_union hdisjA, Finset.sum_add_distrib]
    have hsym : ∑ u ∈ R, ∑ v ∈ A, sfKern t u v = ∑ u ∈ A, ∑ v ∈ R, sfKern t u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => sfKern_symm t v u
    linarith
  have hSB := hexpand B₀ B hdisjB hunionB.symm
  have hSB' := hexpand B₀' B' hdisj rfl
  have hB₀'_self : ∑ u ∈ B₀', ∑ v ∈ B₀', sfKern t u v = ∑ u ∈ B₀, ∑ v ∈ B₀, sfKern t u v := by
    dsimp only [B₀']
    rw [Finset.sum_image hswap_inj]
    simp_rw [Finset.sum_image hswap_inj]
    exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hswap_pair u hu v hv
  have hB₀'_cross : ∑ u ∈ B₀', ∑ v ∈ R, sfKern t u v = ∑ u ∈ B₀, ∑ v ∈ R, sfKern t (swap u) v := by
    dsimp only [B₀']
    rw [Finset.sum_image hswap_inj]
  have hlt : sfS t B < sfS t B' := by
    rw [hSB, hSB', hB₀'_self, hB₀'_cross]
    linarith
  exact (not_lt.mpr (hmax B' hB'card)) hlt


/-- In a divisor-closed set `B`, `2 ^ s.card ≤ B.card` for every `s ∈ B`. -/
lemma sfDivClosed_two_pow_le {B : Finset (Finset ℕ)} (hB : sfDivClosed B)
    {s : Finset ℕ} (hs : s ∈ B) : 2 ^ s.card ≤ B.card := by
  have hsub : s.powerset ⊆ B := fun u hu =>
    sfDivClosed_subset hB hs (Finset.mem_powerset.mp hu)
  calc
    2 ^ s.card = s.powerset.card := (Finset.card_powerset s).symm
    _ ≤ B.card := Finset.card_le_card hsub

/-- Shifting any element of a sorted tuple down preserves membership in a complete set `B`. -/
lemma sfComplete_shift_down {B : Finset (Finset ℕ)} (hB : sfComplete B)
    {k : ℕ} (u v : Fin k → ℕ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hle : ∀ r : Fin k, u r ≤ v r)
    (hvB : (Finset.univ.image v) ∈ B) :
    (Finset.univ.image u) ∈ B := by
  -- Induct on how many initial coordinates `m ≤ k` have already been shifted from `v` to `u`
  suffices hstep : ∀ m : ℕ, m ≤ k →
      (Finset.univ.image fun r : Fin k => if r.val < m then u r else v r) ∈ B by
    have hfin := hstep k le_rfl
    convert hfin using 2
    ext r
    simp [r.isLt]
  intro m hm
  induction m with
  | zero =>
    convert hvB using 2
    ext r
    simp
  | succ m ih =>
    have hm_lt : m < k := hm
    have hprev := ih (Nat.le_of_lt hm_lt)
    let f : Fin k → ℕ := fun r => if r.val < m then u r else v r
    let g : Fin k → ℕ := fun r => if r.val < m + 1 then u r else v r
    let r₀ : Fin k := ⟨m, hm_lt⟩
    change Finset.univ.image f ∈ B at hprev
    change Finset.univ.image g ∈ B
    by_cases heq : u r₀ = v r₀
    · convert hprev using 2
      ext r
      dsimp only [f, g]
      by_cases hr : r.val < m
      · have hr1 : r.val < m + 1 := Nat.lt_succ_of_lt hr
        rw [ite_eq_left hr, ite_eq_left hr1]
      · by_cases hrm : r.val = m
        · have hr0 : r = r₀ := Fin.ext hrm
          subst hr0
          simp [heq]
        · have hr1 : ¬ r.val < m + 1 := by omega
          rw [ite_eq_right hr, ite_eq_right hr1]
    · have hlt : u r₀ < v r₀ := lt_of_le_of_ne (hle r₀) heq
      have hvr0_mem : v r₀ ∈ Finset.univ.image f :=
        Finset.mem_image.mpr ⟨r₀, Finset.mem_univ _, by simp [f, r₀]⟩
      have hur0_not : u r₀ ∉ Finset.univ.image f := by
        intro hmem
        obtain ⟨r, _, hfr⟩ := Finset.mem_image.mp hmem
        dsimp only [f] at hfr
        by_cases hr : r.val < m
        · rw [ite_eq_left hr] at hfr
          have : u r < u r₀ := hu (show r < r₀ from hr)
          omega
        · rw [ite_eq_right hr] at hfr
          have hge : v r₀ ≤ v r := hv.monotone (show r₀ ≤ r by
            change m ≤ r.val; omega)
          omega
      have hnew : insert (u r₀) ((Finset.univ.image f).erase (v r₀)) ∈ B :=
        hB.2 _ hprev (v r₀) hvr0_mem (u r₀) hlt hur0_not
      have hset_eq : Finset.univ.image g = insert (u r₀) ((Finset.univ.image f).erase (v r₀)) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨r, rfl⟩
          by_cases hrm : r = r₀
          · subst hrm; left; simp [g, r₀]
          · right
            have hne_val : r.val ≠ m := fun h => hrm (Fin.ext h)
            have hfg : g r = f r := by
              dsimp only [f, g]
              by_cases hr : r.val < m
              · rw [ite_eq_left hr, ite_eq_left (Nat.lt_succ_of_lt hr)]
              · have hr1 : ¬ r.val < m + 1 := by omega
                rw [ite_eq_right hr, ite_eq_right hr1]
            rw [hfg]
            refine ⟨?_, r, rfl⟩
            dsimp only [f]
            by_cases hr : r.val < m
            · rw [ite_eq_left hr]
              have h1 : u r < u r₀ := hu (show r < r₀ from hr)
              omega
            · rw [ite_eq_right hr]
              have hgt : r₀ < r := by change m < r.val; omega
              exact (hv hgt).ne'
        · rintro (rfl | ⟨hne, r, rfl⟩)
          · exact ⟨r₀, by simp [g, r₀]⟩
          · have hrm : r ≠ r₀ := by
              intro h; subst h; simp [f, r₀] at hne
            have hne_val : r.val ≠ m := fun h => hrm (Fin.ext h)
            refine ⟨r, ?_⟩
            dsimp only [f, g]
            by_cases hr : r.val < m
            · rw [ite_eq_left hr, ite_eq_left (Nat.lt_succ_of_lt hr)]
            · have hr1 : ¬ r.val < m + 1 := by omega
              rw [ite_eq_right hr, ite_eq_right hr1]
      rwa [hset_eq]

/-- Recursive builder of distinct tuples `[x_{m-1}, ..., x_0]` with `x_r ≤ b_r`. -/
def validTuples : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | b :: bs =>
    (validTuples bs).biUnion fun l =>
      ((Finset.range (b + 1)).filter fun x => x ∉ l).image fun x => x :: l

lemma validTuples_mem_props : ∀ (bs : List ℕ) (l : List ℕ), l ∈ validTuples bs →
    ∃ hlen : l.length = bs.length, l.Nodup ∧
      ∀ (i : ℕ) (hi : i < bs.length), l[i]'(hlen.symm ▸ hi) ≤ bs[i]'hi := by
  intro bs
  induction bs with
  | nil =>
    intro l hl
    simp only [validTuples, Finset.mem_singleton] at hl
    subst hl
    exact ⟨rfl, List.nodup_nil, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons b bs ih =>
    intro l hl
    simp only [validTuples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at hl
    obtain ⟨l', hl', x, ⟨hxb, hxnot⟩, rfl⟩ := hl
    obtain ⟨hlen, hnd, hle⟩ := ih l' hl'
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_⟩
    intro i hi
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa using hle i hi'

lemma validTuples_card_ge' (bs : List ℕ) :
    (List.ofFn fun i : Fin bs.length => bs[i] + 1 - (bs.length - 1 - i.val)).prod ≤
      (validTuples bs).card := by
  induction bs with
  | nil => simp [validTuples]
  | cons b bs ih =>
    have hdisj : (validTuples bs : Set (List ℕ)).PairwiseDisjoint
        (fun l => ((Finset.range (b + 1)).filter fun x => x ∉ l).image fun x => x :: l) := by
      intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (List.cons.inj heq).2.symm
    have hcard_eq : (validTuples (b :: bs)).card =
        ∑ l ∈ validTuples bs, (((Finset.range (b + 1)).filter fun x => x ∉ l).image fun x => x :: l).card :=
      Finset.card_biUnion hdisj
    have hstep : ∀ l ∈ validTuples bs,
        b + 1 - bs.length ≤
          (((Finset.range (b + 1)).filter fun x => x ∉ l).image fun x => x :: l).card := by
      intro l hl
      have hlen := (validTuples_mem_props bs l hl).1
      rw [Finset.card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
      have hsub : Finset.range (b + 1) \ l.toFinset ⊆ (Finset.range (b + 1)).filter fun x => x ∉ l := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, fun h => hx2 (List.mem_toFinset.mpr h)⟩
      have h1 : (Finset.range (b + 1)).card - l.toFinset.card ≤
          (Finset.range (b + 1) \ l.toFinset).card := Finset.le_card_sdiff _ _
      have h2 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
      have h3 : (Finset.range (b + 1)).card = b + 1 := Finset.card_range _
      have h4 := Finset.card_le_card hsub
      omega
    have hsum_ge : (validTuples bs).card * (b + 1 - bs.length) ≤ (validTuples (b :: bs)).card := by
      rw [hcard_eq]
      calc
        (validTuples bs).card * (b + 1 - bs.length)
            = ∑ _l ∈ validTuples bs, (b + 1 - bs.length) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ l ∈ validTuples bs,
              (((Finset.range (b + 1)).filter fun x => x ∉ l).image fun x => x :: l).card :=
              Finset.sum_le_sum hstep
    have hprod_eq :
        (List.ofFn fun i : Fin (b :: bs).length => (b :: bs)[i] + 1 - ((b :: bs).length - 1 - i.val)).prod =
        (b + 1 - bs.length) *
        (List.ofFn fun i : Fin bs.length => bs[i] + 1 - (bs.length - 1 - i.val)).prod := by
      rw [List.prod_ofFn, List.prod_ofFn]
      have hlen : (b :: bs).length = bs.length + 1 := List.length_cons
      calc
        (∏ i : Fin (b :: bs).length, ((b :: bs)[i] + 1 - ((b :: bs).length - 1 - i.val)))
            = ∏ i : Fin (bs.length + 1),
                ((b :: bs)[i.val]'(by omega) + 1 - (bs.length - i.val)) := by
              refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
              simp [hlen]
        _ = (b + 1 - bs.length) *
            ∏ i : Fin bs.length, (bs[i] + 1 - (bs.length - 1 - i.val)) := by
              rw [Fin.prod_univ_succ]
              congr 1
              refine Finset.prod_congr rfl fun x _ => by
                simp only [Fin.val_succ, List.getElem_cons_succ]
                congr 1
                omega
    rw [hprod_eq, mul_comm]
    exact (Nat.mul_le_mul_right _ ih).trans hsum_ge

/-- The number of `Nodup` lists with a given `toFinset` of cardinality `k` is at most `k!`. -/
lemma card_nodup_lists_with_toFinset_le (F : Finset (List ℕ)) (u : Finset ℕ)
    (hF : ∀ l ∈ F, l.Nodup ∧ l.toFinset = u) :
    F.card ≤ u.card.factorial := by
  let emb : Fin u.card ↪o ℕ := u.orderEmbOfFin rfl
  have hlen : ∀ l ∈ F, l.length = u.card := fun l hl => by
    have ⟨hnd, hto⟩ := hF l hl
    rw [← hto, List.toFinset_card_of_nodup hnd]
  -- Map each `l ∈ F` to an injection `Fin u.card → Fin u.card` (hence a permutation)
  have hex : ∀ l (hl : l ∈ F), ∃ σ : Equiv.Perm (Fin u.card),
      ∀ i : Fin u.card, emb (σ i) = l[i.val]'(by have := hlen l hl; omega) := by
    intro l hl
    obtain ⟨hnd, hto⟩ := hF l hl
    have hl_len := hlen l hl
    have hmem : ∀ i : Fin u.card, l[i.val]'(by omega) ∈ u := by
      intro i
      have h1 : l[i.val]'(by omega) ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      exact hto ▸ h1
    have hfin : ∀ i : Fin u.card, ∃ j : Fin u.card, emb j = l[i.val]'(by omega) := by
      intro i
      have hrange : l[i.val]'(by omega) ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem i
      exact hrange
    choose f hf using hfin
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : l[i₁.val]'(by omega) = l[i₂.val]'(by omega) := by
        rw [← hf i₁, ← hf i₂, heq]
      have h2 := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i₁.val, by omega⟩) (a₂ := ⟨i₂.val, by omega⟩) h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
  classical
  let toPerm (l : List ℕ) : Equiv.Perm (Fin u.card) :=
    if h : l ∈ F then Classical.choose (hex l h) else 1
  have hinj : Set.InjOn toPerm (F : Set (List ℕ)) := by
    intro l₁ h₁ l₂ h₂ heq
    simp only [Finset.mem_coe] at h₁ h₂
    have h1 := Classical.choose_spec (hex l₁ h₁)
    have h2 := Classical.choose_spec (hex l₂ h₂)
    have hσ : Classical.choose (hex l₁ h₁) = Classical.choose (hex l₂ h₂) := by
      simpa [toPerm, h₁, h₂] using heq
    apply List.ext_getElem ((hlen l₁ h₁).trans (hlen l₂ h₂).symm)
    intro i hi₁ hi₂
    have hi : i < u.card := by have := hlen l₁ h₁; omega
    have e1 := h1 ⟨i, hi⟩
    have e2 := h2 ⟨i, hi⟩
    rw [← e1, ← e2, hσ]
  calc
    F.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin u.card))).card :=
      Finset.card_le_card_of_injOn toPerm (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card (Equiv.Perm (Fin u.card)) := Finset.card_univ
    _ = u.card.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Bondarenko-Seip Lemma 3 (shifted to clean threshold `T₀ = 2 * (Nat.log 2 N + 1)`):
    For a complete set `B` of size `N ≥ 4` and any `s ∈ B`,
    `∑ j ∈ s.filter (T₀ ≤ ·), (log j - log (log N)) ≤ 5 * log N`. -/
lemma sf_complete_log_sum {B : Finset (Finset ℕ)} (hB : sfComplete B)
    {N : ℕ} (hNcard : B.card = N) (hN4 : 4 ≤ N) {s : Finset ℕ} (hs : s ∈ B) :
    let L : ℕ := Nat.log 2 N + 1
    let T₀ : ℕ := 2 * L
    ∑ j ∈ s.filter (T₀ ≤ ·), (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))) ≤
      5 * Real.log (N : ℝ) := by
  intro L T₀
  set s₂ := s.filter (T₀ ≤ ·)
  set k := s₂.card
  have h2pow : 2 ^ s.card ≤ N := hNcard ▸ sfDivClosed_two_pow_le hB.1 hs
  have hs_le_log : s.card ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2pow
  have hk_lt_L : k < L := by
    have hk_le : k ≤ s.card := Finset.card_filter_le s _
    omega
  by_cases hk0 : k = 0
  · have hemp : s₂ = ∅ := Finset.card_eq_zero.mp hk0
    rw [hemp, Finset.sum_empty]
    have hlogN_pos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  let v : Fin k → ℕ := s₂.orderEmbOfFin rfl
  have hv_strict : StrictMono v := (s₂.orderEmbOfFin rfl).strictMono
  have hv_img : Finset.univ.image v = s₂ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change x ∈ Set.range (s₂.orderEmbOfFin rfl) ↔ x ∈ s₂
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hs₂B : s₂ ∈ B := sfDivClosed_subset hB.1 hs (Finset.filter_subset _ _)
  -- Build `bs = [v (k-1), v (k-2), ..., v 0]` so index `i` has bound `v (k - 1 - i)`
  let bs : List ℕ := List.ofFn fun i : Fin k => v ⟨k - 1 - i.val, by omega⟩
  have hbs_len : bs.length = k := List.length_ofFn
  -- Every `l ∈ validTuples bs` has `l.toFinset ∈ B`!
  have hmemB : ∀ l ∈ validTuples bs, l.toFinset ∈ B := by
    intro l hl
    obtain ⟨hlen, hnd, hle⟩ := validTuples_mem_props bs l hl
    have hcard_u : l.toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hnd, hlen, hbs_len]
    let u : Fin k → ℕ := l.toFinset.orderEmbOfFin hcard_u
    have hu_strict : StrictMono u := (l.toFinset.orderEmbOfFin hcard_u).strictMono
    have hu_img : Finset.univ.image u = l.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change x ∈ Set.range (l.toFinset.orderEmbOfFin hcard_u) ↔ x ∈ l.toFinset
      rw [Finset.range_orderEmbOfFin]
      rfl
    have huv : ∀ r : Fin k, u r ≤ v r := by
      intro r
      -- At least `r + 1` distinct elements of `l.toFinset` are `≤ v r` (the last `r + 1` entries of `l`)
      let S_low : Finset ℕ := (Finset.range (r.val + 1)).image fun t =>
        if h : k - 1 - t < l.length then l[k - 1 - t]'h else 0
      have hSlow_sub : S_low ⊆ l.toFinset.filter (· ≤ v r) := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have ht' : t ≤ r.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hlt_bs : k - 1 - t < bs.length := by omega
        have hlt_l : k - 1 - t < l.length := by omega
        rw [dite_eq_left hlt_l]
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt_l), ?_⟩
        have h1 : l[k - 1 - t]'hlt_l ≤ bs[k - 1 - t]'hlt_bs := hle (k - 1 - t) hlt_bs
        have h2 : bs[k - 1 - t]'hlt_bs = v ⟨t, by omega⟩ := by
          dsimp only [bs]
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          dsimp only
          omega
        have h3 : v ⟨t, by omega⟩ ≤ v r := hv_strict.monotone (show (⟨t, by omega⟩ : Fin k) ≤ r from ht')
        omega
      have hSlow_card : S_low.card = r.val + 1 := by
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_range _
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hlt1 : k - 1 - t₁ < l.length := by omega
          have hlt2 : k - 1 - t₂ < l.length := by omega
          dsimp only at heq
          rw [dite_eq_left hlt1, dite_eq_left hlt2] at heq
          have h1 := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨k - 1 - t₁, hlt1⟩) (a₂ := ⟨k - 1 - t₂, hlt2⟩) heq
          have h2 : k - 1 - t₁ = k - 1 - t₂ := congrArg Fin.val h1
          omega
      by_contra hgt
      push Not at hgt
      -- Then every element of `l.toFinset.filter (· ≤ v r)` is `< u r`, so its image under `u⁻¹` has `< r` elements!
      have hsub_lt : l.toFinset.filter (· ≤ v r) ⊆ (Finset.univ.filter (· < r)).image u := by
        intro x hx
        obtain ⟨hxl, hxv⟩ := Finset.mem_filter.mp hx
        have hxmem : x ∈ Finset.univ.image u := hu_img.symm ▸ hxl
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxmem
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hu_strict.lt_iff_lt.mp (lt_of_le_of_lt hxv hgt)
      have hcard_lt : (l.toFinset.filter (· ≤ v r)).card ≤ r.val := by
        calc
          (l.toFinset.filter (· ≤ v r)).card
              ≤ ((Finset.univ.filter (· < r)).image u).card := Finset.card_le_card hsub_lt
          _ ≤ (Finset.univ.filter (· < r)).card := Finset.card_image_le
          _ ≤ (Finset.range r.val).card := by
                refine Finset.card_le_card_of_injOn Fin.val (fun q hq =>
                  Finset.mem_range.mpr (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h => Fin.ext h)
          _ = r.val := Finset.card_range _
      have hge := Finset.card_le_card hSlow_sub
      omega
    rw [← hu_img]
    exact sfComplete_shift_down hB u v hu_strict hv_strict huv (hv_img.symm ▸ hs₂B)
  -- Fiberwise count ` (validTuples bs).card ≤ k! * N`
  have hcount : (validTuples bs).card ≤ k.factorial * N := by
    rw [Finset.card_eq_sum_card_fiberwise (f := List.toFinset) hmemB]
    calc
      ∑ u ∈ B, ((validTuples bs).filter fun l => l.toFinset = u).card
          ≤ ∑ _u ∈ B, k.factorial := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hne : ((validTuples bs).filter fun l => l.toFinset = u).Nonempty
            · obtain ⟨l₀, hl₀⟩ := hne
              obtain ⟨hl₀v, hl₀u⟩ := Finset.mem_filter.mp hl₀
              obtain ⟨hlen, hnd, _⟩ := validTuples_mem_props bs l₀ hl₀v
              have hucard : u.card = k := by
                rw [← hl₀u, List.toFinset_card_of_nodup hnd, hlen, hbs_len]
              rw [← hucard]
              exact card_nodup_lists_with_toFinset_le _ u fun l hl =>
                ⟨(validTuples_mem_props bs l (Finset.mem_filter.mp hl).1).2.1,
                 (Finset.mem_filter.mp hl).2⟩
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
      _ = B.card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ = k.factorial * N := by rw [hNcard, mul_comm]
  -- Lower bound ` (validTuples bs).card` by `∏ r : Fin k, (v r + 1 - r)`
  have hprod_le : (∏ r : Fin k, (v r + 1 - r.val)) ≤ k.factorial * N := by
    have h1 := (validTuples_card_ge' bs).trans hcount
    have h2 : (List.ofFn fun i : Fin bs.length => bs[i] + 1 - (bs.length - 1 - i.val)).prod =
        ∏ r : Fin k, (v r + 1 - r.val) := by
      rw [List.prod_ofFn]
      refine Fintype.prod_equiv (Equiv.trans (finCongr hbs_len) (Fin.revPerm)) _ _ fun i => ?_
      simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
      have hget : bs[i.val]'i.isLt = v ⟨k - 1 - i.val, by omega⟩ := by
        have hlt : i.val < k := hbs_len ▸ i.isLt
        simp [bs]
      have hget' : bs[i] = v ⟨k - 1 - i.val, by omega⟩ := hget
      rw [hget']
      have hfin : (⟨k - 1 - i.val, by omega⟩ : Fin k) = (Fin.cast hbs_len i).rev := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      rw [hfin]
      congr 1
      omega
    rwa [h2] at h1
  -- Convert to real inequality `∏ r : Fin k, (v r : ℝ) / (2 * L) ≤ N`
  have hfact_le : (k.factorial : ℝ) ≤ (L : ℝ) ^ k := by
    have hnat : k.factorial ≤ L ^ k := by
      have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      exact h1.trans (Nat.pow_le_pow_left hk_lt_L.le k)
    exact_mod_cast hnat
  have hv_ge_T0 : ∀ r : Fin k, T₀ ≤ v r := by
    intro r
    have hmem : v r ∈ s₂ := hv_img ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
    exact (Finset.mem_filter.mp hmem).2
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hreal_prod : ∏ r : Fin k, ((v r : ℝ) / (2 * (L : ℝ))) ≤ (N : ℝ) := by
    have hterm : ∀ r : Fin k, (v r : ℝ) / 2 ≤ ((v r + 1 - r.val : ℕ) : ℝ) := by
      intro r
      have hge := hv_ge_T0 r
      have hr : r.val < k := r.isLt
      have hnat : v r ≤ 2 * (v r + 1 - r.val) := by omega
      have hcast : (v r : ℝ) ≤ 2 * ((v r + 1 - r.val : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hprod1 : ∏ r : Fin k, ((v r : ℝ) / 2) ≤ ((k.factorial * N : ℕ) : ℝ) := by
      have hple : ∀ (s : Finset (Fin k)),
          ∏ r ∈ s, ((v r : ℝ) / 2) ≤ ∏ r ∈ s, ((v r + 1 - r.val : ℕ) : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a) ih
            (Finset.prod_nonneg fun r _ => by positivity) (by positivity)
      calc
        ∏ r : Fin k, ((v r : ℝ) / 2)
            ≤ ∏ r : Fin k, ((v r + 1 - r.val : ℕ) : ℝ) := hple Finset.univ
        _ = ((∏ r : Fin k, (v r + 1 - r.val) : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ ((k.factorial * N : ℕ) : ℝ) := by exact_mod_cast hprod_le
    have hprod2 : ∏ r : Fin k, ((v r : ℝ) / (2 * (L : ℝ))) =
        (∏ r : Fin k, ((v r : ℝ) / 2)) / (L : ℝ) ^ k := by
      have hLk : (L : ℝ) ^ k = ∏ _r : Fin k, (L : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hLk, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => by ring
    rw [hprod2, div_le_iff₀ (pow_pos hLpos k)]
    have h1 : ((k.factorial * N : ℕ) : ℝ) ≤ (N : ℝ) * (L : ℝ) ^ k := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact hprod1.trans h1
  -- Take logs!
  have hv_pos : ∀ r : Fin k, (0 : ℝ) < (v r : ℝ) := fun r => by
    have := hv_ge_T0 r
    exact_mod_cast (by omega : 0 < v r)
  have hlog_sum : ∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (2 * (L : ℝ))) ≤ Real.log (N : ℝ) := by
    have hpos_prod : 0 < ∏ r : Fin k, ((v r : ℝ) / (2 * (L : ℝ))) :=
      Finset.prod_pos fun r _ => div_pos (hv_pos r) (by positivity)
    have hlog1 : Real.log (∏ r : Fin k, ((v r : ℝ) / (2 * (L : ℝ)))) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hpos_prod hreal_prod
    rw [Real.log_prod (fun r _ => (div_pos (hv_pos r) (by positivity)).ne')] at hlog1
    have hrew : ∑ r : Fin k, Real.log ((v r : ℝ) / (2 * (L : ℝ))) =
        ∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (2 * (L : ℝ))) := by
      refine Finset.sum_congr rfl fun r _ => Real.log_div (hv_pos r).ne' (by positivity)
    rwa [hrew] at hlog1
  -- Compare `Real.log (2 * L)` with `Real.log (Real.log N) + 2`:
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2L : Real.log (2 * (L : ℝ)) ≤ Real.log (Real.log (N : ℝ)) + 2 := by
    have h2pow_log : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog_nat : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) h2pow_log
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogN_ge_1 : 1 ≤ Real.log (N : ℝ) := by
      have he : Real.exp 1 ≤ (4 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN4)
    have hL_le : (L : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      dsimp only [L]
      push_cast
      nlinarith
    have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2.718 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      linarith
    have h2L_le : 2 * (L : ℝ) ≤ Real.exp 2 * Real.log (N : ℝ) := by nlinarith
    calc
      Real.log (2 * (L : ℝ))
          ≤ Real.log (Real.exp 2 * Real.log (N : ℝ)) :=
            Real.log_le_log (by positivity) h2L_le
      _ = Real.log (Real.exp 2) + Real.log (Real.log (N : ℝ)) :=
            Real.log_mul (Real.exp_pos 2).ne' hlogN_pos.ne'
      _ = Real.log (Real.log (N : ℝ)) + 2 := by rw [Real.log_exp]; ring
  have hk_le_logN : (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) := by
      have h1 : k ≤ s.card := Finset.card_filter_le s _
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) h1).trans h2pow
    have hlog1 := Real.log_le_log (by positivity) h2k
    rw [Real.log_pow] at hlog1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hsum_eq :
      ∑ j ∈ s₂, (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))) =
      ∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (Real.log (N : ℝ))) := by
    rw [← hv_img, Finset.sum_image (fun a _ b _ h => hv_strict.injective h)]
  rw [hsum_eq]
  calc
    ∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (Real.log (N : ℝ)))
        ≤ ∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (2 * (L : ℝ)) + 2) := by
          refine Finset.sum_le_sum fun r _ => by linarith
    _ = (∑ r : Fin k, (Real.log (v r : ℝ) - Real.log (2 * (L : ℝ)))) + 2 * (k : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ Real.log (N : ℝ) + 2 * (2 * Real.log (N : ℝ)) := by nlinarith
    _ = 5 * Real.log (N : ℝ) := by ring

/-! ### Bondarenko-Seip Lemma 4 (LCM Cauchy-Schwarz) and Euler product -/

lemma sum_powerset_prod (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ s.powerset, ∏ j ∈ u, f j = ∏ j ∈ s, (1 + f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ u ∈ s.powerset, ∏ j ∈ insert a u, f j =
            f a * ∑ u ∈ s.powerset, ∏ j ∈ u, f j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
          rw [Finset.prod_insert hau]
        rw [h1, ih]
        ring
      · intro u₁ hu₁ u₂ hu₂ heq
        have ha1 : a ∉ u₁ := fun h => ha (Finset.mem_powerset.mp hu₁ h)
        have ha2 : a ∉ u₂ := fun h => ha (Finset.mem_powerset.mp hu₂ h)
        have := congrArg (fun v => v.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
      exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a v))

lemma prod_one_add_le_exp {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∏ j ∈ s, (1 + f j) ≤ Real.exp (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have h1 : 1 + f a ≤ Real.exp (f a) := by
      have := Real.add_one_le_exp (f a)
      linarith
    have h2 : ∏ j ∈ s, (1 + f j) ≤ Real.exp (∑ j ∈ s, f j) :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 : 0 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.prod_nonneg fun j hj => by linarith [hf j (Finset.mem_insert_of_mem hj)]
    exact mul_le_mul h1 h2 h3 (Real.exp_pos _).le

/-- Bondarenko-Seip Lemma 4: `sfS t B ≤ ∑ β ∈ B*, (∑ s ∈ B with s ⊆ β, ∏ j ∈ β \ s, t j)^2`. -/
lemma sf_sum_le_lcm_sq {t : ℕ → ℝ} (ht0 : ∀ j, 0 ≤ t j) (B : Finset (Finset ℕ)) :
    let Bstar : Finset (Finset ℕ) := (B ×ˢ B).image fun p => p.1 ∪ p.2
    sfS t B ≤ ∑ β ∈ Bstar, (∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, t j) ^ 2 := by
  intro Bstar
  have hexpand : ∀ β : Finset ℕ,
      (∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, t j) ^ 2 =
      ∑ s₁ ∈ B.filter (· ⊆ β), ∑ s₂ ∈ B.filter (· ⊆ β),
        (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ := by
    intro β
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ => ?_
    have h1 : s₁ ⊆ β := (Finset.mem_filter.mp hs₁).2
    have h2 : s₂ ⊆ β := (Finset.mem_filter.mp hs₂).2
    have hp1 : β \ s₁ = (β \ (s₁ ∪ s₂)) ∪ (s₂ \ s₁) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hxb, hx1⟩; by_cases hx2 : x ∈ s₂ <;> tauto
      · rintro (⟨hxb, hnot⟩ | ⟨hx2, hx1⟩)
        · exact ⟨hxb, fun h => hnot (Or.inl h)⟩
        · exact ⟨h2 hx2, hx1⟩
    have hd1 : Disjoint (β \ (s₁ ∪ s₂)) (s₂ \ s₁) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx2).1)
    have hp2 : β \ s₂ = (β \ (s₁ ∪ s₂)) ∪ (s₁ \ s₂) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hxb, hx2⟩; by_cases hx1 : x ∈ s₁ <;> tauto
      · rintro (⟨hxb, hnot⟩ | ⟨hx1, hx2⟩)
        · exact ⟨hxb, fun h => hnot (Or.inr h)⟩
        · exact ⟨h1 hx1, hx2⟩
    have hd2 : Disjoint (β \ (s₁ ∪ s₂)) (s₁ \ s₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx2).1)
    have hsym : symmDiff s₁ s₂ = (s₁ \ s₂) ∪ (s₂ \ s₁) := Finset.symmDiff_def s₁ s₂
    have hdsym : Disjoint (s₁ \ s₂) (s₂ \ s₁) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    rw [hp1, Finset.prod_union hd1, hp2, Finset.prod_union hd2]
    unfold sfKern
    rw [hsym, Finset.prod_union hdsym, Finset.prod_pow]
    ring
  simp_rw [hexpand]
  have hswap :
      ∑ β ∈ Bstar, ∑ s₁ ∈ B.filter (· ⊆ β), ∑ s₂ ∈ B.filter (· ⊆ β),
        (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ =
      ∑ s₁ ∈ B, ∑ s₂ ∈ B, ∑ β ∈ Bstar,
        if s₁ ⊆ β ∧ s₂ ⊆ β then (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ else 0 := by
    have h1 : ∀ β ∈ Bstar,
        ∑ s₁ ∈ B.filter (· ⊆ β), ∑ s₂ ∈ B.filter (· ⊆ β),
          (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ =
        ∑ s₁ ∈ B, ∑ s₂ ∈ B,
          if s₁ ⊆ β ∧ s₂ ⊆ β then (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ else 0 := by
      intro β _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases hs₁ : s₁ ⊆ β
      · rw [ite_eq_left hs₁]
        refine Finset.sum_congr rfl fun s₂ _ => by simp [hs₁]
      · rw [ite_eq_right hs₁]
        symm
        refine Finset.sum_eq_zero fun s₂ _ => by simp [hs₁]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
  rw [hswap]
  unfold sfS
  refine Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₂ hs₂ => ?_
  have hmem : s₁ ∪ s₂ ∈ Bstar :=
    Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mk_mem_product hs₁ hs₂, rfl⟩
  have hsingle := Finset.single_le_sum
    (f := fun β => if s₁ ⊆ β ∧ s₂ ⊆ β then (∏ j ∈ β \ (s₁ ∪ s₂), (t j) ^ 2) * sfKern t s₁ s₂ else 0)
    (fun β _ => by
      split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun j _ => sq_nonneg _)
          (Finset.prod_nonneg fun j _ => ht0 j)
      · exact le_rfl)
    hmem
  simpa [Finset.subset_union_left, Finset.subset_union_right] using hsingle

/-- Cauchy-Schwarz + Euler product bound for a square-free set `B`
    with auxiliary positive weight `w`. -/
lemma sf_cs_euler_bound {t w : ℕ → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (hw0 : ∀ j, 0 < w j)
    (B : Finset (Finset ℕ)) (A₁ A₂ : ℝ)
    (hA1 : ∀ β ∈ (B ×ˢ B).image (fun p => p.1 ∪ p.2), ∑ j ∈ β, w j ≤ A₁)
    (hA2 : ∑ j ∈ B.biUnion id, (t j) ^ 2 / w j ≤ A₂) :
    sfS t B ≤ (B.card : ℝ) * Real.exp (A₁ + A₂) := by
  let Bstar : Finset (Finset ℕ) := (B ×ˢ B).image fun p => p.1 ∪ p.2
  have hstep1 := sf_sum_le_lcm_sq ht0 B
  have hcs : ∀ β ∈ Bstar,
      (∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, t j) ^ 2 ≤
      Real.exp A₁ * ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) := by
    intro β hβ
    have hrewrite :
        ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, t j =
        ∑ s ∈ B.filter (· ⊆ β),
          Real.sqrt (∏ j ∈ β \ s, w j) * Real.sqrt (∏ j ∈ β \ s, ((t j) ^ 2 / w j)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Real.sqrt_mul (Finset.prod_nonneg fun j _ => (hw0 j).le), ← Finset.prod_mul_distrib]
      have hprod : ∏ j ∈ β \ s, (w j * ((t j) ^ 2 / w j)) = (∏ j ∈ β \ s, t j) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [mul_div_cancel₀ _ (hw0 j).ne']
      rw [hprod, Real.sqrt_sq (Finset.prod_nonneg fun j _ => ht0 j)]
    rw [hrewrite]
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (B.filter (· ⊆ β))
      (fun s => Real.sqrt (∏ j ∈ β \ s, w j))
      (fun s => Real.sqrt (∏ j ∈ β \ s, ((t j) ^ 2 / w j)))
    have hsq1 : ∑ s ∈ B.filter (· ⊆ β), (Real.sqrt (∏ j ∈ β \ s, w j)) ^ 2 =
        ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, w j :=
      Finset.sum_congr rfl fun s _ => Real.sq_sqrt (Finset.prod_nonneg fun j _ => (hw0 j).le)
    have hsq2 : ∑ s ∈ B.filter (· ⊆ β), (Real.sqrt (∏ j ∈ β \ s, ((t j) ^ 2 / w j))) ^ 2 =
        ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) :=
      Finset.sum_congr rfl fun s _ => Real.sq_sqrt (Finset.prod_nonneg fun j _ => by
        exact div_nonneg (sq_nonneg _) (hw0 j).le)
    rw [hsq1, hsq2] at hcauchy
    have hfac1 : ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, w j ≤ Real.exp A₁ := by
      have hinj : Set.InjOn (fun s => β \ s) ((B.filter (· ⊆ β)) : Set (Finset ℕ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have h1 : s₁ ⊆ β := (Finset.mem_filter.mp hs₁).2
        have h2 : s₂ ⊆ β := (Finset.mem_filter.mp hs₂).2
        have := congrArg (fun u => β \ u) heq
        rwa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at this
      have himg_sub : (B.filter (· ⊆ β)).image (fun s => β \ s) ⊆ β.powerset := by
        intro u hu
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_powerset.mpr Finset.sdiff_subset
      calc
        ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, w j
            = ∑ u ∈ (B.filter (· ⊆ β)).image (fun s => β \ s), ∏ j ∈ u, w j :=
              (Finset.sum_image (f := fun u => ∏ j ∈ u, w j) hinj).symm
        _ ≤ ∑ u ∈ β.powerset, ∏ j ∈ u, w j :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u _ _ =>
                Finset.prod_nonneg fun j _ => (hw0 j).le
        _ = ∏ j ∈ β, (1 + w j) := sum_powerset_prod β w
        _ ≤ Real.exp (∑ j ∈ β, w j) := prod_one_add_le_exp fun j _ => (hw0 j).le
        _ ≤ Real.exp A₁ := Real.exp_le_exp.mpr (hA1 β hβ)
    have hfac2_nonneg : 0 ≤ ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) :=
      Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw0 j).le
    exact hcauchy.trans (mul_le_mul_of_nonneg_right hfac1 hfac2_nonneg)
  have hsum2 :
      ∑ β ∈ Bstar, ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) ≤
      (B.card : ℝ) * Real.exp A₂ := by
    have hswap :
        ∑ β ∈ Bstar, ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) =
        ∑ s ∈ B, ∑ β ∈ Bstar.filter (s ⊆ ·), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ s ∈ B,
        ∑ β ∈ Bstar.filter (s ⊆ ·), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) ≤ Real.exp A₂ := by
      intro s _
      let J := B.biUnion id
      have hinj : Set.InjOn (fun β => β \ s) ((Bstar.filter (s ⊆ ·)) : Set (Finset ℕ)) := by
        intro β₁ h₁ β₂ h₂ heq
        have hs1 : s ⊆ β₁ := (Finset.mem_filter.mp h₁).2
        have hs2 : s ⊆ β₂ := (Finset.mem_filter.mp h₂).2
        have := congrArg (fun u => u ∪ s) heq
        rwa [Finset.sdiff_union_of_subset hs1, Finset.sdiff_union_of_subset hs2] at this
      have himg_sub : (Bstar.filter (s ⊆ ·)).image (fun β => β \ s) ⊆ J.powerset := by
        intro u hu
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hu
        have hβstar : β ∈ Bstar := (Finset.mem_filter.mp hβ).1
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hβstar
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        rw [Finset.mem_powerset]
        intro j hj
        have hjab := (Finset.mem_sdiff.mp hj).1
        rcases Finset.mem_union.mp hjab with hja | hjb
        · exact Finset.mem_biUnion.mpr ⟨a, ha, hja⟩
        · exact Finset.mem_biUnion.mpr ⟨b, hb, hjb⟩
      calc
        ∑ β ∈ Bstar.filter (s ⊆ ·), ∏ j ∈ β \ s, ((t j) ^ 2 / w j)
            = ∑ u ∈ (Bstar.filter (s ⊆ ·)).image (fun β => β \ s), ∏ j ∈ u, ((t j) ^ 2 / w j) :=
              (Finset.sum_image (f := fun u => ∏ j ∈ u, ((t j) ^ 2 / w j)) hinj).symm
        _ ≤ ∑ u ∈ J.powerset, ∏ j ∈ u, ((t j) ^ 2 / w j) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u _ _ =>
                Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw0 j).le
        _ = ∏ j ∈ J, (1 + (t j) ^ 2 / w j) := sum_powerset_prod J (fun j => (t j) ^ 2 / w j)
        _ ≤ Real.exp (∑ j ∈ J, (t j) ^ 2 / w j) :=
              prod_one_add_le_exp fun j _ => div_nonneg (sq_nonneg _) (hw0 j).le
        _ ≤ Real.exp A₂ := Real.exp_le_exp.mpr hA2
    calc
      ∑ s ∈ B, ∑ β ∈ Bstar.filter (s ⊆ ·), ∏ j ∈ β \ s, ((t j) ^ 2 / w j)
          ≤ ∑ _s ∈ B, Real.exp A₂ := Finset.sum_le_sum hinner
      _ = (B.card : ℝ) * Real.exp A₂ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    sfS t B ≤ ∑ β ∈ Bstar, (∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, t j) ^ 2 := hstep1
    _ ≤ ∑ β ∈ Bstar, (Real.exp A₁ * ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j)) :=
          Finset.sum_le_sum hcs
    _ = Real.exp A₁ * ∑ β ∈ Bstar, ∑ s ∈ B.filter (· ⊆ β), ∏ j ∈ β \ s, ((t j) ^ 2 / w j) :=
          (Finset.mul_sum ..).symm
    _ ≤ Real.exp A₁ * ((B.card : ℝ) * Real.exp A₂) :=
          mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos A₁).le
    _ = (B.card : ℝ) * Real.exp (A₁ + A₂) := by rw [Real.exp_add]; ring


noncomputable def sumMI (t : ℕ → ℝ) (B : Finset MI) : ℝ :=
  ∑ α ∈ B, ∑ β ∈ B, kern t α β

def miDivClosed (B : Finset MI) : Prop :=
  ∀ α ∈ B, ∀ j, 0 < α j → α - Finsupp.single j 1 ∈ B

noncomputable def etaVal (x : ℝ) : ℝ :=
  if x < 1 / 2 then 2 * x else x

/-! ### 1D Abel summation & two-chain inequality -/

lemma abel_sum_pow (τ : ℝ) (D : ℕ) (a : ℕ → ℝ) :
    ∑ d ∈ Finset.range (D + 1), a d * τ ^ d =
      (∑ k ∈ Finset.range (D + 1), a k) * τ ^ D +
      (1 - τ) * ∑ d ∈ Finset.range D, (∑ k ∈ Finset.range (d + 1), a k) * τ ^ d := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ (f := fun d => a d * τ ^ d), ih]
    rw [Finset.sum_range_succ (f := fun d => (∑ k ∈ Finset.range (d + 1), a k) * τ ^ d)]
    rw [Finset.sum_range_succ (f := a) (n := D + 1)]
    rw [pow_succ]
    ring

/-- 1D two-chain inequality for strictly increasing `x : Fin r → ℕ`, `y : Fin s → ℕ`:
    `∑ u v, τ ^ |x u - y v| ≤ (∑ u v with u = v, 1) + 2 * (∑ u v with u ≠ v, τ ^ |u - v|)`. -/
lemma chain_1d_le_two {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {r s : ℕ} (x : Fin r → ℕ) (y : Fin s → ℕ)
    (hx : StrictMono x) (hy : StrictMono y) :
    ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist (x u) (y v) ≤
      (∑ u : Fin r, ∑ v : Fin s, if u.val = v.val then (1 : ℝ) else 0) +
      2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) := by
  -- WLOG `r ≤ s` by symmetry
  suffices hmain : ∀ {r s : ℕ} (x : Fin r → ℕ) (y : Fin s → ℕ),
      StrictMono x → StrictMono y → r ≤ s →
      ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist (x u) (y v) ≤
        (∑ u : Fin r, ∑ v : Fin s, if u.val = v.val then (1 : ℝ) else 0) +
        2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) by
    rcases le_total r s with hrs | hsr
    · exact hmain x y hx hy hrs
    · have h1 := hmain y x hy hx hsr
      rw [Finset.sum_comm]
      have hlhs : ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist (x u) (y v) =
          ∑ v : Fin s, ∑ u : Fin r, τ ^ Nat.dist (y v) (x u) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [Nat.dist_comm]
      have hr1 : ∑ u : Fin r, ∑ v : Fin s, (if u.val = v.val then (1 : ℝ) else 0) =
          ∑ v : Fin s, ∑ u : Fin r, (if v.val = u.val then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by simp [eq_comm]
      have hr2 : ∑ u : Fin r, ∑ v : Fin s, (if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) =
          ∑ v : Fin s, ∑ u : Fin r, (if v.val ≠ u.val then τ ^ Nat.dist v.val u.val else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
          simp [ne_comm, Nat.dist_comm]
      rw [Finset.sum_comm] at hlhs
      linarith
  intro r s x y hx hy hrs
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hs_pos : 0 < s := by omega
  let D : ℕ := max s (max (Finset.univ.sup x) (Finset.univ.sup y)) + 1
  let a (d : ℕ) : ℝ :=
    (((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
      fun p => Nat.dist (x p.1) (y p.2) = d).card : ℝ)
  let b (d : ℕ) : ℝ :=
    if d = 0 then
      (((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
        fun p => p.1.val = p.2.val).card : ℝ)
    else
      2 * (((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
        fun p => Nat.dist p.1.val p.2.val = d).card : ℝ)
  have hdist_xy_lt : ∀ p : Fin r × Fin s, Nat.dist (x p.1) (y p.2) < D + 1 := by
    intro p
    have h1 : x p.1 ≤ Finset.univ.sup x := Finset.le_sup (f := x) (Finset.mem_univ p.1)
    have h2 : y p.2 ≤ Finset.univ.sup y := Finset.le_sup (f := y) (Finset.mem_univ p.2)
    have h3 : Nat.dist (x p.1) (y p.2) ≤ max (x p.1) (y p.2) := by
      rw [Nat.dist]; omega
    omega
  have hdist_uv_lt : ∀ p : Fin r × Fin s, Nat.dist p.1.val p.2.val < D + 1 := by
    intro p
    have h1 : p.1.val < r := p.1.isLt
    have h2 : p.2.val < s := p.2.isLt
    rw [Nat.dist]; omega
  -- Rewrite LHS as `∑ d ∈ range (D + 1), a d * τ ^ d`
  have hlhs_eq : ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist (x u) (y v) =
      ∑ d ∈ Finset.range (D + 1), a d * τ ^ d := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)),
        Nat.dist (x p.1) (y p.2) ∈ Finset.range (D + 1) :=
      fun p _ => Finset.mem_range.mpr (hdist_xy_lt p)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcongr : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p => Nat.dist (x p.1) (y p.2) = d),
        τ ^ Nat.dist (x p.1) (y p.2) =
        ∑ _p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p => Nat.dist (x p.1) (y p.2) = d), τ ^ d :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  -- Rewrite RHS as `∑ d ∈ range (D + 1), b d * τ ^ d`
  have hrhs_eq :
      (∑ u : Fin r, ∑ v : Fin s, if u.val = v.val then (1 : ℝ) else 0) +
      2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) =
      ∑ d ∈ Finset.range (D + 1), b d * τ ^ d := by
    have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)),
        Nat.dist p.1.val p.2.val ∈ Finset.range (D + 1) :=
      fun p _ => Finset.mem_range.mpr (hdist_uv_lt p)
    have h1 : ∑ u : Fin r, ∑ v : Fin s, (if u.val = v.val then (1 : ℝ) else 0) = b 0 * τ ^ 0 := by
      rw [← Finset.sum_product', pow_zero, mul_one]
      simp only [b, ↓reduceIte, Finset.sum_boole]
    have h2 : 2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) =
        ∑ d ∈ Finset.Icc 1 D, b d * τ ^ d := by
      rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      rw [show Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      have hzero : 2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
          (fun p => Nat.dist p.1.val p.2.val = 0),
          (if p.1.val ≠ p.2.val then τ ^ Nat.dist p.1.val p.2.val else 0) = 0 := by
        have : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
            (fun p => Nat.dist p.1.val p.2.val = 0),
            (if p.1.val ≠ p.2.val then τ ^ Nat.dist p.1.val p.2.val else 0) = 0 := by
          intro p hp
          have hd0 : p.1.val = p.2.val := by
            have := (Finset.mem_filter.mp hp).2
            rw [Nat.dist] at this
            omega
          simp [hd0]
        rw [Finset.sum_eq_zero this, mul_zero]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_ne : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have hcongr : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
          (fun p => Nat.dist p.1.val p.2.val = d),
          (if p.1.val ≠ p.2.val then τ ^ Nat.dist p.1.val p.2.val else 0) =
          ∑ _p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
            (fun p => Nat.dist p.1.val p.2.val = d), τ ^ d := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hdp := (Finset.mem_filter.mp hp).2
        have hne : p.1.val ≠ p.2.val := fun h => hd_ne (by rw [← hdp, h, Nat.dist_self])
        rw [ite_eq_left hne, hdp]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      simp only [b, ite_eq_right hd_ne]
      ring
    rw [h1, h2]
    rw [show Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
  -- Key running-sum dominance: `∀ d ≤ D, ∑ k ≤ d, a k ≤ ∑ k ≤ d, b k`!
  have hpart_le : ∀ d : ℕ, d ≤ D →
      ∑ k ∈ Finset.range (d + 1), a k ≤ ∑ k ∈ Finset.range (d + 1), b k := by
    intro d _
    -- Bound LHS by `r * min (2 * d + 1) s`
    have hA_le : ∑ k ∈ Finset.range (d + 1), a k ≤ (r : ℝ) * (min (2 * d + 1) s : ℕ) := by
      have hA_eq : ∑ k ∈ Finset.range (d + 1), a k =
          ∑ u : Fin r, (((Finset.univ : Finset (Fin s)).filter
            fun v => Nat.dist (x u) (y v) ≤ d).card : ℝ) := by
        have h1 : ∀ u : Fin r,
            (((Finset.univ : Finset (Fin s)).filter fun v => Nat.dist (x u) (y v) ≤ d).card : ℝ) =
            ∑ k ∈ Finset.range (d + 1),
              (((Finset.univ : Finset (Fin s)).filter fun v => Nat.dist (x u) (y v) = k).card : ℝ) := by
          intro u
          have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin s)).filter (fun v => Nat.dist (x u) (y v) ≤ d),
              Nat.dist (x u) (y v) ∈ Finset.range (d + 1) :=
            fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2)
          rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          congr 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hk', h⟩⟩
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [a]
        rw [← Nat.cast_sum]
        congr 1
        have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
            (fun p => Nat.dist (x p.1) (y p.2) = k), p.1 ∈ (Finset.univ : Finset (Fin r)) :=
          fun _ _ => Finset.mem_univ _
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hmaps]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨hdist, rfl⟩
          exact hdist
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) heq
        · intro v hv
          refine ⟨(u, v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨hv, trivial⟩
      rw [hA_eq]
      calc
        ∑ u : Fin r, (((Finset.univ : Finset (Fin s)).filter fun v => Nat.dist (x u) (y v) ≤ d).card : ℝ)
            ≤ ∑ _u : Fin r, ((min (2 * d + 1) s : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have hnat : ((Finset.univ : Finset (Fin s)).filter fun v => Nat.dist (x u) (y v) ≤ d).card ≤
                  min (2 * d + 1) s := by
                refine le_min ?_ ?_
                · -- Injection `v ↦ y v` into `Finset.Icc (x u - d) (x u + d)` of card `≤ 2 * d + 1`
                  have hcard_Icc : (Finset.Icc (x u - d) (x u + d)).card ≤ 2 * d + 1 := by
                    rw [Nat.card_Icc]; omega
                  refine (Finset.card_le_card_of_injOn y ?_ (fun a _ b _ h => hy.injective h)).trans hcard_Icc
                  intro v hv
                  have hd' : Nat.dist (x u) (y v) ≤ d := (Finset.mem_filter.mp hv).2
                  rw [Finset.mem_coe, Finset.mem_Icc]
                  rw [Nat.dist] at hd'
                  omega
                · calc
                    ((Finset.univ : Finset (Fin s)).filter fun v => Nat.dist (x u) (y v) ≤ d).card
                        ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
                    _ = s := Finset.card_fin s
              exact_mod_cast hnat
        _ = (r : ℝ) * (min (2 * d + 1) s : ℕ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Lower bound RHS by `r * min (2 * d + 1) s`
    have hB_ge : (r : ℝ) * (min (2 * d + 1) s : ℕ) ≤ ∑ k ∈ Finset.range (d + 1), b k := by
      have hB_eq : ∑ k ∈ Finset.range (d + 1), b k =
          ∑ u : Fin r, (1 + 2 * (((Finset.univ : Finset (Fin s)).filter
            fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card : ℝ)) := by
        rw [show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp)]
        have hb0 : b 0 = (r : ℝ) := by
          simp only [b, ↓reduceIte]
          have hcard0 : ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
              fun p => p.1.val = p.2.val).card = r := by
            refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_fin r)
            · intro p₁ hp₁ p₂ hp₂ h1
              have e1 : p₁.1.val = p₁.2.val := (Finset.mem_filter.mp hp₁).2
              have e2 : p₂.1.val = p₂.2.val := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext h1 (Fin.ext (by rw [← e1, ← e2, h1]))
            · intro u _
              refine ⟨(u, ⟨u.val, lt_of_lt_of_le u.isLt hrs⟩), ?_, rfl⟩
              simp
          rw [hcard0]
        have hb1 : ∑ k ∈ Finset.Icc 1 d, b k =
            2 * ∑ u : Fin r, (((Finset.univ : Finset (Fin s)).filter
              fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card : ℝ) := by
          have hcongr : ∑ k ∈ Finset.Icc 1 d, b k =
              2 * ∑ k ∈ Finset.Icc 1 d,
                (((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
                  fun p => Nat.dist p.1.val p.2.val = k).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            simp only [b, ite_eq_right hk0]
          rw [hcongr]
          congr 1
          rw [← Nat.cast_sum, ← Nat.cast_sum]
          congr 1
          -- Both count `{p : Fin r × Fin s | 1 ≤ Nat.dist p.1 p.2 ≤ d}`
          let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
            fun p => 1 ≤ Nat.dist p.1.val p.2.val ∧ Nat.dist p.1.val p.2.val ≤ d
          have h1 : E.card = ∑ k ∈ Finset.Icc 1 d,
              ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin s)).filter
                fun p => Nat.dist p.1.val p.2.val = k).card := by
            have hmaps : ∀ p ∈ E, Nat.dist p.1.val p.2.val ∈ Finset.Icc 1 d :=
              fun p hp => Finset.mem_Icc.mpr (Finset.mem_filter.mp hp).2
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
            refine Finset.sum_congr rfl fun k hk => ?_
            congr 1; ext p
            simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            have hk' := Finset.mem_Icc.mp hk
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hk', h⟩⟩
          have h2 : E.card = ∑ u : Fin r,
              ((Finset.univ : Finset (Fin s)).filter
                fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card := by
            have hmaps : ∀ p ∈ E, p.1 ∈ (Finset.univ : Finset (Fin r)) := fun _ _ => Finset.mem_univ _
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
            refine Finset.sum_congr rfl fun u _ => ?_
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
              rcases hp with ⟨h, rfl⟩; exact h
            · intro p₁ hp₁ p₂ hp₂ heq
              exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
            · intro v hv
              refine ⟨(u, v), ?_, rfl⟩
              simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hv ⊢
              exact ⟨hv, trivial⟩
          exact h1.symm.trans h2
        rw [hb0, hb1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hB_eq]
      calc
        (r : ℝ) * (min (2 * d + 1) s : ℕ)
            = ∑ _u : Fin r, ((min (2 * d + 1) s : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ u : Fin r, (1 + 2 * (((Finset.univ : Finset (Fin s)).filter
              fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card : ℝ)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have hu_lt_s : u.val < s := lt_of_lt_of_le u.isLt hrs
              -- Elements `v` with `1 ≤ |u - v| ≤ d` are ` (Icc (u - min d u) (u - 1)) ∪ (Icc (u + 1) (u + min d (s - 1 - u)))`
              have hnat : min (2 * d + 1) s ≤ 1 + 2 * ((Finset.univ : Finset (Fin s)).filter
                  fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card := by
                let A1 := (Finset.Icc (u.val - min d u.val) (u.val - 1)).filter (· < u.val)
                let A2 := Finset.Icc (u.val + 1) (u.val + min d (s - 1 - u.val))
                have hA1_card : A1.card = min d u.val := by
                  have h1 : A1 = Finset.Ico (u.val - min d u.val) u.val := by
                    ext m; simp only [A1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
                  rw [h1, Nat.card_Ico]; omega
                have hA2_card : A2.card = min d (s - 1 - u.val) := by
                  dsimp only [A2]; rw [Nat.card_Icc]; omega
                have hdisj : Disjoint A1 A2 := by
                  rw [Finset.disjoint_left]; intro m hm1 hm2
                  have h1 := (Finset.mem_filter.mp hm1).2
                  have h2 := (Finset.mem_Icc.mp hm2).1
                  omega
                have hinj : (A1 ∪ A2).card ≤ ((Finset.univ : Finset (Fin s)).filter
                    fun v => 1 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ d).card := by
                  have hlt_s : ∀ m ∈ A1 ∪ A2, m < s := by
                    intro m hm
                    rcases Finset.mem_union.mp hm with h1 | h2
                    · have := (Finset.mem_filter.mp h1).2; omega
                    · have := (Finset.mem_Icc.mp h2).2; omega
                  refine Finset.card_le_card_of_injOn
                    (fun m => if h : m < s then ⟨m, h⟩ else ⟨0, hs_pos⟩) ?_ ?_
                  · intro m hm
                    have hms : m < s := hlt_s m hm
                    rw [Finset.mem_coe]
                    dsimp only
                    rw [dite_eq_left hms, Finset.mem_filter]
                    refine ⟨Finset.mem_univ _, ?_⟩
                    rcases Finset.mem_union.mp hm with h1 | h2
                    · have h1a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
                      have h1b := (Finset.mem_filter.mp h1).2
                      dsimp only; rw [Nat.dist]; omega
                    · have h2a := (Finset.mem_Icc.mp h2).1
                      have h2b := (Finset.mem_Icc.mp h2).2
                      dsimp only; rw [Nat.dist]; omega
                  · intro m₁ hm₁ m₂ hm₂ heq
                    have h1 := hlt_s m₁ hm₁
                    have h2 := hlt_s m₂ hm₂
                    dsimp only at heq
                    rw [dite_eq_left h1, dite_eq_left h2] at heq
                    exact congrArg Fin.val heq
                rw [Finset.card_union_of_disjoint hdisj, hA1_card, hA2_card] at hinj
                omega
              exact_mod_cast hnat
    exact hA_le.trans hB_ge
  rw [hlhs_eq, hrhs_eq, abel_sum_pow τ D a, abel_sum_pow τ D b]
  have h1 := hpart_le D le_rfl
  have h2 : ∑ d ∈ Finset.range D, (∑ k ∈ Finset.range (d + 1), a k) * τ ^ d ≤
      ∑ d ∈ Finset.range D, (∑ k ∈ Finset.range (d + 1), b k) * τ ^ d :=
    Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_right (hpart_le d (Nat.le_of_lt (Finset.mem_range.mp hd))) (pow_nonneg hτ0.le d)
  have h1m : (∑ k ∈ Finset.range (D + 1), a k) * τ ^ D ≤
      (∑ k ∈ Finset.range (D + 1), b k) * τ ^ D :=
    mul_le_mul_of_nonneg_right h1 (pow_nonneg hτ0.le D)
  have h2m : (1 - τ) * ∑ d ∈ Finset.range D, (∑ k ∈ Finset.range (d + 1), a k) * τ ^ d ≤
      (1 - τ) * ∑ d ∈ Finset.range D, (∑ k ∈ Finset.range (d + 1), b k) * τ ^ d :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- Consequence of `chain_1d_le_two` with `etaVal τ`:
    - If `τ < 1/2`, `∑ u v, τ^|x u - y v| ≤ ∑ u v, (2τ)^|u - v|`.
    - If `1/2 ≤ τ < 1`, `∑ u v, τ^|x u - y v| ≤ 2 * ∑ u v, τ^|u - v|`. -/
lemma chain_1d_eta {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {r s : ℕ} (x : Fin r → ℕ) (y : Fin s → ℕ)
    (hx : StrictMono x) (hy : StrictMono y) :
    ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist (x u) (y v) ≤
      (if τ < 1 / 2 then (1 : ℝ) else 2) *
      ∑ u : Fin r, ∑ v : Fin s, (etaVal τ) ^ Nat.dist u.val v.val := by
  have hbase := chain_1d_le_two hτ0 hτ1 x y hx hy
  by_cases hhalf : τ < 1 / 2
  · rw [ite_eq_left hhalf, one_mul]
    unfold etaVal; simp only [ite_eq_left hhalf]
    refine hbase.trans ?_
    have hrew :
        ∑ u : Fin r, ∑ v : Fin s, (2 * τ) ^ Nat.dist u.val v.val =
        (∑ u : Fin r, ∑ v : Fin s, if u.val = v.val then (1 : ℝ) else 0) +
        (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then (2 * τ) ^ Nat.dist u.val v.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases heq : u.val = v.val
      · simp [heq]
      · simp [heq]
    rw [hrew]
    have hle2 : 2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) ≤
        ∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then (2 * τ) ^ Nat.dist u.val v.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases heq : u.val = v.val
      · simp [heq]
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, mul_pow]
        have hd1 : 1 ≤ Nat.dist u.val v.val := by rw [Nat.dist]; omega
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ Nat.dist u.val v.val := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ Nat.dist u.val v.val := pow_le_pow_right₀ (by norm_num) hd1
        exact mul_le_mul_of_nonneg_right h2pow (pow_nonneg hτ0.le _)
    linarith
  · rw [ite_eq_right hhalf]
    unfold etaVal; simp only [ite_eq_right hhalf]
    refine hbase.trans ?_
    have hrew :
        2 * ∑ u : Fin r, ∑ v : Fin s, τ ^ Nat.dist u.val v.val =
        2 * (∑ u : Fin r, ∑ v : Fin s, if u.val = v.val then (1 : ℝ) else 0) +
        2 * (∑ u : Fin r, ∑ v : Fin s, if u.val ≠ v.val then τ ^ Nat.dist u.val v.val else 0) := by
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases heq : u.val = v.val
      · simp [heq]
      · simp [heq]
    rw [hrew]
    have hnn : 0 ≤ ∑ u : Fin r, ∑ v : Fin s, (if u.val = v.val then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith


lemma kern_split_coord (t : ℕ → ℝ) (j : ℕ) (α β : MI) :
    kern t α β = kern t (α.erase j) (β.erase j) * (t j) ^ (Nat.dist (α j) (β j)) := by
  let s : Finset ℕ := insert j (α.support ∪ β.support)
  have hs1 : α.support ∪ β.support ⊆ s := Finset.subset_insert j _
  have hs2 : (α.erase j).support ∪ (β.erase j).support ⊆ s.erase j := by
    intro k hk
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hk with h1 | h2
    · rw [Finsupp.support_erase] at h1
      have hne := (Finset.mem_erase.mp h1).1
      exact ⟨hne, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mp h1).2)⟩
    · rw [Finsupp.support_erase] at h2
      have hne := (Finset.mem_erase.mp h2).1
      exact ⟨hne, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mp h2).2)⟩
  rw [kern_eq_prod_of_subset t α β hs1, kern_eq_prod_of_subset t (α.erase j) (β.erase j) hs2]
  rw [← Finset.mul_prod_erase s (fun k => (t k) ^ Nat.dist (α k) (β k)) (Finset.mem_insert_self j _)]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  rw [Finsupp.erase_ne hkj, Finsupp.erase_ne hkj]

lemma mi_erase_add_single (j : ℕ) (α : MI) :
    α.erase j + Finsupp.single j (α j) = α := by
  ext k
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Finsupp.erase_ne hkj, Ne.symm hkj]

lemma mi_erase_of_add_single (j : ℕ) (μ : MI) (hμ : μ j = 0) (k : ℕ) :
    (μ + Finsupp.single j k).erase j = μ := by
  ext x
  by_cases hxj : x = j
  · subst hxj; simp [hμ]
  · simp [Finsupp.erase_ne hxj]

/-! ### Single-coordinate chain compression `compressJ` -/

noncomputable def chainOf (j : ℕ) (B : Finset MI) (μ : MI) : Finset ℕ :=
  (B.filter fun α => α.erase j = μ).image fun α => α j

noncomputable def compressJ (j : ℕ) (B : Finset MI) : Finset MI :=
  (B.image (Finsupp.erase j)).biUnion fun μ =>
    (Finset.range (chainOf j B μ).card).image fun k => μ + Finsupp.single j k

lemma chainOf_card_eq_filter_card (j : ℕ) (B : Finset MI) (μ : MI) :
    (chainOf j B μ).card = (B.filter fun α => α.erase j = μ).card := by
  unfold chainOf
  refine Finset.card_image_of_injOn ?_
  intro α₁ h₁ α₂ h₂ heq
  dsimp only at heq
  have e1 : α₁.erase j = μ := (Finset.mem_filter.mp h₁).2
  have e2 : α₂.erase j = μ := (Finset.mem_filter.mp h₂).2
  rw [← mi_erase_add_single j α₁, ← mi_erase_add_single j α₂, e1, e2, heq]

lemma compressJ_card (j : ℕ) (B : Finset MI) : (compressJ j B).card = B.card := by
  unfold compressJ
  have hdisj : ((B.image (Finsupp.erase j)) : Set MI).PairwiseDisjoint
      (fun μ => (Finset.range (chainOf j B μ).card).image fun k => μ + Finsupp.single j k) := by
    intro μ₁ h₁ μ₂ h₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α ha1 ha2
    obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨β₂, _, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp ha2
    have h1 := congrArg (Finsupp.erase j) heq
    rw [mi_erase_of_add_single j (β₁.erase j) (Finsupp.erase_same) k₁,
        mi_erase_of_add_single j (β₂.erase j) (Finsupp.erase_same) k₂] at h1
    exact hne h1.symm
  rw [Finset.card_biUnion hdisj]
  have hfib : ∀ μ ∈ B.image (Finsupp.erase j),
      ((Finset.range (chainOf j B μ).card).image fun k => μ + Finsupp.single j k).card =
      (B.filter fun α => α.erase j = μ).card := by
    intro μ hμ
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hμ
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_range, chainOf_card_eq_filter_card]
    · intro k₁ _ k₂ _ heq
      have h1 := congrArg (fun f : MI => f j) heq
      simpa [Finsupp.erase_same] using h1
  rw [Finset.sum_congr rfl hfib, ← Finset.card_eq_sum_card_fiberwise (fun α hα => Finset.mem_image_of_mem _ hα)]

lemma compressJ_closed_self (j : ℕ) (B : Finset MI) :
    ∀ α ∈ compressJ j B, 0 < α j → α - Finsupp.single j 1 ∈ compressJ j B := by
  intro α hα hpos
  unfold compressJ at hα ⊢
  obtain ⟨μ, hμ, hα'⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hα'
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hμ
  have hkpos : 0 < k := by simpa [Finsupp.erase_same] using hpos
  refine Finset.mem_biUnion.mpr ⟨β.erase j, hμ, Finset.mem_image.mpr ⟨k - 1, ?_, ?_⟩⟩
  · have hklt := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · ext x
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hxj : x = j
    · subst hxj; simp [Finsupp.erase_same]
    · simp [Ne.symm hxj]

lemma compressJ_preserves_closed (j j' : ℕ) (hne : j' ≠ j) (B : Finset MI)
    (hB : ∀ α ∈ B, 0 < α j' → α - Finsupp.single j' 1 ∈ B) :
    ∀ α ∈ compressJ j B, 0 < α j' → α - Finsupp.single j' 1 ∈ compressJ j B := by
  intro α hα hpos
  unfold compressJ at hα ⊢
  obtain ⟨μ, hμ, hα'⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hα'
  obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp hμ
  set μ := β.erase j
  have hμj : μ j = 0 := Finsupp.erase_same
  have hμj' : 0 < μ j' := by
    have : (μ + Finsupp.single j k) j' = μ j' := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
    omega
  let μ' : MI := μ - Finsupp.single j' 1
  have hμ'j : μ' j = 0 := by
    dsimp only [μ']
    rw [Finsupp.tsub_apply, hμj, Nat.zero_sub]
  have hchain_sub : chainOf j B μ ⊆ chainOf j B μ' := by
    intro a ha
    obtain ⟨γ, hγf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hγB, hγer⟩ := Finset.mem_filter.mp hγf
    have hγj' : 0 < γ j' := by
      have : γ j' = (γ.erase j) j' := (Finsupp.erase_ne hne).symm
      rw [this, hγer]; exact hμj'
    have hγ'B : γ - Finsupp.single j' 1 ∈ B := hB γ hγB hγj'
    refine Finset.mem_image.mpr ⟨γ - Finsupp.single j' 1, Finset.mem_filter.mpr ⟨hγ'B, ?_⟩, ?_⟩
    · ext x
      by_cases hxj : x = j
      · subst hxj; simp [hμ'j]
      · rw [Finsupp.erase_ne hxj]
        simp only [μ', Finsupp.tsub_apply, Finsupp.single_apply, ← hγer, Finsupp.erase_ne hxj]
    · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, Nat.sub_zero]
  have hcard_le : (chainOf j B μ).card ≤ (chainOf j B μ').card :=
    Finset.card_le_card hchain_sub
  have hne_chain : (chainOf j B μ').Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_le k |>.trans_lt (Finset.mem_range.mp hk)) hcard_le)
  obtain ⟨a₀, ha₀⟩ := hne_chain
  obtain ⟨γ₀, hγ₀f, _⟩ := Finset.mem_image.mp ha₀
  have hμ'mem : μ' ∈ B.image (Finsupp.erase j) :=
    Finset.mem_image.mpr ⟨γ₀, (Finset.mem_filter.mp hγ₀f).1, (Finset.mem_filter.mp hγ₀f).2⟩
  refine Finset.mem_biUnion.mpr ⟨μ', hμ'mem, Finset.mem_image.mpr ⟨k, ?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hcard_le)
  · ext x
    simp only [μ', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hxj : x = j
    · subst hxj; simp [hμj, hne]
    · by_cases hxj' : x = j'
      · subst hxj'; simp [hne.symm]
      · simp [Ne.symm hxj, Ne.symm hxj']

/-! ### Support-fiber 1D geometric series helper -/

lemma sum_Icc_pow_dist_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (a D : ℕ) :
    ∑ b ∈ Finset.Icc 1 D, u ^ Nat.dist a b ≤ (1 + u) / (1 - u) := by
  have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, u ^ d ≤ u / (1 - u) := by
    intro m
    have h1 : (1 - u) * ∑ d ∈ Finset.Icc 1 m, u ^ d = u - u ^ (m + 1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), mul_add, ih, pow_succ]
        ring
    have hpos : 0 < 1 - u := sub_pos.mpr hu1
    rw [le_div_iff₀ hpos, mul_comm]
    have hp : 0 ≤ u ^ (m + 1) := pow_nonneg hu0.le _
    linarith
  -- Split `Icc 1 D` into `{b = a}`, `{b > a}` (distance `b - a ∈ Icc 1 D`), `{b < a}` (distance `a - b ∈ Icc 1 a`)
  let S0 := (Finset.Icc 1 D).filter (· = a)
  let S1 := (Finset.Icc 1 D).filter (a < ·)
  let S2 := (Finset.Icc 1 D).filter (· < a)
  have hpart : Finset.Icc 1 D = S0 ∪ (S1 ∪ S2) := by
    ext b; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb; rcases lt_trichotomy b a with h | rfl | h <;> tauto
    · rintro (h | h | h) <;> exact h.1
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro b h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro b h0 h12
    have e0 := (Finset.mem_filter.mp h0).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  rw [hpart, Finset.sum_union hd0, Finset.sum_union hd12]
  have hS0 : ∑ b ∈ S0, u ^ Nat.dist a b ≤ 1 := by
    by_cases ha : a ∈ Finset.Icc 1 D
    · have : S0 = {a} := by
        ext b; simp only [S0, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
      rw [this, Finset.sum_singleton, Nat.dist_self, pow_zero]
    · have : S0 = ∅ := by
        ext b; simp only [S0, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hb, rfl⟩; exact ha hb
      rw [this, Finset.sum_empty]; norm_num
  have hS1 : ∑ b ∈ S1, u ^ Nat.dist a b ≤ u / (1 - u) := by
    have heq : ∑ b ∈ S1, u ^ Nat.dist a b = ∑ b ∈ S1, u ^ (b - a) :=
      Finset.sum_congr rfl fun b hb => by
        rw [Nat.dist_eq_sub_of_le (le_of_lt (Finset.mem_filter.mp hb).2)]
    rw [heq]
    have hinj : Set.InjOn (fun b => b - a) (S1 : Set ℕ) := by
      intro b₁ h1 b₂ h2 heq'
      dsimp only at heq'
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      omega
    have hsub : S1.image (fun b => b - a) ⊆ Finset.Icc 1 D := by
      intro d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hb2 := (Finset.mem_filter.mp hb).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hu0.le _).trans (hgeom D)
  have hS2 : ∑ b ∈ S2, u ^ Nat.dist a b ≤ u / (1 - u) := by
    have heq : ∑ b ∈ S2, u ^ Nat.dist a b = ∑ b ∈ S2, u ^ (a - b) :=
      Finset.sum_congr rfl fun b hb => by
        rw [Nat.dist_eq_sub_of_le_right (le_of_lt (Finset.mem_filter.mp hb).2)]
    rw [heq]
    have hinj : Set.InjOn (fun b => a - b) (S2 : Set ℕ) := by
      intro b₁ h1 b₂ h2 heq'
      dsimp only at heq'
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      omega
    have hsub : S2.image (fun b => a - b) ⊆ Finset.Icc 1 a := by
      intro d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hb2 := (Finset.mem_filter.mp hb).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hu0.le _).trans (hgeom a)
  have hsum : 1 + u / (1 - u) + u / (1 - u) = (1 + u) / (1 - u) := by
    have hne : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    field_simp [hne]; ring
  linarith

lemma sum_Icc_pow_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (D : ℕ) :
    ∑ b ∈ Finset.Icc 1 D, u ^ b ≤ u * ((1 + u) / (1 - u)) := by
  have h1 : (1 - u) * ∑ b ∈ Finset.Icc 1 D, u ^ b = u - u ^ (D + 1) := by
    induction D with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih, pow_succ]
      ring
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hle1 : ∑ b ∈ Finset.Icc 1 D, u ^ b ≤ u / (1 - u) := by
    rw [le_div_iff₀ hpos, mul_comm]
    have hp : 0 ≤ u ^ (D + 1) := pow_nonneg hu0.le _
    linarith
  have hle2 : u / (1 - u) ≤ u * ((1 + u) / (1 - u)) := by
    have : u / (1 - u) = u * (1 / (1 - u)) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hu0.le
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  exact hle1.trans hle2

/-- Support-fiber bound for a fixed `α` with `α.support = s₁` summed over all `β ∈ F` with `β.support = s₂`. -/
lemma fiber_sum_le {u : ℕ → ℝ} (hu0 : ∀ j, 0 < u j) (hu1 : ∀ j, u j < 1)
    (s₁ s₂ : Finset ℕ) (α : MI) (hα : α.support = s₁)
    (F : Finset MI) (hF : ∀ β ∈ F, β.support = s₂) :
    ∑ β ∈ F, kern u α β ≤ sfKern u s₁ s₂ * ∏ j ∈ s₂, (1 + u j) / (1 - u j) := by
  classical
  let D : ℕ := F.sup fun β => β.support.sup β
  let rng : Finset ℕ := Finset.Icc 1 D
  have hβmem : ∀ β ∈ F, ∀ j : s₂, β j.val ∈ rng := by
    intro β hβ j
    have hj : j.val ∈ β.support := (hF β hβ).symm ▸ j.property
    have hpos : 1 ≤ β j.val := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : β j.val ≤ D :=
      (Finset.le_sup (f := β) hj).trans (Finset.le_sup (f := fun β => β.support.sup β) hβ)
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  let toFun (β : MI) : s₂ → ℕ := fun j => β j.val
  have hinj : Set.InjOn toFun (F : Set MI) := by
    intro β₁ h1 β₂ h2 heq
    ext j
    by_cases hj : j ∈ s₂
    · exact congrFun heq ⟨j, hj⟩
    · have h10 : β₁ j = 0 := Finsupp.notMem_support_iff.mp (by rw [hF β₁ h1]; exact hj)
      have h20 : β₂ j = 0 := Finsupp.notMem_support_iff.mp (by rw [hF β₂ h2]; exact hj)
      rw [h10, h20]
  -- Split `kern u α β` into ` (j ∈ s₁ \ s₂)` factor `≤ ∏_{s₁ \ s₂} u j` and ` (j ∈ s₂)` factor!
  have hsplit : ∀ β ∈ F,
      kern u α β ≤ (∏ j ∈ s₁ \ s₂, u j) * ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (β j.val) := by
    intro β hβ
    unfold kern
    rw [hα, hF β hβ]
    have hu_eq : s₁ ∪ s₂ = (s₁ \ s₂) ∪ s₂ := (Finset.sdiff_union_self_eq_union).symm
    have hdisj : Disjoint (s₁ \ s₂) s₂ := Finset.sdiff_disjoint
    rw [hu_eq, Finset.prod_union hdisj, ← Finset.prod_attach s₂]
    have h1 : ∏ j ∈ s₁ \ s₂, (u j) ^ Nat.dist (α j) (β j) ≤ ∏ j ∈ s₁ \ s₂, u j := by
      have hgen : ∀ (A : Finset ℕ), A ⊆ s₁ \ s₂ →
          ∏ j ∈ A, (u j) ^ Nat.dist (α j) (β j) ≤ ∏ j ∈ A, u j := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; simp
        | @insert a A ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_mem := hsub (Finset.mem_insert_self a A)
          have ha1 : a ∈ s₁ := (Finset.mem_sdiff.mp ha_mem).1
          have ha2 : a ∉ s₂ := (Finset.mem_sdiff.mp ha_mem).2
          have hαa : 1 ≤ α a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hα.symm ▸ ha1))
          have hβa : β a = 0 := Finsupp.notMem_support_iff.mp (by rw [hF β hβ]; exact ha2)
          have hd : 1 ≤ Nat.dist (α a) (β a) := by rw [hβa, Nat.dist_zero_right]; exact hαa
          have hpow : (u a) ^ Nat.dist (α a) (β a) ≤ u a := by
            calc (u a) ^ Nat.dist (α a) (β a) ≤ (u a) ^ 1 :=
                  pow_le_pow_of_le_one (hu0 a).le (hu1 a).le hd
              _ = u a := pow_one _
          exact mul_le_mul hpow (ih fun x hx => hsub (Finset.mem_insert_of_mem hx))
            (Finset.prod_nonneg fun x _ => pow_nonneg (hu0 x).le _) (hu0 a).le
      exact hgen (s₁ \ s₂) Subset.rfl
    exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun j _ => pow_nonneg (hu0 j.val).le _)
  -- Bound `∑ β ∈ F, ∏ j : s₂, (u j)^|α j - β j|` by `∏ j : s₂, ∑ b ∈ rng, (u j)^|α j - b|`
  let allFuns : Finset (s₂ → ℕ) := Fintype.piFinset fun _ : s₂ => rng
  have himg_sub : F.image toFun ⊆ allFuns := by
    intro g hg
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hg
    rw [Fintype.mem_piFinset]
    exact hβmem β hβ
  have hsum_prod :
      ∑ β ∈ F, ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (β j.val) ≤
      ∏ j : s₂, ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b := by
    calc
      ∑ β ∈ F, ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (β j.val)
          = ∑ g ∈ F.image toFun, ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (g j) :=
            (Finset.sum_image (f := fun g => ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (g j)) hinj).symm
      _ ≤ ∑ g ∈ allFuns, ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (g j) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
              Finset.prod_nonneg fun j _ => pow_nonneg (hu0 j.val).le _
      _ = ∏ j : s₂, ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b :=
            (Finset.prod_univ_sum (t := fun _ : s₂ => rng)
              (f := fun (j : s₂) (b : ℕ) => (u j.val) ^ Nat.dist (α j.val) b)).symm
  -- Now bound each coordinate factor in `∏ j : s₂, ...` depending on `j ∈ s₂ \ s₁` vs `j ∈ s₂ ∩ s₁`!
  have hcoord : ∀ j : s₂,
      ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b ≤
        (if j.val ∉ s₁ then u j.val else 1) * ((1 + u j.val) / (1 - u j.val)) := by
    intro j
    by_cases hj1 : j.val ∈ s₁
    · rw [ite_eq_right (not_not.mpr hj1), one_mul]
      exact sum_Icc_pow_dist_le (hu0 j.val) (hu1 j.val) (α j.val) D
    · rw [ite_eq_left hj1]
      have hα0 : α j.val = 0 := Finsupp.notMem_support_iff.mp (by rw [hα]; exact hj1)
      have heq : ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b = ∑ b ∈ rng, (u j.val) ^ b :=
        Finset.sum_congr rfl fun b _ => by rw [hα0, Nat.dist_zero_left]
      rw [heq]
      exact sum_Icc_pow_le (hu0 j.val) (hu1 j.val) D
  have hprod_le :
      ∏ j : s₂, ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b ≤
      (∏ j ∈ s₂ \ s₁, u j) * ∏ j ∈ s₂, (1 + u j) / (1 - u j) := by
    have hgen : ∀ (A : Finset s₂),
        ∏ j ∈ A, ∑ b ∈ rng, (u j.val) ^ Nat.dist (α j.val) b ≤
        ∏ j ∈ A, ((if j.val ∉ s₁ then u j.val else 1) * ((1 + u j.val) / (1 - u j.val))) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hpos : 0 ≤ (if a.val ∉ s₁ then u a.val else 1) * ((1 + u a.val) / (1 - u a.val)) := by
          have := hu0 a.val; have := hu1 a.val
          split_ifs <;> positivity
        exact mul_le_mul (hcoord a) ih
          (Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun _ _ => pow_nonneg (hu0 j.val).le _)
          hpos
    refine (hgen Finset.univ).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_coe_sort s₂ (fun j => if j ∉ s₁ then u j else 1), ← Finset.prod_filter]
      congr 1
      ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
    · exact Finset.prod_coe_sort s₂ (fun j => (1 + u j) / (1 - u j))
  have hsymm_prod : (∏ j ∈ s₁ \ s₂, u j) * (∏ j ∈ s₂ \ s₁, u j) = sfKern u s₁ s₂ := by
    unfold sfKern
    rw [Finset.symmDiff_def, Finset.prod_union]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  calc
    ∑ β ∈ F, kern u α β
        ≤ ∑ β ∈ F, (∏ j ∈ s₁ \ s₂, u j) * ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (β j.val) :=
          Finset.sum_le_sum hsplit
    _ = (∏ j ∈ s₁ \ s₂, u j) * ∑ β ∈ F, ∏ j : s₂, (u j.val) ^ Nat.dist (α j.val) (β j.val) :=
          (Finset.mul_sum ..).symm
    _ ≤ (∏ j ∈ s₁ \ s₂, u j) * ((∏ j ∈ s₂ \ s₁, u j) * ∏ j ∈ s₂, (1 + u j) / (1 - u j)) :=
          mul_le_mul_of_nonneg_left (hsum_prod.trans hprod_le)
            (Finset.prod_nonneg fun j _ => (hu0 j).le)
    _ = sfKern u s₁ s₂ * ∏ j ∈ s₂, (1 + u j) / (1 - u j) := by
          rw [← mul_assoc, hsymm_prod]



/-! ## Part 7: `logFactor` monotonicity and deduction of `Audit.A9080.claim_3` from `Audit.A9080.claim_2` -/

lemma exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlt : (2.72 : ℝ) ≤ 11 / 4 := by norm_num
  have h2 : Real.exp (Real.exp 1) < Real.exp ((11 : ℝ) / 4) :=
    Real.exp_lt_exp.mpr (lt_of_lt_of_le he hlt)
  have hpow : (Real.exp ((11 : ℝ) / 4)) ^ 4 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num
  have hbound : (Real.exp 1) ^ 11 < (16 : ℝ) ^ 4 := by
    have h11 : (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.72 : ℝ) ^ 11 < (16 : ℝ) ^ 4 := by norm_num
    exact h11.trans hnum
  have hlt4 : (Real.exp ((11 : ℝ) / 4)) ^ 4 < (16 : ℝ) ^ 4 := hpow ▸ hbound
  have hlt1 : Real.exp ((11 : ℝ) / 4) < 16 := by
    by_contra hge
    push Not at hge
    have : (16 : ℝ) ^ 4 ≤ (Real.exp ((11 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  exact h2.trans hlt1

lemma log_pos_of_sixteen_le {M : ℕ} (hM : 16 ≤ M) :
    0 < Real.log (M : ℝ) ∧
    0 < Real.log (Real.log (M : ℝ)) ∧
    0 < Real.log (Real.log (Real.log (M : ℝ))) := by
  have h1 : Real.exp (Real.exp 1) < (M : ℝ) :=
    exp_exp_one_lt_sixteen.trans_le (by exact_mod_cast hM)
  have h2 : Real.exp 1 < Real.log (M : ℝ) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (M : ℝ) := Real.log_lt_log (Real.exp_pos _) h1
  have h3 : (1 : ℝ) < Real.log (Real.log (M : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log (M : ℝ)) := Real.log_lt_log (Real.exp_pos 1) h2
  have h4 : 0 < Real.log (Real.log (Real.log (M : ℝ))) := Real.log_pos h3
  exact ⟨(Real.exp_pos 1).trans h2, zero_lt_one.trans h3, h4⟩

lemma sixteen_le_of_log3_pos {M : ℕ}
    (hM1 : 0 < Real.log (M : ℝ))
    (hM2 : 0 < Real.log (Real.log (M : ℝ)))
    (hM3 : 0 < Real.log (Real.log (Real.log (M : ℝ)))) :
    16 ≤ M := by
  have hlog2_gt1 : 1 < Real.log (Real.log (M : ℝ)) := by
    by_contra hle; push Not at hle
    have := Real.log_nonpos hM2.le hle
    linarith
  have hlog_gt_e : Real.exp 1 < Real.log (M : ℝ) := by
    have h1 : Real.exp 1 < Real.exp (Real.log (Real.log (M : ℝ))) := Real.exp_lt_exp.mpr hlog2_gt1
    rwa [Real.exp_log hM1] at h1
  have hM_gt_ee : Real.exp (Real.exp 1) < (M : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : M = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg M)
      rw [h0, Nat.cast_zero, Real.log_zero] at hM1
      linarith
    have h1 : Real.exp (Real.exp 1) < Real.exp (Real.log (M : ℝ)) := Real.exp_lt_exp.mpr hlog_gt_e
    rwa [Real.exp_log hMpos] at h1
  -- Show `15 < exp (exp 1)` via `exp(2) * exp(718/1000) < exp (exp 1)`:
  have h15 : (15 : ℝ) < Real.exp (Real.exp 1) := by
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsplit : Real.exp (2.718 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (0.718 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num
    have htail : (2.037 : ℝ) ≤ Real.exp (0.718 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.718 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hsq : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (15 : ℝ) < (2.718 : ℝ) ^ 2 * 2.037 := by norm_num
    have hprod : (15 : ℝ) < (Real.exp 1) ^ 2 * Real.exp (0.718 : ℝ) := by nlinarith
    rw [← hsplit] at hprod
    exact hprod.trans (Real.exp_lt_exp.mpr he)
  have hM15 : (15 : ℝ) < (M : ℝ) := h15.trans hM_gt_ee
  have hM15_nat : 15 < M := by exact_mod_cast hM15
  omega

lemma logFactor_nonneg (N : ℕ) : 0 ≤ logFactor N := by
  unfold logFactor
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma div_log_mono {u v : ℝ} (hu : Real.exp 1 < u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  let g : ℝ → ℝ := fun x => x / Real.log x
  have hderiv : ∀ x : ℝ, u ≤ x →
      HasDerivAt g ((Real.log x - 1) / (Real.log x) ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := (Real.exp_pos 1).trans (hu.trans_le hx)
    have hlog_gt : 1 < Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) (hu.trans_le hx)
    have hd := (hasDerivAt_id x).div (Real.hasDerivAt_log hxpos.ne') (zero_lt_one.trans hlog_gt).ne'
    have heq : (1 * Real.log x - id x * x⁻¹) / Real.log x ^ 2 = (Real.log x - 1) / Real.log x ^ 2 := by
      rw [one_mul, id_eq, mul_inv_cancel₀ hxpos.ne']
    rw [heq] at hd
    exact hd
  have hcont : ContinuousOn g (Set.Icc u v) := fun x hx =>
    (hderiv x hx.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont
    (fun x hx => hderiv x hx.1.le)
  have hlogc_gt : 1 < Real.log c := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log c := Real.log_lt_log (Real.exp_pos 1) (hu.trans hc.1)
  have hderiv_pos : 0 ≤ (Real.log c - 1) / (Real.log c) ^ 2 := by
    have : 0 < Real.log c - 1 := sub_pos.mpr hlogc_gt
    positivity
  have hsub_pos : 0 < v - u := sub_pos.mpr hlt
  have h0 : 0 ≤ (g v - g u) / (v - u) := hslope ▸ hderiv_pos
  have h1 : 0 ≤ g v - g u := ((div_nonneg_iff.mp h0).resolve_right (fun h => by linarith)).1
  linarith

lemma logFactor_mono {M N : ℕ}
    (hM1 : 0 < Real.log (M : ℝ))
    (hM2 : 0 < Real.log (Real.log (M : ℝ)))
    (hM3 : 0 < Real.log (Real.log (Real.log (M : ℝ))))
    (hMN : M ≤ N) :
    logFactor M ≤ logFactor N := by
  have hM16 := sixteen_le_of_log3_pos hM1 hM2 hM3
  have hN16 : 16 ≤ N := hM16.trans hMN
  obtain ⟨hN1, hN2, hN3⟩ := log_pos_of_sixteen_le hN16
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog2M_gt1 : 1 < Real.log (Real.log (M : ℝ)) := by
    by_contra hle; push Not at hle
    have := Real.log_nonpos hM2.le hle
    linarith
  have hu_gt_e : Real.exp 1 < Real.log (M : ℝ) := by
    have h1 : Real.exp 1 < Real.exp (Real.log (Real.log (M : ℝ))) := Real.exp_lt_exp.mpr hlog2M_gt1
    rwa [Real.exp_log hM1] at h1
  have huv : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hMpos (by exact_mod_cast hMN)
  have hratio := div_log_mono hu_gt_e huv
  have hlog3_le : Real.log (Real.log (Real.log (M : ℝ))) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    Real.log_le_log hM2 (Real.log_le_log hM1 huv)
  have hprod :
      (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) * Real.log (Real.log (Real.log (M : ℝ))) ≤
      (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) * Real.log (Real.log (Real.log (N : ℝ))) :=
    mul_le_mul hratio hlog3_le hM3.le (div_nonneg hN1.le hN2.le)
  have hrew : ∀ K : ℕ, 0 < Real.log (K : ℝ) → 0 < Real.log (Real.log (K : ℝ)) →
      0 < Real.log (Real.log (Real.log (K : ℝ))) →
      logFactor K = Real.sqrt ((Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))) *
        Real.log (Real.log (Real.log (K : ℝ)))) := by
    intro K h1 h2 h3
    unfold logFactor
    rw [← Real.sqrt_div (mul_nonneg h1.le h3.le)]
    congr 1; ring
  rw [hrew M hM1 hM2 hM3, hrew N hN1 hN2 hN3]
  exact Real.sqrt_le_sqrt hprod

lemma logFactor_sq_le {N : ℕ}
    (hN1 : 0 < Real.log (N : ℝ))
    (hN2 : 0 < Real.log (Real.log (N : ℝ)))
    (hN3 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ)))) :
    logFactor (N ^ 2) ≤ 2 * logFactor N := by
  have hN16 := sixteen_le_of_log3_pos hN1 hN2 (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_sq : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * Real.log (N : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlog2_sq : Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)) = Real.log 2 + Real.log (Real.log (N : ℝ)) := by
    rw [hlog_sq, Real.log_mul (by norm_num) hN1.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog2N_gt1 : 1 < Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.exp_le_exp.mpr hN3
      rwa [Real.exp_log hN2] at this
    linarith [Real.exp_one_gt_d9]
  have hlog3_sq :
      Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))) ≤ 2 * Real.log (Real.log (Real.log (N : ℝ))) := by
    rw [hlog2_sq]
    have h1 : Real.log 2 + Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by linarith
    calc
      Real.log (Real.log 2 + Real.log (Real.log (N : ℝ)))
          ≤ Real.log (2 * Real.log (Real.log (N : ℝ))) :=
            Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log (Real.log (Real.log (N : ℝ))) :=
            Real.log_mul (by norm_num) hN2.ne'
      _ ≤ 2 * Real.log (Real.log (Real.log (N : ℝ))) := by linarith
  have hnum :
      Real.log ((N ^ 2 : ℕ) : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))) ≤
      4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_left hlog3_sq (by positivity : 0 ≤ 2 * Real.log (N : ℝ))
    calc
      Real.log ((N ^ 2 : ℕ) : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)))
          = 2 * Real.log (N : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))) := by
            rw [hlog_sq]
      _ ≤ 2 * Real.log (N : ℝ) * (2 * Real.log (Real.log (Real.log (N : ℝ)))) := hmul
      _ = 4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by ring
  have hden : Real.sqrt (Real.log (Real.log (N : ℝ))) ≤
      Real.sqrt (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))) := by
    rw [hlog2_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  unfold logFactor
  have hsq4 : Real.sqrt (Real.log ((N ^ 2 : ℕ) : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)))) ≤
      2 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
    calc
      Real.sqrt (Real.log ((N ^ 2 : ℕ) : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))))
          ≤ Real.sqrt (4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))))) :=
            Real.sqrt_le_sqrt hnum
      _ = Real.sqrt 4 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) :=
            Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden_pos : 0 < Real.sqrt (Real.log (Real.log (N : ℝ))) := Real.sqrt_pos.mpr hN2
  calc
    Real.sqrt (Real.log ((N ^ 2 : ℕ) : ℝ) * Real.log (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)))) /
        Real.sqrt (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)))
        ≤ (2 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))))) /
            Real.sqrt (Real.log (Real.log ((N ^ 2 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right hsq4 (Real.sqrt_nonneg _)
    _ ≤ (2 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))))) /
          Real.sqrt (Real.log (Real.log (N : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = 2 * (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
          Real.sqrt (Real.log (Real.log (N : ℝ)))) := by ring

lemma nat_le_of_log3_lt_one {N : ℕ}
    (hN1 : 0 < Real.log (N : ℝ))
    (hN2 : 0 < Real.log (Real.log (N : ℝ)))
    (hN3 : Real.log (Real.log (Real.log (N : ℝ))) < 1) :
    N ≤ 10 ^ 7 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : N = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg N)
    rw [h0, Nat.cast_zero, Real.log_zero] at hN1; linarith
  have h1 : Real.log (Real.log (N : ℝ)) < Real.exp 1 := by
    have := Real.exp_lt_exp.mpr hN3
    rwa [Real.exp_log hN2] at this
  have h2 : Real.log (N : ℝ) < Real.exp (Real.exp 1) := by
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hN1] at this
  have h3 : Real.log (N : ℝ) < 16 := h2.trans exp_exp_one_lt_sixteen
  have h4 : (N : ℝ) < Real.exp 16 := by
    have := Real.exp_lt_exp.mpr h3
    rwa [Real.exp_log hNpos] at this
  have hexp16 : Real.exp 16 < (10 ^ 7 : ℝ) := by
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h16]
    have hlt : (Real.exp 1) ^ 16 < (2.72 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.72 : ℝ) ^ 16 < (10 ^ 7 : ℝ) := by norm_num
    exact hlt.trans hnum
  have hN_lt : (N : ℝ) < ((10 ^ 7 : ℕ) : ℝ) := by
    have := h4.trans hexp16
    norm_num at this ⊢
    exact this
  exact le_of_lt (by exact_mod_cast hN_lt)

/-! ### Self-contained geometric hit & variance model (adapted cleanly for `claim_3`) -/

private noncomputable def hitFn (u : ℕ) (t α : ℝ) : ℝ := by
  classical
  exact if nearestDist (α * u) ≤ t then 1 else 0

private lemma hit_integrable {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hf.aestronglyMeasurable
    (ae_of_all _ hb)

private lemma hit_shift_integrable {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (v j : ℕ) :
    IntervalIntegrable (fun x => f (((j : ℝ) + x) / v)) volume 0 1 :=
  hit_integrable (hf.comp ((measurable_const.add measurable_id).div_const _)) (fun _ => hb _) 0 1

private lemma hit_partition (v : ℕ) (hv : 0 < v) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    (v : ℝ) * (∫ x in (0 : ℝ)..1, f x) =
      ∫ x in (0 : ℝ)..1, ∑ j ∈ range v, f (((j : ℝ) + x) / v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / v) (n := v) (f := f) (μ := volume)
    (fun _ _ => hit_integrable hf hb _ _)
  simp only [Nat.cast_zero, zero_div, div_self hv', Nat.cast_add, Nat.cast_one] at h
  rw [intervalIntegral.integral_finsetSum (s := range v)
      (f := fun (j : ℕ) (x : ℝ) => f (((j : ℝ) + x) / v))
      (fun j _ => hit_shift_integrable hf hb v j),
    ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_comp_add_left (fun y => f (y / v)) (j : ℝ),
    add_zero, intervalIntegral.integral_comp_div f hv', smul_eq_mul]

private lemma hit_partition_le (v : ℕ) (hv : 0 < v) {f g : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hg : IntervalIntegrable g volume 0 1)
    (hle : ∀ x : ℝ, (∑ j ∈ range v, f (((j : ℝ) + x) / v)) ≤ g x) :
    (v : ℝ) * (∫ x in (0 : ℝ)..1, f x) ≤ ∫ x in (0 : ℝ)..1, g x := by
  rw [hit_partition v hv hf hb]
  refine intervalIntegral.integral_mono zero_le_one ?_ hg hle
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum (range v)
    (f := fun (j : ℕ) (x : ℝ) => f (((j : ℝ) + x) / v))
    (fun j _ => hit_shift_integrable hf hb v j)

private lemma hit_norm (u : ℕ) (t x : ℝ) : ‖hitFn u t x‖ ≤ 1 := by
  unfold hitFn; split <;> simp

private lemma hit_nonneg (u : ℕ) (t x : ℝ) : 0 ≤ hitFn u t x := by
  unfold hitFn; split <;> simp

private lemma hit_mul_norm (u v : ℕ) (t x : ℝ) : ‖hitFn u t x * hitFn v t x‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (hit_norm u t x) (hit_norm v t x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma hit_period (v : ℕ) (hv : 0 < v) (t x : ℝ) (j : ℕ) :
    hitFn v t (((j : ℝ) + x) / v) = hitFn 1 t x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [hitFn, nearestDist, div_mul_cancel₀ _ hv', Int.fract_natCast_add, Nat.cast_one, mul_one]

private lemma hit_as_interval (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma hit_meas (u : ℕ) (t : ℝ) : Measurable (hitFn u t) := by
  have hf : Measurable (fun x : ℝ => Int.fract (x * u)) :=
    (measurable_id.mul_const (u : ℝ)).fract
  have hd : Measurable (fun x : ℝ => nearestDist (x * u)) :=
    hf.min (measurable_const.sub hf)
  unfold hitFn
  exact Measurable.ite (measurableSet_le hd measurable_const) measurable_const measurable_const

private lemma hit_unit (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ x in Set.Icc (0 : ℝ) 1, hitFn 1 t x) = 2 * t := by
  let s := Set.Icc 0 t ∪ Set.Icc (1 - t) 1
  have hs : MeasurableSet s := measurableSet_Icc.union measurableSet_Icc
  have hsub : s ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.union_subset (Set.Icc_subset_Icc le_rfl (by linarith))
      (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hd : AEDisjoint volume (Set.Icc 0 t) (Set.Icc (1 - t) 1) := by
    refine measure_mono_null ?_ (measure_singleton t)
    intro x hx
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 ((show t ≤ 1 - t by linarith).trans hx.2.1))
  have hmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, nearestDist x ≤ t ↔ x ∈ s := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with h | rfl
    · have hr : 1 - x ≤ t ↔ 1 - t ≤ x := by constructor <;> intro <;> linarith
      simp only [s, nearestDist, Int.fract_eq_self.mpr ⟨hx.1, h⟩, min_le_iff, hr,
        Set.mem_union, Set.mem_Icc, hx.1, hx.2, true_and, and_true]
    · refine iff_of_true ?_ (Or.inr ⟨sub_le_self _ ht, le_rfl⟩)
      rw [nearestDist, Int.fract_one]
      exact (min_le_left _ _).trans ht
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, s.indicator (fun _ => (1 : ℝ)) x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs]
        simp only [hitFn, Nat.cast_one, mul_one, ite_eq_left ((hmem x hx).mpr hxs)]
      · rw [Set.indicator_of_notMem hxs]
        simp only [hitFn, Nat.cast_one, mul_one, ite_eq_right (mt (hmem x hx).mp hxs)]
    _ = volume.real s := by
      rw [setIntegral_indicator hs, Set.inter_eq_self_of_subset_right hsub, setIntegral_const,
        smul_eq_mul, mul_one]
    _ = 2 * t := by
      have hfin (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      unfold s
      rw [measureReal_union₀ measurableSet_Icc.nullMeasurableSet hd (hfin _ _) (hfin _ _),
        Real.volume_real_Icc_of_le ht, Real.volume_real_Icc_of_le (sub_le_self _ ht)]
      linarith

private lemma hit_count (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (t x : ℝ) (ht : 0 ≤ t) :
    (∑ j ∈ Finset.range v, hitFn u t (((j : ℝ) + x) / v)) ≤
      2 * t * v + 2 * (Nat.gcd u v : ℝ) := by
  classical
  let d := Nat.gcd u v
  have hd : 0 < d := Nat.gcd_pos_of_pos_left v hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  let m (j : ℕ) := round (((j : ℝ) + x) / v * u)
  let k (j : ℕ) := ((j : ℤ) * u - m j * v) / d
  have hk (j : ℕ) : k j * d = (j : ℤ) * u - m j * v := by
    apply Int.ediv_mul_cancel
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u v)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)) _)
  let a := (-t * v - x * u) / d
  let b := (t * v - x * u) / d
  let S := (Finset.range v).filter fun j : ℕ => nearestDist (((j : ℝ) + x) / v * u) ≤ t
  have hc : S.card ≤ (Finset.Icc ⌈a⌉ ⌊b⌋ ×ˢ Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (k j, j / (v / d))) ?_ ?_
    · intro j hj
      obtain ⟨hjv, hjt⟩ := Finset.mem_filter.mp (show j ∈ S from hj)
      refine Finset.mk_mem_product ?_ (Finset.mem_range.mpr ?_)
      · let y := ((j : ℝ) + x) / v * u
        have herr : |y - (m j : ℝ)| ≤ t := by rw [abs_sub_round_eq_min]; exact hjt
        have hkr : (k j : ℝ) * d = (j : ℝ) * u - (m j : ℝ) * v := by exact_mod_cast hk j
        have he : (y - (m j : ℝ)) * v = (k j : ℝ) * d + x * u := by
          have hy : y * v = ((j : ℝ) + x) * u := by
            unfold y; rw [mul_right_comm, div_mul_cancel₀ _ hv'.ne']
          rw [sub_mul, hy, hkr]; ring
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hd', le_div_iff₀ hd']
        constructor
        · linarith only [he, mul_le_mul_of_nonneg_right (abs_le.mp herr).1 hv'.le]
        · linarith only [he, mul_le_mul_of_nonneg_right (abs_le.mp herr).2 hv'.le]
      · have hdiv : 0 < v / d := Nat.div_gcd_pos_of_pos_right u hv
        have hprod : d * (v / d) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
        exact (Nat.div_lt_iff_lt_mul hdiv).mpr ((Finset.mem_range.mp hjv).trans_eq hprod.symm)
    · intro i _ j _ hij
      have he : k i = k j := congrArg Prod.fst hij
      have hq : i / (v / d) = j / (v / d) := congrArg Prod.snd hij
      have hlin : (i : ℤ) * u - m i * v = (j : ℤ) * u - m j * v := by rw [← hk i, ← hk j, he]
      have hm : Nat.ModEq v (i * u) (j * u) := by
        apply Nat.modEq_iff_dvd.mpr
        refine ⟨m j - m i, ?_⟩
        push_cast; linarith only [hlin]
      have hr : i % (v / d) = j % (v / d) := by
        dsimp only [d]; rw [Nat.gcd_comm u v]; exact hm.cancel_right_div_gcd hv
      calc i = v / d * (i / (v / d)) + i % (v / d) := (Nat.div_add_mod _ _).symm
        _ = v / d * (j / (v / d)) + j % (v / d) := by rw [hq, hr]
        _ = j := Nat.div_add_mod _ _
  rw [Finset.card_product, Finset.card_range] at hc
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (neg_le_self ht) (Nat.cast_nonneg v)) _) hd'.le
  have hint : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
    have hle : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
    have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le _ _ hle
    linarith only [hcard, Int.floor_le b, Int.le_ceil a]
  have hdiff : (b - a + 1) * d = 2 * t * v + d := by
    unfold a b
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne']; ring
  unfold hitFn
  rw [Finset.sum_boole]
  calc
    (S.card : ℝ) ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) * d := by exact_mod_cast hc
    _ ≤ (b - a + 1) * d := mul_le_mul_of_nonneg_right hint hd'.le
    _ = 2 * t * v + d := hdiff
    _ ≤ 2 * t * v + 2 * (d : ℝ) := by linarith only [hd']

private lemma hit_mean (u : ℕ) (hu : 0 < u) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ x in Set.Icc (0 : ℝ) 1, hitFn u t x) = 2 * t := by
  have hunit := hit_unit t ht ht'
  rw [hit_as_interval] at hunit ⊢
  apply mul_left_cancel₀ (show (u : ℝ) ≠ 0 by exact_mod_cast hu.ne')
  rw [hit_partition u hu (hit_meas u t) (hit_norm u t)]
  simp_rw [hit_period u hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hunit]

private lemma hit_cov_bound (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    Integrable (fun x => (hitFn u t x - 2 * t) * (hitFn v t x - 2 * t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, (hitFn u t x - 2 * t) * (hitFn v t x - 2 * t)) ≤
      4 * t * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) := by
  have hord : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
      (∫ x in Set.Icc (0 : ℝ) 1, hitFn a t x * hitFn b t x) ≤
        4 * t ^ 2 + 4 * t * ((Nat.gcd a b : ℝ) / (b : ℝ)) := by
    intro a b ha hb hab
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hunit := hit_unit t ht ht'
    rw [hit_as_interval] at hunit ⊢
    apply (mul_le_mul_iff_right₀ hb').mp
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, (2 * t * b + 2 * (Nat.gcd a b : ℝ)) * hitFn 1 t x := by
        refine hit_partition_le b hb (f := fun x => hitFn a t x * hitFn b t x)
          ((hit_meas a t).mul (hit_meas b t)) (hit_mul_norm a b t)
          ((hit_integrable (hit_meas 1 t) (hit_norm 1 t) 0 1).const_mul _) fun x => ?_
        simp_rw [hit_period b hb]
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hit_count a b ha hb t x ht) (hit_nonneg 1 t x)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, hunit]
        field_simp [hb'.ne']
        ring
  have hprod_le : (∫ x in Set.Icc (0 : ℝ) 1, hitFn u t x * hitFn v t x) ≤
      4 * t ^ 2 + 4 * t * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) := by
    have hsq_le : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
        (Nat.gcd a b : ℝ) / (b : ℝ) ≤ (Nat.gcd a b : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      intro a b ha hb hab
      have hpos : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt ((a : ℝ) * (b : ℝ)) ≤ (b : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨Nat.cast_nonneg b, ?_⟩
        have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        nlinarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle
    rcases le_total u v with huv | hvu
    · exact (hord u v hu hv huv).trans (by
        have := hsq_le u v hu hv huv; nlinarith)
    · have h1 := hord v u hv hu hvu
      simp_rw [mul_comm (hitFn v t _) (hitFn u t _)] at h1
      rw [Nat.gcd_comm v u] at h1
      have h2 := hsq_le v u hv hu hvu
      rw [Nat.gcd_comm v u, mul_comm (v : ℝ) (u : ℝ)] at h2
      nlinarith
  have mu := hit_meas u t
  have mv := hit_meas v t
  have eu := hit_mean u hu t ht ht'
  have ev := hit_mean v hv t ht ht'
  have ic : Integrable (fun _ : ℝ => 2 * t) (volume.restrict (Set.Icc (0 : ℝ) 1)) := integrable_const _
  have ec : (∫ _ in Set.Icc (0 : ℝ) 1, 2 * t) = 2 * t := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have iu : Integrable (hitFn u t) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)).mono'
      mu.aestronglyMeasurable (Filter.Eventually.of_forall (hit_norm u t))
  have iv : Integrable (hitFn v t) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)).mono'
      mv.aestronglyMeasurable (Filter.Eventually.of_forall (hit_norm v t))
  have iuv := iu.mul_bdd mv.aestronglyMeasurable (Filter.Eventually.of_forall (hit_norm v t))
  have splitCov :
      (fun x => (hitFn u t x - 2 * t) * (hitFn v t x - 2 * t)) =
      (fun x => (hitFn u t x * hitFn v t x - 2 * t * hitFn v t x) -
        2 * t * (hitFn u t x - 2 * t)) := by funext x; ring
  rw [splitCov]
  have il := iuv.sub' (iv.const_mul (2 * t))
  have ir := (iu.sub' ic).const_mul (2 * t)
  refine ⟨il.sub' ir, ?_⟩
  rw [integral_sub il ir, integral_sub iuv (iv.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, integral_sub iu ic, ec, eu, ev]
  linarith only [hprod_le]

private def diffDist (a : ℕ → ℤ) (p : ℕ × ℕ) : ℕ :=
  (a (p.1 + 1) - a (p.2 + 1)).natAbs

private lemma pair_model (a : ℕ → ℤ) (ha : distinctPositive a) (N : ℕ) (hN : 0 < (N : ℝ)) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ u ∈ S, 0 < u) ∧ (∀ u ∈ S, 0 ≤ w u) ∧
      S.card ≤ N ^ 2 ∧
      (∑ u ∈ S, (w u) ^ 2) ≤ 2 * (additiveEnergy (truncation a N) : ℝ) ∧
      ∀ s x : ℝ, (N : ℝ) * (pairCorrelation a s N x - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) =
        ∑ u ∈ S, w u * (hitFn u (s / (N : ℝ)) x - 2 * (s / (N : ℝ))) := by
  classical
  have hinj : Function.Injective (fun i : ℕ => a (i + 1)) := fun i j h =>
    Nat.succ.inj (ha (i + 1) (j + 1) (Nat.succ_pos i) (Nat.succ_pos j) h)
  let D := (range N).offDiag
  let S := D.image (diffDist a)
  let w : ℕ → ℝ := fun u => ((D.filter fun p => diffDist a p = u).card : ℝ)
  refine ⟨S, w, ?_, fun _ _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hneq := (mem_offDiag.mp hp).2.2
    unfold diffDist
    exact Int.natAbs_pos.mpr fun h => hneq (hinj (sub_eq_zero.mp h))
  · refine Finset.card_image_le.trans ?_
    rw [offDiag_card, card_range, sq]
    exact Nat.sub_le _ _
  · -- Prove `∑ u ∈ S, w u ^ 2 ≤ 2 * additiveEnergy (truncation a N)`
    let f := fun i : ℕ => a (i + 1)
    let A := truncation a N
    let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2
    let T := (D ×ˢ D).filter fun q => diffDist a q.1 = diffDist a q.2
    let U := E.image fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2))
    let V := E.image fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hm : ∀ i ∈ range N, f i ∈ A := fun _ hi => mem_image_of_mem f hi
    have hfib : (∑ u ∈ S, ((D.filter fun p => diffDist a p = u).card) ^ 2) = T.card := by
      have hmaps : Set.MapsTo (fun q : (ℕ × ℕ) × (ℕ × ℕ) => diffDist a q.1) T S :=
        fun q hq => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hq).1).1
      refine Eq.trans ?_ (card_eq_sum_card_fiberwise hmaps).symm
      refine sum_congr rfl fun u _ => ?_
      rw [pow_two, ← card_product]
      congr 1; ext q
      simp only [T, mem_filter, mem_product]
      exact ⟨fun ⟨⟨hp, hf⟩, hq, hg⟩ => ⟨⟨⟨hp, hq⟩, hf.trans hg.symm⟩, hf⟩,
             fun ⟨⟨⟨hp, hq⟩, he⟩, hf⟩ => ⟨⟨hp, hf⟩, hq, he.symm.trans hf⟩⟩
    have hnat : (∑ u ∈ S, ((D.filter fun p => diffDist a p = u).card) ^ 2) ≤
        2 * additiveEnergy A := by
      rw [hfib]
      change T.card ≤ 2 * E.card
      calc
        T.card ≤ (U ∪ V).card := by
          refine card_le_card_of_injOn
            (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ((f q.1.1, f q.1.2), (f q.2.1, f q.2.2))) ?_ ?_
          · rintro ⟨⟨i, j⟩, k, l⟩ h
            change ((i, j), k, l) ∈ T at h
            simp only [T, D, mem_filter, mem_product, mem_offDiag] at h
            obtain ⟨⟨⟨hi, hj, _⟩, hk, hl, _⟩, he⟩ := h
            change (f i - f j).natAbs = (f k - f l).natAbs at he
            rcases Int.natAbs_eq_natAbs_iff.mp he with he | he
            · exact mem_union_left _ (mem_image.mpr ⟨((f i, f l), f j, f k),
                mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm i hi, hm l hl⟩,
                  mem_product.mpr ⟨hm j hj, hm k hk⟩⟩, show f i + f l = f j + f k by omega⟩, rfl⟩)
            · exact mem_union_right _ (mem_image.mpr ⟨((f i, f k), f j, f l),
                mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm i hi, hm k hk⟩,
                  mem_product.mpr ⟨hm j hj, hm l hl⟩⟩, show f i + f k = f j + f l by omega⟩, rfl⟩)
          · rintro ⟨⟨i, j⟩, k, l⟩ _ ⟨⟨m, n⟩, p, q⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Prod.ext (hinj h.1.1) (hinj h.1.2))
              (Prod.ext (hinj h.2.1) (hinj h.2.2))
        _ ≤ U.card + V.card := card_union_le _ _
        _ ≤ E.card + E.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * E.card := (two_mul _).symm
    dsimp only [w]
    exact_mod_cast hnat
  · intro s x
    have hneg : ∀ y : ℝ, nearestDist (-y) = nearestDist y := fun y => by
      unfold nearestDist
      by_cases h : Int.fract y = 0
      · rw [Int.fract_neg_eq_zero.mpr h, h]
      · rw [Int.fract_neg h, sub_sub_cancel, min_comm]
    have habs : ∀ y z : ℝ, nearestDist (y * |z|) = nearestDist (y * z) := fun y z => by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, hneg]
    have hhits : (N : ℝ) * pairCorrelation a s N x =
        ∑ p ∈ D, hitFn (diffDist a p) (s / (N : ℝ)) x := by
      unfold pairCorrelation
      rw [mul_div_cancel₀ _ hN.ne']
      simp only [hitFn, diffDist, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, habs,
        Finset.sum_boole]
      rfl
    have hNle : N ≤ N * N := Nat.le_mul_of_pos_right _ (by exact_mod_cast hN)
    have hcent : (N : ℝ) * (pairCorrelation a s N x - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) =
        ∑ p ∈ D, (hitFn (diffDist a p) (s / (N : ℝ)) x - 2 * (s / (N : ℝ))) := by
      rw [sum_sub_distrib, ← hhits, sum_const, nsmul_eq_mul, offDiag_card, card_range,
        Nat.cast_sub hNle, Nat.cast_mul]
      field_simp [hN.ne']
    rw [hcent]
    simpa only [nsmul_eq_mul, w, S] using
      (Finset.sum_comp (s := D) (fun u => hitFn u (s / (N : ℝ)) x - 2 * (s / (N : ℝ))) (diffDist a))

/-- Main deduction: `Audit.A9080.claim_2 → Audit.A9080.claim_3`. -/
theorem claim_3_of_claim_2 (h2 : Audit.A9080.claim_2) : Audit.A9080.claim_3 := by
  obtain ⟨κ, hκ, hgcd⟩ := h2
  refine ⟨2 * κ, by positivity, fun s hs => ?_⟩
  let K0 : ℝ := max 16 (Real.exp (κ * logFactor (10 ^ 14)))
  refine ⟨max 1 (8 * s * K0), by positivity, fun a ha N hN1 hN2 hN3 h2s => ?_⟩
  have hN16 := sixteen_le_of_log3_pos hN1 hN2 hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨S, w, hSpos, hw0, hScard, hw_sq, hrep⟩ := pair_model a ha N hNpos
  let r : ℝ := s / (N : ℝ)
  have hr0 : 0 ≤ r := div_nonneg hs hNpos.le
  have hr2 : r ≤ 1 / 2 := by
    dsimp only [r]
    rw [div_le_iff₀ hNpos]
    linarith
  -- Variance integral bound via `hit_cov_bound`
  let g (u v : ℕ) (x : ℝ) : ℝ := w u * (hitFn u r x - 2 * r) * (w v * (hitFn v r x - 2 * r))
  have hpairs : ∀ u ∈ S, ∀ v ∈ S,
      Integrable (g u v) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, g u v x) ≤
        4 * r * (w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ)))) := by
    intro u hu v hv
    obtain ⟨hi, he⟩ := hit_cov_bound u v (hSpos u hu) (hSpos v hv) r hr0 hr2
    have hgeq : g u v = fun x => (w u * w v) * ((hitFn u r x - 2 * r) * (hitFn v r x - 2 * r)) := by
      funext x; dsimp only [g]; ring
    rw [hgeq]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg (hw0 u hu) (hw0 v hv))).trans_eq (by ring)
  have hrows : ∀ u ∈ S, Integrable (fun x => ∑ v ∈ S, g u v x) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun u hu => integrable_finsetSum S fun v hv => (hpairs u hu v hv).1
  have hsq_eq : (fun x : ℝ => (∑ u ∈ S, w u * (hitFn u r x - 2 * r)) ^ 2) =
      (fun x => ∑ u ∈ S, ∑ v ∈ S, g u v x) := by
    funext x; rw [sq]
    exact Finset.sum_mul_sum S S (fun u => w u * (hitFn u r x - 2 * r))
      (fun v => w v * (hitFn v r x - 2 * r))
  have hint_le :
      (∫ x in Set.Icc (0 : ℝ) 1, (∑ u ∈ S, w u * (hitFn u r x - 2 * r)) ^ 2) ≤
      4 * r * ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) := by
    rw [hsq_eq, integral_finsetSum S hrows, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [integral_finsetSum S (fun v hv => (hpairs u hu v hv).1), Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => (hpairs u hu v hv).2
  -- Bound the GCD quadratic form using `hgcd`!
  have hquad_le :
      ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) ≤
      (∑ u ∈ S, (w u) ^ 2) * (K0 * Real.exp (2 * κ * logFactor N)) := by
    set W := ∑ u ∈ S, (w u) ^ 2
    by_cases hW0 : W = 0
    · have hzero : ∀ u ∈ S, w u = 0 := by
        intro u hu
        have hle : (w u) ^ 2 ≤ W := Finset.single_le_sum (fun x _ => sq_nonneg (w x)) hu
        have hsq0 : (w u) ^ 2 = 0 := le_antisymm (hW0 ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have hlhs0 : ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by rw [hzero u hu]; ring
      rw [hlhs0, hW0, zero_mul]
    have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hW0)
    by_cases hS16 : S.card < 16
    · have h1 : ∀ u ∈ S, ∀ v ∈ S, (Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ)) ≤ 1 := by
        intro u hu v hv
        have hpos : 0 < Real.sqrt ((u : ℝ) * (v : ℝ)) :=
          Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hSpos u hu) (by exact_mod_cast hSpos v hv))
        rw [div_le_one hpos, Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        have h1 : Nat.gcd u v ≤ u := Nat.gcd_le_left v (hSpos u hu)
        have h2 : Nat.gcd u v ≤ v := Nat.gcd_le_right u (hSpos v hv)
        have h3 : (Nat.gcd u v : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
        have h4 : (Nat.gcd u v : ℝ) ≤ (v : ℝ) := by exact_mod_cast h2
        nlinarith
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := w)
      have hsum_le : ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) ≤
          16 * W := by
        calc
          ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ)))
              ≤ ∑ u ∈ S, ∑ v ∈ S, w u * w v := by
                refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
                have := mul_le_mul_of_nonneg_left (h1 u hu v hv) (mul_nonneg (hw0 u hu) (hw0 v hv))
                linarith
          _ = (∑ u ∈ S, w u) ^ 2 := by rw [sq, Finset.sum_mul_sum]
          _ ≤ (S.card : ℝ) * W := hcs
          _ ≤ 16 * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hS16.le) hWpos.le
      have hexp_ge1 : 1 ≤ Real.exp (2 * κ * logFactor N) :=
        Real.one_le_exp (mul_nonneg (by positivity) (logFactor_nonneg N))
      have hK16 : 16 ≤ K0 := le_max_left _ _
      have hK_le : 16 ≤ K0 * Real.exp (2 * κ * logFactor N) := by nlinarith
      calc
        ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ)))
            ≤ 16 * W := hsum_le
        _ ≤ W * (K0 * Real.exp (2 * κ * logFactor N)) := by nlinarith
    · push Not at hS16
      obtain ⟨hS1, hS2, hS3⟩ := log_pos_of_sixteen_le hS16
      let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
      have hemb_mem : ∀ i : Fin S.card, emb i ∈ S := fun i => by
        have : emb i ∈ Set.range emb := ⟨i, rfl⟩
        rwa [Finset.range_orderEmbOfFin] at this
      let b : Fin S.card → ℝ := fun i => w (emb i) / Real.sqrt W
      have hb_sq : ∑ i : Fin S.card, (b i) ^ 2 ≤ 1 := by
        have h1 : ∑ i : Fin S.card, (b i) ^ 2 = (∑ i : Fin S.card, (w (emb i)) ^ 2) / W := by
          simp only [b, div_pow, Real.sq_sqrt hWpos.le, ← Finset.sum_div]
        have h2 : ∑ i : Fin S.card, (w (emb i)) ^ 2 = W := by
          have himg : Finset.univ.image emb = S := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            change x ∈ Set.range emb ↔ x ∈ S
            rw [Finset.range_orderEmbOfFin]; rfl
          have hW_eq : W = ∑ u ∈ Finset.univ.image emb, (w u) ^ 2 := by rw [himg]
          rw [hW_eq, Finset.sum_image (fun i _ j _ h => emb.injective h)]
        rw [h1, h2, div_self hWpos.ne']
      have hgcd_app := hgcd S.card hS1 hS2 hS3 emb (fun i => hSpos (emb i) (hemb_mem i))
        emb.injective b hb_sq
      have hrew_sum :
          ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ))) =
          W * ∑ i : Fin S.card, ∑ j : Fin S.card,
            b i * b j * (Nat.gcd (emb i) (emb j) : ℝ) /
              Real.sqrt ((emb i : ℝ) * (emb j : ℝ)) := by
        have himg : Finset.univ.image emb = S := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          change x ∈ Set.range emb ↔ x ∈ S
          rw [Finset.range_orderEmbOfFin]; rfl
        conv_lhs => rw [← himg]
        rw [Finset.sum_image (fun i _ j _ h => emb.injective h)]
        simp_rw [Finset.sum_image (fun i _ j _ h => emb.injective h)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [b]
        have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hWpos.le
        have hsW : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr hWpos).ne'
        field_simp [hsW]
        rw [hsqW]
      have hlf_le : logFactor S.card ≤ logFactor (N ^ 2) := logFactor_mono hS1 hS2 hS3 hScard
      have hexp_le : Real.exp (κ * logFactor S.card) ≤ K0 * Real.exp (2 * κ * logFactor N) := by
        by_cases hN3_big : 1 ≤ Real.log (Real.log (Real.log (N : ℝ)))
        · have hlf2 := logFactor_sq_le hN1 hN2 hN3_big
          have hK1 : 1 ≤ K0 := by
            have : (16 : ℝ) ≤ K0 := le_max_left _ _; linarith
          calc
            Real.exp (κ * logFactor S.card)
                ≤ Real.exp (κ * (2 * logFactor N)) := Real.exp_le_exp.mpr (by nlinarith)
            _ = 1 * Real.exp (2 * κ * logFactor N) := by ring_nf
            _ ≤ K0 * Real.exp (2 * κ * logFactor N) :=
                  mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
        · push Not at hN3_big
          have hN_le := nat_le_of_log3_lt_one hN1 hN2 hN3_big
          have hN2_le : N ^ 2 ≤ 10 ^ 14 := by
            calc N ^ 2 ≤ (10 ^ 7) ^ 2 := Nat.pow_le_pow_left hN_le 2
              _ = 10 ^ 14 := by norm_num
          have hlf14 : logFactor S.card ≤ logFactor (10 ^ 14) :=
            logFactor_mono hS1 hS2 hS3 (hScard.trans hN2_le)
          have hKexp : Real.exp (κ * logFactor S.card) ≤ K0 :=
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlf14 hκ.le)).trans (le_max_right _ _)
          have hexp1 : 1 ≤ Real.exp (2 * κ * logFactor N) :=
            Real.one_le_exp (mul_nonneg (by positivity) (logFactor_nonneg N))
          have hK0pos : 0 ≤ K0 := le_trans (by norm_num) (le_max_left _ _)
          nlinarith
      rw [hrew_sum]
      exact (mul_le_mul_of_nonneg_left hgcd_app hWpos.le).trans
        (mul_le_mul_of_nonneg_left hexp_le hWpos.le)
  -- Divide the integral by `N ^ 2`
  have hrep_sq :
      (∫ α in (0 : ℝ)..1, (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2) =
      ((N : ℝ) ^ 2)⁻¹ * ∫ α in Set.Icc (0 : ℝ) 1, (∑ u ∈ S, w u * (hitFn u r α - 2 * r)) ^ 2 := by
    rw [hit_as_interval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [← hrep s α, mul_pow]
    field_simp [hNpos.ne']
  rw [hrep_sq]
  have hpow3 : ((N : ℝ) ^ (-3 : ℤ)) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  have hE_nonneg : 0 ≤ (additiveEnergy (truncation a N) : ℝ) := Nat.cast_nonneg _
  have hC_ge : 8 * s * K0 ≤ max 1 (8 * s * K0) := le_max_right _ _
  calc
    ((N : ℝ) ^ 2)⁻¹ * ∫ α in Set.Icc (0 : ℝ) 1, (∑ u ∈ S, w u * (hitFn u r α - 2 * r)) ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ *
            (4 * r * ∑ u ∈ S, ∑ v ∈ S, w u * w v * ((Nat.gcd u v : ℝ) / Real.sqrt ((u : ℝ) * (v : ℝ)))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ ((N : ℝ) ^ 2)⁻¹ *
          (4 * r * ((∑ u ∈ S, (w u) ^ 2) * (K0 * Real.exp (2 * κ * logFactor N)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_le (by positivity)) (by positivity)
    _ ≤ ((N : ℝ) ^ 2)⁻¹ *
          (4 * r * ((2 * (additiveEnergy (truncation a N) : ℝ)) * (K0 * Real.exp (2 * κ * logFactor N)))) := by
          have hK0pos : 0 ≤ K0 := le_trans (by norm_num) (le_max_left _ _)
          gcongr
    _ = (8 * s * K0) * (additiveEnergy (truncation a N) : ℝ) * ((N : ℝ) ^ (-3 : ℤ)) *
          Real.exp (2 * κ * logFactor N) := by
          rw [hpow3]
          dsimp only [r]
          field_simp [hNpos.ne']
          ring
    _ ≤ max 1 (8 * s * K0) * (additiveEnergy (truncation a N) : ℝ) * ((N : ℝ) ^ (-3 : ℤ)) *
          Real.exp (2 * κ * logFactor N) := by
          have hN3pos : 0 ≤ (N : ℝ) ^ (-3 : ℤ) := by rw [hpow3]; positivity
          have hexp_pos : 0 ≤ Real.exp (2 * κ * logFactor N) := (Real.exp_pos _).le
          gcongr


noncomputable def tPrime (j : ℕ) : ℝ :=
  1 / Real.sqrt (Nat.nth Nat.Prime j : ℝ)


noncomputable def uTilde (j : ℕ) : ℝ :=
  if j < 6 then (95 - (j : ℝ)) / 100 else 2 / Real.sqrt (Nat.nth Nat.Prime j : ℝ)

lemma nth_prime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

lemma nth_prime_prime (j : ℕ) : (Nat.nth Nat.Prime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

lemma nth_prime_pos (j : ℕ) : 0 < Nat.nth Nat.Prime j :=
  (nth_prime_prime j).pos

lemma nth_prime_ge_two (j : ℕ) : 2 ≤ Nat.nth Nat.Prime j :=
  (nth_prime_prime j).two_le

lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

lemma nth_prime_ge_of_count_le {j N : ℕ} (hcnt : Nat.count Nat.Prime N ≤ j) :
    N ≤ Nat.nth Nat.Prime j := by
  by_contra hlt; push Not at hlt
  have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) ≤ Nat.count Nat.Prime N :=
    Nat.count_monotone Nat.Prime hlt
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) = j + 1 := by
    rw [Nat.count_succ, ite_eq_left (nth_prime_prime j), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma nth_prime_ge_of_ge_six {j : ℕ} (hj : 6 ≤ j) : 17 ≤ Nat.nth Nat.Prime j := by
  have h6 : 17 ≤ Nat.nth Nat.Prime 6 := nth_prime_ge_of_count_le (by decide : Nat.count Nat.Prime 17 ≤ 6)
  exact h6.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hj)

lemma nth_prime_ge_five_of_ge_two {j : ℕ} (hj : 2 ≤ j) : 5 ≤ Nat.nth Nat.Prime j := by
  have h2 : 5 ≤ Nat.nth Nat.Prime 2 := nth_prime_ge_of_count_le (by decide : Nat.count Nat.Prime 5 ≤ 2)
  exact h2.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hj)

lemma tPrime_pos (j : ℕ) : 0 < tPrime j := by
  unfold tPrime
  have : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_pos j
  positivity

lemma tPrime_lt_one (j : ℕ) : tPrime j < 1 := by
  unfold tPrime
  have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_ge_two j
  have hs : 1 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  exact (div_lt_one (by positivity)).mpr hs

lemma tPrime_lt_half_of_ge_two {j : ℕ} (hj : 2 ≤ j) : tPrime j < 1 / 2 := by
  unfold tPrime
  have h5 : (5 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_ge_five_of_ge_two hj
  have hs : 2 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma uTilde_pos (j : ℕ) : 0 < uTilde j := by
  unfold uTilde
  split_ifs with h
  · have : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    linarith
  · have : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_pos j
    positivity

lemma uTilde_lt_half_of_ge_six {j : ℕ} (hj : 6 ≤ j) : uTilde j < 1 / 2 := by
  unfold uTilde
  rw [ite_eq_right (by omega : ¬ j < 6)]
  have h17 : (17 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_ge_of_ge_six hj
  have hs : 4 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma uTilde_lt_one (j : ℕ) : uTilde j < 1 := by
  by_cases hj : j < 6
  · unfold uTilde; rw [ite_eq_left hj]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  · have := uTilde_lt_half_of_ge_six (by omega : 6 ≤ j)
    linarith

lemma uTilde_strictAnti : StrictAnti uTilde := by
  intro i j hij
  by_cases hi : i < 6
  · by_cases hj : j < 6
    · unfold uTilde; rw [ite_eq_left hi, ite_eq_left hj]
      have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith
    · have h1 : uTilde j < 1 / 2 := uTilde_lt_half_of_ge_six (by omega)
      have h2 : (90 : ℝ) / 100 ≤ uTilde i := by
        unfold uTilde; rw [ite_eq_left hi]
        have : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
        linarith
      linarith
  · have hj : ¬ j < 6 := by omega
    unfold uTilde; rw [ite_eq_right hi, ite_eq_right hj]
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
    have hsq : Real.sqrt (Nat.nth Nat.Prime i : ℝ) < Real.sqrt (Nat.nth Nat.Prime j : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hlt)
    have hpos : 0 < Real.sqrt (Nat.nth Nat.Prime i : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast nth_prime_pos i)
    exact div_lt_div_of_pos_left (by norm_num) hpos hsq

lemma etaVal_tPrime_le_uTilde (j : ℕ) : etaVal (tPrime j) ≤ uTilde j := by
  by_cases hj6 : 6 ≤ j
  · have h2 : 2 ≤ j := by omega
    have hlt : tPrime j < 1 / 2 := tPrime_lt_half_of_ge_two h2
    unfold etaVal uTilde
    rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ j < 6)]
    unfold tPrime; ring_nf; exact le_rfl
  · by_cases hj2 : 2 ≤ j
    · have hlt : tPrime j < 1 / 2 := tPrime_lt_half_of_ge_two hj2
      unfold etaVal uTilde
      rw [ite_eq_left hlt, ite_eq_left (by omega : j < 6)]
      have h5 : (5 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_ge_five_of_ge_two hj2
      have hsq : (2 / (9 / 10 : ℝ)) ≤ Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        norm_num; linarith
      have h1 : 2 * tPrime j ≤ 9 / 10 := by
        unfold tPrime
        have hspos : 0 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) :=
          Real.sqrt_pos.mpr (by linarith)
        rw [show 2 * (1 / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) = 2 / Real.sqrt (Nat.nth Nat.Prime j : ℝ) by ring]
        rw [div_le_iff₀ hspos]
        linarith
      have h2 : (9 / 10 : ℝ) ≤ (95 - (j : ℝ)) / 100 := by
        have : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
        linarith
      linarith
    · -- `j = 0` or `j = 1`, where `tPrime j ≥ 1 / 2`!
      have hle : ¬ tPrime j < 1 / 2 := by
        push Not
        have h3 : (Nat.nth Nat.Prime j : ℝ) ≤ 3 := by
          interval_cases j
          · rw [nth_prime_zero]; norm_num
          · have hlt : Nat.nth Nat.Prime 1 ≤ 3 := by
              have hcnt := Nat.primeCounting'_nth_eq 1
              by_contra h; push Not at h
              have h3 : Nat.Prime 3 := by decide
              have h2 : Nat.Prime 2 := by decide
              have hle2 : 2 ≤ Nat.count Nat.Prime 4 := by decide
              have h4 : Nat.nth Nat.Prime 1 < 4 := by
                have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (by omega : 1 < Nat.count Nat.Prime 4)
                exact this
              omega
            exact_mod_cast hlt
        unfold tPrime
        have hspos : 0 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast nth_prime_pos j)
        have hs2 : Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤ 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by linarith⟩
        rw [div_le_div_iff₀ (by norm_num) hspos]; linarith
      unfold etaVal uTilde
      rw [ite_eq_right hle, ite_eq_left (by omega : j < 6)]
      have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_ge_two j
      have hs : (100 / 90 : ℝ) ≤ Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have h1 : tPrime j ≤ 90 / 100 := by
        unfold tPrime
        have hspos : 0 < Real.sqrt (Nat.nth Nat.Prime j : ℝ) := Real.sqrt_pos.mpr (by linarith)
        rw [div_le_iff₀ hspos]; linarith
      have h3 : (90 / 100 : ℝ) ≤ (95 - (j : ℝ)) / 100 := by
        have : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
        linarith
      linarith

/-! ### Prime factorization bijection `toMI : ℕ → MI` -/

noncomputable def toMI (m : ℕ) : MI :=
  m.factorization.comapDomain (Nat.nth Nat.Prime) nth_prime_injective.injOn

lemma toMI_apply (m j : ℕ) : toMI m j = m.factorization (Nat.nth Nat.Prime j) :=
  Finsupp.comapDomain_apply _ _ _ _

lemma toMI_inj {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (h : toMI m₁ = toMI m₂) :
    m₁ = m₂ := by
  apply Nat.factorization_inj hm₁.ne' hm₂.ne'
  ext p
  by_cases hp : p.Prime
  · have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p :=
      Nat.nth_count hp
    have h1 := congrArg (fun f : MI => f (Nat.count Nat.Prime p)) h
    simpa only [toMI_apply, hnth] using h1
  · rw [Nat.factorization_eq_zero_of_not_prime m₁ hp,
        Nat.factorization_eq_zero_of_not_prime m₂ hp]

lemma kern_toMI_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    kern tPrime (toMI m₁) (toMI m₂) =
      (Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  have hlhs_nn : 0 ≤ kern tPrime (toMI m₁) (toMI m₂) :=
    Finset.prod_nonneg fun j _ => pow_nonneg (tPrime_pos j).le _
  have hrhs_nn : 0 ≤ (Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by positivity
  -- Show squares are equal!
  suffices hsq : (kern tPrime (toMI m₁) (toMI m₂)) ^ 2 =
      ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))) ^ 2 by
    nlinarith
  have hm12_pos : (0 : ℝ) < (m₁ : ℝ) * (m₂ : ℝ) := by positivity
  rw [div_pow, Real.sq_sqrt hm12_pos.le]
  let S := (toMI m₁).support ∪ (toMI m₂).support
  have hprod_factor : ∀ m : ℕ, 0 < m → (toMI m).support ⊆ S →
      (m : ℝ) = ∏ j ∈ S, (Nat.nth Nat.Prime j : ℝ) ^ (toMI m j) := by
    intro m hm hsub
    have h1 : m = ∏ p ∈ m.factorization.support, p ^ (m.factorization p) := by
      rw [Nat.support_factorization]
      exact Nat.prod_primeFactors_pow_factorization hm.ne'
    have himg : (toMI m).support.image (Nat.nth Nat.Prime) = m.factorization.support := by
      ext p
      simp only [Finset.mem_image, Finsupp.mem_support_iff, toMI_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hp
        have hmem : p ∈ m.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
        exact ⟨Nat.count Nat.Prime p, by rwa [Nat.nth_count hprime], Nat.nth_count hprime⟩
    have h2 : (m : ℝ) = ∏ j ∈ (toMI m).support, (Nat.nth Nat.Prime j : ℝ) ^ (toMI m j) := by
      conv_lhs => rw [h1]
      rw [Nat.cast_prod, ← himg, Finset.prod_image (fun a _ b _ h => nth_prime_injective h)]
      refine Finset.prod_congr rfl fun j _ => by rw [Nat.cast_pow, toMI_apply]
    rw [h2]
    refine Finset.prod_subset hsub fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  have hprod_gcd :
      ((Nat.gcd m₁ m₂ : ℝ)) ^ 2 =
      ∏ j ∈ S, (Nat.nth Nat.Prime j : ℝ) ^ (2 * min (toMI m₁ j) (toMI m₂ j)) := by
    have hgpos : 0 < Nat.gcd m₁ m₂ := Nat.gcd_pos_of_pos_left m₂ hm₁
    have hgsub : (toMI (Nat.gcd m₁ m₂)).support ⊆ S := by
      intro j hj
      rw [Finsupp.mem_support_iff, toMI_apply, Nat.factorization_gcd hm₁.ne' hm₂.ne',
        Finsupp.inf_apply] at hj
      have h1 : m₁.factorization (Nat.nth Nat.Prime j) ≠ 0 := by omega
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by rw [toMI_apply]; exact h1))
    have hg := hprod_factor (Nat.gcd m₁ m₂) hgpos hgsub
    rw [hg, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm, toMI_apply, Nat.factorization_gcd hm₁.ne' hm₂.ne', Finsupp.inf_apply,
      toMI_apply, toMI_apply]
  have hm1_eq := hprod_factor m₁ hm₁ Finset.subset_union_left
  have hm2_eq := hprod_factor m₂ hm₂ Finset.subset_union_right
  have hlhs_sq :
      (kern tPrime (toMI m₁) (toMI m₂)) ^ 2 =
      ∏ j ∈ S, ((Nat.nth Nat.Prime j : ℝ) ^ Nat.dist (toMI m₁ j) (toMI m₂ j))⁻¹ := by
    unfold kern
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold tPrime
    rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _), one_div]
  rw [hlhs_sq, hprod_gcd, hm1_eq, hm2_eq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp_ne : (Nat.nth Nat.Prime j : ℝ) ≠ 0 := by exact_mod_cast (nth_prime_pos j).ne'
  set a := toMI m₁ j
  set b := toMI m₂ j
  have hdist : 2 * min a b + Nat.dist a b = a + b := by rw [Nat.dist]; omega
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero a hp_ne) (pow_ne_zero b hp_ne))]
  rw [← pow_add, ← hdist, pow_add]
  field_simp [pow_ne_zero (Nat.dist a b) hp_ne]


/-! ## Part 9: Final assembly proving `Audit.A9080.claim_2` and `Audit.A9080.claim_3` -/

/-! ### Helper: `logFactor` lower bound and `sfToMI` embedding -/

lemma logFactor_ge_one {N : ℕ}
    (h1 : 0 < Real.log (N : ℝ))
    (h2 : 0 < Real.log (Real.log (N : ℝ)))
    (h3 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ)))) :
    1 ≤ logFactor N := by
  unfold logFactor
  rw [one_le_div (Real.sqrt_pos.mpr h2)]
  apply Real.sqrt_le_sqrt
  have hexp : Real.log (Real.log (N : ℝ)) + 1 ≤ Real.log (N : ℝ) := by
    have := Real.add_one_le_exp (Real.log (Real.log (N : ℝ)))
    rwa [Real.exp_log h1] at this
  nlinarith

noncomputable def sfToMI (s : Finset ℕ) : MI :=
  ∑ j ∈ s, Finsupp.single j 1

lemma sfToMI_apply (s : Finset ℕ) (j : ℕ) :
    sfToMI s j = if j ∈ s then 1 else 0 := by
  unfold sfToMI
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hja : a = j
    · subst hja; simp [ha]
    · have hne : j ≠ a := fun h => hja h.symm
      simp [hja, hne]

lemma sfToMI_support (s : Finset ℕ) : (sfToMI s).support = s := by
  ext j
  simp only [Finsupp.mem_support_iff, sfToMI_apply]
  split_ifs with h <;> simp [h]

lemma sfToMI_injective : Function.Injective sfToMI := by
  intro s₁ s₂ h
  have := congrArg Finsupp.support h
  rwa [sfToMI_support, sfToMI_support] at this

lemma kern_sfToMI (t : ℕ → ℝ) (s₁ s₂ : Finset ℕ) :
    kern t (sfToMI s₁) (sfToMI s₂) = sfKern t s₁ s₂ := by
  have hsub : (sfToMI s₁).support ∪ (sfToMI s₂).support ⊆ s₁ ∪ s₂ := by
    rw [sfToMI_support, sfToMI_support]
  rw [kern_eq_prod_of_subset t (sfToMI s₁) (sfToMI s₂) hsub]
  unfold sfKern
  have hsd : symmDiff s₁ s₂ ⊆ s₁ ∪ s₂ := by
    intro j hj
    rw [Finset.mem_symmDiff] at hj
    rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ h2
  symm
  rw [← Finset.prod_subset hsd]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [sfToMI_apply, sfToMI_apply]
    rw [Finset.mem_symmDiff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · simp [h1, h2, Nat.dist]
    · simp [h1, h2, Nat.dist]
  · intro j hj hnsd
    rw [sfToMI_apply, sfToMI_apply]
    rw [Finset.mem_symmDiff] at hnsd
    rw [Finset.mem_union] at hj
    have h12 : j ∈ s₁ ∧ j ∈ s₂ := by tauto
    simp [h12.1, h12.2]

/-! ### Step 1: Bondarenko-Seip square-free bound for `uTilde` -/

lemma sum_uTilde_range_le {C_p : ℝ}
    (hsum : ∀ T : ℕ, 4 ≤ T →
      ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
        C_p * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)))
    {T : ℕ} (hT : 4 ≤ T) :
    ∑ j ∈ Finset.range (T + 1), uTilde j ≤
      6 + 2 * C_p * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by
  have hpt : ∀ j ∈ Finset.range (T + 1),
      uTilde j ≤ (if j < 6 then (1 : ℝ) else 0) +
        2 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by
    intro j _
    by_cases hj : j < 6
    · have hlt : uTilde j < 1 := uTilde_lt_one j
      rw [ite_eq_left hj]
      have : 0 ≤ 2 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by positivity
      linarith
    · unfold uTilde
      rw [ite_eq_right hj, ite_eq_right hj]
      ring_nf; exact le_rfl
  calc
    ∑ j ∈ Finset.range (T + 1), uTilde j
      ≤ ∑ j ∈ Finset.range (T + 1),
          ((if j < 6 then (1 : ℝ) else 0) +
            2 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ))) := Finset.sum_le_sum hpt
    _ = (∑ j ∈ Finset.range (T + 1), if j < 6 then (1 : ℝ) else 0) +
          2 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 6 + 2 * (C_p * Real.sqrt ((T : ℝ) / Real.log (T : ℝ))) := by
        have h6 : (∑ j ∈ Finset.range (T + 1), if j < 6 then (1 : ℝ) else 0) ≤ 6 := by
          rw [Finset.sum_boole]
          have hsub : (Finset.range (T + 1)).filter (· < 6) ⊆ Finset.range 6 := by
            intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          have hcard : ((Finset.range (T + 1)).filter (· < 6)).card ≤ 6 := by
            simpa using Finset.card_le_card hsub
          exact_mod_cast hcard
        have h2 := hsum T hT
        nlinarith
    _ = 6 + 2 * C_p * Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) := by ring

lemma sf_bs_bound :
    ∃ C_sf K_sf : ℝ, 1 ≤ C_sf ∧ 0 < K_sf ∧
      ∀ B : Finset (Finset ℕ),
        sfS uTilde B ≤ (B.card : ℝ) * (C_sf * Real.exp (K_sf * logFactor (max 16 B.card))) := by
  obtain ⟨J₀, hJ0_4, hprime_ge⟩ := eventually_nth_prime_ge
  obtain ⟨C_p, hCp_pos, hsum_p⟩ := sum_inv_sqrt_nth_prime_le
  let N₀ : ℕ := max (max 16 (Nat.ceil (Real.exp (Real.exp (Real.exp 2))))) (2 ^ (max J₀ 10))
  let K_sf : ℝ := 76 + 6 * C_p * Real.sqrt 6
  let C_sf : ℝ := max 1 (N₀ : ℝ)
  refine ⟨C_sf, K_sf, le_max_left _ _, by positivity, ?_⟩
  intro B
  set N := B.card
  by_cases hN : N < N₀
  · -- Small `N < N₀`: trivial `sfS ≤ N * N ≤ N * C_sf * exp (...)`
    have htriv : sfS uTilde B ≤ (N : ℝ) * (N : ℝ) := by
      unfold sfS
      calc
        ∑ s₁ ∈ B, ∑ s₂ ∈ B, sfKern uTilde s₁ s₂
          ≤ ∑ _s₁ ∈ B, ∑ _s₂ ∈ B, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_
            unfold sfKern
            exact (prod_le_prod_nonneg (fun j _ => (uTilde_pos j).le)
              (fun j _ => (uTilde_lt_one j).le)).trans (by simp)
        _ = (N : ℝ) * (N : ℝ) := by simp [N]
    have hNC : (N : ℝ) ≤ C_sf :=
      le_trans (by exact_mod_cast hN.le) (le_max_right 1 (N₀ : ℝ))
    have hexp1 : 1 ≤ Real.exp (K_sf * logFactor (max 16 N)) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg (by positivity) (logFactor_nonneg _)
    calc
      sfS uTilde B ≤ (N : ℝ) * (N : ℝ) := htriv
      _ ≤ (N : ℝ) * C_sf := mul_le_mul_of_nonneg_left hNC (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (C_sf * Real.exp (K_sf * logFactor (max 16 N))) := by
        have hCnn : 0 ≤ C_sf := le_trans (by norm_num) (le_max_left 1 (N₀ : ℝ))
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hCnn hexp1) (Nat.cast_nonneg N)
  · -- Large `N ≥ N₀`
    push Not at hN
    have hN16 : 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hmax16 : max 16 N = N := max_eq_right hN16
    rw [hmax16]
    have hNpos : 1 ≤ N := by omega
    have hN4 : 4 ≤ N := by omega
    have hNexp : Real.exp (Real.exp (Real.exp 2)) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp (Real.exp 2))) ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
      have hadd : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog1 : Real.exp (Real.exp 2) ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N))).mpr hNexp
    have hlog1_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlog1
    have hlog2 : Real.exp 2 ≤ Real.log (Real.log (N : ℝ)) :=
      (Real.le_log_iff_exp_le hlog1_pos).mpr hlog1
    have hlog2_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlog2
    have hlog3 : (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
      (Real.le_log_iff_exp_le hlog2_pos).mpr hlog2
    have hlog3_pos : 0 < Real.log (Real.log (Real.log (N : ℝ))) := by linarith
    have hlog1_ge4 : 4 ≤ Real.log (N : ℝ) := by
      have : Real.exp 2 + 1 ≤ Real.exp (Real.exp 2) := Real.add_one_le_exp (Real.exp 2)
      linarith
    have hlog2_ge4 : 4 ≤ Real.log (Real.log (N : ℝ)) := le_trans hexp2_ge4 hlog2
    have hLF_ge1 : 1 ≤ logFactor N := logFactor_ge_one hlog1_pos hlog2_pos (by linarith)
    have hLF_pos : 0 < logFactor N := by linarith
    -- Pass to extremal complete set `B₀` of size `N`
    obtain ⟨B₀, hB0_card, hB0_div, hB0_max⟩ :=
      sf_exists_extremal uTilde_pos uTilde_lt_one uTilde_strictAnti N hNpos
    have hB0_comp : sfComplete B₀ :=
      sf_extremal_complete uTilde_pos uTilde_lt_one uTilde_strictAnti hB0_div
        (fun B' hB' => hB0_max B' (hB'.trans hB0_card))
    have hB_le_B0 : sfS uTilde B ≤ sfS uTilde B₀ := hB0_max B rfl
    -- Parameters `L_nat`, `T₀`, `α`, `w`
    let L_nat : ℕ := Nat.log 2 N + 1
    let T₀ : ℕ := 2 * L_nat
    have hlog2N_ge : max J₀ 10 ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (le_max_right _ _) hN)
    have hT0_J0 : J₀ ≤ T₀ := by omega
    have hT0_6 : 6 ≤ T₀ := by omega
    have hT0_4 : 4 ≤ T₀ := by omega
    -- Bounds `2 * log N < T₀ ≤ 6 * log N`
    have hL_gt_log : Real.log (N : ℝ) < (L_nat : ℝ) := by
      have hpow : (N : ℝ) < (2 : ℝ) ^ L_nat := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hLpos : (0 : ℝ) < (L_nat : ℝ) := by positivity
      nlinarith
    have hT0_gt : 2 * Real.log (N : ℝ) < (T₀ : ℝ) := by
      have : (T₀ : ℝ) = 2 * (L_nat : ℝ) := by push_cast [T₀]; ring
      linarith
    have hT0_le : (T₀ : ℝ) ≤ 6 * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hgt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnat_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
      have hT0_cast : (T₀ : ℝ) = 2 * ((Nat.log 2 N : ℝ) + 1) := by push_cast [T₀, L_nat]; ring
      linarith
    have hT0_pos : (0 : ℝ) < (T₀ : ℝ) := by positivity
    have hlogT0_gt : Real.log (Real.log (N : ℝ)) + 1 / 2 < Real.log (T₀ : ℝ) := by
      have h1 : Real.log (2 * Real.log (N : ℝ)) < Real.log (T₀ : ℝ) :=
        Real.log_lt_log (by positivity) hT0_gt
      rw [Real.log_mul (by norm_num) hlog1_pos.ne'] at h1
      linarith [Real.log_two_gt_d9]
    have hlogT0_pos : 0 < Real.log (T₀ : ℝ) := by linarith
    have hlogT0_le : Real.log (T₀ : ℝ) ≤ 3 * Real.log (Real.log (N : ℝ)) := by
      have h1 : Real.log (T₀ : ℝ) ≤ Real.log (6 * Real.log (N : ℝ)) :=
        Real.log_le_log hT0_pos hT0_le
      rw [Real.log_mul (by norm_num) hlog1_pos.ne'] at h1
      have hlog6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    -- Small-index sum bound `∑_{j ≤ T₀} uTilde j ≤ (6 + 2 C_p √6) logFactor N`
    have hhead_sum :
        ∑ j ∈ Finset.range (T₀ + 1), uTilde j ≤ (6 + 2 * C_p * Real.sqrt 6) * logFactor N := by
      have h1 := sum_uTilde_range_le hsum_p hT0_4
      have hsqrt_le : Real.sqrt ((T₀ : ℝ) / Real.log (T₀ : ℝ)) ≤ Real.sqrt 6 * logFactor N := by
        unfold logFactor
        rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt
        rw [div_le_iff₀ hlogT0_pos]
        have hstep1 : (T₀ : ℝ) ≤ 6 * Real.log (N : ℝ) := hT0_le
        have hstep2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (T₀ : ℝ) := by linarith
        have hstep3 : 6 * Real.log (N : ℝ) ≤ 6 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
          nlinarith
        have hstep4 :
            6 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
              Real.log (Real.log (N : ℝ)) =
            6 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
          field_simp [hlog2_pos.ne']
        have hstep5 :
            6 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
              Real.log (Real.log (N : ℝ)) ≤
            6 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
              Real.log (T₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
        linarith
      nlinarith
    -- Define `α` and weights `w`
    let α : ℝ := Real.sqrt (Real.log (Real.log (Real.log (N : ℝ))) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_mul_log : α * Real.log (N : ℝ) = logFactor N := by
      have hsq : (α * Real.log (N : ℝ)) ^ 2 = (logFactor N) ^ 2 := by
        unfold logFactor
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt hlog2_pos.le]
        field_simp [hlog1_pos.ne', hlog2_pos.ne']
      have hlhs_nn : 0 ≤ α * Real.log (N : ℝ) := by positivity
      nlinarith
    have hratio_div_α :
        (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) / α = logFactor N := by
      have hsq :
          ((Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) / α) ^ 2 =
            (logFactor N) ^ 2 := by
        unfold logFactor
        rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt hlog2_pos.le]
        field_simp [hlog1_pos.ne', hlog2_pos.ne', hlog3_pos.ne']
      have hlhs_nn : 0 ≤ (Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) / α := by
        positivity
      nlinarith
    let w : ℕ → ℝ := fun j =>
      if j ≤ T₀ then uTilde j else α * (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ)))
    have hw_pos : ∀ j, 0 < w j := by
      intro j
      unfold w
      split_ifs with hj
      · exact uTilde_pos j
      · have hgt : (T₀ : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : T₀ < j)
        have hlj : Real.log (T₀ : ℝ) < Real.log (j : ℝ) := Real.log_lt_log hT0_pos hgt
        have hdiff : 0 < Real.log (j : ℝ) - Real.log (Real.log (N : ℝ)) := by linarith
        exact mul_pos hα_pos hdiff
    -- Bound `A₁` for every `β ∈ (B₀ ×ˢ B₀).image (fun p => p.1 ∪ p.2)`
    let A₁ : ℝ := 2 * ((6 + 2 * C_p * Real.sqrt 6 + 5) * logFactor N)
    have hA1_single : ∀ s ∈ B₀, ∑ j ∈ s, w j ≤ (6 + 2 * C_p * Real.sqrt 6 + 5) * logFactor N := by
      intro s hs
      have hsplit : ∑ j ∈ s, w j =
          (∑ j ∈ s.filter (· ≤ T₀), w j) + (∑ j ∈ s.filter (fun j => ¬ j ≤ T₀), w j) :=
        (Finset.sum_filter_add_sum_filter_not s (· ≤ T₀) w).symm
      rw [hsplit]
      have hpart1 : ∑ j ∈ s.filter (· ≤ T₀), w j ≤ (6 + 2 * C_p * Real.sqrt 6) * logFactor N := by
        calc
          ∑ j ∈ s.filter (· ≤ T₀), w j
            = ∑ j ∈ s.filter (· ≤ T₀), uTilde j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              unfold w; rw [ite_eq_left (Finset.mem_filter.mp hj).2]
          _ ≤ ∑ j ∈ Finset.range (T₀ + 1), uTilde j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (uTilde_pos j).le)
              intro j hj
              exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
          _ ≤ (6 + 2 * C_p * Real.sqrt 6) * logFactor N := hhead_sum
      have hpart2 : ∑ j ∈ s.filter (fun j => ¬ j ≤ T₀), w j ≤ 5 * logFactor N := by
        have hlem3 := sf_complete_log_sum hB0_comp hB0_card hN4 hs
        dsimp only at hlem3
        calc
          ∑ j ∈ s.filter (fun j => ¬ j ≤ T₀), w j
            = α * ∑ j ∈ s.filter (fun j => ¬ j ≤ T₀),
                (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              unfold w; rw [ite_eq_right (Finset.mem_filter.mp hj).2]
          _ ≤ α * ∑ j ∈ s.filter (T₀ ≤ ·),
                (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro j hj
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, by omega⟩
              · intro j hj _
                have hge : (T₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
                have hlj : Real.log (T₀ : ℝ) ≤ Real.log (j : ℝ) := Real.log_le_log hT0_pos hge
                linarith
          _ ≤ α * (5 * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlem3 hα_pos.le
          _ = 5 * (α * Real.log (N : ℝ)) := by ring
          _ = 5 * logFactor N := by rw [hα_mul_log]
      linarith
    have hA1 : ∀ β ∈ (B₀ ×ˢ B₀).image (fun p => p.1 ∪ p.2), ∑ j ∈ β, w j ≤ A₁ := by
      intro β hβ
      obtain ⟨⟨s₁, s₂⟩, hp, rfl⟩ := Finset.mem_image.mp hβ
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hp
      have hunion : ∑ j ∈ s₁ ∪ s₂, w j ≤ (∑ j ∈ s₁, w j) + (∑ j ∈ s₂, w j) := by
        have := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
        have hinter_nn : 0 ≤ ∑ j ∈ s₁ ∩ s₂, w j := Finset.sum_nonneg fun j _ => (hw_pos j).le
        linarith
      have h1 := hA1_single s₁ hs1
      have h2 := hA1_single s₂ hs2
      dsimp only [A₁]; linarith
    -- Bound `A₂` for `∑ j ∈ B₀.biUnion id, (uTilde j) ^ 2 / w j`
    let A₂ : ℝ := (6 + 2 * C_p * Real.sqrt 6 + 48) * logFactor N
    have hA2 : ∑ j ∈ B₀.biUnion id, (uTilde j) ^ 2 / w j ≤ A₂ := by
      set U := B₀.biUnion id
      have hsplit : ∑ j ∈ U, (uTilde j) ^ 2 / w j =
          (∑ j ∈ U.filter (· ≤ T₀), (uTilde j) ^ 2 / w j) +
          (∑ j ∈ U.filter (fun j => ¬ j ≤ T₀), (uTilde j) ^ 2 / w j) :=
        (Finset.sum_filter_add_sum_filter_not U (· ≤ T₀) _).symm
      rw [hsplit]
      have hpart1 : ∑ j ∈ U.filter (· ≤ T₀), (uTilde j) ^ 2 / w j ≤
          (6 + 2 * C_p * Real.sqrt 6) * logFactor N := by
        calc
          ∑ j ∈ U.filter (· ≤ T₀), (uTilde j) ^ 2 / w j
            = ∑ j ∈ U.filter (· ≤ T₀), uTilde j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              unfold w; rw [ite_eq_left (Finset.mem_filter.mp hj).2]
              have hne := (uTilde_pos j).ne'
              field_simp [hne]
          _ ≤ ∑ j ∈ Finset.range (T₀ + 1), uTilde j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (uTilde_pos j).le)
              intro j hj
              exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
          _ ≤ (6 + 2 * C_p * Real.sqrt 6) * logFactor N := hhead_sum
      let K_sup : ℕ := U.sup id
      have hpart2 : ∑ j ∈ U.filter (fun j => ¬ j ≤ T₀), (uTilde j) ^ 2 / w j ≤
          48 * logFactor N := by
        have hsub : U.filter (fun j => ¬ j ≤ T₀) ⊆ Finset.Icc (T₀ + 1) K_sup := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_Icc]
          exact ⟨by omega, Finset.le_sup (f := id) hj.1⟩
        have hterm : ∀ j ∈ Finset.Icc (T₀ + 1) K_sup,
            (uTilde j) ^ 2 / w j ≤
              (12 / α) * ((1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) *
                (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))))) := by
          intro j hj
          have hj_gt : T₀ < j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hj6 : ¬ j < 6 := by omega
          have hjJ0 : J₀ ≤ j := by omega
          have hu_sq : (uTilde j) ^ 2 = 4 / (Nat.nth Nat.Prime j : ℝ) := by
            unfold uTilde; rw [ite_eq_right hj6, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            norm_num
          have hw_eq : w j = α * (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))) := by
            unfold w; rw [ite_eq_right (by omega : ¬ j ≤ T₀)]
          have hp_ge := hprime_ge j hjJ0
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hlj_gt : Real.log (T₀ : ℝ) < Real.log (j : ℝ) :=
            Real.log_lt_log hT0_pos (by exact_mod_cast hj_gt)
          have hlj_pos : 0 < Real.log (j : ℝ) := by linarith
          have hdiff_pos : 0 < Real.log (j : ℝ) - Real.log (Real.log (N : ℝ)) := by linarith
          have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast nth_prime_pos j
          rw [hu_sq, hw_eq]
          have h1 : 4 / (Nat.nth Nat.Prime j : ℝ) ≤ 12 / ((j : ℝ) * Real.log (j : ℝ)) := by
            rw [div_le_div_iff₀ hp_pos (by positivity)]
            linarith
          calc
            4 / (Nat.nth Nat.Prime j : ℝ) / (α * (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))))
              ≤ (12 / ((j : ℝ) * Real.log (j : ℝ))) /
                  (α * (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ)))) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = (12 / α) * ((1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) *
                  (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))))) := by
                field_simp [hα_pos.ne', hj_pos.ne', hlj_pos.ne', hdiff_pos.ne']
        have htail_le := sum_tail_log_le (Real.log (Real.log (N : ℝ))) hlog2_pos T₀ K_sup (by
          rw [Real.exp_log hlog1_pos]; linarith)
        have hlog_ratio :
            Real.log (Real.log (T₀ : ℝ) / (Real.log (T₀ : ℝ) - Real.log (Real.log (N : ℝ)))) ≤
              4 * Real.log (Real.log (Real.log (N : ℝ))) := by
          have hden : (1 / 2 : ℝ) < Real.log (T₀ : ℝ) - Real.log (Real.log (N : ℝ)) := by linarith
          have hquot :
              Real.log (T₀ : ℝ) / (Real.log (T₀ : ℝ) - Real.log (Real.log (N : ℝ))) ≤
                6 * Real.log (Real.log (N : ℝ)) := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have h1 :
              Real.log (Real.log (T₀ : ℝ) / (Real.log (T₀ : ℝ) - Real.log (Real.log (N : ℝ)))) ≤
                Real.log (6 * Real.log (Real.log (N : ℝ))) :=
            Real.log_le_log (by positivity) hquot
          rw [Real.log_mul (by norm_num) hlog2_pos.ne'] at h1
          have hlog6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
          linarith
        calc
          ∑ j ∈ U.filter (fun j => ¬ j ≤ T₀), (uTilde j) ^ 2 / w j
            ≤ ∑ j ∈ Finset.Icc (T₀ + 1) K_sup, (uTilde j) ^ 2 / w j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
                div_nonneg (sq_nonneg _) (hw_pos j).le
          _ ≤ ∑ j ∈ Finset.Icc (T₀ + 1) K_sup,
                (12 / α) * ((1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) *
                  (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ))))) :=
              Finset.sum_le_sum hterm
          _ = (12 / α) * ∑ j ∈ Finset.Icc (T₀ + 1) K_sup,
                (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ) *
                  (Real.log (j : ℝ) - Real.log (Real.log (N : ℝ)))) := by
              rw [← Finset.mul_sum]
          _ ≤ (12 / α) * ((1 / Real.log (Real.log (N : ℝ))) *
                Real.log (Real.log (T₀ : ℝ) / (Real.log (T₀ : ℝ) - Real.log (Real.log (N : ℝ))))) :=
              mul_le_mul_of_nonneg_left htail_le (by positivity)
          _ ≤ (12 / α) * ((1 / Real.log (Real.log (N : ℝ))) *
                (4 * Real.log (Real.log (Real.log (N : ℝ))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_ratio (by positivity)) (by positivity)
          _ = 48 * ((Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) / α) := by
              ring
          _ = 48 * logFactor N := by rw [hratio_div_α]
      dsimp only [A₂]; linarith
    -- Combine via `sf_cs_euler_bound`
    have hcs := sf_cs_euler_bound (fun j => (uTilde_pos j).le) hw_pos B₀ A₁ A₂ hA1 hA2
    have hA12 : A₁ + A₂ = K_sf * logFactor N := by
      dsimp only [A₁, A₂, K_sf]; ring
    rw [hB0_card, hA12] at hcs
    have hC1 : 1 ≤ C_sf := le_max_left _ _
    calc
      sfS uTilde B ≤ sfS uTilde B₀ := hB_le_B0
      _ ≤ (N : ℝ) * Real.exp (K_sf * logFactor N) := hcs
      _ ≤ (N : ℝ) * (C_sf * Real.exp (K_sf * logFactor N)) := by
        have hexp_pos : 0 ≤ Real.exp (K_sf * logFactor N) := (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hexp_pos hC1) (Nat.cast_nonneg N)

/-! ### Step 2: Spectral norm bound for square-free kernel `sfKern uTilde` -/

lemma sf_spectral_bound :
    ∃ C_sf K_sf : ℝ, 1 ≤ C_sf ∧ 0 < K_sf ∧
      ∀ (S : Finset (Finset ℕ)) (c : Finset ℕ → ℝ),
        ∑ s₁ ∈ S, ∑ s₂ ∈ S, c s₁ * c s₂ * sfKern uTilde s₁ s₂ ≤
          5 * ((Nat.clog 2 S.card : ℝ) + 2) *
            (C_sf * Real.exp (K_sf * logFactor (max 16 S.card))) *
            (∑ s ∈ S, (c s) ^ 2) := by
  obtain ⟨C_sf, K_sf, hCsf1, hKsf_pos, hsf⟩ := sf_bs_bound
  refine ⟨C_sf, K_sf, hCsf1, hKsf_pos, ?_⟩
  intro S c
  set D : ℝ := ∑ s ∈ S, (c s) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun s _ => sq_nonneg (c s)
  by_cases hD0 : D = 0
  · have hc0 : ∀ s ∈ S, c s = 0 := by
      intro s hs
      have hsq0 : (c s) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => sq_nonneg (c s'))).mp hD0 s hs
      exact sq_eq_zero_iff.mp hsq0
    have hlhs : ∑ s₁ ∈ S, ∑ s₂ ∈ S, c s₁ * c s₂ * sfKern uTilde s₁ s₂ = 0 := by
      refine Finset.sum_eq_zero fun s₁ hs1 => Finset.sum_eq_zero fun s₂ _ => ?_
      rw [hc0 s₁ hs1, zero_mul, zero_mul]
    rw [hlhs, hD0, mul_zero]
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
  let b : Finset ℕ → ℝ := fun s => c s / Real.sqrt D
  have hb_sum : ∑ s ∈ S, (b s) ^ 2 ≤ 1 := by
    have heq : ∑ s ∈ S, (b s) ^ 2 = 1 := by
      calc
        ∑ s ∈ S, (c s / Real.sqrt D) ^ 2
          = ∑ s ∈ S, (c s) ^ 2 / D := by
            refine Finset.sum_congr rfl fun s _ => by rw [div_pow, Real.sq_sqrt hD_nn]
        _ = (∑ s ∈ S, (c s) ^ 2) / D := (Finset.sum_div S _ D).symm
        _ = 1 := div_self hD_pos.ne'
    exact heq.le
  let B_bound : ℝ := C_sf * Real.exp (K_sf * logFactor (max 16 S.card))
  have hB1 : 1 ≤ B_bound := by
    have hexp1 : 1 ≤ Real.exp (K_sf * logFactor (max 16 S.card)) :=
      Real.one_le_exp (mul_nonneg hKsf_pos.le (logFactor_nonneg _))
    nlinarith
  have hΓ : ∀ A ⊆ S, ∑ s₁ ∈ A, ∑ s₂ ∈ A, kern uTilde (sfToMI s₁) (sfToMI s₂) ≤
      (A.card : ℝ) * B_bound := by
    intro A hAS
    have hkeq : ∑ s₁ ∈ A, ∑ s₂ ∈ A, kern uTilde (sfToMI s₁) (sfToMI s₂) = sfS uTilde A := by
      unfold sfS
      refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
        kern_sfToMI uTilde s₁ s₂
    rw [hkeq]
    have h1 := hsf A
    have hA_le_S : max 16 A.card ≤ max 16 S.card := max_le_max_left 16 (Finset.card_le_card hAS)
    have ⟨hl1, hl2, hl3⟩ := log_pos_of_sixteen_le (le_max_left 16 A.card)
    have hLF_le : logFactor (max 16 A.card) ≤ logFactor (max 16 S.card) :=
      logFactor_mono hl1 hl2 hl3 hA_le_S
    have hexp_le : Real.exp (K_sf * logFactor (max 16 A.card)) ≤
        Real.exp (K_sf * logFactor (max 16 S.card)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLF_le hKsf_pos.le)
    have hB_le : C_sf * Real.exp (K_sf * logFactor (max 16 A.card)) ≤ B_bound :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))
  have hdy := spectral_le_dyadic (fun j => (uTilde_pos j).le) (fun j => (uTilde_lt_one j).le)
    S sfToMI b B_bound hB1 hb_sum hΓ
  have hlhs_eq :
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, c s₁ * c s₂ * sfKern uTilde s₁ s₂ =
        (∑ s₁ ∈ S, ∑ s₂ ∈ S, b s₁ * b s₂ * kern uTilde (sfToMI s₁) (sfToMI s₂)) * D := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [kern_sfToMI]
    dsimp only [b]
    have hne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hne]
    rw [Real.sq_sqrt hD_nn]
  rw [hlhs_eq]
  exact mul_le_mul_of_nonneg_right hdy hD_nn

/-! ### Step 3: Coordinatewise chain compression `compressJ_sumMI_le` and `mi_compress_all` -/

lemma compressJ_sumMI_le {t : ℕ → ℝ} (ht0 : ∀ k, 0 < t k) (ht1 : ∀ k, t k < 1)
    (j : ℕ) (B : Finset MI) :
    sumMI t B ≤
      (if t j < 1 / 2 then (1 : ℝ) else 2) *
      sumMI (Function.update t j (etaVal (t j))) (compressJ j B) := by
  set M := B.image (Finsupp.erase j)
  let F : MI → Finset MI := fun μ => B.filter fun α => α.erase j = μ
  let G : MI → Finset MI := fun μ =>
    (Finset.range (chainOf j B μ).card).image fun k => μ + Finsupp.single j k
  have hdisjF : (M : Set MI).PairwiseDisjoint F := by
    intro μ₁ _ μ₂ _ hne
    change Disjoint (F μ₁) (F μ₂)
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hB_eq : B = M.biUnion F := by
    ext α
    simp only [Finset.mem_biUnion, M, F, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hα; exact ⟨α.erase j, ⟨α, hα, rfl⟩, hα, rfl⟩
    · rintro ⟨_, _, hα, _⟩; exact hα
  have hdisjG : (M : Set MI).PairwiseDisjoint G := by
    intro μ₁ h₁ μ₂ h₂ hne
    change Disjoint (G μ₁) (G μ₂)
    rw [Finset.disjoint_left]
    intro α ha1 ha2
    obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨β₂, _, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp ha2
    have h1 := congrArg (Finsupp.erase j) heq
    rw [mi_erase_of_add_single j (β₁.erase j) Finsupp.erase_same k₁,
        mi_erase_of_add_single j (β₂.erase j) Finsupp.erase_same k₂] at h1
    exact hne h1.symm
  have hC_eq : compressJ j B = M.biUnion G := rfl
  let t' : ℕ → ℝ := Function.update t j (etaVal (t j))
  have hlhs_decomp :
      sumMI t B = ∑ μ₁ ∈ M, ∑ μ₂ ∈ M, ∑ α ∈ F μ₁, ∑ β ∈ F μ₂, kern t α β := by
    unfold sumMI
    conv_lhs => arg 1; rw [hB_eq]
    rw [Finset.sum_biUnion hdisjF]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    have hinner : ∑ α ∈ F μ₁, ∑ β ∈ B, kern t α β =
        ∑ α ∈ F μ₁, ∑ μ₂ ∈ M, ∑ β ∈ F μ₂, kern t α β := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hB_eq, Finset.sum_biUnion hdisjF]
    rw [hinner, Finset.sum_comm]
  have hrhs_decomp :
      sumMI t' (compressJ j B) = ∑ μ₁ ∈ M, ∑ μ₂ ∈ M, ∑ α ∈ G μ₁, ∑ β ∈ G μ₂, kern t' α β := by
    unfold sumMI
    conv_lhs => arg 1; rw [hC_eq]
    rw [Finset.sum_biUnion hdisjG]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    have hinner : ∑ α ∈ G μ₁, ∑ β ∈ compressJ j B, kern t' α β =
        ∑ α ∈ G μ₁, ∑ μ₂ ∈ M, ∑ β ∈ G μ₂, kern t' α β := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hC_eq, Finset.sum_biUnion hdisjG]
    rw [hinner, Finset.sum_comm]
  rw [hlhs_decomp, hrhs_decomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ₁ hμ1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ₂ hμ2 => ?_
  obtain ⟨γ₁, _, rfl⟩ := Finset.mem_image.mp hμ1
  obtain ⟨γ₂, _, rfl⟩ := Finset.mem_image.mp hμ2
  set μ₁ := γ₁.erase j
  set μ₂ := γ₂.erase j
  have hμ1j : μ₁ j = 0 := Finsupp.erase_same
  have hμ2j : μ₂ j = 0 := Finsupp.erase_same
  -- Reindex `F μ₁` by `Fin r` via `orderEmbOfFin` of `chainOf j B μ₁`
  set r := (chainOf j B μ₁).card
  set s := (chainOf j B μ₂).card
  let x : Fin r → ℕ := (chainOf j B μ₁).orderEmbOfFin rfl
  let y : Fin s → ℕ := (chainOf j B μ₂).orderEmbOfFin rfl
  have hx_strict : StrictMono x := (chainOf j B μ₁).orderEmbOfFin rfl |>.strictMono
  have hy_strict : StrictMono y := (chainOf j B μ₂).orderEmbOfFin rfl |>.strictMono
  have hF_sum : ∀ (μ : MI) (m : ℕ) (hm : (chainOf j B μ).card = m) (f : MI → ℝ),
      ∑ α ∈ F μ, f α =
        ∑ u : Fin m, f (μ + Finsupp.single j ((chainOf j B μ).orderEmbOfFin hm u)) := by
    intro μ m hm f
    have hbij :
        Finset.univ.image (fun u : Fin m => μ + Finsupp.single j ((chainOf j B μ).orderEmbOfFin hm u)) = F μ := by
      ext α
      simp only [Finset.mem_image, Finset.mem_univ, true_and, F, Finset.mem_filter]
      constructor
      · rintro ⟨u, rfl⟩
        have hmem : (chainOf j B μ).orderEmbOfFin hm u ∈ chainOf j B μ :=
          Finset.orderEmbOfFin_mem _ hm u
        obtain ⟨α₀, hα0F, hα0j⟩ := Finset.mem_image.mp hmem
        obtain ⟨hα0B, hα0e⟩ := Finset.mem_filter.mp hα0F
        have heq : μ + Finsupp.single j (α₀ j) = α₀ := by
          rw [← hα0e]; exact mi_erase_add_single j α₀
        rw [← hα0j, heq]
        exact ⟨hα0B, hα0e⟩
      · rintro ⟨hαB, hαe⟩
        have hmem : α j ∈ chainOf j B μ :=
          Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hαB, hαe⟩, rfl⟩
        have hmem_range : α j ∈ Set.range ((chainOf j B μ).orderEmbOfFin hm) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨u, hu⟩ := hmem_range
        refine ⟨u, ?_⟩
        rw [hu, ← hαe]
        exact mi_erase_add_single j α
    rw [← hbij, Finset.sum_image]
    intro u₁ _ u₂ _ heq
    have hval := congrArg (fun g : MI => g j) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hval
    exact ((chainOf j B μ).orderEmbOfFin hm).injective (Nat.add_left_cancel hval)
  have hG_sum : ∀ (μ : MI) (hμj : μ j = 0) (f : MI → ℝ),
      ∑ α ∈ G μ, f α = ∑ u : Fin (chainOf j B μ).card, f (μ + Finsupp.single j u.val) := by
    intro μ hμj f
    unfold G
    rw [Finset.sum_image]
    · rw [Finset.sum_range]
    · intro k₁ _ k₂ _ heq
      have hval := congrArg (fun g : MI => g j) heq
      simpa [hμj] using hval
  have hblock_lhs :
      ∑ α ∈ F μ₁, ∑ β ∈ F μ₂, kern t α β =
        kern t μ₁ μ₂ * ∑ u : Fin r, ∑ v : Fin s, (t j) ^ Nat.dist (x u) (y v) := by
    rw [hF_sum μ₁ r rfl]
    simp_rw [hF_sum μ₂ s rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [kern_split_coord t j,
      mi_erase_of_add_single j μ₁ hμ1j (x u),
      mi_erase_of_add_single j μ₂ hμ2j (y v)]
    simp only [Finsupp.add_apply, hμ1j, hμ2j, zero_add, Finsupp.single_eq_same]
    rfl
  have hkern_t' : kern t' μ₁ μ₂ = kern t μ₁ μ₂ := by
    unfold kern
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := by
      intro heq; subst heq
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact (Finsupp.mem_support_iff.mp h1) hμ1j
      · exact (Finsupp.mem_support_iff.mp h2) hμ2j
    dsimp only [t']
    rw [Function.update_of_ne hkj]
  have hblock_rhs :
      ∑ α ∈ G μ₁, ∑ β ∈ G μ₂, kern t' α β =
        kern t μ₁ μ₂ * ∑ u : Fin r, ∑ v : Fin s, (etaVal (t j)) ^ Nat.dist u.val v.val := by
    rw [hG_sum μ₁ hμ1j]
    simp_rw [hG_sum μ₂ hμ2j]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [kern_split_coord t' j,
      mi_erase_of_add_single j μ₁ hμ1j u.val,
      mi_erase_of_add_single j μ₂ hμ2j v.val, hkern_t']
    simp only [t', Function.update_self, Finsupp.add_apply, hμ1j, hμ2j, zero_add,
      Finsupp.single_eq_same]
  rw [hblock_lhs, hblock_rhs]
  have h1d := chain_1d_eta (ht0 j) (ht1 j) x y hx_strict hy_strict
  have hk_nn : 0 ≤ kern t μ₁ μ₂ := kern_nonneg (fun k => (ht0 k).le) μ₁ μ₂
  calc
    kern t μ₁ μ₂ * ∑ u : Fin r, ∑ v : Fin s, (t j) ^ Nat.dist (x u) (y v)
      ≤ kern t μ₁ μ₂ * ((if t j < 1 / 2 then (1 : ℝ) else 2) *
          ∑ u : Fin r, ∑ v : Fin s, (etaVal (t j)) ^ Nat.dist u.val v.val) :=
        mul_le_mul_of_nonneg_left h1d hk_nn
    _ = (if t j < 1 / 2 then (1 : ℝ) else 2) *
          (kern t μ₁ μ₂ * ∑ u : Fin r, ∑ v : Fin s, (etaVal (t j)) ^ Nat.dist u.val v.val) := by
        ring

lemma mi_compress_all (B : Finset MI) :
    ∃ B' : Finset MI, B'.card = B.card ∧ miDivClosed B' ∧
      sumMI tPrime B ≤ 4 * sumMI uTilde B' := by
  let tOf : Finset ℕ → ℕ → ℝ := fun S k => if k ∈ S then tPrime k else etaVal (tPrime k)
  have htOf_pos : ∀ S k, 0 < tOf S k := by
    intro S k; dsimp only [tOf]
    split_ifs
    · exact tPrime_pos k
    · unfold etaVal; split_ifs <;> linarith [tPrime_pos k]
  have htOf_lt1 : ∀ S k, tOf S k < 1 := by
    intro S k; dsimp only [tOf]
    split_ifs
    · exact tPrime_lt_one k
    · exact lt_of_le_of_lt (etaVal_tPrime_le_uTilde k) (uTilde_lt_one k)
  have hind : ∀ S : Finset ℕ, ∀ B₀ : Finset MI,
      (∀ k ∉ S, ∀ α ∈ B₀, 0 < α k → α - Finsupp.single k 1 ∈ B₀) →
      ∃ B' : Finset MI, B'.card = B₀.card ∧ miDivClosed B' ∧
        sumMI (tOf S) B₀ ≤
          (∏ j ∈ S, if tPrime j < 1 / 2 then (1 : ℝ) else 2) * sumMI (tOf ∅) B' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro B₀ hcl
      refine ⟨B₀, rfl, ?_, by simp⟩
      intro α hα k hk
      exact hcl k (Finset.notMem_empty k) α hα hk
    | @insert j S hj ih =>
      intro B₀ hcl
      let B₁ := compressJ j B₀
      have hcl1 : ∀ k ∉ S, ∀ α ∈ B₁, 0 < α k → α - Finsupp.single k 1 ∈ B₁ := by
        intro k hkS
        by_cases hkj : k = j
        · subst hkj; exact compressJ_closed_self k B₀
        · have hk_not : k ∉ insert j S := by simp [hkj, hkS]
          exact compressJ_preserves_closed j k hkj B₀ (hcl k hk_not)
      obtain ⟨B', hcard', hdiv', hsum'⟩ := ih B₁ hcl1
      refine ⟨B', hcard'.trans (compressJ_card j B₀), hdiv', ?_⟩
      have hstep := compressJ_sumMI_le (htOf_pos (insert j S)) (htOf_lt1 (insert j S)) j B₀
      have htOf_j : tOf (insert j S) j = tPrime j := by
        dsimp only [tOf]; rw [ite_eq_left (Finset.mem_insert_self j S)]
      have hupd : Function.update (tOf (insert j S)) j (etaVal (tOf (insert j S) j)) = tOf S := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          rw [Function.update_self, htOf_j]
          dsimp only [tOf]; rw [ite_eq_right hj]
        · rw [Function.update_of_ne hkj]
          dsimp only [tOf]
          have : k ∈ insert j S ↔ k ∈ S := by simp [hkj]
          simp only [this]
      rw [hupd, htOf_j] at hstep
      rw [Finset.prod_insert hj]
      have hfac_nn : 0 ≤ (if tPrime j < 1 / 2 then (1 : ℝ) else 2) := by split_ifs <;> norm_num
      calc
        sumMI (tOf (insert j S)) B₀
          ≤ (if tPrime j < 1 / 2 then (1 : ℝ) else 2) * sumMI (tOf S) B₁ := hstep
        _ ≤ (if tPrime j < 1 / 2 then (1 : ℝ) else 2) *
              ((∏ i ∈ S, if tPrime i < 1 / 2 then (1 : ℝ) else 2) * sumMI (tOf ∅) B') :=
            mul_le_mul_of_nonneg_left hsum' hfac_nn
        _ = ((if tPrime j < 1 / 2 then (1 : ℝ) else 2) *
              ∏ i ∈ S, if tPrime i < 1 / 2 then (1 : ℝ) else 2) * sumMI (tOf ∅) B' := by ring
  let J : Finset ℕ := B.biUnion Finsupp.support
  have hclJ : ∀ k ∉ J, ∀ α ∈ B, 0 < α k → α - Finsupp.single k 1 ∈ B := by
    intro k hk α hα hpos
    exfalso
    apply hk
    exact Finset.mem_biUnion.mpr ⟨α, hα, Finsupp.mem_support_iff.mpr hpos.ne'⟩
  obtain ⟨B', hcard', hdiv', hsum'⟩ := hind J B hclJ
  refine ⟨B', hcard', hdiv', ?_⟩
  have hsum_eq : sumMI tPrime B = sumMI (tOf J) B := by
    unfold sumMI
    refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
    unfold kern
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkJ : k ∈ J := by
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact Finset.mem_biUnion.mpr ⟨α, hα, h1⟩
      · exact Finset.mem_biUnion.mpr ⟨β, hβ, h2⟩
    dsimp only [tOf]; rw [ite_eq_left hkJ]
  have hprod_le4 : (∏ j ∈ J, if tPrime j < 1 / 2 then (1 : ℝ) else 2) ≤ 4 := by
    let g : ℕ → ℝ := fun j => if tPrime j < 1 / 2 then (1 : ℝ) else 2
    have hg1 : ∀ j, 1 ≤ g j := fun j => by dsimp only [g]; split_ifs <;> norm_num
    have hg_ge2 : ∀ j, 2 ≤ j → g j = 1 := fun j hj => by
      dsimp only [g]; rw [ite_eq_left (tPrime_lt_half_of_ge_two hj)]
    have hsub : ∏ j ∈ J, g j ≤ ∏ j ∈ J ∪ {0, 1}, g j := by
      have hdiff : 1 ≤ ∏ j ∈ (J ∪ {0, 1}) \ J, g j := by
        simpa using prod_le_prod_nonneg (s := (J ∪ {0, 1}) \ J) (f := fun _ => (1 : ℝ)) (g := g)
          (fun _ _ => by norm_num) (fun j _ => hg1 j)
      have hunion : ∏ j ∈ J ∪ {0, 1}, g j = (∏ j ∈ J, g j) * (∏ j ∈ (J ∪ {0, 1}) \ J, g j) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset Finset.subset_union_left]
      have hJ_nn : 0 ≤ ∏ j ∈ J, g j := Finset.prod_nonneg fun j _ => by linarith [hg1 j]
      nlinarith
    have heq01 : ∏ j ∈ J ∪ {0, 1}, g j = ∏ j ∈ ({0, 1} : Finset ℕ), g j := by
      symm
      refine Finset.prod_subset Finset.subset_union_right fun j _ hj => ?_
      have hj2 : 2 ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        omega
      exact hg_ge2 j hj2
    have h01_le4 : ∏ j ∈ ({0, 1} : Finset ℕ), g j ≤ 4 := by
      rw [Finset.prod_pair (by norm_num : (0 : ℕ) ≠ 1)]
      have h0 : g 0 ≤ 2 := by dsimp only [g]; split_ifs <;> norm_num
      have h1 : g 1 ≤ 2 := by dsimp only [g]; split_ifs <;> norm_num
      have h0nn : 0 ≤ g 0 := by linarith [hg1 0]
      have h1nn : 0 ≤ g 1 := by linarith [hg1 1]
      nlinarith
    exact hsub.trans (heq01.le.trans h01_le4)
  have hmono : sumMI (tOf ∅) B' ≤ sumMI uTilde B' := by
    unfold sumMI
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
    refine kern_mono (fun k => (htOf_pos ∅ k).le) ?_ α β
    intro k
    dsimp only [tOf]; rw [ite_eq_right (Finset.notMem_empty k)]
    exact etaVal_tPrime_le_uTilde k
  have hsum_nn : 0 ≤ sumMI uTilde B' :=
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
      kern_nonneg (fun k => (uTilde_pos k).le) α β
  have hprod_nn : 0 ≤ ∏ j ∈ J, if tPrime j < 1 / 2 then (1 : ℝ) else 2 :=
    Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
  rw [hsum_eq]
  calc
    sumMI (tOf J) B
      ≤ (∏ j ∈ J, if tPrime j < 1 / 2 then (1 : ℝ) else 2) * sumMI (tOf ∅) B' := hsum'
    _ ≤ (∏ j ∈ J, if tPrime j < 1 / 2 then (1 : ℝ) else 2) * sumMI uTilde B' :=
        mul_le_mul_of_nonneg_left hmono hprod_nn
    _ ≤ 4 * sumMI uTilde B' := mul_le_mul_of_nonneg_right hprod_le4 hsum_nn

/-! ### Step 4: Divisor-closed multi-index bound via support fibers + `sf_spectral_bound` -/

lemma miDivClosed_le {B : Finset MI} (hB : miDivClosed B) {α β : MI}
    (hα : α ∈ B) (hle : ∀ j, β j ≤ α j) : β ∈ B := by
  have hind : ∀ D : ℕ, ∀ α ∈ B, (∀ j, β j ≤ α j) →
      (∑ j ∈ α.support, (α j - β j)) = D → β ∈ B := by
    intro D
    induction D with
    | zero =>
      intro α hα hle hsum
      have heq : β = α := by
        ext j
        by_cases hj : j ∈ α.support
        · have h0 : α j - β j = 0 :=
            (Finset.sum_eq_zero_iff.mp hsum) j hj
          have := hle j
          omega
        · have hα0 : α j = 0 := Finsupp.notMem_support_iff.mp hj
          have := hle j
          omega
      rwa [heq]
    | succ D ih =>
      intro α hα hle hsum
      have hpos_ex : ∃ j ∈ α.support, 0 < α j - β j := by
        by_contra hall
        push Not at hall
        have h0 : ∑ j ∈ α.support, (α j - β j) = 0 :=
          Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j hj)
        omega
      obtain ⟨j, hj, hdiff⟩ := hpos_ex
      have hαj : 0 < α j := by omega
      let α' := α - Finsupp.single j 1
      have hα'B : α' ∈ B := hB α hα j hαj
      have hle' : ∀ k, β k ≤ α' k := by
        intro k
        dsimp only [α']; rw [Finsupp.tsub_apply]
        by_cases hkj : k = j
        · subst hkj; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hkj]; simpa using hle k
      have hsupp' : α'.support ⊆ α.support := by
        intro k hk
        rw [Finsupp.mem_support_iff] at hk ⊢
        dsimp only [α'] at hk; rw [Finsupp.tsub_apply] at hk
        omega
      have hsum' : ∑ k ∈ α'.support, (α' k - β k) = D := by
        have h1 : ∑ k ∈ α'.support, (α' k - β k) = ∑ k ∈ α.support, (α' k - β k) := by
          refine Finset.sum_subset hsupp' fun k _ hk => ?_
          have h0 : α' k = 0 := Finsupp.notMem_support_iff.mp hk
          omega
        rw [h1]
        have hadd : (∑ k ∈ α.support, (α' k - β k)) + 1 = ∑ k ∈ α.support, (α k - β k) := by
          rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase (s := α.support) (f := fun k => α k - β k) hj]
          have hrest : ∑ k ∈ α.support.erase j, (α' k - β k) =
              ∑ k ∈ α.support.erase j, (α k - β k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            dsimp only [α']; rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hkj]; simp
          rw [hrest]
          have hj_eq : α' j - β j + 1 = α j - β j := by
            dsimp only [α']; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          omega
        omega
      exact ih α' hα'B hle' hsum'
  exact hind _ α hα hle rfl

lemma miDivClosed_support_two_pow_le {B : Finset MI} (hB : miDivClosed B)
    {α : MI} (hα : α ∈ B) : 2 ^ α.support.card ≤ B.card := by
  have hsub : α.support.powerset.image sfToMI ⊆ B := by
    intro β hβ
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hβ
    have hus : u ⊆ α.support := Finset.mem_powerset.mp hu
    refine miDivClosed_le hB hα fun j => ?_
    rw [sfToMI_apply]
    split_ifs with hju
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hus hju))
    · exact Nat.zero_le _
  calc
    2 ^ α.support.card = α.support.powerset.card := (Finset.card_powerset α.support).symm
    _ = (α.support.powerset.image sfToMI).card :=
        (Finset.card_image_of_injective _ sfToMI_injective).symm
    _ ≤ B.card := Finset.card_le_card hsub

lemma fiber_prod_bound :
    ∃ C_fib K_fib : ℝ, 1 ≤ C_fib ∧ 0 < K_fib ∧
      ∀ (N : ℕ) (s : Finset ℕ), 1 ≤ N → s.card ≤ Nat.log 2 N →
        ∏ j ∈ s, (1 + uTilde j) / (1 - uTilde j) ≤
          C_fib * Real.exp (K_fib * logFactor (max 16 N)) := by
  obtain ⟨C_p, hCp_pos, hsum_p⟩ := sum_inv_sqrt_nth_prime_le
  let g : ℕ → ℝ := fun j => (1 + uTilde j) / (1 - uTilde j)
  have hg_ge1 : ∀ j, 1 ≤ g j := by
    intro j; dsimp only [g]
    have h0 := uTilde_pos j
    have h1 := uTilde_lt_one j
    rw [one_le_div (by linarith)]; linarith
  have hg_anti : Antitone g := by
    intro i j hij
    dsimp only [g]
    have hu : uTilde j ≤ uTilde i := uTilde_strictAnti.antitone hij
    have hi1 : 0 < 1 - uTilde i := by linarith [uTilde_lt_one i]
    have hj1 : 0 < 1 - uTilde j := by linarith [uTilde_lt_one j]
    rw [div_le_div_iff₀ hj1 hi1]
    nlinarith
  let C_fib : ℝ := (40 : ℝ) ^ 6 * Real.exp 200
  let K_fib : ℝ := 16 * C_p
  refine ⟨C_fib, K_fib, ?_, by positivity, ?_⟩
  · have h1 : (1 : ℝ) ≤ (40 : ℝ) ^ 6 := by norm_num
    have h2 : (1 : ℝ) ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
    nlinarith
  intro N s hN hs_le
  set T := Nat.log 2 N
  -- Step A: `∏ j ∈ s, g j ≤ ∏ j ∈ range T, g j`
  have hprod_range : ∏ j ∈ s, g j ≤ ∏ j ∈ Finset.range T, g j := by
    let e := s.orderEmbOfFin rfl
    have hbij : Finset.univ.image (fun i : Fin s.card => e i) = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change x ∈ Set.range (s.orderEmbOfFin rfl) ↔ x ∈ s
      rw [Finset.range_orderEmbOfFin]; rfl
    have h1 : ∏ j ∈ s, g j = ∏ i : Fin s.card, g (e i) := by
      conv_lhs => rw [← hbij]
      rw [Finset.prod_image (fun a _ b _ h => e.injective h)]
    have h2 : ∏ i : Fin s.card, g (e i) ≤ ∏ i : Fin s.card, g i.val := by
      refine prod_le_prod_nonneg (fun i _ => by linarith [hg_ge1 (e i)]) fun i _ => ?_
      have hid : i.val ≤ e i := by
        have hsm : ∀ k : ℕ, ∀ (hk : k < s.card), k ≤ e ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero => intro hk; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have hk1 : k < s.card := by omega
            have hlt : e ⟨k, hk1⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by exact Nat.lt_succ_self k)
            have := ih hk1
            omega
        exact hsm i.val i.isLt
      exact hg_anti hid
    have h3 : ∏ i : Fin s.card, g i.val = ∏ j ∈ Finset.range s.card, g j :=
      (Finset.prod_range g).symm
    have h4 : ∏ j ∈ Finset.range s.card, g j ≤ ∏ j ∈ Finset.range T, g j := by
      have hsub : Finset.range s.card ⊆ Finset.range T := Finset.range_mono hs_le
      have hsplit : ∏ j ∈ Finset.range T, g j =
          (∏ j ∈ Finset.range s.card, g j) * (∏ j ∈ Finset.range T \ Finset.range s.card, g j) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
      have hrem : 1 ≤ ∏ j ∈ Finset.range T \ Finset.range s.card, g j := by
        simpa using prod_le_prod_nonneg (s := Finset.range T \ Finset.range s.card)
          (f := fun _ => (1 : ℝ)) (g := g) (fun _ _ => by norm_num) (fun j _ => hg_ge1 j)
      have hnn : 0 ≤ ∏ j ∈ Finset.range s.card, g j :=
        Finset.prod_nonneg fun j _ => by linarith [hg_ge1 j]
      nlinarith
    exact h1.le.trans (h2.trans (h3.le.trans h4))
  -- Step B: Split `range T` into `j < 6` and `6 ≤ j`
  have hsplit_6 :
      ∏ j ∈ Finset.range T, g j ≤
        (40 : ℝ) ^ 6 * Real.exp (8 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range T) (· < 6) g]
    have hlow : ∏ j ∈ (Finset.range T).filter (· < 6), g j ≤ (40 : ℝ) ^ 6 := by
      have hpt : ∀ j ∈ (Finset.range T).filter (· < 6), g j ≤ 40 := by
        intro j hj
        have hj6 : j < 6 := (Finset.mem_filter.mp hj).2
        have hu_le : uTilde j ≤ 95 / 100 := by
          unfold uTilde; rw [ite_eq_left hj6]
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        dsimp only [g]
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc
        ∏ j ∈ (Finset.range T).filter (· < 6), g j
          ≤ ∏ _j ∈ (Finset.range T).filter (· < 6), (40 : ℝ) :=
            prod_le_prod_nonneg (fun j _ => by linarith [hg_ge1 j]) hpt
        _ = (40 : ℝ) ^ ((Finset.range T).filter (· < 6)).card := by simp
        _ ≤ (40 : ℝ) ^ 6 := by
            have hcard : ((Finset.range T).filter (· < 6)).card ≤ 6 := by
              have hsub : (Finset.range T).filter (· < 6) ⊆ Finset.range 6 :=
                fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              simpa using Finset.card_le_card hsub
            exact pow_le_pow_right₀ (by norm_num) hcard
    have hhigh :
        ∏ j ∈ (Finset.range T).filter (fun j => ¬ j < 6), g j ≤
          Real.exp (8 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by
      have hpt : ∀ j ∈ (Finset.range T).filter (fun j => ¬ j < 6),
          g j ≤ Real.exp (8 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ))) := by
        intro j hj
        have hj6 : 6 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
        have hu_lt : uTilde j < 1 / 2 := uTilde_lt_half_of_ge_six hj6
        have hu_pos : 0 < uTilde j := uTilde_pos j
        have hu_eq : uTilde j = 2 / Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
          unfold uTilde; rw [ite_eq_right (by omega : ¬ j < 6)]
        have h1 : g j ≤ 1 + 4 * uTilde j := by
          dsimp only [g]
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : 1 + 4 * uTilde j ≤ Real.exp (4 * uTilde j) := by
          linarith [Real.add_one_le_exp (4 * uTilde j)]
        have h3 : 4 * uTilde j = 8 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by
          rw [hu_eq]; ring
        rw [← h3]; exact h1.trans h2
      calc
        ∏ j ∈ (Finset.range T).filter (fun j => ¬ j < 6), g j
          ≤ ∏ j ∈ (Finset.range T).filter (fun j => ¬ j < 6),
              Real.exp (8 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ))) :=
            prod_le_prod_nonneg (fun j _ => by linarith [hg_ge1 j]) hpt
        _ = Real.exp (∑ j ∈ (Finset.range T).filter (fun j => ¬ j < 6),
              8 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑ j ∈ Finset.range (T + 1),
              8 * ((1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ))) := by
            apply Real.exp_le_exp.mpr
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
            intro j hj
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
        _ = Real.exp (8 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := by
            rw [← Finset.mul_sum]
    have hlow_nn : 0 ≤ ∏ j ∈ (Finset.range T).filter (· < 6), g j :=
      Finset.prod_nonneg fun j _ => by linarith [hg_ge1 j]
    exact mul_le_mul hlow hhigh (Finset.prod_nonneg fun j _ => by linarith [hg_ge1 j]) (by positivity)
  -- Step C: Bound `8 * ∑_{j ≤ T} 1 / √p_j`
  suffices hsum_bound :
      8 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤
        200 + K_fib * logFactor (max 16 N) by
    calc
      ∏ j ∈ s, g j ≤ ∏ j ∈ Finset.range T, g j := hprod_range
      _ ≤ (40 : ℝ) ^ 6 * Real.exp (8 * ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)) := hsplit_6
      _ ≤ (40 : ℝ) ^ 6 * Real.exp (200 + K_fib * logFactor (max 16 N)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_bound) (by positivity)
      _ = C_fib * Real.exp (K_fib * logFactor (max 16 N)) := by
          dsimp only [C_fib]; rw [Real.exp_add]; ring
  by_cases hT24 : T ≤ 24
  · -- Small `T ≤ 24`: each term `1 / √p_j ≤ 1`, so `8 * (T + 1) ≤ 8 * 25 = 200`
    have h1 : ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ) ≤ (T + 1 : ℝ) := by
      calc
        ∑ j ∈ Finset.range (T + 1), (1 : ℝ) / Real.sqrt (Nat.nth Nat.Prime j : ℝ)
          ≤ ∑ _j ∈ Finset.range (T + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hp : (1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast (by have := nth_prime_ge_two j; omega : 1 ≤ Nat.nth Nat.Prime j)
            have hs : 1 ≤ Real.sqrt (Nat.nth Nat.Prime j : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
            exact (div_le_one (by positivity)).mpr hs
        _ = (T + 1 : ℝ) := by simp
    have hTcast : (T + 1 : ℝ) ≤ 25 := by exact_mod_cast (by omega : T + 1 ≤ 25)
    have hLF_nn : 0 ≤ K_fib * logFactor (max 16 N) := mul_nonneg (by positivity) (logFactor_nonneg _)
    linarith
  · -- Large `T ≥ 25`: then `N ≥ 2^25 > 10^7`, so `log_3 N ≥ 1`!
    have hT25 : 25 ≤ T := by omega
    have hN16 : 16 ≤ N := by
      have hpow : 2 ^ T ≤ N := Nat.pow_log_le_self 2 (by omega)
      have h25 : 16 ≤ 2 ^ T := le_trans (by decide : 16 ≤ 2 ^ 25) (Nat.pow_le_pow_right (by norm_num) hT25)
      omega
    have hmax16 : max 16 N = N := max_eq_right hN16
    rw [hmax16]
    have ⟨hlog1_pos, hlog2_pos, hlog3_pos⟩ := log_pos_of_sixteen_le hN16
    have hlog3_ge1 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
      by_contra hlt; push Not at hlt
      have hle := nat_le_of_log3_lt_one hlog1_pos hlog2_pos hlt
      have hpow : 2 ^ T ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hbig : 10 ^ 7 < 2 ^ T := lt_of_lt_of_le (by decide : 10 ^ 7 < 2 ^ 25)
        (Nat.pow_le_pow_right (by norm_num) hT25)
      omega
    have hlog2_ge_e : Real.exp 1 ≤ Real.log (Real.log (N : ℝ)) :=
      (Real.le_log_iff_exp_le hlog2_pos).mp hlog3_ge1
    have hlog2_ge2 : 2 ≤ Real.log (Real.log (N : ℝ)) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hT_le : (T : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ T ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hgt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hT_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) := by
      have hpow : (N : ℝ) < (2 : ℝ) ^ (T + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hT1 : (T : ℝ) + 1 > Real.log (N : ℝ) := by
        have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hlog
        nlinarith
      have hTge25 : (25 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT25
      linarith
    have hlogT_ge : (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (T : ℝ) := by
      have h1 : Real.log ((1 / 2 : ℝ) * Real.log (N : ℝ)) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) hT_ge
      rw [Real.log_mul (by norm_num) hlog1_pos.ne', one_div, Real.log_inv] at h1
      have hlt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
    have hsqrt_le : Real.sqrt ((T : ℝ) / Real.log (T : ℝ)) ≤ 2 * logFactor N := by
      unfold logFactor
      have h2eq : 2 * (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
          Real.sqrt (Real.log (Real.log (N : ℝ)))) =
          Real.sqrt (4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) /
            Real.log (Real.log (N : ℝ)))) := by
        conv_rhs => rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity)]
        have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [h2eq]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hlogT_pos]
      have hstep :
          4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) *
            ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) =
          2 * Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) := by
        field_simp [hlog2_pos.ne']; ring
      have hmono := mul_le_mul_of_nonneg_left hlogT_ge (show 0 ≤ 4 * (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) by positivity)
      nlinarith
    have hsum := hsum_p T (by omega)
    dsimp only [K_fib]
    nlinarith

lemma mi_divClosed_bound :
    ∃ C_mi K_mi : ℝ, 1 ≤ C_mi ∧ 0 < K_mi ∧
      ∀ B : Finset MI, miDivClosed B →
        sumMI uTilde B ≤
          (B.card : ℝ) *
            (((Nat.clog 2 B.card : ℝ) + 2) *
              (C_mi * Real.exp (K_mi * logFactor (max 16 B.card)))) := by
  obtain ⟨C_sf, K_sf, hCsf1, hKsf_pos, hsf_spec⟩ := sf_spectral_bound
  obtain ⟨C_fib, K_fib, hCfib1, hKfib_pos, hfib_prod⟩ := fiber_prod_bound
  let C_mi : ℝ := 5 * C_fib * C_sf
  let K_mi : ℝ := K_fib + K_sf
  refine ⟨C_mi, K_mi, by nlinarith, by positivity, ?_⟩
  intro B hBdiv
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    rw [hBe]
    unfold sumMI
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl]
  have hBpos : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
  set N := B.card
  set SF : Finset (Finset ℕ) := B.image Finsupp.support
  let F : Finset ℕ → Finset MI := fun s => B.filter fun α => α.support = s
  have hdisj : (SF : Set (Finset ℕ)).PairwiseDisjoint F := by
    intro s₁ _ s₂ _ hne
    change Disjoint (F s₁) (F s₂)
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hB_eq : B = SF.biUnion F := by
    ext α
    simp only [Finset.mem_biUnion, SF, F, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hα; exact ⟨α.support, ⟨α, hα, rfl⟩, hα, rfl⟩
    · rintro ⟨_, _, hα, _⟩; exact hα
  have hsum_decomp :
      sumMI uTilde B = ∑ s₁ ∈ SF, ∑ s₂ ∈ SF, ∑ α ∈ F s₁, ∑ β ∈ F s₂, kern uTilde α β := by
    unfold sumMI
    conv_lhs => arg 1; rw [hB_eq]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    have hinner : ∑ α ∈ F s₁, ∑ β ∈ B, kern uTilde α β =
        ∑ α ∈ F s₁, ∑ s₂ ∈ SF, ∑ β ∈ F s₂, kern uTilde α β := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hB_eq, Finset.sum_biUnion hdisj]
    rw [hinner, Finset.sum_comm]
  let M_fib : ℝ := C_fib * Real.exp (K_fib * logFactor (max 16 N))
  have hMfib_nn : 0 ≤ M_fib := by positivity
  have hP_le : ∀ s ∈ SF, ∏ j ∈ s, (1 + uTilde j) / (1 - uTilde j) ≤ M_fib := by
    intro s hs
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hs
    have h2pow : 2 ^ α.support.card ≤ N := miDivClosed_support_two_pow_le hBdiv hαB
    have hcard_le : α.support.card ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2pow
    exact hfib_prod N α.support hBpos hcard_le
  -- Symmetrized fiber bound for every `s₁, s₂ ∈ SF`
  have hpair_le : ∀ s₁ ∈ SF, ∀ s₂ ∈ SF,
      ∑ α ∈ F s₁, ∑ β ∈ F s₂, kern uTilde α β ≤
        M_fib * (Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * sfKern uTilde s₁ s₂) := by
    intro s₁ hs1 s₂ hs2
    set A := ∑ α ∈ F s₁, ∑ β ∈ F s₂, kern uTilde α β
    set R := sfKern uTilde s₁ s₂ * M_fib
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
      kern_nonneg (fun j => (uTilde_pos j).le) α β
    have hR_nn : 0 ≤ R := mul_nonneg (sfKern_nonneg (fun j => (uTilde_pos j).le) s₁ s₂) hMfib_nn
    have h1 : A ≤ ((F s₁).card : ℝ) * R := by
      calc
        A ≤ ∑ _α ∈ F s₁, sfKern uTilde s₁ s₂ * ∏ j ∈ s₂, (1 + uTilde j) / (1 - uTilde j) :=
            Finset.sum_le_sum fun α hα =>
              fiber_sum_le uTilde_pos uTilde_lt_one s₁ s₂ α (Finset.mem_filter.mp hα).2
                (F s₂) (fun β hβ => (Finset.mem_filter.mp hβ).2)
        _ = ((F s₁).card : ℝ) * (sfKern uTilde s₁ s₂ * ∏ j ∈ s₂, (1 + uTilde j) / (1 - uTilde j)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((F s₁).card : ℝ) * R :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP_le s₂ hs2) (sfKern_nonneg (fun j => (uTilde_pos j).le) s₁ s₂))
              (Nat.cast_nonneg _)
    have h2 : A ≤ ((F s₂).card : ℝ) * R := by
      have hswap : A = ∑ β ∈ F s₂, ∑ α ∈ F s₁, kern uTilde β α := by
        dsimp only [A]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => kern_symm uTilde α β
      rw [hswap]
      calc
        ∑ β ∈ F s₂, ∑ α ∈ F s₁, kern uTilde β α
          ≤ ∑ _β ∈ F s₂, sfKern uTilde s₂ s₁ * ∏ j ∈ s₁, (1 + uTilde j) / (1 - uTilde j) :=
            Finset.sum_le_sum fun β hβ =>
              fiber_sum_le uTilde_pos uTilde_lt_one s₂ s₁ β (Finset.mem_filter.mp hβ).2
                (F s₁) (fun α hα => (Finset.mem_filter.mp hα).2)
        _ = ((F s₂).card : ℝ) * (sfKern uTilde s₁ s₂ * ∏ j ∈ s₁, (1 + uTilde j) / (1 - uTilde j)) := by
            rw [sfKern_symm, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((F s₂).card : ℝ) * R :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP_le s₁ hs1) (sfKern_nonneg (fun j => (uTilde_pos j).le) s₁ s₂))
              (Nat.cast_nonneg _)
    have hsq : A ^ 2 ≤ (Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * R) ^ 2 := by
      have hmul := mul_le_mul h1 h2 hA_nn (mul_nonneg (Nat.cast_nonneg _) hR_nn)
      calc
        A ^ 2 = A * A := sq A
        _ ≤ (((F s₁).card : ℝ) * R) * (((F s₂).card : ℝ) * R) := hmul
        _ = ((Real.sqrt ((F s₁).card : ℝ)) ^ 2 * (Real.sqrt ((F s₂).card : ℝ)) ^ 2) * R ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        _ = (Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * R) ^ 2 := by ring
    have hrhs_nn : 0 ≤ Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * R :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hR_nn
    have hA_le : A ≤ Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * R := by nlinarith
    calc
      A ≤ Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * (sfKern uTilde s₁ s₂ * M_fib) := hA_le
      _ = M_fib * (Real.sqrt ((F s₁).card : ℝ) * Real.sqrt ((F s₂).card : ℝ) * sfKern uTilde s₁ s₂) := by ring
  -- Sum over `SF × SF` and apply `sf_spectral_bound`
  let c : Finset ℕ → ℝ := fun s => Real.sqrt ((F s).card : ℝ)
  have hc_sq_sum : ∑ s ∈ SF, (c s) ^ 2 = (N : ℝ) := by
    calc
      ∑ s ∈ SF, (Real.sqrt ((F s).card : ℝ)) ^ 2
        = ∑ s ∈ SF, ((F s).card : ℝ) :=
          Finset.sum_congr rfl fun s _ => Real.sq_sqrt (Nat.cast_nonneg _)
      _ = ((∑ s ∈ SF, (F s).card : ℕ) : ℝ) := by push_cast; rfl
      _ = (B.card : ℝ) := by
          congr 1
          rw [← Finset.card_biUnion hdisj, ← hB_eq]
  have hSF_le_N : SF.card ≤ N := Finset.card_image_le
  have hclog_le : (Nat.clog 2 SF.card : ℝ) ≤ (Nat.clog 2 N : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 hSF_le_N
  have hLF_le : logFactor (max 16 SF.card) ≤ logFactor (max 16 N) := by
    have ⟨hl1, hl2, hl3⟩ := log_pos_of_sixteen_le (le_max_left 16 SF.card)
    exact logFactor_mono hl1 hl2 hl3 (max_le_max_left 16 hSF_le_N)
  have hspec := hsf_spec SF c
  rw [hc_sq_sum] at hspec
  have hspec' :
      ∑ s₁ ∈ SF, ∑ s₂ ∈ SF, c s₁ * c s₂ * sfKern uTilde s₁ s₂ ≤
        5 * ((Nat.clog 2 N : ℝ) + 2) * (C_sf * Real.exp (K_sf * logFactor (max 16 N))) * (N : ℝ) := by
    refine hspec.trans ?_
    have hexp_le : Real.exp (K_sf * logFactor (max 16 SF.card)) ≤
        Real.exp (K_sf * logFactor (max 16 N)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLF_le hKsf_pos.le)
    have h1 : 5 * ((Nat.clog 2 SF.card : ℝ) + 2) ≤ 5 * ((Nat.clog 2 N : ℝ) + 2) := by linarith
    have h2 : C_sf * Real.exp (K_sf * logFactor (max 16 SF.card)) ≤
        C_sf * Real.exp (K_sf * logFactor (max 16 N)) :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (Nat.cast_nonneg _)
  calc
    sumMI uTilde B
      = ∑ s₁ ∈ SF, ∑ s₂ ∈ SF, ∑ α ∈ F s₁, ∑ β ∈ F s₂, kern uTilde α β := hsum_decomp
    _ ≤ ∑ s₁ ∈ SF, ∑ s₂ ∈ SF, M_fib * (c s₁ * c s₂ * sfKern uTilde s₁ s₂) :=
        Finset.sum_le_sum fun s₁ hs1 => Finset.sum_le_sum fun s₂ hs2 => hpair_le s₁ hs1 s₂ hs2
    _ = M_fib * ∑ s₁ ∈ SF, ∑ s₂ ∈ SF, c s₁ * c s₂ * sfKern uTilde s₁ s₂ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ M_fib * (5 * ((Nat.clog 2 N : ℝ) + 2) * (C_sf * Real.exp (K_sf * logFactor (max 16 N))) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hspec' hMfib_nn
    _ = (N : ℝ) * (((Nat.clog 2 N : ℝ) + 2) * (C_mi * Real.exp (K_mi * logFactor (max 16 N)))) := by
        dsimp only [M_fib, C_mi, K_mi]
        rw [show (K_fib + K_sf) * logFactor (max 16 N) =
              K_fib * logFactor (max 16 N) + K_sf * logFactor (max 16 N) by ring, Real.exp_add]
        ring

/-! ### Step 5: Main theorems `prove_claim_2` and `prove_claim_3` -/

private theorem prove_claim_2_helper : Audit.A9080.claim_2 := by
  obtain ⟨C_mi, K_mi, hCmi1, hKmi_pos, hmi⟩ := mi_divClosed_bound
  have ⟨h16_1, h16_2, h16_3⟩ := log_pos_of_sixteen_le (le_refl 16)
  have hLF16_pos : 0 < logFactor 16 := by
    unfold logFactor; positivity
  let M₁ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp (max 24 (Real.log (500 * C_mi))))))
  have hM1_16 : 16 ≤ M₁ := le_max_left _ _
  let κ : ℝ := max (K_mi + 3) (Real.log (M₁ : ℝ) / logFactor 16 + 1)
  refine ⟨κ, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro M hM1 hM2 hM3 m hmpos hminj b hb
  have hM16 : 16 ≤ M := sixteen_le_of_log3_pos hM1 hM2 hM3
  have hmax16 : max 16 M = M := max_eq_right hM16
  let β : Fin M → MI := fun i => toMI (m i)
  have hβ_inj : Function.Injective β := fun i j hij =>
    hminj (toMI_inj (hmpos i) (hmpos j) hij)
  have hlhs_kern :
      (∑ i : Fin M, ∑ j : Fin M,
        b i * b j * (Nat.gcd (m i) (m j) : ℝ) / Real.sqrt ((m i : ℝ) * (m j : ℝ))) =
      ∑ i : Fin M, ∑ j : Fin M, b i * b j * kern tPrime (β i) (β j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, kern_toMI_eq (hmpos i) (hmpos j)]
  rw [hlhs_kern]
  by_cases hMsmall : M < M₁
  · -- Small `16 ≤ M < M₁`: trivial CS bound `≤ M ≤ M₁ ≤ exp (κ * logFactor M)`
    have htriv :
        ∑ i : Fin M, ∑ j : Fin M, b i * b j * kern tPrime (β i) (β j) ≤ (M : ℝ) := by
      have hstep1 :
          ∑ i : Fin M, ∑ j : Fin M, b i * b j * kern tPrime (β i) (β j) ≤
          (∑ i : Fin M, |b i|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hk0 : 0 ≤ kern tPrime (β i) (β j) := kern_nonneg (fun k => (tPrime_pos k).le) _ _
        have hk1 : kern tPrime (β i) (β j) ≤ 1 :=
          kern_le_one (fun k => (tPrime_pos k).le) (fun k => (tPrime_lt_one k).le) _ _
        have habs : b i * b j ≤ |b i| * |b j| := by rw [← abs_mul]; exact le_abs_self _
        calc
          b i * b j * kern tPrime (β i) (β j)
            ≤ |b i| * |b j| * kern tPrime (β i) (β j) := mul_le_mul_of_nonneg_right habs hk0
          _ ≤ |b i| * |b j| * 1 := mul_le_mul_of_nonneg_left hk1 (by positivity)
          _ = |b i| * |b j| := mul_one _
      have hcs : (∑ i : Fin M, |b i|) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (b i) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
          (fun _ => (1 : ℝ)) (fun i => |b i|)
        simpa [sq_abs] using h
      nlinarith
    have hM_le_M1 : (M : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hMsmall.le
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    have hLF_mono : logFactor 16 ≤ logFactor M := logFactor_mono h16_1 h16_2 h16_3 hM16
    have hκ_ge : Real.log (M₁ : ℝ) / logFactor 16 ≤ κ :=
      le_trans (by linarith) (le_max_right _ _)
    calc
      ∑ i : Fin M, ∑ j : Fin M, b i * b j * kern tPrime (β i) (β j)
        ≤ (M₁ : ℝ) := htriv.trans hM_le_M1
      _ = Real.exp (Real.log (M₁ : ℝ)) := (Real.exp_log hM1_pos).symm
      _ = Real.exp ((Real.log (M₁ : ℝ) / logFactor 16) * logFactor 16) := by
          congr 1; field_simp [hLF16_pos.ne']
      _ ≤ Real.exp (κ * logFactor M) := by
          apply Real.exp_le_exp.mpr
          have hκ_pos : 0 ≤ κ := le_trans (by linarith) (le_max_left _ _)
          have hlogM1_nn : 0 ≤ Real.log (M₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₁))
          exact mul_le_mul hκ_ge hLF_mono hLF16_pos.le hκ_pos
  · -- Large `M ≥ M₁`
    push Not at hMsmall
    let B_bound : ℝ := 4 * ((Nat.clog 2 M : ℝ) + 2) * (C_mi * Real.exp (K_mi * logFactor M))
    have hB1 : 1 ≤ B_bound := by
      have hexp1 : 1 ≤ Real.exp (K_mi * logFactor M) :=
        Real.one_le_exp (mul_nonneg hKmi_pos.le (logFactor_nonneg M))
      have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 M : ℝ) := Nat.cast_nonneg _
      have h1 : 1 ≤ 4 * ((Nat.clog 2 M : ℝ) + 2) := by linarith
      have h2 : 1 ≤ C_mi * Real.exp (K_mi * logFactor M) := by nlinarith
      dsimp only [B_bound]
      nlinarith
    have hΓ : ∀ A ⊆ (Finset.univ : Finset (Fin M)),
        ∑ i ∈ A, ∑ j ∈ A, kern tPrime (β i) (β j) ≤ (A.card : ℝ) * B_bound := by
      intro A _
      let B : Finset MI := A.image β
      have hBcard : B.card = A.card := Finset.card_image_of_injective A hβ_inj
      have hsum_eq : ∑ i ∈ A, ∑ j ∈ A, kern tPrime (β i) (β j) = sumMI tPrime B := by
        unfold sumMI; dsimp only [B]
        rw [Finset.sum_image (fun a _ b _ h => hβ_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hβ_inj h)]
      rw [hsum_eq]
      obtain ⟨B', hB'card, hB'div, hcomp⟩ := mi_compress_all B
      have hcard_eq : B'.card = A.card := hB'card.trans hBcard
      have hbound := hmi B' hB'div
      rw [hcard_eq] at hbound
      have hA_le_M : A.card ≤ M := by
        simpa using Finset.card_le_card (Finset.subset_univ A)
      have hclog_le : (Nat.clog 2 A.card : ℝ) ≤ (Nat.clog 2 M : ℝ) := by
        exact_mod_cast Nat.clog_mono_right 2 hA_le_M
      have hLF_le : logFactor (max 16 A.card) ≤ logFactor M := by
        have ⟨hl1, hl2, hl3⟩ := log_pos_of_sixteen_le (le_max_left 16 A.card)
        have hle : max 16 A.card ≤ M := max_le hM16 hA_le_M
        exact logFactor_mono hl1 hl2 hl3 hle
      have hexp_le : Real.exp (K_mi * logFactor (max 16 A.card)) ≤
          Real.exp (K_mi * logFactor M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLF_le hKmi_pos.le)
      have hfac_le :
          4 * (((Nat.clog 2 A.card : ℝ) + 2) * (C_mi * Real.exp (K_mi * logFactor (max 16 A.card)))) ≤
            B_bound := by
        dsimp only [B_bound]
        have h1 : (Nat.clog 2 A.card : ℝ) + 2 ≤ (Nat.clog 2 M : ℝ) + 2 := by linarith
        have h2 : C_mi * Real.exp (K_mi * logFactor (max 16 A.card)) ≤
            C_mi * Real.exp (K_mi * logFactor M) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      calc
        sumMI tPrime B ≤ 4 * sumMI uTilde B' := hcomp
        _ ≤ 4 * ((A.card : ℝ) * (((Nat.clog 2 A.card : ℝ) + 2) *
              (C_mi * Real.exp (K_mi * logFactor (max 16 A.card))))) :=
            mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = (A.card : ℝ) * (4 * (((Nat.clog 2 A.card : ℝ) + 2) *
              (C_mi * Real.exp (K_mi * logFactor (max 16 A.card))))) := by ring
        _ ≤ (A.card : ℝ) * B_bound := mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)
    have hdy := spectral_le_dyadic (fun j => (tPrime_pos j).le) (fun j => (tPrime_lt_one j).le)
      (Finset.univ : Finset (Fin M)) β b B_bound hB1 hb hΓ
    simp only [Finset.card_univ, Fintype.card_fin] at hdy
    -- Absorb `20 * C_mi * (clog 2 M + 2)^2` into `exp (3 * logFactor M)`
    have hM_exp : Real.exp (Real.exp (max 24 (Real.log (500 * C_mi)))) ≤ (M : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp (max 24 (Real.log (500 * C_mi))))) ≤ M :=
        le_trans (le_max_right _ _) hMsmall
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hx_ge : max 24 (Real.log (500 * C_mi)) ≤ Real.log (Real.log (M : ℝ)) := by
      have h1 : Real.exp (max 24 (Real.log (500 * C_mi))) ≤ Real.log (M : ℝ) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr hM_exp
      exact (Real.le_log_iff_exp_le hM1).mpr h1
    set x := Real.log (Real.log (M : ℝ))
    have hx24 : 24 ≤ x := le_trans (le_max_left _ _) hx_ge
    have hx_logC : Real.log (500 * C_mi) ≤ x := le_trans (le_max_right _ _) hx_ge
    have hlog3_ge1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      linarith
    have hx_le_LF : x ≤ logFactor M := by
      have htaylor : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x :=
        Real.pow_div_factorial_le_exp x (by linarith) 4
      have hfact4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [hfact4, Real.exp_log hM1] at htaylor
      have hx3_le : x ^ 3 ≤ Real.log (M : ℝ) := by
        have : x ^ 3 ≤ x ^ 4 / 24 := by nlinarith [pow_nonneg (show 0 ≤ x by linarith) 3]
        linarith
      have hx2_le : x ^ 2 ≤ Real.log (M : ℝ) * Real.log x / x := by
        rw [le_div_iff₀ (by linarith)]
        have : x ^ 2 * x = x ^ 3 := by ring
        rw [this]
        nlinarith
      have hsq : x ≤ Real.sqrt (Real.log (M : ℝ) * Real.log x / x) := by
        rw [Real.le_sqrt (by linarith) (by positivity)]
        exact hx2_le
      have hLF_eq : logFactor M = Real.sqrt (Real.log (M : ℝ) * Real.log x / x) := by
        unfold logFactor
        rw [Real.sqrt_div (by positivity)]
      rw [hLF_eq]; exact hsq
    have hclog_le : (Nat.clog 2 M : ℝ) + 2 ≤ 5 * Real.log (M : ℝ) := by
      have hclog_nat : Nat.clog 2 M ≤ Nat.log 2 M + 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M).le
      have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hgt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogM_ge2 : 2 ≤ Real.log (M : ℝ) := by
        have := Real.add_one_le_exp x
        rw [Real.exp_log hM1] at this
        linarith
      have hnat_le : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by nlinarith
      have hclog_cast : (Nat.clog 2 M : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by exact_mod_cast hclog_nat
      linarith
    have hpoly_le :
        20 * C_mi * ((Nat.clog 2 M : ℝ) + 2) ^ 2 ≤ Real.exp (3 * logFactor M) := by
      have h1 : 20 * C_mi * ((Nat.clog 2 M : ℝ) + 2) ^ 2 ≤ 500 * C_mi * (Real.log (M : ℝ)) ^ 2 := by
        have hsq : ((Nat.clog 2 M : ℝ) + 2) ^ 2 ≤ (5 * Real.log (M : ℝ)) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 M)]
        nlinarith
      have h2 : 500 * C_mi * (Real.log (M : ℝ)) ^ 2 =
          Real.exp (Real.log (500 * C_mi) + 2 * x) := by
        rw [Real.exp_add, Real.exp_log (by positivity),
          show 2 * x = x + x by ring, Real.exp_add, Real.exp_log hM1, sq]
      have h3 : Real.log (500 * C_mi) + 2 * x ≤ 3 * logFactor M := by linarith
      exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
    calc
      ∑ i : Fin M, ∑ j : Fin M, b i * b j * kern tPrime (β i) (β j)
        ≤ 5 * ((Nat.clog 2 M : ℝ) + 2) * B_bound := hdy
      _ = (20 * C_mi * ((Nat.clog 2 M : ℝ) + 2) ^ 2) * Real.exp (K_mi * logFactor M) := by
          dsimp only [B_bound]; ring
      _ ≤ Real.exp (3 * logFactor M) * Real.exp (K_mi * logFactor M) :=
          mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      _ = Real.exp ((K_mi + 3) * logFactor M) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (κ * logFactor M) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (logFactor_nonneg M)

theorem solution : Audit.A9080.claim_3 := claim_3_of_claim_2 prove_claim_2_helper

end Sub.S11519
