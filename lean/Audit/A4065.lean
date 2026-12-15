import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065

open scoped Matrix

/-! 2111.11901 重交：Theorem 3.1、Theorem 4.1、Theorem 4.2、Corollary 4.1、Theorem 4.6。 -/

/-- 生成矩阵 G_k(v)（转置成 n×k）：第 j 列是 v_i α_i^j，第 h 列再加 v_i η α_i^{k-1+t}。
码字 G a 的第 i 个分量就是 v_i f(α_i)，f(x) = Σ_{j<k} a_j x^j + η a_h x^{k-1+t}。 -/
def tgrsGen {F : Type} [Field F] {n : ℕ} (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) :
    Matrix (Fin n) (Fin k) F :=
  fun i j => v i * (α i ^ (j : ℕ) + if (j : ℕ) = h then η * α i ^ (k - 1 + t) else 0)

/-- TGRS 码 C_{k,n}(α, v, t, h, η) = { (v_1 f(α_1), …, v_n f(α_n)) : f ∈ V_{k,t,h,η} }。 -/
def tgrsCode {F : Type} [Field F] {n : ℕ} (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) :
    Submodule F (Fin n → F) :=
  LinearMap.range (Matrix.mulVecLin (tgrsGen k α v t h η))

/-- 欧氏对偶码。 -/
def dualCode {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := { c' | ∀ c ∈ C, ∑ i : Fin n, c' i * c i = 0 }
  add_mem' := by
    intro x y hx hy c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx c hc,
      hy c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro a x hx c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hx c hc, mul_zero]

/-- u_i = ∏_{j ≠ i} (α_i - α_j)^{-1}。 -/
def uW {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹

/-- L_m = Σ_l u_l α_l^{n-1+m}。 -/
def Lsum {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (m : ℕ) : F :=
  ∑ l : Fin n, uW α l * α l ^ (n - 1 + m)

/-- σ_i = (-1)^{n-i} Σ_{l_1<…<l_{n-i}} α_{l_1}⋯α_{l_{n-i}}。 -/
def sigmaC {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (i : ℕ) : F :=
  (-1 : F) ^ (n - i) *
    ∑ I ∈ Finset.powersetCard (n - i) (Finset.univ : Finset (Fin n)), ∏ l ∈ I, α l

/-- Theorem 3.1 的 H_{n-k}(v) 第 r 行（r 从 0 数）第 j 列：前 n-(k+t) 行是 (u_j/v_j) α_j^r，
接着一行特殊行，再 t-1 行 (u_j/v_j)(α_j^{n-(k+t-s)} - L_s α_j^{n-(k+t)})（s = 1,…,t-1）。 -/
def pcmEntry {F : Type} [Field F] {n : ℕ} (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F)
    (r : ℕ) (j : Fin n) : F :=
  let e := n - (k + t)
  let Ltil : F :=
    (∑ m ∈ Finset.Icc 1 (k - h - 1), Lsum α m * Lsum α (k + t - h - 1 - m)) -
      η⁻¹ * (1 + η * Lsum α (k + t - h - 1))
  (uW α j / v j) *
    (if r < e then α j ^ r
     else if r = e then
       α j ^ (n - (h + 1)) -
         (∑ m ∈ Finset.Icc 1 (k - h - 1), Lsum α m * α j ^ (n - (h + 1) - m)) +
         Ltil * α j ^ e
     else α j ^ (n - (k + t - (r - e))) - Lsum α (r - e) * α j ^ e)

/-- 汉明重量。 -/
noncomputable def wt {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : ℕ :=
  Nat.card { i : Fin n // c i ≠ 0 }

/-- 最小距离：非零码字重量的下确界。 -/
noncomputable def minDist {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : ℕ :=
  sInf { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ wt c = w }

/-- Singleton 亏量 S(C) = n + 1 - dim C - d(C)（整数）。 -/
noncomputable def singletonDefect {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℤ :=
  (n : ℤ) + 1 - (Module.finrank F C : ℤ) - (minDist C : ℤ)

/-- 定义 2.1：C 是 m-MDS 码 ⇔ S(C) = S(C^⊥) = m（MDS 即 m = 0）。 -/
def isMMDS {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (m : ℕ) : Prop :=
  singletonDefect C = (m : ℤ) ∧ singletonDefect (dualCode C) = (m : ℤ)

/-- Theorem 3.1 -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ), 0 < t → h < k → k + t ≤ n →
    k ≤ Fintype.card F →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i, v i ≠ 0) →
    ∀ (η : F), η ≠ 0 →
    ∀ c : Fin n → F, c ∈ tgrsCode k α v t h η ↔
      ∀ r : Fin (n - k), ∑ j : Fin n, pcmEntry k α v t h η r j * c j = 0

/-- Theorem 4.1 -/
def claim_2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ), n = 2 * k → 4 ≤ k → 1 ≤ t →
    k - 1 + t ≤ n → h < k → k ≤ Fintype.card F →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i, v i ≠ 0) →
    ∀ (η : F), η ≠ 0 →
    ((h + t = k ∧
        (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uW α i = lam) ∧
        ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
          2 - η * sigmaC α (n - (2 * t - 1)) = 0)) →
      tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η)) ∧
    (t ≤ h → tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) →
      h + t = k ∧
        (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / uW α i = lam) ∧
        ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
          2 - η * sigmaC α (n - (2 * t - 1)) = 0))

/-- Theorem 4.2 -/
def claim_3 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
    ∀ (K : Subfield F), Nat.card K = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 →
    ∀ (v : Fin (2 ^ s) → F),
      (∀ i, v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
    ∃ m' : ℕ, m' ≤ t ∧
      tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η =
        dualCode (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
      isMMDS (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) m'

/-- Corollary 4.1 -/
def claim_4 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
    ∀ (K : Subfield F), Nat.card K = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 → η ∉ K →
    ∀ (v : Fin (2 ^ s) → F),
      (∀ i, v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
    tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η =
        dualCode (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
      isMMDS (tgrsCode (2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) 0

/-- Theorem 4.6 -/
def claim_5 : Prop :=
  ∀ (p t s m : ℕ), Nat.Prime p → Odd p → 0 < t → 0 < s → 0 < m → 2 ∣ m → s ∣ m / 2 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ m →
    ∀ (K : Subfield F), Nat.card K = p ^ s →
    ∀ (β : F), β ≠ 0 → β ∉ K →
    ∀ (η : F), η = -2 * β⁻¹ →
    ∀ (α : Fin (p ^ s - 1) → F), Function.Injective α →
      Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a } →
    ∀ (v : Fin (p ^ s - 1) → F), (∀ i, v i ^ 2 = (α i)⁻¹) →
    tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η =
      dualCode (tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η)

/-! ## 证伪 -/

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro H
  let α : Fin 6 → ZMod 7 := fun i => (i.val : ZMod 7)
  let v : Fin 6 → ZMod 7 := fun _ => 1
  have hα : Function.Injective α := by decide +kernel
  have hk : 4 ≤ Fintype.card (ZMod 7) := by rw [ZMod.card]; omega
  have hc := (H (ZMod 7) 6 4 1 1 (by omega) (by omega) (by omega) hk α v hα
    (fun _ => one_ne_zero) 1 one_ne_zero
    (Matrix.mulVec (tgrsGen 4 α v 1 1 1) (Pi.single 3 1))).mp ⟨Pi.single 3 1, rfl⟩ ⟨1, by omega⟩
  revert hc
  decide +kernel

/-- 小工具：生成矩阵 M 满足 MᵀM = 0 且 M L + K Mᵀ = 1 时，它张成的码自对偶。 -/
theorem range_eq_dual_of_matrix {F : Type} [Field F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F)
    (L : Matrix (Fin k) (Fin n) F) (K : Matrix (Fin n) (Fin k) F)
    (h1 : Mᵀ * M = 0) (h2 : M * L + K * Mᵀ = 1) :
    LinearMap.range (Matrix.mulVecLin M) = dualCode (LinearMap.range (Matrix.mulVecLin M)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change (M *ᵥ a) ⬝ᵥ (M *ᵥ b) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, h1,
      Matrix.vecMul_zero, zero_dotProduct]
  · intro c hc
    have horth : Mᵀ *ᵥ c = 0 := by
      funext r
      have := hc (M *ᵥ Pi.single r 1) ⟨_, rfl⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm]
        using this
    refine ⟨L *ᵥ c, ?_⟩
    change M *ᵥ (L *ᵥ c) = c
    calc M *ᵥ (L *ᵥ c) = (M * L + K * Mᵀ) *ᵥ c := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, horth,
            Matrix.mulVec_zero, add_zero]
      _ = c := by rw [h2, Matrix.one_mulVec]

theorem refute_claim_2 : ¬ claim_2 := by
  intro H
  let α : Fin 8 → ZMod 23 := ![2, 4, 6, 10, 12, 16, 17, 22]
  let v : Fin 8 → ZMod 23 := ![2, 8, 5, 8, 8, 5, 11, 1]
  let L : Matrix (Fin 4) (Fin 8) (ZMod 23) :=
    !![16, 12, 21, 17, 0, 0, 0, 0;
       4, 1, 7, 8, 0, 0, 0, 0;
       2, 20, 1, 22, 0, 0, 0, 0;
       17, 4, 9, 12, 0, 0, 0, 0]
  let K : Matrix (Fin 8) (Fin 4) (ZMod 23) :=
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
       12, 14, 6, 14; 15, 6, 22, 5; 17, 19, 19, 2; 11, 17, 1, 2]
  have hα : Function.Injective α := by decide +kernel
  have hv : ∀ i, v i ≠ 0 := by decide +kernel
  have h1 : (tgrsGen 4 α v 3 3 4)ᵀ * tgrsGen 4 α v 3 3 4 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply]
    revert i j; decide +kernel
  have h2 : tgrsGen 4 α v 3 3 4 * L + K * (tgrsGen 4 α v 3 3 4)ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply]
    revert i j; decide +kernel
  have hSD := range_eq_dual_of_matrix _ L K h1 h2
  have hk : 4 ≤ Fintype.card (ZMod 23) := by rw [ZMod.card]; omega
  have := (H (ZMod 23) 8 4 3 3 rfl le_rfl (by omega) (by omega) (by omega) hk α v hα hv 4
    (by decide)).2 le_rfl hSD
  omega

/-- 小工具：v 全为 0 时（n ≥ 1）码是零码，对偶是全空间，不自对偶。 -/
theorem not_selfDual_of_v_zero {F : Type} [Field F] {n : ℕ} (k : ℕ) (α v : Fin n → F)
    (t h : ℕ) (η : F) (hv : ∀ i, v i = 0) (i0 : Fin n) :
    tgrsCode k α v t h η ≠ dualCode (tgrsCode k α v t h η) := by
  intro hSD
  have hmem : (Pi.single i0 1 : Fin n → F) ∈ dualCode (tgrsCode k α v t h η) := by
    rintro _ ⟨a, rfl⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [tgrsGen, Matrix.mulVec, dotProduct, hv]
  rw [← hSD] at hmem
  obtain ⟨a, ha⟩ := hmem
  have := congr_fun ha i0
  simp [tgrsGen, Matrix.mulVec, dotProduct, hv] at this

/-- F_64 ⊃ F_8 这一组实例里，印刷版的 v_i = Σ_{j≠i} (α_i-α_j)^{-2^{m-1}} 全为 0。 -/
theorem gf64_instance :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ 6 ∧
    ∃ (K : Subfield F), Nat.card K = 2 ^ 3 ∧
    ∃ (α : Fin (2 ^ 3) → F), Function.Injective α ∧ Set.range α = (K : Set F) ∧
    ∃ (η : F), η ≠ 0 ∧ η ∉ K ∧
    ∀ i, (∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (6 - 1)))⁻¹) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 6
  let E := GaloisField 2 3
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype E := Fintype.ofFinite E
  have hF : Fintype.card F = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 6 (by norm_num)
  have hE : Nat.card E = 2 ^ 3 := GaloisField.card 2 3 (by norm_num)
  have hdvd : Module.finrank (ZMod 2) E ∣ Module.finrank (ZMod 2) F := by
    rw [GaloisField.finrank 2 (by norm_num : (3 : ℕ) ≠ 0),
      GaloisField.finrank 2 (by norm_num : (6 : ℕ) ≠ 0)]
    norm_num
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let K : Subfield F := φ.toRingHom.fieldRange
  have hK : Nat.card K = 2 ^ 3 := by
    rw [← hE]
    exact (Nat.card_congr (Equiv.ofInjective φ φ.toRingHom.injective)).symm
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ 3 := by rw [← Nat.card_eq_fintype_card, hK]
  obtain ⟨η, hηK⟩ : ∃ η : F, η ∉ K := by
    by_contra hall
    push Not at hall
    have hle : Nat.card F ≤ Nat.card K :=
      Nat.card_le_card_of_surjective (fun x : K => (x : F)) (fun y => ⟨⟨y, hall y⟩, rfl⟩)
    rw [hK, Nat.card_eq_fintype_card, hF] at hle
    norm_num at hle
  have hη0 : η ≠ 0 := fun h => hηK (h ▸ K.zero_mem)
  let e : K ≃ Fin (2 ^ 3) := Fintype.equivFinOfCardEq hKc
  let α : Fin (2 ^ 3) → F := fun i => ((e.symm i : K) : F)
  have hα : Function.Injective α := fun i j h => e.symm.injective (Subtype.ext h)
  have hαr : Set.range α = (K : Set F) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [α]⟩
  have hsumK : ∀ x : K, ∑ y : K, ((x - y)⁻¹) ^ (2 ^ (6 - 1)) = 0 := by
    intro x
    have h1 : ∑ y : K, ((x - y)⁻¹) ^ (2 ^ (6 - 1)) = ∑ y : K, (y⁻¹) ^ (2 ^ (6 - 1)) :=
      Equiv.sum_comp (Equiv.subLeft x) (fun y : K => (y⁻¹) ^ (2 ^ (6 - 1)))
    have h2 : ∑ y : K, (y⁻¹) ^ (2 ^ (6 - 1)) = ∑ y : K, y ^ (2 ^ (6 - 1)) :=
      Equiv.sum_comp (Equiv.inv K) (fun y : K => y ^ (2 ^ (6 - 1)))
    rw [h1, h2]
    have hp : ∀ y : K, y ^ (2 ^ (6 - 1)) = y ^ 4 := by
      intro y
      have h8 : y ^ 8 = y := by
        have := FiniteField.pow_card y
        rwa [hKc] at this
      calc y ^ (2 ^ (6 - 1)) = (y ^ 8) ^ 4 := by rw [← pow_mul]; norm_num
        _ = y ^ 4 := by rw [h8]
    simp only [hp]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by rw [hKc]; norm_num)
  refine ⟨F, inferInstance, inferInstance, hF, K, hK, α, hα, hαr, η, hη0, hηK, ?_⟩
  intro i
  simp only [← inv_pow]
  rw [Finset.sum_erase _ (by simp)]
  have hc : ∀ j : Fin (2 ^ 3), ((α i - α j)⁻¹) ^ (2 ^ (6 - 1)) =
      ((((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1)) : K) : F) := by
    intro j
    simp [α]
  simp only [hc]
  have hz : (∑ j : Fin (2 ^ 3), ((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1))) = 0 := by
    rw [Equiv.sum_comp e.symm (fun y : K => ((e.symm i - y)⁻¹) ^ (2 ^ (6 - 1)))]
    exact hsumK _
  have hz' := congrArg (fun z : K => (z : F)) hz
  simp only [Subfield.coe_zero] at hz'
  rw [← hz']
  exact (map_sum K.subtype (fun j => ((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1))) Finset.univ).symm

theorem refute_claim_3 : ¬ claim_3 := by
  intro H
  obtain ⟨F, _, _, hF, K, hK, α, hα, hαr, η, hη0, -, hv⟩ := gf64_instance
  obtain ⟨_, -, hSD, -⟩ := H 1 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num) F hF K hK α hα hαr η hη0 _ (fun _ => rfl)
  exact not_selfDual_of_v_zero _ α _ _ _ η hv 0 hSD

theorem refute_claim_4 : ¬ claim_4 := by
  intro H
  obtain ⟨F, _, _, hF, K, hK, α, hα, hαr, η, hη0, hηK, hv⟩ := gf64_instance
  obtain ⟨hSD, -⟩ := H 1 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num) F hF K hK α hα hαr η hη0 hηK _ (fun _ => rfl)
  exact not_selfDual_of_v_zero _ α _ _ _ η hv 0 hSD

theorem refute_claim_5 : ¬ claim_5 := by
  intro H
  let F := GaloisField 3 4
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hF : Fintype.card F = 3 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 4 (by omega)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) = -1 := by
    have : (2 : F) + 1 = 0 := by norm_num; exact h3
    exact eq_neg_of_add_eq_zero_left this
  have hneg2 : (-2 : F) = 1 := by rw [h2, neg_neg]
  have h1neneg1 : (1 : F) ≠ -1 := by
    intro h
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = 1 + 1 := by norm_num
        _ = 1 + -1 := by rw [← h]
        _ = 0 := add_neg_cancel 1
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = 3 - 2 := by norm_num
        _ = 0 - 0 := by rw [h3, h20]
        _ = 0 := sub_self 0
    exact one_ne_zero h10
  let K : Subfield F := ⊥
  let f : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  have hK_eq : f.fieldRange = K := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      fin_cases a
      · change f 0 ∈ K; rw [map_zero]; exact zero_mem K
      · change f 1 ∈ K; rw [map_one]; exact one_mem K
      · change f (1 + 1) ∈ K
        rw [map_add, map_one]
        exact add_mem (one_mem K) (one_mem K)
    · exact bot_le
  have hK_mem : ∀ x : F, x ∈ K ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    rw [← hK_eq]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · left; change f 0 = 0; exact map_zero f
      · right; left; change f 1 = 1; exact map_one f
      · right; right
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, map_zero f⟩
      · exact ⟨1, map_one f⟩
      · refine ⟨2, ?_⟩
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
  have hK : Nat.card K = 3 ^ 1 := by
    have hcard_range : Nat.card (Set.range f) = Nat.card (ZMod 3) :=
      Nat.card_congr (Equiv.ofInjective f f.injective).symm
    have hset : (K : Set F) = Set.range f := by
      rw [← hK_eq]; rfl
    rw [show Nat.card K = Nat.card (K : Set F) from rfl, hset, hcard_range, Nat.card_zmod]
    norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 80 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hF] at h1
    omega
  let β : F := ((g ^ 20 : Fˣ) : F)
  have hβ0 : β ≠ 0 := Units.ne_zero _
  have hβ2 : β ^ 2 = -1 := by
    have hsq : ((g ^ 40 : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 40 * 2 = 80 by omega, ← hord,
        pow_orderOf_eq_one, Units.val_one]
    have hne1 : ((g ^ 40 : Fˣ) : F) ≠ 1 := by
      intro h
      have h1 : (g ^ 40 : Fˣ) = 1 := Units.ext h
      have hdvd : orderOf g ∣ 40 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      omega
    have hval : ((g ^ 40 : Fˣ) : F) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hpow : β ^ 2 = ((g ^ 40 : Fˣ) : F) := by
      dsimp only [β]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hpow, hval]
  have hβK : β ∉ K := by
    rw [hK_mem]
    rintro (h | h | h)
    · exact hβ0 h
    · have : (-1 : F) = 1 := by rw [← hβ2, h, one_pow]
      exact h1neneg1 this.symm
    · have : (-1 : F) = 1 := by rw [← hβ2, h]; ring
      exact h1neneg1 this.symm
  have hsq_of_pow8 : ∀ u : Fˣ, u ^ 8 = 1 → ∃ w : F, w ^ 2 = (u : F)⁻¹ := by
    intro u hu8
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hk8 : g ^ (k * 8) = 1 := by
      rw [zpow_mul, hk, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, hu8]
    have hdvd : (orderOf g : ℤ) ∣ k * 8 := orderOf_dvd_iff_zpow_eq_one.mpr hk8
    rw [hord] at hdvd
    obtain ⟨r, hr⟩ := hdvd
    have hk_eq : k = 5 * r + 5 * r := by omega
    refine ⟨((g ^ (-(5 * r)) : Fˣ) : F), ?_⟩
    have hu_inv : u⁻¹ = g ^ (-(5 * r)) * g ^ (-(5 * r)) := by
      rw [← zpow_add, ← hk, hk_eq, ← zpow_neg]
      congr 1; omega
    have : ((g ^ (-(5 * r)) : Fˣ) : F) ^ 2 = ((u⁻¹ : Fˣ) : F) := by
      rw [sq, ← Units.val_mul, ← hu_inv]
    simpa [Units.val_inv_eq_inv_val] using this
  have hβp1_ne : β + 1 ≠ 0 := by
    intro h
    have : β = -1 := eq_neg_of_add_eq_zero_left h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inr this)))
  have hβm1_ne : β - 1 ≠ 0 := by
    intro h
    have : β = 1 := sub_eq_zero.mp h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inl this)))
  have hβp1_pow8 : (Units.mk0 (β + 1) hβp1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β + 1) ^ 2 = 2 * β := by
      linear_combination hβ2
    have h4 : (β + 1) ^ 4 = -1 := by
      calc (β + 1) ^ 4 = ((β + 1) ^ 2) ^ 2 := by ring
        _ = (2 * β) ^ 2 := by rw [hsq1]
        _ = (-1 * β) ^ 2 := by rw [h2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β + 1) ^ 8 = ((β + 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  have hβm1_pow8 : (Units.mk0 (β - 1) hβm1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β - 1) ^ 2 = -2 * β := by
      linear_combination hβ2
    have h4 : (β - 1) ^ 4 = -1 := by
      calc (β - 1) ^ 4 = ((β - 1) ^ 2) ^ 2 := by ring
        _ = (-2 * β) ^ 2 := by rw [hsq1]
        _ = (1 * β) ^ 2 := by rw [hneg2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β - 1) ^ 8 = ((β - 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  obtain ⟨v0, hv0⟩ := hsq_of_pow8 (Units.mk0 (β + 1) hβp1_ne) hβp1_pow8
  obtain ⟨v1, hv1⟩ := hsq_of_pow8 (Units.mk0 (β - 1) hβm1_ne) hβm1_pow8
  let α : Fin 2 → F := ![β + 1, β - 1]
  let v : Fin 2 → F := ![v0, v1]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change β + 1 = β - 1 at hij
      have : (1 : F) = -1 := by linear_combination hij
      exact h1neneg1 this
    · exfalso
      change β - 1 = β + 1 at hij
      have : (1 : F) = -1 := by linear_combination -hij
      exact h1neneg1 this
    · rfl
  have hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a } := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, hK_mem]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, Or.inr (Or.inl rfl), one_ne_zero, rfl⟩
      · exact ⟨-1, Or.inr (Or.inr rfl), neg_ne_zero.mpr one_ne_zero, by
          change β - 1 = β + -1; ring⟩
    · rintro ⟨a, ha, ha0, rfl⟩
      rcases ha with rfl | rfl | rfl
      · exact absurd rfl ha0
      · exact ⟨0, rfl⟩
      · exact ⟨1, by change β - 1 = β + -1; ring⟩
  have hv : ∀ i : Fin 2, v i ^ 2 = (α i)⁻¹ := by
    intro i
    fin_cases i
    · exact hv0
    · exact hv1
  let η : F := -2 * β⁻¹
  have hη_val : η = -β := by
    have hβinv : β⁻¹ = -β := by
      apply inv_eq_of_mul_eq_one_right
      calc β * -β = -(β ^ 2) := by ring
        _ = -(-1) := by rw [hβ2]
        _ = 1 := neg_neg 1
    dsimp only [η]
    rw [hneg2, one_mul, hβinv]
  have hSD : tgrsCode 1 α v 1 0 η = dualCode (tgrsCode 1 α v 1 0 η) :=
    H 3 1 1 4 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
      ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ F hF K hK β hβ0 hβK η rfl α hα_inj hα_range v hv
  let c : Fin 2 → F := tgrsGen 1 α v 1 0 η *ᵥ (fun _ => 1)
  have hc_mem : c ∈ tgrsCode 1 α v 1 0 η := ⟨fun _ => 1, rfl⟩
  have hc_dual : c ∈ dualCode (tgrsCode 1 α v 1 0 η) := by
    rw [← hSD]; exact hc_mem
  have hsum0 : ∑ j : Fin 2, c j * c j = 0 := hc_dual c hc_mem
  have hcj : ∀ j : Fin 2, c j = v j * (1 + η * α j) := by
    intro j
    simp [c, tgrsGen, Matrix.mulVec, dotProduct]
  have hc0 : c 0 = v0 * -(β + 1) := by
    rw [hcj]
    change v0 * (1 + η * (β + 1)) = v0 * -(β + 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hc1 : c 1 = v1 * (β - 1) := by
    rw [hcj]
    change v1 * (1 + η * (β - 1)) = v1 * (β - 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hpair : ∑ j : Fin 2, c j * c j = c 0 * c 0 + c 1 * c 1 :=
    Fin.sum_univ_two _
  rw [hpair, hc0, hc1] at hsum0
  have hterm0 : v0 * -(β + 1) * (v0 * -(β + 1)) = β + 1 := by
    calc v0 * -(β + 1) * (v0 * -(β + 1)) = v0 ^ 2 * (β + 1) * (β + 1) := by ring
      _ = (β + 1)⁻¹ * (β + 1) * (β + 1) := by rw [hv0]; rfl
      _ = 1 * (β + 1) := by rw [inv_mul_cancel₀ hβp1_ne]
      _ = β + 1 := one_mul _
  have hterm1 : v1 * (β - 1) * (v1 * (β - 1)) = β - 1 := by
    calc v1 * (β - 1) * (v1 * (β - 1)) = v1 ^ 2 * (β - 1) * (β - 1) := by ring
      _ = (β - 1)⁻¹ * (β - 1) * (β - 1) := by rw [hv1]; rfl
      _ = 1 * (β - 1) := by rw [inv_mul_cancel₀ hβm1_ne]
      _ = β - 1 := one_mul _
  rw [hterm0, hterm1] at hsum0
  have h2β : (2 : F) * β = 0 := by linear_combination hsum0
  rw [h2, neg_one_mul, neg_eq_zero] at h2β
  exact hβ0 h2β

end Audit.A4065
