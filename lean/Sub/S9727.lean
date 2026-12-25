import Mathlib
import Audit.A3351

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9727

open Audit.A3351

/-! ## 单位根共轭引理（借鉴 A3351 已验证版本） -/

lemma xi_pow_q {q : ℕ} (hq : q ≠ 0) : (xi q) ^ q = 1 := by
  unfold xi
  rw [← Complex.exp_nat_mul]
  have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
  have heq : ((q : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((q : ℕ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I := by field_simp
  rw [heq, Complex.exp_two_pi_mul_I]

lemma star_xi {q : ℕ} (hq : q ≠ 0) : star (xi q) = (xi q) ^ (q - 1) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
  have hstar : star (xi q)
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) := by
    unfold xi
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hpow : (xi q) ^ (q - 1)
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) := by
    unfold xi
    rw [← Complex.exp_nat_mul]
    have h1 : (((q - 1 : ℕ)) : ℂ) = (q : ℂ) - 1 := by
      rw [Nat.cast_sub hq1]; simp
    have heq : (((q - 1 : ℕ)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
        = -(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I := by
      have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
      rw [h1]; field_simp; ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hstar, hpow]

lemma star_xi_pow_val {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    star ((xi q) ^ x.val) = (xi q) ^ (-x).val := by
  haveI : NeZero q := ⟨by omega⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hlt : x.val < q := ZMod.val_lt x
    have hpow : (xi q) ^ q = 1 := xi_pow_q (by omega)
    have hmul1 : (xi q) ^ (q - 1) * (xi q) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hq]; exact hpow
    have hstarinv : (xi q) ^ (q - 1) = (xi q)⁻¹ := eq_inv_of_mul_eq_one_left hmul1
    have hmul2 : (xi q) ^ (q - x.val) * (xi q) ^ x.val = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]; exact hpow
    have h2 : (xi q) ^ (q - x.val) = ((xi q) ^ x.val)⁻¹ := eq_inv_of_mul_eq_one_left hmul2
    rw [ZMod.neg_val, if_neg hx]
    rw [star_pow, star_xi (by omega), hstarinv, inv_pow, h2]

-- 关键：(xi q)^((x-y).val) = (xi q)^x.val * star((xi q)^y.val)
lemma xi_pow_sub {q : ℕ} (hq : 0 < q) (x y : ZMod q) :
    (xi q) ^ (x - y).val = (xi q) ^ x.val * star ((xi q) ^ y.val) := by
  rw [star_xi_pow_val hq y, ← pow_add]
  haveI : NeZero q := ⟨by omega⟩
  have hpow : (xi q) ^ q = 1 := xi_pow_q (by omega)
  have hz : ((x - y).val : ZMod q) = ((x.val + (-y).val : ℕ) : ZMod q) := by
    simp [sub_eq_add_neg]
  have hcong : (x - y).val % q = (x.val + (-y).val) % q :=
    (ZMod.natCast_eq_natCast_iff' _ _ q).mp hz
  have h1 := pow_eq_pow_mod (x - y).val hpow
  have h2 := pow_eq_pow_mod (x.val + (-y).val) hpow
  rw [h1, h2, hcong]



/-! ## Gram 矩阵展开 -/

/-- 每个集合 i 在频率 1（Z=1）处的 N 维复向量。 -/
noncomputable def uVec {q M N L : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q)
    (i : Fin M) (n : Fin N) : ℂ :=
  ∑ t ∈ Finset.range L, (xi q) ^ (fam i n t).val

lemma gram_expand {q M N L : ℕ} (hq : 0 < q)
    (fam : Fin M → Fin N → ℕ → ZMod q) (i j : Fin M) (n : Fin N) :
    uVec (L := L) fam i n * star (uVec (L := L) fam j n)
      = ∑ t ∈ Finset.range L, ∑ s ∈ Finset.range L,
          (xi q) ^ ((fam i n t - fam j n s).val) := by
  unfold uVec
  rw [star_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  exact (xi_pow_sub hq (fam i n t) (fam j n s)).symm



/-! ## 纯组合：正方形拆两个三角 -/

lemma sum_square_filter {L : ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ t ∈ Finset.range L, ∑ s ∈ Finset.range L, F t s)
    = (∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 ≤ p.2), F p.1 p.2)
      + (∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => ¬ p.1 ≤ p.2), F p.1 p.2) := by
  rw [Finset.sum_filter_add_sum_filter_not (Finset.range L ×ˢ Finset.range L)
        (fun p : ℕ × ℕ => p.1 ≤ p.2) (fun p => F p.1 p.2)]
  rw [Finset.sum_product]

lemma sum_tri_le {L : ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ τ ∈ Finset.range L, ∑ i ∈ Finset.range (L - τ), F i (i + τ))
    = ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 ≤ p.2), F p.1 p.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (x.2, x.2 + x.1))
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · constructor <;> omega
    · omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨a₁, b₁⟩
    rcases x₂ with ⟨a₂, b₂⟩
    simp only at heq ⊢
    have hb : b₁ = b₂ := congrArg Prod.fst heq
    have hsum : b₁ + a₁ = b₂ + a₂ := congrArg Prod.snd heq
    have ha : a₁ = a₂ := by omega
    subst b₂
    subst a₂
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases p with ⟨t, s⟩
    simp only at hp
    rcases hp with ⟨⟨ht, hs⟩, hle⟩
    refine ⟨⟨s - t, t⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      constructor <;> omega
    · simp only
      congr 1 <;> omega
  · intro x hx
    rfl

lemma sum_tri_lt {L : ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ u ∈ Finset.Ico 1 L, ∑ i ∈ Finset.range (L - u), F (i + u) i)
    = ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => ¬ p.1 ≤ p.2), F p.1 p.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (x.2 + x.1, x.2))
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · constructor <;> omega
    · omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨a₁, b₁⟩
    rcases x₂ with ⟨a₂, b₂⟩
    simp only at heq ⊢
    have hsum : b₁ + a₁ = b₂ + a₂ := congrArg Prod.fst heq
    have hb : b₁ = b₂ := congrArg Prod.snd heq
    have ha : a₁ = a₂ := by omega
    subst b₂
    subst a₂
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases p with ⟨t, s⟩
    simp only at hp
    rcases hp with ⟨⟨ht, hs⟩, hnle⟩
    refine ⟨⟨t - s, s⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
      constructor
      · constructor <;> omega
      · omega
    · simp only
      congr 1 <;> omega
  · intro x hx
    simp only [add_comm]



/-! ## corrSet 与两个三角和 -/

lemma corr_of_nonneg {q : ℕ} (a b : ℕ → ZMod q) (L τ : ℕ) :
    corr a b L (τ : ℤ) = corrPos a b L τ := by
  unfold corr
  rw [if_pos (by exact_mod_cast (Nat.zero_le τ) : (0 : ℤ) ≤ (τ : ℤ))]
  simp

lemma corr_of_neg {q : ℕ} (a b : ℕ → ZMod q) (L u : ℕ) (hu : 1 ≤ u) :
    corr a b L (-(u : ℤ)) =
      ∑ i ∈ Finset.range (L - u), (xi q) ^ ((a (i + u) - b i).val) := by
  unfold corr
  rw [if_neg (by omega : ¬ (0 : ℤ) ≤ -(u : ℤ))]
  simp

lemma corrSet_pos {q M N L : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (i j : Fin M) :
    (∑ τ ∈ Finset.range L, corrSet (fam i) (fam j) L (τ : ℤ))
    = ∑ n : Fin N, ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 ≤ p.2),
        (xi q) ^ ((fam i n p.1 - fam j n p.2).val) := by
  unfold corrSet
  simp_rw [corr_of_nonneg]
  unfold corrPos
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  exact sum_tri_le (fun t s => (xi q) ^ ((fam i n t - fam j n s).val))

lemma corrSet_neg {q M N L : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (i j : Fin M) :
    (∑ u ∈ Finset.Ico 1 L, corrSet (fam i) (fam j) L (-(u : ℤ)))
    = ∑ n : Fin N, ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => ¬ p.1 ≤ p.2),
        (xi q) ^ ((fam i n p.1 - fam j n p.2).val) := by
  unfold corrSet
  have hpoint : ∀ u ∈ Finset.Ico 1 L,
      (∑ n : Fin N, corr (fam i n) (fam j n) L (-(u : ℤ)))
      = ∑ n : Fin N, ∑ k ∈ Finset.range (L - u),
          (xi q) ^ ((fam i n (k + u) - fam j n k).val) := by
    intro u hu
    apply Finset.sum_congr rfl
    intro n hn
    exact corr_of_neg (fam i n) (fam j n) L u (Finset.mem_Ico.mp hu).1
  rw [Finset.sum_congr rfl hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  exact sum_tri_lt (fun t s => (xi q) ^ ((fam i n t - fam j n s).val))



/-! ## Gram 和 = N·L·δ_ij -/

lemma gram_sum {q M N L : ℕ} (hq : 0 < q) (hN : 0 < N) (hL : 0 < L)
    (fam : Fin M → Fin N → ℕ → ZMod q) (hM : IsMOCSS fam L) (i j : Fin M) :
    (∑ n : Fin N, uVec (L := L) fam i n * star (uVec (L := L) fam j n))
      = if i = j then ((N * L : ℕ) : ℂ) else 0 := by
  unfold IsMOCSS IsZCCS at hM
  rcases hM with ⟨hself0, hself, hcross⟩
  simp_rw [gram_expand hq]
  simp_rw [sum_square_filter]
  rw [Finset.sum_add_distrib]
  rw [← corrSet_pos fam i j, ← corrSet_neg fam i j]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    simp only [↓reduceIte]
    have h1 : (∑ τ ∈ Finset.range L, corrSet (fam i) (fam i) L (τ : ℤ))
        = ((N * L : ℕ) : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · exact hself0 i
      · intro τ hτ hne
        have hτne : (τ : ℤ) ≠ 0 := by exact_mod_cast hne
        have hlt : (τ : ℤ).natAbs < L := by
          simpa using Finset.mem_range.mp hτ
        exact hself i (τ : ℤ) hτne hlt
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr hL)
    have h2 : (∑ u ∈ Finset.Ico 1 L, corrSet (fam i) (fam i) L (-(u : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
      have huL : u < L := (Finset.mem_Ico.mp hu).2
      have hne : -(u : ℤ) ≠ 0 := by omega
      have hlt : (-(u : ℤ)).natAbs < L := by
        simpa using huL
      exact hself i (-(u : ℤ)) hne hlt
    rw [h1, h2, add_zero]
  · simp only [if_neg hij]
    have h1 : (∑ τ ∈ Finset.range L, corrSet (fam i) (fam j) L (τ : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro τ hτ
      have hlt : (τ : ℤ).natAbs < L := by
        simpa using Finset.mem_range.mp hτ
      exact hcross i j hij (τ : ℤ) hlt
    have h2 : (∑ u ∈ Finset.Ico 1 L, corrSet (fam i) (fam j) L (-(u : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have huL : u < L := (Finset.mem_Ico.mp hu).2
      have hlt : (-(u : ℤ)).natAbs < L := by
        simpa using huL
      exact hcross i j hij (-(u : ℤ)) hlt
    rw [h1, h2, add_zero]



/-! ## 线性无关与最终上界 -/

lemma uVec_linearIndependent {q M N L : ℕ} (hq : 0 < q) (hN : 0 < N) (hL : 0 < L)
    (fam : Fin M → Fin N → ℕ → ZMod q) (hM : IsMOCSS fam L) :
    LinearIndependent ℂ (uVec (L := L) fam) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hpoint : ∀ n : Fin N, ∑ i : Fin M, g i * uVec (L := L) fam i n = 0 := by
    intro n
    have h := congrFun hg n
    simpa [Finset.sum_apply] using h
  have hzero : (∑ n : Fin N,
      (∑ i : Fin M, g i * uVec (L := L) fam i n) * star (uVec (L := L) fam j n)) = 0 := by
    simp [hpoint]
  have hexpand : (∑ n : Fin N,
      (∑ i : Fin M, g i * uVec (L := L) fam i n) * star (uVec (L := L) fam j n))
      = ∑ i : Fin M, g i * (∑ n : Fin N,
          uVec (L := L) fam i n * star (uVec (L := L) fam j n)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hexpand] at hzero
  simp_rw [gram_sum hq hN hL fam hM] at hzero
  rw [Finset.sum_eq_single j] at hzero
  · simp only [if_pos rfl] at hzero
    have hNL : (((N * L : ℕ) : ℂ) ≠ 0) := by
      exact_mod_cast (Nat.mul_pos hN hL).ne'
    exact (mul_eq_zero.mp hzero).resolve_right hNL
  · intro i hi hij
    simp [hij]
  · intro hj
    simp at hj

theorem prove_claim_2 : Audit.A3351.claim_2 := by
  intro q M N L hq hN hL fam hM
  have hLI := uVec_linearIndependent hq hN hL fam hM
  have hcard := LinearIndependent.fintype_card_le_finrank hLI
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  simpa using hcard

end Sub.S9727
