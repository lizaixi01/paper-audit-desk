import Mathlib

set_option autoImplicit false

namespace Audit.A2498

noncomputable def vecWt {F : Type} [Field F] {n : ℕ} (v : Fin n → F) : ℕ :=
  letI : DecidableEq F := Classical.decEq F
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

def vecCovers {F : Type} [Field F] {n : ℕ} (b a : Fin n → F) : Prop :=
  ∀ i : Fin n, b i ≠ 0 → a i ≠ 0

noncomputable def vecInter {F : Type} [Field F] {n : ℕ} (a b : Fin n → F) : Fin n → F :=
  letI : DecidableEq F := Classical.decEq F
  fun i => if a i = b i ∧ a i ≠ 0 then a i else 0

def isMinimalCode {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, vecCovers v u → ∃ a : F, v = a • u

def krawtchouk (q t x m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)

def lloyd (q k x m : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (k + 1), krawtchouk q t x m

noncomputable def zeta (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def dotProd3 {m : ℕ} (w x : Fin m → ZMod 3) : ZMod 3 :=
  ∑ i : Fin m, w i * x i

noncomputable def walsh3 {m : ℕ} (f : (Fin m → ZMod 3) → ZMod 3) (w : Fin m → ZMod 3) : ℂ :=
  ∑ x : Fin m → ZMod 3, zeta 3 ^ ((f x - dotProd3 w x).val)

def ternaryCodeMap {m : ℕ} (f : (Fin m → ZMod 3) → ZMod 3) :
    (ZMod 3 × (Fin m → ZMod 3)) →ₗ[ZMod 3] ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) where
  toFun p x := p.1 * f x.1 + dotProd3 p.2 x.1
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, dotProd3, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, dotProd3,
      RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]

def ternaryCode {m : ℕ} (f : (Fin m → ZMod 3) → ZMod 3) :
    Submodule (ZMod 3) ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) :=
  LinearMap.range (ternaryCodeMap f)

def gFun (m k : ℕ) (x : Fin m → ZMod 3) : ZMod 3 :=
  if 1 ≤ (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ∧
     (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ≤ k then 1 else 0

noncomputable def subWt {α : Type} [Fintype α] (v : α → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i : α => v i ≠ 0)).card

noncomputable def weightEnum {m : ℕ} (f : (Fin m → ZMod 3) → ZMod 3) : Polynomial ℕ :=
  letI : DecidableEq ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) := Classical.decEq _
  letI : Fintype (ternaryCode f) := Fintype.ofFinite _
  ∑ c : ternaryCode f, Polynomial.X ^ (subWt c.1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (wmin wmax : ℕ),
    (∀ c ∈ C, c ≠ 0 → wmin ≤ vecWt c ∧ vecWt c ≤ wmax) →
    (Fintype.card F - 1) * wmax < Fintype.card F * wmin →
    isMinimalCode C

def claim_2 : Prop :=
  ∀ (q m x k : ℕ), 0 < q → 1 ≤ m → 1 ≤ x → x ≤ m →
    lloyd q k x m = krawtchouk q k (x - 1) (m - 1)

def claim_3 : Prop :=
  ∀ (q m : ℕ), 0 < q → 0 < m →
    (∀ t : ℕ, krawtchouk q t 0 m = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ)) ∧
    (∀ t : ℕ, 1 ≤ t →
      krawtchouk q t 1 m =
        ((q : ℤ) - 1) ^ t * (Nat.choose (m - 1) t : ℤ) -
        ((q : ℤ) - 1) ^ (t - 1) * (Nat.choose (m - 1) (t - 1) : ℤ)) ∧
    (∀ t : ℕ, krawtchouk q t m m = (-1 : ℤ) ^ t * (Nat.choose m t : ℤ)) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) * krawtchouk q t (x + 1) m -
      ((x : ℤ) + ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) - (q : ℤ) * (t : ℤ)) * krawtchouk q t x m +
      (x : ℤ) * krawtchouk q t (x - 1) m = 0) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * krawtchouk q t x m =
      ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) * krawtchouk q x t m)

def claim_4 : Prop :=
  ∀ (q m x t : ℕ), 0 < q → 0 < m → x ≤ m → t ≤ m →
    krawtchouk q t x m ≤ krawtchouk q t 0 m

def claim_5 : Prop :=
  ∀ (q m x t : ℕ), 0 < q → 0 < m → x ≤ m → t ≤ m →
    |krawtchouk q t x m| ≤ ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ)

def claim_6 : Prop :=
  ∀ (q m x k : ℕ), 0 < q → 1 ≤ x → x ≤ m → 1 ≤ k → k ≤ m - 1 →
    |lloyd q k x m| ≤ ((q : ℤ) - 1) ^ k * (Nat.choose (m - 1) k : ℤ)

def claim_7 : Prop :=
  ∀ (q m t : ℕ) (hq : 2 ≤ q), 0 < m → t ≤ m →
    haveI : NeZero q := ⟨by omega⟩
    ∀ (u : Fin m → ZMod q),
      let i := (Finset.univ.filter (fun j : Fin m => u j ≠ 0)).card
      (∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q =>
          (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card = t),
        zeta q ^ ((∑ j : Fin m, u j * v j).val)) = (krawtchouk q t i m : ℂ)

def claim_8 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F),
    letI : DecidableEq F := Classical.decEq F
    (vecCovers b a ↔ (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecInter (c • a) b) = b) ∧
    (((∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecInter (c • a) b) = b) ↔
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (vecInter (c • a) b)) = vecWt b)

def claim_9 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F),
    letI : DecidableEq F := Classical.decEq F
    (Fintype.card F - 1) * (vecWt a + vecWt b) =
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (a + c • b)) +
      Fintype.card F * (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (vecInter (c • a) b))

def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F),
    letI : DecidableEq F := Classical.decEq F
    vecCovers b a ↔
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (a + c • b)) + vecWt b =
        (Fintype.card F - 1) * vecWt a

def claim_11 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)),
    letI : DecidableEq F := Classical.decEq F
    isMinimalCode C ↔
      ∀ a ∈ C, ∀ b ∈ C, LinearIndependent F ![a, b] →
        (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (a + c • b)) + vecWt b ≠
          (Fintype.card F - 1) * vecWt a

def claim_12 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (w1 w2 : ℕ),
    0 < w1 → w1 < w2 → w2 < n →
    (∀ c ∈ C, c ≠ 0 → vecWt c = w1 ∨ vecWt c = w2) →
    (∀ j : ℕ, 2 ≤ j → j ≤ Fintype.card F → j * w1 ≠ (j - 1) * w2) →
    isMinimalCode C

def claim_13 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (f : (Fin m → ZMod 3) → ZMod 3), f 0 = 0 →
      (∀ w : Fin m → ZMod 3, ∃ x : Fin m → ZMod 3, f x ≠ dotProd3 w x) →
      Module.finrank (ZMod 3) (ternaryCode f) = m + 1 ∧
      (∀ (u : ZMod 3) (v : Fin m → ZMod 3),
        (subWt (ternaryCodeMap f (u, v)) : ℝ) =
          if u = 0 then (if v = 0 then 0 else (3 ^ m - 3 ^ (m - 1) : ℝ))
          else if u = 1 then 2 * ((3 ^ (m - 1) : ℝ) - (walsh3 f (-v)).re / 3)
          else 2 * ((3 ^ (m - 1) : ℝ) - (walsh3 f v).re / 3))

def claim_14 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (f : (Fin m → ZMod 3) → ZMod 3), f 0 = 0 →
      (∀ w : Fin m → ZMod 3, ∃ x : Fin m → ZMod 3, f x ≠ dotProd3 w x) →
      ((∀ u ∈ ternaryCode f, ∀ v ∈ ternaryCode f,
          (∀ x, v x ≠ 0 → u x ≠ 0) → ∃ a : ZMod 3, v = a • u) ↔
        ∀ w1 w2 w3 : Fin m → ZMod 3,
          w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 → w1 + w2 + w3 = 0 →
          (walsh3 f w1).re + (walsh3 f w2).re - 2 * (walsh3 f w3).re ≠ (3 ^ m : ℝ) ∧
          (walsh3 f w1).re + (walsh3 f w2).re + (walsh3 f w3).re ≠ (3 ^ m : ℝ))

def claim_15 : Prop :=
  ∀ (m k : ℕ), 1 ≤ k → k ≤ m →
    Module.finrank (ZMod 3) (ternaryCode (gFun m k)) = m + 1 ∧
    (∀ (u : ZMod 3) (v : Fin m → ZMod 3),
      let i := (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card
      (subWt (ternaryCodeMap (gFun m k) (u, v)) : ℤ) =
        if u = 0 then (if v = 0 then 0 else (3 ^ m : ℤ) - 3 ^ (m - 1))
        else if v = 0 then ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ)
        else (3 ^ m : ℤ) - 3 ^ (m - 1) + lloyd 3 k i m - 1)

def claim_16 : Prop :=
  letI : Fintype (ternaryCode (gFun 7 2)) := Fintype.ofFinite _
  ((Finset.univ.image (fun c : ternaryCode (gFun 7 2) => subWt c.1)).filter (fun w => w ≠ 0)).card = 5

def claim_17 : Prop :=
  ∀ (m k : ℕ), 5 ≤ m → 2 ≤ k → k ≤ (m - 1) / 2 →
    let wmin := ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j
    let wmax := 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k - 1
    (∀ c ∈ ternaryCode (gFun m k), c ≠ 0 → wmin ≤ subWt c ∧ subWt c ≤ wmax) ∧
    (∃ c ∈ ternaryCode (gFun m k), subWt c = wmin) ∧
    (∃ c ∈ ternaryCode (gFun m k), subWt c = wmax) ∧
    (3 * wmin ≤ 2 * wmax ↔
      3 * wmin ≤ 2 * (3 ^ m - 3 ^ (m - 1)) + 2 ^ (k + 1) * Nat.choose (m - 1) k - 2)

def claim_18 : Prop :=
  ∀ (m k i : ℕ), 5 ≤ m → 2 ≤ k → k ≤ (m - 1) / 2 → 1 ≤ i → i ≤ m →
    (∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ)) ≠ -2 * (lloyd 3 k i m - 1)

def claim_19 : Prop :=
  ∀ (m k : ℕ), 5 ≤ m → 2 ≤ k → k ≤ (m - 1) / 2 →
    let wmin := ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j
    let wmax := 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k - 1
    (∀ u ∈ ternaryCode (gFun m k), ∀ v ∈ ternaryCode (gFun m k),
      (∀ x, v x ≠ 0 → u x ≠ 0) → ∃ a : ZMod 3, v = a • u) ∧
    (∀ c ∈ ternaryCode (gFun m k), c ≠ 0 → wmin ≤ subWt c ∧ subWt c ≤ wmax) ∧
    (∃ c ∈ ternaryCode (gFun m k), subWt c = wmin) ∧
    (∃ c ∈ ternaryCode (gFun m k), subWt c = wmax) ∧
    (3 * wmin ≤ 2 * wmax ↔
      3 * wmin ≤ 2 * (3 ^ m - 3 ^ (m - 1)) + 2 ^ (k + 1) * Nat.choose (m - 1) k - 2)

def claim_20 : Prop :=
  ∀ (m : ℕ), 5 ≤ m →
    let wmin := ∑ j ∈ Finset.Icc 1 2, 2 ^ j * Nat.choose m j
    let wmax := 3 ^ m - 3 ^ (m - 1) + 2 ^ 2 * Nat.choose (m - 1) 2 - 1
    (∀ u ∈ ternaryCode (gFun m 2), ∀ v ∈ ternaryCode (gFun m 2),
      (∀ x, v x ≠ 0 → u x ≠ 0) → ∃ a : ZMod 3, v = a • u) ∧
    (∀ c ∈ ternaryCode (gFun m 2), c ≠ 0 → wmin ≤ subWt c ∧ subWt c ≤ wmax) ∧
    3 * wmin < 2 * wmax

def claim_21 : Prop :=
  weightEnum (gFun 5 2) =
    1 + Polynomial.C 2 * Polynomial.X ^ 50 + Polynomial.C 320 * Polynomial.X ^ 158 +
    Polynomial.C 242 * Polynomial.X ^ 162 + Polynomial.C 144 * Polynomial.X ^ 167 +
    Polynomial.C 20 * Polynomial.X ^ 185

def claim_22 : Prop :=
  weightEnum (gFun 7 2) =
    1 + Polynomial.C 2 * Polynomial.X ^ 98 +
    Polynomial.C (1344 ^ 1451) + Polynomial.C (1120 ^ 1454) + Polynomial.C (896 ^ 1457) +
    Polynomial.C 2186 * Polynomial.X ^ 1458 + Polynomial.C 560 * Polynomial.X ^ 1466 +
    Polynomial.C 256 * Polynomial.X ^ 1472 + Polynomial.C 168 * Polynomial.X ^ 1487 +
    Polynomial.C 28 * Polynomial.X ^ 1517

theorem prove_claim_8 : claim_8 := by
  intro F _ _ n a b
  classical
  set S := Finset.univ.filter (fun c : F => c ≠ 0) with hS_def
  have hcoord : ∀ i : Fin n,
      (∑ c ∈ S, vecInter (c • a) b i) = if a i ≠ 0 then b i else 0 := by
    intro i
    by_cases ha : a i = 0
    · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro c _
      simp [vecInter, ha]
    · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hb : b i = 0
      · simp only [hb]
        apply Finset.sum_eq_zero
        intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        simp [vecInter, hb, mul_ne_zero hc0 ha]
      · have hmem : b i / a i ∈ S := by
          simp [hS_def, div_ne_zero hb ha]
        rw [Finset.sum_eq_single (b i / a i)]
        · simp [vecInter, div_mul_cancel₀ _ ha, hb]
        · intro c hc hne
          have : c * a i ≠ b i := fun heq => hne (by rw [← heq, mul_div_cancel_right₀ _ ha])
          simp [vecInter, this]
        · intro hnot; exact absurd hmem hnot
  have hwt_coord : ∀ i : Fin n,
      (∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then (1 : ℕ) else 0) =
      if a i ≠ 0 ∧ b i ≠ 0 then 1 else 0 := by
    intro i
    by_cases ha : a i = 0
    · simp only [ha, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro c _
      simp [vecInter, ha]
    · by_cases hb : b i = 0
      · simp only [hb, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        simp [vecInter, hb, mul_ne_zero hc0 ha]
      · simp only [ha, hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hmem : b i / a i ∈ S := by simp [hS_def, div_ne_zero hb ha]
        rw [Finset.sum_eq_single (b i / a i)]
        · simp [vecInter, div_mul_cancel₀ _ ha, hb]
        · intro c hc hne
          have : c * a i ≠ b i := fun heq => hne (by rw [← heq, mul_div_cancel_right₀ _ ha])
          simp [vecInter, this]
        · intro hnot; exact absurd hmem hnot
  have hsum_wt : (∑ c ∈ S, vecWt (vecInter (c • a) b)) =
      (Finset.univ.filter (fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0)).card := by
    have h1 : ∀ c ∈ S, vecWt (vecInter (c • a) b) =
        ∑ i : Fin n, if vecInter (c • a) b i ≠ 0 then 1 else 0 := by
      intro c _
      unfold vecWt
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [hwt_coord]
    rw [Finset.card_filter]
  have hiff1 : vecCovers b a ↔ (∑ c ∈ S, vecInter (c • a) b) = b := by
    constructor
    · intro hcov
      ext i
      rw [Finset.sum_apply, hcoord i]
      by_cases hb : b i = 0
      · simp [hb]
      · simp [hcov i hb]
    · intro heq i hb
      have hi := congrFun heq i
      rw [Finset.sum_apply, hcoord i] at hi
      by_contra ha
      simp [ha] at hi
      exact hb hi.symm
  have hiff2 : vecCovers b a ↔ (∑ c ∈ S, vecWt (vecInter (c • a) b)) = vecWt b := by
    rw [hsum_wt]
    unfold vecWt
    have hsub : Finset.univ.filter (fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin n => b i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    constructor
    · intro hcov
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun hb => ⟨hcov i hb, hb⟩⟩
    · intro hcard_eq i hb
      have heq_set : Finset.univ.filter (fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0) =
          Finset.univ.filter (fun i : Fin n => b i ≠ 0) :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hmem : i ∈ Finset.univ.filter (fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0) := by
        rw [heq_set]; simp [hb]
      exact (Finset.mem_filter.mp hmem).2.1
  exact ⟨hiff1, hiff1.symm.trans hiff2⟩

theorem prove_claim_9 : claim_9 := by
  intro F _ _ n a b
  classical
  set S := Finset.univ.filter (fun c : F => c ≠ 0) with hS_def
  have hS_card : S.card = Fintype.card F - 1 := by
    have hcomp : Finset.univ.filter (fun c : F => c = 0) = {0} := by ext c; simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (p := fun c : F => c = 0)
    rw [hcomp, Finset.card_singleton, Finset.card_univ] at htot
    change 1 + S.card = Fintype.card F at htot
    omega
  have hcoord : ∀ i : Fin n,
      (Fintype.card F - 1) * ((if a i ≠ 0 then 1 else 0) + (if b i ≠ 0 then 1 else 0)) =
      (∑ c ∈ S, if a i + c * b i ≠ 0 then 1 else 0) +
      Fintype.card F * (∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then 1 else 0) := by
    intro i
    by_cases ha : a i = 0 <;> by_cases hb : b i = 0
    · simp [ha, hb, vecInter]
    · simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add]
      have h1 : (∑ c ∈ S, if ¬c * b i = 0 then (1 : ℕ) else 0) = S.card := by
        calc (∑ c ∈ S, if ¬c * b i = 0 then (1 : ℕ) else 0) = ∑ _c ∈ S, (1 : ℕ) :=
              Finset.sum_congr rfl (fun c hc => by
                have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
                simp [mul_ne_zero hc0 hb])
          _ = S.card := by simp
      have h2 : (∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro c _; simp [vecInter, ha]
      rw [h1, h2, hS_card]; ring
    · simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
      have h1 : (∑ c ∈ S, if a i + c * (0 : F) ≠ 0 then (1 : ℕ) else 0) = S.card := by
        calc (∑ c ∈ S, if a i + c * (0 : F) ≠ 0 then (1 : ℕ) else 0) = ∑ _c ∈ S, (1 : ℕ) :=
              Finset.sum_congr rfl (fun c _ => by simp [ha])
          _ = S.card := by simp
      have h2 : (∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        simp [vecInter, hb, mul_ne_zero hc0 ha]
      rw [h1, h2, hS_card]; ring
    · simp only [ha, hb, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmem1 : -(a i) / b i ∈ S := by simp [hS_def, div_ne_zero (neg_ne_zero.mpr ha) hb]
      have h1 : (∑ c ∈ S, if a i + c * b i ≠ 0 then (1 : ℕ) else 0) = S.card - 1 := by
        rw [← Finset.add_sum_erase S _ hmem1]
        have hzero : a i + (-(a i) / b i) * b i = 0 := by
          rw [div_mul_cancel₀ _ hb, add_neg_cancel]
        simp only [hzero, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        calc (∑ c ∈ S.erase (-(a i) / b i), if a i + c * b i ≠ 0 then (1 : ℕ) else 0) =
              ∑ _c ∈ S.erase (-(a i) / b i), (1 : ℕ) :=
              Finset.sum_congr rfl (fun c hc => by
                have hne : c ≠ -(a i) / b i := (Finset.mem_erase.mp hc).1
                have hnz : a i + c * b i ≠ 0 := by
                  intro h0
                  apply hne
                  have : c * b i = -(a i) := eq_neg_of_add_eq_zero_right h0
                  rw [← this, mul_div_cancel_right₀ _ hb]
                simp [hnz])
          _ = S.card - 1 := by simp [Finset.card_erase_of_mem hmem1]
      have hmem2 : b i / a i ∈ S := by simp [hS_def, div_ne_zero hb ha]
      have h2 : (∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (b i / a i)]
        · simp [vecInter, div_mul_cancel₀ _ ha, hb]
        · intro c _ hne
          have : c * a i ≠ b i := fun heq => hne (by rw [← heq, mul_div_cancel_right₀ _ ha])
          simp [vecInter, this]
        · intro hnot; exact absurd hmem2 hnot
      rw [h1, h2, hS_card]
      have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hcoord i)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hwt_a : vecWt a = ∑ i : Fin n, if a i ≠ 0 then 1 else 0 := by unfold vecWt; rw [Finset.card_filter]
  have hwt_b : vecWt b = ∑ i : Fin n, if b i ≠ 0 then 1 else 0 := by unfold vecWt; rw [Finset.card_filter]
  have hwt_sum1 : (∑ c ∈ S, vecWt (a + c • b)) =
      ∑ i : Fin n, ∑ c ∈ S, if a i + c * b i ≠ 0 then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    unfold vecWt
    rw [Finset.card_filter]
    rfl
  have hwt_sum2 : (∑ c ∈ S, vecWt (vecInter (c • a) b)) =
      ∑ i : Fin n, ∑ c ∈ S, if vecInter (c • a) b i ≠ 0 then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    unfold vecWt
    rw [Finset.card_filter]
  rw [hwt_a, hwt_b, hwt_sum1, hwt_sum2]
  simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum

theorem prove_claim_10 : claim_10 := by
  intro F _ _ n a b
  classical
  have h8 := (prove_claim_8 F n a b).1.trans (prove_claim_8 F n a b).2
  have h9 := prove_claim_9 F n a b
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [h8]
  set q := Fintype.card F
  set A := ∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (a + c • b)
  set B := ∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecWt (vecInter (c • a) b)
  constructor
  · intro hB
    rw [hB] at h9
    have hmul : (q - 1) * (vecWt a + vecWt b) = (q - 1) * vecWt a + (q - 1) * vecWt b := Nat.mul_add _ _ _
    have hq_eq : q * vecWt b = (q - 1) * vecWt b + vecWt b := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, one_mul]
    omega
  · intro hA
    have hmul : (q - 1) * (vecWt a + vecWt b) = (q - 1) * vecWt a + (q - 1) * vecWt b := Nat.mul_add _ _ _
    have hq_eq : q * vecWt b = (q - 1) * vecWt b + vecWt b := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, one_mul]
    have hqB : q * B = q * vecWt b := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hqB

theorem prove_claim_11 : claim_11 := by
  intro F _ _ n C
  classical
  have hli_iff : ∀ a b : Fin n → F, LinearIndependent F ![a, b] ↔
      a ≠ 0 ∧ ∀ c : F, b ≠ c • a := by
    intro a b
    constructor
    · intro hli
      refine ⟨?_, ?_⟩
      · intro ha0
        have := hli.ne_zero (0 : Fin 2)
        exact this (by simpa using ha0)
      · intro c hbc
        rw [Fintype.linearIndependent_iff] at hli
        have hsum : ∑ i : Fin 2, (![c, -1] i) • (![a, b] i) = 0 := by
          rw [Fin.sum_univ_two]
          simp [hbc]
        have hzero := hli ![c, -1] hsum 1
        simp at hzero
    · rintro ⟨ha0, hnot⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right ha0
        fin_cases i
        · exact hg0
        · exact hg1
      · exfalso
        have hbeq : b = (-(g 0 / g 1)) • a := by
          have : g 1 • b = (-(g 0)) • a := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          calc b = (g 1)⁻¹ • (g 1 • b) := by rw [inv_smul_smul₀ hg1]
            _ = (g 1)⁻¹ • ((-(g 0)) • a) := by rw [this]
            _ = (-(g 0 / g 1)) • a := by rw [smul_smul]; congr 1; ring
        exact hnot (-(g 0 / g 1)) hbeq
  constructor
  · intro hmin a ha b hb hli heq
    have hcov : vecCovers b a := (prove_claim_10 F n a b).mpr heq
    obtain ⟨c, hbc⟩ := hmin a ha b hb hcov
    exact ((hli_iff a b).mp hli).2 c hbc
  · intro hcond u hu v hv hcov
    by_cases hu0 : u = 0
    · refine ⟨0, ?_⟩
      ext i
      by_contra hvi
      simp only [zero_smul, Pi.zero_apply] at hvi
      have := hcov i hvi
      simp [hu0] at this
    · by_contra hnot
      push_neg at hnot
      have hli : LinearIndependent F ![u, v] := (hli_iff u v).mpr ⟨hu0, hnot⟩
      exact hcond u hu v hv hli ((prove_claim_10 F n u v).mp hcov)

theorem prove_claim_1 : claim_1 := by
  intro F _ _ n C wmin wmax hbounds hAB
  classical
  rw [prove_claim_11]
  intro a ha b hb hli heq
  have ha0 : a ≠ 0 := fun h0 => hli.ne_zero (0 : Fin 2) (by simpa using h0)
  have hb0 : b ≠ 0 := fun h0 => hli.ne_zero (1 : Fin 2) (by simpa using h0)
  have hab_ne : ∀ c : F, c ≠ 0 → a + c • b ≠ 0 := by
    intro c hc h0
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 2, (![1, c] i) • (![a, b] i) = 0 := by
      rw [Fin.sum_univ_two]; simpa using h0
    have := hli ![1, c] hsum 0
    simp at this
  have hwta : vecWt a ≤ wmax := (hbounds a ha ha0).2
  have hwtb : wmin ≤ vecWt b := (hbounds b hb hb0).1
  set S := Finset.univ.filter (fun c : F => c ≠ 0)
  have hS_card : S.card = Fintype.card F - 1 := by
    have hcomp : Finset.univ.filter (fun c : F => c = 0) = {0} := by ext c; simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (p := fun c : F => c = 0)
    rw [hcomp, Finset.card_singleton, Finset.card_univ] at htot
    change 1 + S.card = Fintype.card F at htot
    omega
  have hsum_ge : (Fintype.card F - 1) * wmin ≤ ∑ c ∈ S, vecWt (a + c • b) := by
    calc (Fintype.card F - 1) * wmin = ∑ _c ∈ S, wmin := by rw [Finset.sum_const, smul_eq_mul, hS_card]
      _ ≤ ∑ c ∈ S, vecWt (a + c • b) := by
        apply Finset.sum_le_sum
        intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        exact (hbounds (a + c • b) (C.add_mem ha (C.smul_mem c hb)) (hab_ne c hc0)).1
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  have h1 : Fintype.card F * wmin ≤ (Fintype.card F - 1) * vecWt a := by
    have : Fintype.card F * wmin = (Fintype.card F - 1) * wmin + wmin := by
      conv_lhs => rw [show Fintype.card F = (Fintype.card F - 1) + 1 by omega, Nat.add_mul, one_mul]
    omega
  have h2 : (Fintype.card F - 1) * vecWt a ≤ (Fintype.card F - 1) * wmax :=
    Nat.mul_le_mul_left _ hwta
  omega

theorem prove_claim_12 : claim_12 := by
  intro F _ _ n C w1 w2 hw1 hw12 _ htwo hcond
  classical
  rw [prove_claim_11]
  intro a ha b hb hli heq
  have ha0 : a ≠ 0 := fun h0 => hli.ne_zero (0 : Fin 2) (by simpa using h0)
  have hb0 : b ≠ 0 := fun h0 => hli.ne_zero (1 : Fin 2) (by simpa using h0)
  have hab_ne : ∀ c : F, c ≠ 0 → a + c • b ≠ 0 := by
    intro c hc h0
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 2, (![1, c] i) • (![a, b] i) = 0 := by
      rw [Fin.sum_univ_two]; simpa using h0
    have := hli ![1, c] hsum 0
    simp at this
  set S := Finset.univ.filter (fun c : F => c ≠ 0)
  have hS_card : S.card = Fintype.card F - 1 := by
    have hcomp : Finset.univ.filter (fun c : F => c = 0) = {0} := by ext c; simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (p := fun c : F => c = 0)
    rw [hcomp, Finset.card_singleton, Finset.card_univ] at htot
    change 1 + S.card = Fintype.card F at htot
    omega
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hge_w1 : ∀ c ∈ S, w1 ≤ vecWt (a + c • b) := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    rcases htwo (a + c • b) (C.add_mem ha (C.smul_mem c hb)) (hab_ne c hc0) with h | h <;> omega
  have hbw1 : w1 ≤ vecWt b := by rcases htwo b hb hb0 with h | h <;> omega
  have hsum_ge : (q - 1) * w1 ≤ ∑ c ∈ S, vecWt (a + c • b) := by
    calc (q - 1) * w1 = ∑ _c ∈ S, w1 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
      _ ≤ ∑ c ∈ S, vecWt (a + c • b) := Finset.sum_le_sum hge_w1
  have haw2 : vecWt a = w2 := by
    rcases htwo a ha ha0 with h | h
    · rw [h] at heq; omega
    · exact h
  set S1 := S.filter (fun c => vecWt (a + c • b) = w1)
  set S2 := S.filter (fun c => vecWt (a + c • b) ≠ w1)
  have hS_split : (∑ c ∈ S, vecWt (a + c • b)) = S1.card * w1 + S2.card * w2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun c => vecWt (a + c • b) = w1)]
    have h1 : (∑ c ∈ S1, vecWt (a + c • b)) = S1.card * w1 := by
      rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2),
        Finset.sum_const, smul_eq_mul]
    have h2 : (∑ c ∈ S2, vecWt (a + c • b)) = S2.card * w2 := by
      rw [Finset.sum_congr rfl (fun c hc => by
        have hmem := Finset.mem_filter.mp hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hmem.1).2
        rcases htwo (a + c • b) (C.add_mem ha (C.smul_mem c hb)) (hab_ne c hc0) with h | h
        · exact absurd h hmem.2
        · exact h), Finset.sum_const, smul_eq_mul]
    rw [h1, h2]
  have hS12 : S1.card + S2.card = q - 1 := by
    rw [Finset.card_filter_add_card_filter_not, hS_card]
  rw [haw2, hS_split] at heq
  rcases htwo b hb hb0 with hbw | hbw
  · set j := S1.card + 1
    have hj_le : j ≤ q := by omega
    have hj_eq : j * w1 = (j - 1) * w2 := by
      rw [hbw] at heq
      have h1 : j * w1 = S1.card * w1 + w1 := by dsimp [j]; ring
      have h2 : (j - 1) * w2 + S2.card * w2 = (q - 1) * w2 := by
        rw [← Nat.add_mul, show (j - 1) + S2.card = q - 1 by omega]
      omega
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      rw [hj1] at hj_eq
      simp at hj_eq
      omega
    exact hcond j hj_ge2 hj_le hj_eq
  · set j := S1.card
    have hj_le : j ≤ q := by omega
    have hj_eq : j * w1 = (j - 1) * w2 := by
      rw [hbw] at heq
      have h2 : j * w2 + S2.card * w2 = (q - 1) * w2 := by
        rw [← Nat.add_mul, show j + S2.card = q - 1 by omega]
      have hpos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have hS2 : S2.card = q - 1 := by omega
        rw [hj0, hS2] at heq
        omega
      have h3 : (j - 1) * w2 + w2 = j * w2 := by
        conv_rhs => rw [show j = (j - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt
      have : j = 0 ∨ j = 1 := by omega
      rcases this with hj0 | hj1
      · rw [hj0] at heq
        have hS2 : S2.card = q - 1 := by omega
        rw [hS2, hbw] at heq
        omega
      · rw [hj1] at hj_eq
        simp at hj_eq
        omega
    exact hcond j hj_ge2 hj_le hj_eq

theorem prove_claim_2 : claim_2 := by
  intro q m x k _ hm hx hxm
  unfold lloyd krawtchouk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : ∀ t : ℕ,
        krawtchouk q t (x - 1) (m - 1) + krawtchouk q (t + 1) x m =
        krawtchouk q (t + 1) (x - 1) (m - 1) := by
      intro t
      unfold krawtchouk
      have hmx : m - 1 - (x - 1) = m - x := by omega
      rw [hmx]
      have hx_eq : x = (x - 1) + 1 := by omega
      have hsum_step :
          (∑ j ∈ Finset.range (t + 2),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t + 1 - j) * (Nat.choose x j : ℤ) *
              (Nat.choose (m - x) (t + 1 - j) : ℤ)) =
          (∑ j ∈ Finset.range (t + 2),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t + 1 - j) * (Nat.choose (x - 1) j : ℤ) *
              (Nat.choose (m - x) (t + 1 - j) : ℤ)) +
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
              (Nat.choose (m - x) (t - j) : ℤ)) := by
        rw [Finset.sum_range_succ' _ (t + 1), Finset.sum_range_succ' _ (t + 1)]
        simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_mul, Nat.cast_one]
        have hterm : ∀ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (t + 1 - (j + 1)) * (Nat.choose x (j + 1) : ℤ) *
              (Nat.choose (m - x) (t + 1 - (j + 1)) : ℤ) =
            (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (t + 1 - (j + 1)) * (Nat.choose (x - 1) (j + 1) : ℤ) *
              (Nat.choose (m - x) (t + 1 - (j + 1)) : ℤ) +
            (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
              (Nat.choose (m - x) (t - j) : ℤ) := by
          intro j _
          have hch : Nat.choose x (j + 1) = Nat.choose (x - 1) j + Nat.choose (x - 1) (j + 1) := by
            conv_lhs => rw [hx_eq, Nat.choose_succ_succ]
          rw [hch, Nat.cast_add, show t + 1 - (j + 1) = t - j by omega]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        ring
      rw [hsum_step]
      have hcancel :
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
              (Nat.choose (m - x) (t - j) : ℤ)) +
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
              (Nat.choose (m - x) (t - j) : ℤ)) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j _
        rw [pow_succ]
        ring
      linear_combination hcancel
    exact hsplit k

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h1 := h 1 2 2 2 (by omega) (by omega) (by omega) (by omega)
  revert h1
  decide

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h1 := h 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
  revert h1
  decide

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have h1 := h 1 2 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  revert h1
  decide

theorem prove_claim_3 : claim_3 := by
  intro q m hq hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold krawtchouk
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ t)) hnot
  · intro t ht
    unfold krawtchouk
    have ht_eq : t + 1 = (t - 1) + 2 := by omega
    rw [Finset.sum_eq_add 0 1 (by omega)]
    · simp [Nat.choose_one_right, show t - 1 = t - 1 from rfl]
      ring
    · intro j _ ⟨hj0, hj1⟩
      have : Nat.choose 1 j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro t
    unfold krawtchouk
    rw [Finset.sum_eq_single t]
    · simp
    · intro j hj hne
      have hjt : j < t := by
        have := Finset.mem_range.mp hj
        omega
      have h0 : Nat.choose 0 (t - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hnot
  · intro x t hxm htm
    have hchoose_sub : ∀ n k : ℕ, 1 ≤ n → k ≤ n → (n - k) * Nat.choose n k = n * Nat.choose (n - 1) k := by
      intro n k hn hkn
      rcases eq_or_ne k n with rfl | hne
      · simp [Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]
      · have hlt : k ≤ n - 1 := by omega
        have h1 := Nat.choose_mul (n := n) (k := n - 1) (s := k) hlt
        have hc1 : Nat.choose n (n - 1) = n := by
          rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
        have hc2 : Nat.choose (n - k) (n - 1 - k) = n - k := by
          rw [← Nat.choose_symm (by omega : n - 1 - k ≤ n - k),
            show n - k - (n - 1 - k) = 1 by omega, Nat.choose_one_right]
        rw [hc1, hc2] at h1
        linarith
    have hmul_choose_rem : ∀ n k : ℕ, ((n : ℤ) - (k : ℤ)) * (Nat.choose n k : ℤ) =
        ((k : ℤ) + 1) * (Nat.choose n (k + 1) : ℤ) := by
      intro n k
      by_cases hkn : k ≤ n
      · have h1 := Nat.choose_succ_right_eq n k
        have h1Z : ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℤ) = ((Nat.choose n k * (n - k) : ℕ) : ℤ) := by
          exact_mod_cast h1
        push_cast [Nat.cast_sub hkn] at h1Z
        linarith
      · have h0a : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h0b : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0a, h0b]
    unfold krawtchouk
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hA : (∑ j ∈ Finset.range (t + 1),
        ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) *
          ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x + 1) j : ℤ) *
            (Nat.choose (m - (x + 1)) (t - j) : ℤ))) =
        ∑ j ∈ Finset.range (t + 1),
          ((q : ℤ) - 1) * (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            ((Nat.choose x j : ℤ) + (if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ))) *
            (((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)) * (Nat.choose (m - x) (t - j) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hch_x : (Nat.choose (x + 1) j : ℤ) =
          (Nat.choose x j : ℤ) + (if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ)) := by
        rcases j with _ | j
        · simp
        · simp [Nat.choose_succ_succ]; ring
      have hch_mx : ((m : ℤ) - (x : ℤ)) * (Nat.choose (m - (x + 1)) (t - j) : ℤ) =
          ((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)) * (Nat.choose (m - x) (t - j) : ℤ) := by
        by_cases hmx0 : x = m
        · subst hmx0
          simp
          rcases eq_or_ne (t - j) 0 with h0 | hne
          · simp [h0]
          · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
        · have hmx_pos : 1 ≤ m - x := by omega
          have hsub : m - (x + 1) = (m - x) - 1 := by omega
          rw [hsub]
          by_cases hle : t - j ≤ m - x
          · have h1 : (m - x - (t - j)) * Nat.choose (m - x) (t - j) =
                (m - x) * Nat.choose (m - x - 1) (t - j) :=
              hchoose_sub (m - x) (t - j) hmx_pos hle
            zify [hxm, hle] at h1 ⊢
            linarith
          · have h0a : Nat.choose (m - x - 1) (t - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h0b : Nat.choose (m - x) (t - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h0a, h0b]
      rw [hch_x]
      calc ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) *
              ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
                ((Nat.choose x j : ℤ) + if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ)) *
                (Nat.choose (m - (x + 1)) (t - j) : ℤ))
          = ((q : ℤ) - 1) * (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
              ((Nat.choose x j : ℤ) + if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ)) *
              (((m : ℤ) - (x : ℤ)) * (Nat.choose (m - (x + 1)) (t - j) : ℤ)) := by ring
        _ = _ := by rw [hch_mx]
    have hC : (∑ j ∈ Finset.range (t + 1),
        (x : ℤ) * ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
          (Nat.choose (m - (x - 1)) (t - j) : ℤ))) =
        ∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            (((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ)) *
            ((Nat.choose (m - x) (t - j) : ℤ) + (if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hch_x : (x : ℤ) * (Nat.choose (x - 1) j : ℤ) = ((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ) := by
        rcases x with _ | x
        · simp
          rcases j with _ | j
          · simp
          · simp
        · by_cases hjx : j ≤ x + 1
          · have h1 : (x + 1 - j) * Nat.choose (x + 1) j = (x + 1) * Nat.choose x j := by
              simpa [Nat.add_sub_cancel] using hchoose_sub (x + 1) j (by omega) hjx
            simp only [Nat.add_sub_cancel]
            zify [hjx] at h1 ⊢
            linarith
          · have h0a : Nat.choose x j = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h0b : Nat.choose (x + 1) j = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h0a, h0b]
      have hch_mx : x = 0 ∨ (Nat.choose (m - (x - 1)) (t - j) : ℤ) =
          (Nat.choose (m - x) (t - j) : ℤ) + (if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ)) := by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hsub : m - (x - 1) = (m - x) + 1 := by omega
          rw [hsub]
          rcases htj : t - j with _ | d
          · simp
          · simp [Nat.choose_succ_succ]; ring
      rcases hch_mx with rfl | hch_mx'
      · simp
        rcases j with _ | j <;> simp
      · rw [hch_mx']
        calc (x : ℤ) * ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose (x - 1) j : ℤ) *
                ((Nat.choose (m - x) (t - j) : ℤ) + if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ)))
            = (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * ((x : ℤ) * (Nat.choose (x - 1) j : ℤ)) *
                ((Nat.choose (m - x) (t - j) : ℤ) + if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ)) := by ring
          _ = _ := by rw [hch_x]
    rw [hA, hC]
    have hsplitA :
        (∑ j ∈ Finset.range (t + 1),
          ((q : ℤ) - 1) * (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            ((Nat.choose x j : ℤ) + (if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ))) *
            (((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)) * (Nat.choose (m - x) (t - j) : ℤ))) =
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
            (((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)))) +
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
            (-((t - j : ℕ) : ℤ))) := by
      have h1 : (∑ j ∈ Finset.range (t + 1),
          ((q : ℤ) - 1) * (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            ((Nat.choose x j : ℤ) + (if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ))) *
            (((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)) * (Nat.choose (m - x) (t - j) : ℤ))) =
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
              (((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)))) +
          (∑ j ∈ Finset.range (t + 1),
            ((q : ℤ) - 1) * (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
              (if j = 0 then 0 else (Nat.choose x (j - 1) : ℤ)) *
              (((m : ℤ) - (x : ℤ) - ((t - j : ℕ) : ℤ)) * (Nat.choose (m - x) (t - j) : ℤ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1]
      congr 1
      rw [Finset.sum_range_succ' _ t, Finset.sum_range_succ _ t]
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.sub_self, Nat.cast_zero, neg_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hjt : j < t := Finset.mem_range.mp hj
      have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [hne1, ↓reduceIte, Nat.add_sub_cancel]
      have hpow1 : ((q : ℤ) - 1) * ((q : ℤ) - 1) ^ (t - (j + 1)) = ((q : ℤ) - 1) ^ (t - j) := by
        rw [← pow_succ', show t - (j + 1) + 1 = t - j by omega]
      have hch1 : (((m : ℤ) - (x : ℤ) - ((t - (j + 1) : ℕ) : ℤ)) * (Nat.choose (m - x) (t - (j + 1)) : ℤ)) =
          ((t - j : ℕ) : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) := by
        have h' := hmul_choose_rem (m - x) (t - (j + 1))
        rw [show t - (j + 1) + 1 = t - j by omega] at h'
        have hcast : ((t - (j + 1) : ℕ) : ℤ) + 1 = ((t - j : ℕ) : ℤ) := by omega
        rw [hcast] at h'
        zify [hxm] at h' ⊢
        linarith
      rw [pow_succ, hch1]
      calc ((q : ℤ) - 1) * ((-1 : ℤ) ^ j * -1) * ((q : ℤ) - 1) ^ (t - (j + 1)) * (Nat.choose x j : ℤ) *
              (((t - j : ℕ) : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))
          = (-1 : ℤ) ^ j * (((q : ℤ) - 1) * ((q : ℤ) - 1) ^ (t - (j + 1))) *
              (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) * (-((t - j : ℕ) : ℤ)) := by ring
        _ = _ := by rw [hpow1]
    have hsplitC :
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            (((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ)) *
            ((Nat.choose (m - x) (t - j) : ℤ) + (if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ)))) =
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
            ((x : ℤ) - (j : ℤ))) +
        (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
            (-(((q : ℤ) - 1) * (j : ℤ)))) := by
      have h1 : (∑ j ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
            (((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ)) *
            ((Nat.choose (m - x) (t - j) : ℤ) + (if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ)))) =
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) *
              ((x : ℤ) - (j : ℤ))) +
          (∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) *
              (((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ)) *
              (if t - j = 0 then 0 else (Nat.choose (m - x) (t - j - 1) : ℤ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1]
      congr 1
      rw [Finset.sum_range_succ _ t, Finset.sum_range_succ' _ t]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero, Nat.cast_zero, neg_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hjt : j < t := Finset.mem_range.mp hj
      have hne2 : t - j ≠ 0 := by omega
      simp only [hne2, ↓reduceIte]
      have hpow2 : ((q : ℤ) - 1) ^ (t - j) = ((q : ℤ) - 1) * ((q : ℤ) - 1) ^ (t - (j + 1)) := by
        rw [← pow_succ', show t - (j + 1) + 1 = t - j by omega]
      have hch2 : ((x : ℤ) - (j : ℤ)) * (Nat.choose x j : ℤ) = ((j : ℤ) + 1) * (Nat.choose x (j + 1) : ℤ) :=
        hmul_choose_rem x j
      have hsub : t - j - 1 = t - (j + 1) := by omega
      rw [hch2, hpow2, hsub, pow_succ]
      push_cast
      ring
    rw [hsplitA, hsplitC]
    have hcomb : ∀ (f1 f2 f3 f4 f5 : ℕ → ℤ),
        (∀ j ∈ Finset.range (t + 1), f1 j + f2 j - f3 j + (f4 j + f5 j) = 0) →
        (∑ j ∈ Finset.range (t + 1), f1 j) + (∑ j ∈ Finset.range (t + 1), f2 j) -
          (∑ j ∈ Finset.range (t + 1), f3 j) +
          ((∑ j ∈ Finset.range (t + 1), f4 j) + (∑ j ∈ Finset.range (t + 1), f5 j)) = 0 := by
      intro f1 f2 f3 f4 f5 h
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero h
    apply hcomb
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast_tj : ((t - j : ℕ) : ℤ) = (t : ℤ) - (j : ℤ) := Nat.cast_sub hjt
    rw [hcast_tj]
    ring
  · intro x t hxm htm
    unfold krawtchouk
    rw [Finset.mul_sum, Finset.mul_sum]
    have hstep : ∀ j : ℕ, j ≤ x → j ≤ t →
        ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) *
          ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) =
        ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) *
          ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (x - j) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
      intro j hjx hjt
      by_cases hle : t - j ≤ m - x
      · have hle2 : x - j ≤ m - t := by omega
        have hpow : ((q : ℤ) - 1) ^ x * ((q : ℤ) - 1) ^ (t - j) =
            ((q : ℤ) - 1) ^ t * ((q : ℤ) - 1) ^ (x - j) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hbin : Nat.choose m x * Nat.choose x j * Nat.choose (m - x) (t - j) =
            Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (x - j) := by
          have hL : Nat.choose m x * Nat.choose x j = Nat.choose m j * Nat.choose (m - j) (x - j) :=
            Nat.choose_mul hjx
          have hR : Nat.choose m t * Nat.choose t j = Nat.choose m j * Nat.choose (m - j) (t - j) :=
            Nat.choose_mul hjt
          rw [hL, hR, mul_assoc, mul_assoc]
          congr 1
          have h1' : Nat.choose (m - j) (x - j + (t - j)) * Nat.choose (x - j + (t - j)) (x - j) =
              Nat.choose (m - j) (x - j) * Nat.choose (m - j - (x - j)) (t - j) := by
            have := Nat.choose_mul (n := m - j) (k := x - j + (t - j)) (s := x - j) (by omega)
            rw [show x - j + (t - j) - (x - j) = t - j by omega] at this
            linarith
          have h2' : Nat.choose (m - j) (t - j + (x - j)) * Nat.choose (t - j + (x - j)) (t - j) =
              Nat.choose (m - j) (t - j) * Nat.choose (m - j - (t - j)) (x - j) := by
            have := Nat.choose_mul (n := m - j) (k := t - j + (x - j)) (s := t - j) (by omega)
            rw [show t - j + (x - j) - (t - j) = x - j by omega] at this
            linarith
          have hsym : Nat.choose (x - j + (t - j)) (x - j) = Nat.choose (x - j + (t - j)) (t - j) := by
            have := Nat.choose_symm (n := x - j + (t - j)) (k := x - j) (by omega)
            rw [show x - j + (t - j) - (x - j) = t - j by omega] at this
            exact this.symm
          rw [show m - j - (x - j) = m - x by omega] at h1'
          rw [show m - j - (t - j) = m - t by omega] at h2'
          rw [add_comm (t - j) (x - j)] at h2'
          rw [← h1', ← h2', hsym]
        have hbinZ : (Nat.choose m x : ℤ) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ) =
            (Nat.choose m t : ℤ) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ) := by
          exact_mod_cast hbin
        calc ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) *
              ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))
            = (-1 : ℤ) ^ j * (((q : ℤ) - 1) ^ x * ((q : ℤ) - 1) ^ (t - j)) *
              ((Nat.choose m x : ℤ) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) := by ring
          _ = (-1 : ℤ) ^ j * (((q : ℤ) - 1) ^ t * ((q : ℤ) - 1) ^ (x - j)) *
              ((Nat.choose m t : ℤ) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
              rw [hpow, hbinZ]
          _ = _ := by ring
      · have hlt1 : m - x < t - j := by omega
        have hlt2 : m - t < x - j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    have hL_trunc : (∑ j ∈ Finset.range (t + 1),
        ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) *
          ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))) =
        ∑ j ∈ Finset.range (min x t + 1),
          ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) *
            ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      have hgt : x < j := by
        simp only [Finset.mem_range] at hj hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    have hR_trunc : (∑ j ∈ Finset.range (x + 1),
        ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) *
          ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (x - j) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ))) =
        ∑ j ∈ Finset.range (min x t + 1),
          ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) *
            ((-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (x - j) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      have hgt : t < j := by
        simp only [Finset.mem_range] at hj hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hL_trunc, hR_trunc]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ min x t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact hstep j (le_trans hjm (min_le_left x t)) (le_trans hjm (min_le_right x t))

theorem prove_claim_13 : claim_13 := by
  intro m hm f hf0 hnonlin
  have hinj : Function.Injective (ternaryCodeMap f) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, v⟩ hmem
    rw [LinearMap.mem_ker] at hmem
    have hall : ∀ x : Fin m → ZMod 3, u * f x + dotProd3 v x = 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [hf0, dotProd3]
      · exact congrFun hmem ⟨x, hx⟩
    by_cases hu : u = 0
    · subst hu
      have hv : v = 0 := by
        ext i
        have hi := hall (Pi.single i 1)
        simp only [zero_mul, zero_add, dotProd3] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa [Pi.single_eq_same] using hi
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hni; exact absurd (Finset.mem_univ i) hni
      exact Prod.ext rfl hv
    · exfalso
      obtain ⟨x, hx⟩ := hnonlin (-(u⁻¹ • v))
      apply hx
      have h1 := hall x
      have h2 : u * f x = -(dotProd3 v x) := eq_neg_of_add_eq_zero_left h1
      have h3 : f x = u⁻¹ * (-(dotProd3 v x)) := by
        calc f x = u⁻¹ * (u * f x) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
          _ = u⁻¹ * (-(dotProd3 v x)) := by rw [h2]
      rw [h3]
      simp only [dotProd3, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
        Finset.sum_neg_distrib, Finset.mul_sum, mul_neg, mul_assoc]
  constructor
  · have heq := (LinearEquiv.ofInjective (ternaryCodeMap f) hinj).finrank_eq
    unfold ternaryCode
    rw [← heq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
    omega
  · intro u v
    have hwt_all : subWt (ternaryCodeMap f (u, v)) =
        (Finset.univ.filter (fun x : Fin m → ZMod 3 => u * f x + dotProd3 v x ≠ 0)).card := by
      unfold subWt
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp [hf0, dotProd3] at hx
        exact ⟨⟨x, hx0⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx, rfl⟩
    rw [hwt_all]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte, zero_mul, zero_add]
      by_cases hv0 : v = 0
      · subst hv0
        simp [dotProd3]
      · simp only [hv0, ↓reduceIte]
        set L : (Fin m → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
          { toFun := fun x => dotProd3 v x
            map_add' := fun x y => by simp [dotProd3, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by simp [dotProd3, Finset.mul_sum, mul_left_comm] }
        have hsurj : Function.Surjective L := by
          have hex : ∃ i : Fin m, v i ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hv0 (funext hall)
          obtain ⟨i, hi⟩ := hex
          intro c
          refine ⟨Pi.single i (c * (v i)⁻¹), ?_⟩
          change dotProd3 v (Pi.single i (c * (v i)⁻¹)) = c
          unfold dotProd3
          rw [Finset.sum_eq_single i]
          · simp [Pi.single_eq_same, mul_left_comm, mul_inv_cancel₀ hi]
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker L) = m - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
            Fintype.card_fin] at hrn
          omega
        letI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
        have hker_card : Fintype.card (LinearMap.ker L) = 3 ^ (m - 1) := by
          have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker L)
          rw [ZMod.card 3, hker_dim] at hc
          simpa [Nat.card_eq_fintype_card] using hc
        have hzero_card : (Finset.univ.filter (fun x : Fin m → ZMod 3 => dotProd3 v x = 0)).card = 3 ^ (m - 1) := by
          rw [← hker_card]
          refine Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker L)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x _ y _ h; exact congrArg Subtype.val h
          · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
        have htot : (Finset.univ.filter (fun x : Fin m → ZMod 3 => dotProd3 v x = 0)).card +
            (Finset.univ.filter (fun x : Fin m → ZMod 3 => dotProd3 v x ≠ 0)).card = 3 ^ m := by
          have h1 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m → ZMod 3))) (p := fun x => dotProd3 v x = 0)
          simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
          exact h1
        have hcard : (Finset.univ.filter (fun x : Fin m → ZMod 3 => dotProd3 v x ≠ 0)).card =
            3 ^ m - 3 ^ (m - 1) := by omega
        rw [hcard, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1))]
        push_cast
        rfl
    · simp only [hu0, ↓reduceIte]
      have hzeta_re : ∀ y : ZMod 3,
          (if y ≠ 0 then (1 : ℝ) else 0) = (2 / 3 : ℝ) * (1 - (zeta 3 ^ y.val).re) := by
        intro y
        have hy : y = 0 ∨ y = 1 ∨ y = 2 := by
          fin_cases y
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hy with rfl | rfl | rfl
        · have hval : (0 : ZMod 3).val = 0 := rfl
          simp [hval, zeta]
        · have hre : (zeta 3 ^ (1 : ZMod 3).val).re = -1 / 2 := by
            have hval : (1 : ZMod 3).val = 1 := rfl
            rw [hval, pow_one, zeta]
            have harg : (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ)) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.exp_mul_I]
            simp only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
              sub_zero, add_zero]
            have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
              rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
              ring
            exact hcos
          have h10 : (1 : ZMod 3) ≠ 0 := by decide
          simp only [h10, ne_eq, not_false_eq_true, ↓reduceIte, hre]
          norm_num
        · have hre : (zeta 3 ^ (2 : ZMod 3).val).re = -1 / 2 := by
            have hval : (2 : ZMod 3).val = 2 := rfl
            rw [hval, zeta, ← Complex.exp_nat_mul]
            have harg : ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ)) =
                ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.exp_mul_I]
            simp only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
              sub_zero, add_zero]
            have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
              rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
              ring
            exact hcos
          have h20 : (2 : ZMod 3) ≠ 0 := by decide
          simp only [h20, ne_eq, not_false_eq_true, ↓reduceIte, hre]
          norm_num
      have hsum_formula : ∀ w : Fin m → ZMod 3,
          ((Finset.univ.filter (fun x : Fin m → ZMod 3 => f x - dotProd3 w x ≠ 0)).card : ℝ) =
            2 * ((3 ^ (m - 1) : ℝ) - (walsh3 f w).re / 3) := by
        intro w
        rw [Finset.card_filter, Nat.cast_sum]
        have hrew : (∑ x : Fin m → ZMod 3, ((if f x - dotProd3 w x ≠ 0 then 1 else 0 : ℕ) : ℝ)) =
            ∑ x : Fin m → ZMod 3, (2 / 3 : ℝ) * (1 - (zeta 3 ^ (f x - dotProd3 w x).val).re) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← hzeta_re (f x - dotProd3 w x)]
          split_ifs <;> simp
        rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hwalsh_re : (∑ x : Fin m → ZMod 3, (zeta 3 ^ (f x - dotProd3 w x).val).re) = (walsh3 f w).re := by
          unfold walsh3
          rw [Complex.re_sum]
        rw [hwalsh_re]
        have hpow : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        rw [hpow]
        ring
      by_cases hu1 : u = 1
      · subst hu1
        simp only [↓reduceIte, one_mul]
        have heq : (Finset.univ.filter (fun x : Fin m → ZMod 3 => f x + dotProd3 v x ≠ 0)) =
            (Finset.univ.filter (fun x : Fin m → ZMod 3 => f x - dotProd3 (-v) x ≠ 0)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdot : dotProd3 (-v) x = -(dotProd3 v x) := by
            simp [dotProd3, Finset.sum_neg_distrib]
          rw [hdot, sub_neg_eq_add]
        rw [heq, hsum_formula (-v)]
      · simp only [hu1, ↓reduceIte]
        have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by
          fin_cases u
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hu2 : u = 2 := by rcases hu_cases with rfl | rfl | rfl <;> simp_all
        subst hu2
        have heq : (Finset.univ.filter (fun x : Fin m → ZMod 3 => 2 * f x + dotProd3 v x ≠ 0)) =
            (Finset.univ.filter (fun x : Fin m → ZMod 3 => f x - dotProd3 v x ≠ 0)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hneg : (2 : ZMod 3) * f x + dotProd3 v x = -(f x - dotProd3 v x) := by
            have h2 : (2 : ZMod 3) = -1 := by decide
            rw [h2]; ring
          rw [hneg, neg_ne_zero]
        rw [heq, hsum_formula v]

theorem prove_claim_18 : claim_18 := by
  intro m k i hm hk hkm hi him
  have hlloyd : lloyd 3 k i m = krawtchouk 3 k (i - 1) (m - 1) :=
    prove_claim_2 3 m i k (by omega) (by omega) hi him
  rw [hlloyd]
  have hvand : (Nat.choose (m - 1) k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (i - 1) j : ℤ) * (Nat.choose (m - i) (k - j) : ℤ) := by
    have hm1 : (i - 1) + (m - i) = m - 1 := by omega
    have hnat := Nat.add_choose_eq (i - 1) (m - i) k
    rw [hm1] at hnat
    have hnat2 : Nat.choose (m - 1) k =
        ∑ j ∈ Finset.range (k + 1), Nat.choose (i - 1) j * Nat.choose (m - i) (k - j) := by
      rw [hnat, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose (i - 1) a * Nat.choose (m - i) b) k]
    exact_mod_cast hnat2
  have hnonneg : 0 ≤ (2 : ℤ) ^ (k - 1) * (Nat.choose (m - 1) k : ℤ) + krawtchouk 3 k (i - 1) (m - 1) := by
    rw [hvand]
    unfold krawtchouk
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : (m - 1) - (i - 1) = m - i := by omega
    rw [hsub]
    have hnorm : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
    rw [hnorm]
    have hfac : (2 : ℤ) ^ (k - 1) * ((Nat.choose (i - 1) j : ℤ) * (Nat.choose (m - i) (k - j) : ℤ)) +
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * (Nat.choose (i - 1) j : ℤ) * (Nat.choose (m - i) (k - j) : ℤ) =
        ((Nat.choose (i - 1) j : ℤ) * (Nat.choose (m - i) (k - j) : ℤ)) *
          ((2 : ℤ) ^ (k - 1) + (-1 : ℤ) ^ j * (2 : ℤ) ^ (k - j)) := by ring
    rw [hfac]
    apply mul_nonneg (by positivity)
    rcases j with _ | j
    · positivity
    · rcases j with _ | j
      · norm_num
      · have hle : (2 : ℤ) ^ (k - (j + 2)) ≤ (2 : ℤ) ^ (k - 1) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
        have habs : (-1 : ℤ) ^ (j + 2) * (2 : ℤ) ^ (k - (j + 2)) ≥ -((2 : ℤ) ^ (k - (j + 2))) := by
          rcases Nat.even_or_odd (j + 2) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
          · rw [hr, pow_add, pow_mul]; norm_num
        linarith
  have hsum_gt : (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) + 2 <
      ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) := by
    have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hkmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_refl k⟩
    have h1nek : (1 : ℕ) ≠ k := by omega
    have hsub : ({1, k} : Finset ℕ) ⊆ Finset.Icc 1 k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1mem
      · exact hkmem
    have hle_sum : ∑ j ∈ ({1, k} : Finset ℕ), (2 : ℤ) ^ j * (Nat.choose m j : ℤ) ≤
        ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    rw [Finset.sum_pair h1nek] at hle_sum
    have hm1 : m = (m - 1) + 1 := by omega
    have hch_k : Nat.choose (m - 1) k ≤ Nat.choose m k := by
      rw [hm1]
      exact Nat.choose_le_succ (m - 1) k
    have hch_kZ : (Nat.choose (m - 1) k : ℤ) ≤ (Nat.choose m k : ℤ) := by exact_mod_cast hch_k
    have hch_1 : (Nat.choose m 1 : ℤ) = (m : ℤ) := by simp
    have hterm_k : (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) ≤ (2 : ℤ) ^ k * (Nat.choose m k : ℤ) :=
      mul_le_mul_of_nonneg_left hch_kZ (by positivity)
    have hterm_1 : (2 : ℤ) < (2 : ℤ) ^ 1 * (Nat.choose m 1 : ℤ) := by
      rw [hch_1]; omega
    linarith
  have hpow2 : (2 : ℤ) * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hnonneg2 : 0 ≤ (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) + 2 * krawtchouk 3 k (i - 1) (m - 1) := by
    rw [← hpow2]
    linarith
  linarith

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℕ => p.coeff 0) h
  have hL : (weightEnum (gFun 7 2)).coeff 0 = 1 := by
    unfold weightEnum
    letI : DecidableEq ({x : Fin 7 → ZMod 3 // x ≠ 0} → ZMod 3) := Classical.decEq _
    letI : Fintype (ternaryCode (gFun 7 2)) := Fintype.ofFinite _
    change (Polynomial.lcoeff ℕ 0) (∑ c : ternaryCode (gFun 7 2), Polynomial.X ^ (subWt c.1)) = 1
    rw [map_sum]
    rw [Finset.sum_eq_single (0 : ternaryCode (gFun 7 2))]
    · have h0 : subWt (0 : ternaryCode (gFun 7 2)).1 = 0 := by
        unfold subWt; simp
      rw [h0, pow_zero]
      simp [Polynomial.lcoeff_apply]
    · intro c _ hc0
      have hne : subWt c.1 ≠ 0 := by
        intro hwt0
        apply hc0
        apply Subtype.ext
        ext x
        by_contra hx
        have hpos : 0 < subWt c.1 :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        omega
      change (Polynomial.X ^ subWt c.1 : Polynomial ℕ).coeff 0 = 0
      rw [Polynomial.coeff_X_pow]
      simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hR : 2 ≤ (1 + Polynomial.C 2 * Polynomial.X ^ 98 +
      Polynomial.C (1344 ^ 1451) + Polynomial.C (1120 ^ 1454) + Polynomial.C (896 ^ 1457) +
      Polynomial.C 2186 * Polynomial.X ^ 1458 + Polynomial.C 560 * Polynomial.X ^ 1466 +
      Polynomial.C 256 * Polynomial.X ^ 1472 + Polynomial.C 168 * Polynomial.X ^ 1487 +
      Polynomial.C 28 * Polynomial.X ^ 1517 : Polynomial ℕ).coeff 0 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
    have hpow : 1 ≤ 1344 ^ 1451 := Nat.one_le_pow 1451 1344 (by omega)
    omega
  omega

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  letI : Fintype (ternaryCode (gFun 7 2)) := Fintype.ofFinite _
  set S := (Finset.univ.image (fun c : ternaryCode (gFun 7 2) => subWt c.1)).filter (fun w => w ≠ 0)
  have hmem : ∀ u v, subWt (ternaryCodeMap (gFun 7 2) (u, v)) ≠ 0 →
      subWt (ternaryCodeMap (gFun 7 2) (u, v)) ∈ S := by
    intro u v hne
    refine Finset.mem_filter.mpr ⟨?_, hne⟩
    refine Finset.mem_image.mpr ⟨⟨ternaryCodeMap (gFun 7 2) (u, v), ⟨(u, v), rfl⟩⟩, Finset.mem_univ _, rfl⟩
  let A1 : Finset (Fin 7 → ZMod 3) :=
    Finset.univ.filter (fun x : Fin 7 → ZMod 3 => (Finset.univ.filter (fun i : Fin 7 => x i ≠ 0)).card = 1)
  let A2 : Finset (Fin 7 → ZMod 3) :=
    Finset.univ.filter (fun x : Fin 7 → ZMod 3 => (Finset.univ.filter (fun i : Fin 7 => x i ≠ 0)).card = 2)
  let A : Finset (Fin 7 → ZMod 3) :=
    Finset.univ.filter (fun x : Fin 7 → ZMod 3 => gFun 7 2 x ≠ 0)
  have hA_eq : A = A1 ∪ A2 := by
    ext x
    simp only [A, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold gFun
    split_ifs with h12
    · exact ⟨fun _ => by omega, fun _ => by decide⟩
    · exact ⟨fun h0 => absurd rfl h0, fun h12' => by omega⟩
  have hA_disj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  let f1 : Fin 7 × Bool → (Fin 7 → ZMod 3) := fun p => Pi.single p.1 (if p.2 then 1 else 2)
  have hf1_inj : Function.Injective f1 := by
    rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have hi : i1 = i2 := by
      by_contra hne
      have := congrFun heq i1
      simp only [f1, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      cases b1 <;> simp_all
    subst hi
    have hb : b1 = b2 := by
      have := congrFun heq i1
      simp only [f1, Pi.single_eq_same] at this
      cases b1 <;> cases b2 <;> simp_all
    rw [hb]
  have hA1_img : A1 = Finset.univ.image f1 := by
    ext x
    simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcard
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      have hxi : x i ≠ 0 := by
        have : i ∈ Finset.univ.filter (fun j : Fin 7 => x j ≠ 0) := by rw [hi]; simp
        exact (Finset.mem_filter.mp this).2
      have hzero : ∀ j : Fin 7, j ≠ i → x j = 0 := by
        intro j hji
        by_contra hxj
        have : j ∈ Finset.univ.filter (fun k : Fin 7 => x k ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
        rw [hi, Finset.mem_singleton] at this
        exact hji this
      have hb : x i = 1 ∨ x i = 2 := by
        have hcases : x i = 0 ∨ x i = 1 ∨ x i = 2 := by
          generalize hz : x i = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hcases with h0 | h1 | h2
        · exact absurd h0 hxi
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hb with h1 | h2
      · refine ⟨(i, true), ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [f1, h1]
        · simp [f1, Pi.single_eq_of_ne hji, hzero j hji]
      · refine ⟨(i, false), ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [f1, h2]
        · simp [f1, Pi.single_eq_of_ne hji, hzero j hji]
    · rintro ⟨⟨i, b⟩, rfl⟩
      have hfilt : Finset.univ.filter (fun j : Fin 7 => f1 (i, b) j ≠ 0) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f1]
        by_cases hji : j = i
        · subst hji
          have h10 : (1 : ZMod 3) ≠ 0 := by decide
          have h20 : (2 : ZMod 3) ≠ 0 := by decide
          cases b <;> simp [h10, h20]
        · simp [hji]
      rw [hfilt, Finset.card_singleton]
  let P2 := {p : Fin 7 × Fin 7 // p.1 < p.2} × Bool × Bool
  let f2 : P2 → (Fin 7 → ZMod 3) := fun q =>
    Pi.single q.1.1.1 (if q.2.1 then 1 else 2) + Pi.single q.1.1.2 (if q.2.2 then 1 else 2)
  have hf2_inj : Function.Injective f2 := by
    rintro ⟨⟨⟨i1, j1⟩, hij1⟩, b1, c1⟩ ⟨⟨⟨i2, j2⟩, hij2⟩, b2, c2⟩ heq
    have hsupp : ∀ (a b : Fin 7) (hab : a < b) (x y : Bool),
        Finset.univ.filter (fun k : Fin 7 => f2 (⟨(a, b), hab⟩, x, y) k ≠ 0) = {a, b} := by
      intro a b hab x y
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, f2, Pi.add_apply]
      by_cases hka : k = a
      · subst k
        have hne : a ≠ b := ne_of_lt hab
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, true_or, iff_true]
        cases x <;> simp [h10, h20]
      · by_cases hkb : k = b
        · subst k
          have hne : b ≠ a := ne_of_gt hab
          simp only [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add, or_true, iff_true]
          cases y <;> simp [h10, h20]
        · simp [Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hkb, hka, hkb]
    have hset_eq : ({i1, j1} : Finset (Fin 7)) = {i2, j2} := by
      rw [← hsupp i1 j1 hij1 b1 c1, ← hsupp i2 j2 hij2 b2 c2, heq]
    have hi_mem : i1 ∈ ({i2, j2} : Finset (Fin 7)) := by rw [← hset_eq]; simp
    have hj_mem : j1 ∈ ({i2, j2} : Finset (Fin 7)) := by rw [← hset_eq]; simp
    have hi2_mem : i2 ∈ ({i1, j1} : Finset (Fin 7)) := by rw [hset_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem hi2_mem
    have hij_eq : i1 = i2 ∧ j1 = j2 := by
      rcases hi_mem with rfl | rfl
      · rcases hj_mem with h | rfl
        · exact absurd h.symm (ne_of_lt hij1)
        · exact ⟨rfl, rfl⟩
      · exfalso
        rcases hi2_mem with h | h
        · rw [h] at hij2; exact lt_irrefl _ hij2
        · rw [h] at hij2; exact lt_irrefl _ (lt_trans hij1 hij2)
    rcases hij_eq with ⟨rfl, rfl⟩
    have hne : i1 ≠ j1 := ne_of_lt hij1
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have hb : b1 = b2 := by
      have := congrFun heq i1
      simp only [f2, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at this
      cases b1 <;> cases b2 <;> simp_all
    have hc : c1 = c2 := by
      have := congrFun heq j1
      simp only [f2, Pi.add_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add] at this
      cases c1 <;> cases c2 <;> simp_all
    subst hb; subst hc; rfl
  have hA2_img : A2 = Finset.univ.image f2 := by
    ext x
    simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcard
      obtain ⟨a, b, hab_ne, hset⟩ := Finset.card_eq_two.mp hcard
      have hab_ord : a < b ∨ b < a := lt_or_gt_of_ne hab_ne
      have hwork : ∀ i j : Fin 7, i < j →
          Finset.univ.filter (fun k : Fin 7 => x k ≠ 0) = {i, j} →
          ∃ q : P2, f2 q = x := by
        intro i j hij hsf
        have hxi : x i ≠ 0 := by
          have : i ∈ Finset.univ.filter (fun k : Fin 7 => x k ≠ 0) := by rw [hsf]; simp
          exact (Finset.mem_filter.mp this).2
        have hxj : x j ≠ 0 := by
          have : j ∈ Finset.univ.filter (fun k : Fin 7 => x k ≠ 0) := by rw [hsf]; simp
          exact (Finset.mem_filter.mp this).2
        have hzero : ∀ k : Fin 7, k ≠ i → k ≠ j → x k = 0 := by
          intro k hki hkj
          by_contra hxk
          have : k ∈ Finset.univ.filter (fun l : Fin 7 => x l ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩
          rw [hsf, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        have hbi : ∃ bi : Bool, (if bi then (1 : ZMod 3) else 2) = x i := by
          generalize hz : x i = z at hxi ⊢
          fin_cases z
          · exact absurd rfl hxi
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
        have hbj : ∃ bj : Bool, (if bj then (1 : ZMod 3) else 2) = x j := by
          generalize hz : x j = z at hxj ⊢
          fin_cases z
          · exact absurd rfl hxj
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
        obtain ⟨bi, hbi⟩ := hbi
        obtain ⟨bj, hbj⟩ := hbj
        refine ⟨(⟨(i, j), hij⟩, bi, bj), ?_⟩
        ext k
        simp only [f2, Pi.add_apply]
        by_cases hki : k = i
        · subst hki; simp [Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hij), hbi]
        · by_cases hkj : k = j
          · subst hkj; simp [Pi.single_eq_of_ne (ne_of_gt hij), Pi.single_eq_same, hbj]
          · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hzero k hki hkj]
      rcases hab_ord with hlt | hgt
      · exact hwork a b hlt hset
      · exact hwork b a hgt (by rw [hset, Finset.pair_comm])
    · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, b, c⟩, rfl⟩
      have hfilt : Finset.univ.filter (fun k : Fin 7 => f2 (⟨(i, j), hij⟩, b, c) k ≠ 0) = {i, j} := by
        have h10 : (1 : ZMod 3) ≠ 0 := by decide
        have h20 : (2 : ZMod 3) ≠ 0 := by decide
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, f2, Pi.add_apply]
        by_cases hki : k = i
        · subst hki; simp only [Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hij), add_zero, true_or, iff_true]
          cases b <;> simp [h10, h20]
        · by_cases hkj : k = j
          · subst hkj; simp only [Pi.single_eq_of_ne (ne_of_gt hij), Pi.single_eq_same, zero_add, or_true, iff_true]
            cases c <;> simp [h10, h20]
          · simp [hki, hkj]
      rw [hfilt, Finset.card_pair (ne_of_lt hij)]
  have hwt_u1_v0 : subWt (ternaryCodeMap (gFun 7 2) (1, 0)) = 98 := by
    have h1 : subWt (ternaryCodeMap (gFun 7 2) (1, 0)) = A.card := by
      unfold subWt
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hgx : gFun 7 2 x.1 ≠ 0 := by
          have hx' := (Finset.mem_filter.mp hx).2
          simpa [ternaryCodeMap, dotProd3] using hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro x hx
        have hgx : gFun 7 2 x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp [gFun] at hgx
        refine ⟨⟨x, hx0⟩, ?_, rfl⟩
        simp [ternaryCodeMap, dotProd3, hgx]
    rw [h1, hA_eq, Finset.card_union_of_disjoint hA_disj, hA1_img, hA2_img,
      Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj]
    decide
  let vr : ℕ → (Fin 7 → ZMod 3) := fun r i => if i.val < r then 1 else 0
  have hwt_u0 : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      subWt (ternaryCodeMap (gFun 7 2) (0, vr r)) = 1458 := by
    intro r hr1 hr7
    have hcard_all : (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => dotProd3 (vr r) x ≠ 0)).card = 1458 := by
      let L : (Fin 7 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
        { toFun := fun x => dotProd3 (vr r) x
          map_add' := fun x y => by simp [dotProd3, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [dotProd3, Finset.mul_sum, mul_left_comm] }
      have hsurj : Function.Surjective L := by
        intro c
        refine ⟨Pi.single 0 c, ?_⟩
        change dotProd3 (vr r) (Pi.single 0 c) = c
        unfold dotProd3
        rw [Finset.sum_eq_single (0 : Fin 7)]
        · have h0lt : ((0 : Fin 7) : ℕ) < r := by change 0 < r; omega
          simp only [vr, h0lt, ↓reduceIte, Pi.single_eq_same, one_mul]
        · intro j _ hj0; simp [Pi.single_eq_of_ne hj0]
        · intro hni; exact absurd (Finset.mem_univ _) hni
      have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker L) = 6 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
          Fintype.card_fin] at hrn
        omega
      letI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
      have hker_card : Fintype.card (LinearMap.ker L) = 729 := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker L)
        rw [ZMod.card 3, hker_dim] at hc
        simpa [Nat.card_eq_fintype_card] using hc
      have hzero_card : (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => dotProd3 (vr r) x = 0)).card = 729 := by
        rw [← hker_card]
        refine Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker L)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ h; exact congrArg Subtype.val h
        · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 7 → ZMod 3))) (p := fun x => dotProd3 (vr r) x = 0)
      simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
      rw [hzero_card] at htot
      change 729 + (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => dotProd3 (vr r) x ≠ 0)).card = 3 ^ 7 at htot
      omega
    have hsub_eq : subWt (ternaryCodeMap (gFun 7 2) (0, vr r)) =
        (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => dotProd3 (vr r) x ≠ 0)).card := by
      unfold subWt
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [ternaryCodeMap] using hx'
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro x hx
        have hdx : dotProd3 (vr r) x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp [dotProd3] at hdx
        exact ⟨⟨x, hx0⟩, by simp [ternaryCodeMap, hdx], rfl⟩
    rw [hsub_eq, hcard_all]
  have hwt_u1_vr : ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      subWt (ternaryCodeMap (gFun 7 2) (1, vr r)) +
        ((Finset.univ.filter (fun p : Fin 7 × Bool => dotProd3 (vr r) (f1 p) = 2)).card +
         (Finset.univ.filter (fun q : P2 => dotProd3 (vr r) (f2 q) = 2)).card) =
      1458 +
        ((Finset.univ.filter (fun p : Fin 7 × Bool => dotProd3 (vr r) (f1 p) = 0)).card +
         (Finset.univ.filter (fun q : P2 => dotProd3 (vr r) (f2 q) = 0)).card) := by
    intro r hr1 hr7
    have h0_eq : (A.filter (fun x => dotProd3 (vr r) x = 0)).card =
        (Finset.univ.filter (fun p : Fin 7 × Bool => dotProd3 (vr r) (f1 p) = 0)).card +
        (Finset.univ.filter (fun q : P2 => dotProd3 (vr r) (f2 q) = 0)).card := by
      rw [hA_eq, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hA_disj), hA1_img, hA2_img,
        Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj]
    have h2_eq : (A.filter (fun x => dotProd3 (vr r) x = 2)).card =
        (Finset.univ.filter (fun p : Fin 7 × Bool => dotProd3 (vr r) (f1 p) = 2)).card +
        (Finset.univ.filter (fun q : P2 => dotProd3 (vr r) (f2 q) = 2)).card := by
      rw [hA_eq, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hA_disj), hA1_img, hA2_img,
        Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj]
    rw [← h0_eq, ← h2_eq, ← hwt_u0 r hr1 hr7]
    have hsub1 : subWt (ternaryCodeMap (gFun 7 2) (1, vr r)) =
        (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => gFun 7 2 x + dotProd3 (vr r) x ≠ 0)).card := by
      unfold subWt
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [ternaryCodeMap] using hx'
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro x hx
        have hdx : gFun 7 2 x + dotProd3 (vr r) x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp [gFun, dotProd3] at hdx
        exact ⟨⟨x, hx0⟩, by simp [ternaryCodeMap, hdx], rfl⟩
    have hsub0 : subWt (ternaryCodeMap (gFun 7 2) (0, vr r)) =
        (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => dotProd3 (vr r) x ≠ 0)).card := by
      unfold subWt
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [ternaryCodeMap] using hx'
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro x hx
        have hdx : dotProd3 (vr r) x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp [dotProd3] at hdx
        exact ⟨⟨x, hx0⟩, by simp [ternaryCodeMap, hdx], rfl⟩
    rw [hsub1, hsub0]
    have hA_filt : ∀ c : ZMod 3, (A.filter (fun x => dotProd3 (vr r) x = c)).card =
        (Finset.univ.filter (fun x : Fin 7 → ZMod 3 => gFun 7 2 x ≠ 0 ∧ dotProd3 (vr r) x = c)).card := by
      intro c
      dsimp only [A]
      rw [Finset.filter_filter]
    rw [hA_filt 2, hA_filt 0]
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hgx : gFun 7 2 x = 0
    · simp only [hgx, zero_add, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    · have hgx1 : gFun 7 2 x = 1 := by
        unfold gFun at hgx ⊢
        split_ifs at hgx ⊢ <;> simp_all
      rw [hgx1]
      have hz_cases : dotProd3 (vr r) x = 0 ∨ dotProd3 (vr r) x = 1 ∨ dotProd3 (vr r) x = 2 := by
        generalize hz : dotProd3 (vr r) x = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h02 : (0 : ZMod 3) ≠ 2 := by decide
      have h12 : (1 : ZMod 3) ≠ 2 := by decide
      have h11 : (1 : ZMod 3) + 1 ≠ 0 := by decide
      have h12_0 : (1 : ZMod 3) + 2 = 0 := by decide
      rcases hz_cases with hz0 | hz1 | hz2
      · rw [hz0]; simp only [add_zero, h10, h02, ne_eq, not_false_eq_true, not_true_eq_false,
          true_and, and_false, and_true, ↓reduceIte]
      · rw [hz1]; simp only [h11, h10, h12, ne_eq, not_false_eq_true, true_and, and_false, ↓reduceIte]
      · rw [hz2]; simp only [h12_0, h10, h20, ne_eq, not_true_eq_false, not_false_eq_true,
          true_and, and_true, and_false, ↓reduceIte]
  have hdot_f1 : ∀ (r : ℕ) (p : Fin 7 × Bool),
      dotProd3 (vr r) (f1 p) = if p.1.val < r then (if p.2 then 1 else 2) else 0 := by
    intro r ⟨i, b⟩
    unfold dotProd3 f1 vr
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      split_ifs <;> simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hni; exact absurd (Finset.mem_univ _) hni
  have hdot_f2 : ∀ (r : ℕ) (q : P2),
      dotProd3 (vr r) (f2 q) =
        (if q.1.1.1.val < r then (if q.2.1 then 1 else 2) else 0) +
        (if q.1.1.2.val < r then (if q.2.2 then 1 else 2) else 0) := by
    intro r ⟨⟨⟨i, j⟩, hij⟩, b1, b2⟩
    unfold dotProd3 f2 vr
    have hsplit : ∀ k : Fin 7,
        (if k.val < r then (1 : ZMod 3) else 0) *
          (((Pi.single i (if b1 then (1 : ZMod 3) else 2) : Fin 7 → ZMod 3) +
            (Pi.single j (if b2 then (1 : ZMod 3) else 2) : Fin 7 → ZMod 3)) k) =
        (if k.val < r then (1 : ZMod 3) else 0) * (Pi.single i (if b1 then (1 : ZMod 3) else 2) : Fin 7 → ZMod 3) k +
        (if k.val < r then (1 : ZMod 3) else 0) * (Pi.single j (if b2 then (1 : ZMod 3) else 2) : Fin 7 → ZMod 3) k := by
      intro k; simp only [Pi.add_apply, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]; split_ifs <;> simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]; split_ifs <;> simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hni; exact absurd (Finset.mem_univ _) hni
  have hw_v1 : subWt (ternaryCodeMap (gFun 7 2) (1, vr 1)) = 1517 := by
    have h1 := hwt_u1_vr 1 (by omega) (by omega)
    simp_rw [hdot_f1, hdot_f2] at h1
    have h2 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 1 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 2)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 1 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 1 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 2)).card = 13 := by decide
    have h3 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 1 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 0)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 1 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 1 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 0)).card = 72 := by decide
    omega
  have hw_v2 : subWt (ternaryCodeMap (gFun 7 2) (1, vr 2)) = 1487 := by
    have h1 := hwt_u1_vr 2 (by omega) (by omega)
    simp_rw [hdot_f1, hdot_f2] at h1
    have h2 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 2 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 2)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 2 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 2 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 2)).card = 23 := by decide
    have h3 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 2 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 0)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 2 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 2 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 0)).card = 52 := by decide
    omega
  have hw_v3 : subWt (ternaryCodeMap (gFun 7 2) (1, vr 3)) = 1466 := by
    have h1 := hwt_u1_vr 3 (by omega) (by omega)
    simp_rw [hdot_f1, hdot_f2] at h1
    have h2 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 3 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 2)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 3 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 3 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 2)).card = 30 := by decide
    have h3 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 3 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 0)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 3 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 3 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 0)).card = 38 := by decide
    omega
  have hw_v4 : subWt (ternaryCodeMap (gFun 7 2) (1, vr 4)) = 1454 := by
    have h1 := hwt_u1_vr 4 (by omega) (by omega)
    simp_rw [hdot_f1, hdot_f2] at h1
    have h2 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 4 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 2)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 4 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 4 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 2)).card = 34 := by decide
    have h3 : (Finset.univ.filter (fun p : Fin 7 × Bool =>
          (if p.1.val < 4 then (if p.2 then (1 : ZMod 3) else 2) else 0) = 0)).card +
        (Finset.univ.filter (fun q : P2 =>
          (if q.1.1.1.val < 4 then (if q.2.1 then (1 : ZMod 3) else 2) else 0) +
          (if q.1.1.2.val < 4 then (if q.2.2 then (1 : ZMod 3) else 2) else 0) = 0)).card = 30 := by decide
    omega
  have hw_u0_1 : subWt (ternaryCodeMap (gFun 7 2) (0, vr 1)) = 1458 := hwt_u0 1 (by omega) (by omega)
  have hsub6 : ({98, 1454, 1458, 1466, 1487, 1517} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hwt_u1_v0]; exact hmem 1 0 (by omega)
    · rw [← hw_v4]; exact hmem 1 (vr 4) (by omega)
    · rw [← hw_u0_1]; exact hmem 0 (vr 1) (by omega)
    · rw [← hw_v3]; exact hmem 1 (vr 3) (by omega)
    · rw [← hw_v2]; exact hmem 1 (vr 2) (by omega)
    · rw [← hw_v1]; exact hmem 1 (vr 1) (by omega)
  have hcard6 : ({98, 1454, 1458, 1466, 1487, 1517} : Finset ℕ).card = 6 := by decide
  have hle := Finset.card_le_card hsub6
  have hS5 : S.card = 5 := h
  omega

end Audit.A2498
