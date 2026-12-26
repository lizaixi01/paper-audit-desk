import Mathlib
import Audit.A7604

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9781

open Audit.A7604


lemma xi6_cube : (xi 6) ^ 3 = -1 := by
  unfold xi
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)
  change (Complex.exp z) ^ 3 = -1
  have hpow : (Complex.exp z) ^ 3 = Complex.exp (3 * z) := by
    calc
      (Complex.exp z) ^ 3 = Complex.exp z * Complex.exp z * Complex.exp z := by ring
      _ = Complex.exp (z + z) * Complex.exp z := by rw [← Complex.exp_add]
      _ = Complex.exp (z + z + z) := by rw [← Complex.exp_add]
      _ = Complex.exp (3 * z) := by congr 1; ring
  rw [hpow]
  have h : 3 * z = Real.pi * Complex.I := by
    dsimp [z]
    ring
  rw [h, Complex.exp_pi_mul_I]

lemma xi6_re : (xi 6).re = 1 / 2 := by
  unfold xi
  rw [Complex.exp_re]
  have h1 : (2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)).re = 0 := by simp
  have h2 : (2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)).im = Real.pi / 3 := by
    simp; ring
  rw [h1, h2, Real.exp_zero, Real.cos_pi_div_three]
  ring

lemma xi6_im : (xi 6).im = Real.sqrt 3 / 2 := by
  unfold xi
  rw [Complex.exp_im]
  have h1 : (2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)).re = 0 := by simp
  have h2 : (2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)).im = Real.pi / 3 := by
    simp; ring
  rw [h1, h2, Real.exp_zero, Real.sin_pi_div_three]
  ring

lemma xi6_quad : (xi 6) ^ 2 - xi 6 + 1 = 0 := by
  have hfac : (xi 6) ^ 3 + 1 = ((xi 6) + 1) * ((xi 6) ^ 2 - xi 6 + 1) := by ring
  have hne : xi 6 + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [xi6_im] at him
  have hc : (xi 6) ^ 3 + 1 = 0 := by rw [xi6_cube]; norm_num
  exact (mul_eq_zero.mp (hfac ▸ hc)).resolve_left hne

lemma xi6_lin_indep (A B : ℤ) (h : (A : ℂ) + (B : ℂ) * xi 6 = 0) : A = 0 ∧ B = 0 := by
  have him := congrArg Complex.im h
  simp [Complex.mul_im, xi6_im] at him
  subst B
  have hre := congrArg Complex.re h
  simp at hre
  exact ⟨by exact_mod_cast hre, rfl⟩

/-- (xi 6)^k 表示为 A + B * xi 6 的整系数对。 -/
def red (e : ZMod 6) : ℤ × ℤ :=
  match e.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

lemma xi6_pow_red (e : ZMod 6) :
    (xi 6) ^ e.val = (red e).1 + (red e).2 * xi 6 := by
  have hlt : e.val < 6 := ZMod.val_lt e
  have hq2 : (xi 6) ^ 2 = xi 6 - 1 := by
    calc (xi 6) ^ 2 = ((xi 6) ^ 2 - xi 6 + 1) + (xi 6 - 1) := by ring
      _ = xi 6 - 1 := by rw [xi6_quad]; ring
  have hq4 : (xi 6) ^ 4 = -xi 6 := by
    calc (xi 6) ^ 4 = (xi 6) ^ 3 * xi 6 := by ring
      _ = -xi 6 := by rw [xi6_cube]; ring
  have hq5 : (xi 6) ^ 5 = 1 - xi 6 := by
    calc (xi 6) ^ 5 = (xi 6) ^ 3 * (xi 6) ^ 2 := by ring
      _ = -(xi 6) ^ 2 := by rw [xi6_cube]; ring
      _ = 1 - xi 6 := by rw [hq2]; ring
  have hc : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 ∨ e.val = 3 ∨ e.val = 4 ∨ e.val = 5 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5
  · simp [red, h0]
  · simp [red, h1]
  · simp [red, h2, hq2]; ring
  · simp [red, h3, xi6_cube]
  · simp [red, h4, hq4]
  · simp [red, h5, hq5]; ring

lemma sum_red {α : Type*} (s : Finset α) (f : α → ZMod 6) :
    (∑ x ∈ s, (xi 6) ^ (f x).val) =
      (((∑ x ∈ s, (red (f x)).1) : ℤ) : ℂ) +
        (((∑ x ∈ s, (red (f x)).2) : ℤ) : ℂ) * xi 6 := by
  simp_rw [xi6_pow_red]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul]
  push_cast
  rfl

def famData : List (List (List ℕ)) := [
  [[0,0,0,0,0,3], [0,3,0,3,0,0], [0,0,3,3,0,3], [0,3,3,0,0,0]],
  [[0,1,2,3,4,2], [0,4,2,0,4,5], [0,1,5,0,4,2], [0,4,5,3,4,5]],
  [[0,2,4,0,2,1], [0,5,4,3,2,4], [0,2,1,3,2,1], [0,5,1,0,2,4]],
  [[0,3,0,3,0,0], [0,0,0,0,0,3], [0,3,3,0,0,0], [0,0,3,3,0,3]],
  [[0,4,2,0,4,5], [0,1,2,3,4,2], [0,4,5,3,4,5], [0,1,5,0,4,2]],
  [[0,5,4,3,2,4], [0,2,4,0,2,1], [0,5,1,0,2,4], [0,2,1,3,2,1]],
]
def fam (i : Fin 6) (n : Fin 4) (t : ℕ) : ZMod 6 :=
  ((famData.getD i.val []).getD n.val []).getD t 0

def redA (e : ZMod 6) : ℤ := (red e).1
def redB (e : ZMod 6) : ℤ := (red e).2

def corrPairZ (a b : ℕ → ZMod 6) (τ : ℤ) : ℤ × ℤ :=
  if 0 ≤ τ then
    (∑ i ∈ Finset.range (6 - τ.toNat), redA (a i - b (i + τ.toNat)),
     ∑ i ∈ Finset.range (6 - τ.toNat), redB (a i - b (i + τ.toNat)))
  else
    (∑ i ∈ Finset.range (6 - (-τ).toNat), redA (a (i + (-τ).toNat) - b i),
     ∑ i ∈ Finset.range (6 - (-τ).toNat), redB (a (i + (-τ).toNat) - b i))

def corrSetZ (A B : Fin 4 → ℕ → ZMod 6) (τ : ℤ) : ℤ × ℤ :=
  (∑ n : Fin 4, (corrPairZ (A n) (B n) τ).1,
   ∑ n : Fin 4, (corrPairZ (A n) (B n) τ).2)

lemma corrPairZ_eq (a b : ℕ → ZMod 6) (τ : ℤ) :
    corr a b 6 τ = ((corrPairZ a b τ).1 : ℂ) + ((corrPairZ a b τ).2 : ℂ) * xi 6 := by
  by_cases h : 0 ≤ τ
  · simp [corr, corrPos, corrPairZ, h, sum_red, redA, redB]
  · simp [corr, corrPairZ, h, sum_red, redA, redB]

lemma corrSetZ_eq (A B : Fin 4 → ℕ → ZMod 6) (τ : ℤ) :
    corrSet A B 6 τ = ((corrSetZ A B τ).1 : ℂ) + ((corrSetZ A B τ).2 : ℂ) * xi 6 := by
  simp [corrSet, corrSetZ, corrPairZ_eq, Finset.sum_add_distrib, ← Finset.sum_mul]

lemma corrSetZ_eq_zero_iff (A B : Fin 4 → ℕ → ZMod 6) (τ : ℤ) :
    corrSet A B 6 τ = 0 ↔ corrSetZ A B τ = (0, 0) := by
  rw [corrSetZ_eq]
  constructor
  · intro h
    have hz := xi6_lin_indep (corrSetZ A B τ).1 (corrSetZ A B τ).2 h
    ext <;> simp [hz.1, hz.2]
  · intro h
    simp [h]

lemma corrSetZ_eq_24_iff (A : Fin 4 → ℕ → ZMod 6) :
    corrSet A A 6 0 = ((24 : ℕ) : ℂ) ↔ corrSetZ A A 0 = (24, 0) := by
  rw [corrSetZ_eq]
  constructor
  · intro h
    have h'' : (((corrSetZ A A 0).1 - 24 : ℤ) : ℂ) + ((corrSetZ A A 0).2 : ℂ) * xi 6 = 0 := by
      calc
        (((corrSetZ A A 0).1 - 24 : ℤ) : ℂ) + ((corrSetZ A A 0).2 : ℂ) * xi 6
            = ((corrSetZ A A 0).1 : ℂ) + ((corrSetZ A A 0).2 : ℂ) * xi 6 - 24 := by
                push_cast; ring
        _ = 0 := by rw [h]; norm_num
    have hz := xi6_lin_indep ((corrSetZ A A 0).1 - 24) (corrSetZ A A 0).2 h''
    ext <;> simp
    · omega
    · exact hz.2
  · intro h
    simp [h]


lemma isZCCS_fam : IsZCCS fam 6 4 := by
  constructor
  · intro i
    fin_cases i <;> rw [corrSetZ_eq_24_iff] <;> decide
  constructor
  · intro i τ hτ hlt
    have hτ' : τ = -3 ∨ τ = -2 ∨ τ = -1 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by omega
    fin_cases i <;> rcases hτ' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [corrSetZ_eq_zero_iff] <;> decide
  · intro i j hij τ hlt
    have hτ' : τ = -3 ∨ τ = -2 ∨ τ = -1 ∨ τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by omega
    fin_cases i <;> fin_cases j
    all_goals
      first
      | omega
      | rcases hτ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [corrSetZ_eq_zero_iff] <;> decide

theorem solution : ¬ Audit.A7604.claim_2 := by
  intro h
  have hb := h 6 6 4 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fam isZCCS_fam
  norm_num at hb

end Sub.S9781
