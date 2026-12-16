import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4288

def isF (x : ℤ → ℝ) : Prop :=
  ∀ n, x (n + 3) = 2 * (x (n + 2) + x (n + 1)) - x n

def fibR (n : ℤ) : ℝ := (Int.fib n : ℝ)
def lucR (n : ℤ) : ℝ := fibR (n - 1) + fibR (n + 1)

def fibRec (x : ℤ → ℝ) : Prop :=
  ∀ n, x (n + 2) = x n + x (n + 1)

theorem fibR_rec : fibRec fibR := by
  intro n
  unfold fibR
  rw [Int.fib_add_two, Int.cast_add]

theorem fibRec_shift {x : ℤ → ℝ} (hx : fibRec x) (r : ℤ) :
    fibRec (fun n => x (n + r)) := by
  intro n
  have h := hx (n + r)
  rw [add_right_comm n r 2, add_right_comm n r 1] at h
  exact h

theorem lucR_rec : fibRec lucR := by
  intro n
  unfold lucR
  simp only [sub_eq_add_neg]
  have h := fibRec_shift fibR_rec (-1) n
  have k := fibRec_shift fibR_rec 1 n
  linarith only [h, k]

theorem product_isF {x y : ℤ → ℝ} (hx : fibRec x) (hy : fibRec y) :
    isF (fun n => x n * y n) := by
  simp only [isF]
  intro n
  rw [show n + 3 = n + 1 + 2 by ring, hx (n + 1), hy (n + 1),
      show n + 1 + 1 = n + 2 by ring, hx n, hy n]
  ring

theorem square_isF {x : ℤ → ℝ} (hx : fibRec x) : isF (fun n => x n ^ 2) := by
  simpa only [pow_two] using product_isF hx hx

theorem double_rec {x : ℤ → ℝ} (hx : fibRec x) (n : ℤ) :
    x (2 * (n + 2)) = 3 * x (2 * (n + 1)) - x (2 * n) := by
  have h₁ := hx (2 * n + 1)
  have h₂ := hx (2 * n + 2)
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring,
      show 2 * n + 1 + 2 = 2 * n + 2 + 1 by ring] at h₁
  rw [show 2 * (n + 2) = 2 * n + 2 + 2 by ring,
      show 2 * (n + 1) = 2 * n + 2 by ring]
  linarith only [hx (2 * n), h₁, h₂]

theorem double_isF {x : ℤ → ℝ} (hx : fibRec x) : isF (fun n => x (2 * n)) := by
  intro n
  have h := double_rec hx (n + 1)
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h
  linarith only [double_rec hx n, h]

theorem alternating_isF : isF (fun n => (-1 : ℝ) ^ n) := by
  simp only [isF]
  intro n
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  rw [zpow_add₀ h n 3, zpow_add₀ h n 2, zpow_add₀ h n 1]
  norm_num

def bothDirections : Prop :=
  isF (fun n => (-1 : ℝ) ^ n) ∧
  isF (fun n => fibR n ^ 2) ∧
  (∀ r : ℤ, isF (fun n => fibR (n + r) * fibR n)) ∧
  isF (fun n => fibR (2 * n)) ∧
  isF (fun n => lucR n ^ 2) ∧
  (∀ r : ℤ, isF (fun n => lucR (n + r) * lucR n)) ∧
  isF (fun n => lucR (2 * n)) ∧
  (∀ r : ℤ, isF (fun n => fibR n * lucR (n + r))) ∧
  ∀ (A B : ℤ → ℝ) (r : ℤ), isF A → isF B →
    isF (fun n => A (n + r)) ∧ isF (fun n => (r : ℝ) * A n) ∧
    isF (fun n => A n + B n) ∧ isF (fun n => A n - B n)

theorem prove_bothDirections : bothDirections := by
  refine ⟨alternating_isF, square_isF fibR_rec,
    fun r => product_isF (fibRec_shift fibR_rec r) fibR_rec,
    double_isF fibR_rec, square_isF lucR_rec,
    fun r => product_isF (fibRec_shift lucR_rec r) lucR_rec,
    double_isF lucR_rec,
    fun r => product_isF fibR_rec (fibRec_shift lucR_rec r), ?_⟩
  intro A B r hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have h := hA (n + r)
    rw [add_right_comm n r 3, add_right_comm n r 2, add_right_comm n r 1] at h
    exact h
  · simp only [isF]
    intro n
    rw [hA n]
    ring
  · simp only [isF]
    intro n
    rw [hA n, hB n]
    ring
  · simp only [isF]
    intro n
    rw [hA n, hB n]
    ring

def follows (g : ℝ → ℝ → ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 3) = g (x n) (x (n + 1)) (x (n + 2))

def sameStart (A B : ℕ → ℝ) : Prop :=
  (∀ n, A n = B n) ↔ A 0 = B 0 ∧ A 1 = B 1 ∧ A 2 = B 2

theorem initial_test {g : ℝ → ℝ → ℝ → ℝ} {A B : ℕ → ℝ}
    (ha : follows g A) (hb : follows g B) : sameStart A B := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  intro h
  have step (n : ℕ) : A n = B n ∧ A (n+1) = B (n+1) ∧ A (n+2) = B (n+2) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      change A (n+3) = B (n+3)
      rw [ha n, hb n, ih.1, ih.2.1, ih.2.2]
  exact fun n => (step n).1

def forwardF := follows (fun a b c => 2*(c+b)-a)

def claim_2 : Prop :=
  ∀ A B, forwardF A → forwardF B → sameStart A B

theorem prove_claim_2 : claim_2 := fun _ _ h k => initial_test h k

def altTwo (x : ℕ → ℝ) : Prop := ∀ n, x (n+2) = -x (n+1) + x n
def altThree := follows (fun a b c => -2*c+2*b+a)

def claim_3 : Prop :=
  ∀ A B, ((altTwo A ∧ altTwo B) ∨ (altThree A ∧ altThree B)) → sameStart A B

theorem prove_claim_3 : claim_3 := by
  intro A B h
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact initial_test (g := fun _ b c => -c+b) (fun n => ha (n+1)) (fun n => hb (n+1))
  · exact initial_test ha hb

noncomputable def reverseF (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | 1 => 2*(a 1+a 0)-a 2
  | 2 => 2*(reverseF a 1+a 0)-a 1
  | n+3 => 2*(reverseF a (n+2)+reverseF a (n+1))-reverseF a n

noncomputable def extendF (a : ℕ → ℝ) : ℤ → ℝ
  | .ofNat n => a n
  | .negSucc n => reverseF a (n+1)

theorem extendF_valid (a : ℕ → ℝ) (ha : forwardF a) :
    isF (extendF a) ∧ ∀ n : ℕ, extendF a n = a n := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i with
  | ofNat n => exact ha n
  | negSucc n =>
    match n with
    | 0 =>
      change a 2 = 2*(a 1+a 0)-reverseF a 1
      rw [reverseF]
      ring
    | 1 =>
      change a 1 = 2*(a 0+reverseF a 1)-reverseF a 2
      simp only [reverseF]
      ring
    | k+2 =>
      have he : extendF a (-(k : ℤ)) = reverseF a k := by
        cases k with
        | zero => exact (show a 0 = reverseF a 0 by rw [reverseF])
        | succ k => rfl
      rw [show Int.negSucc (k+2) + 3 = -(k : ℤ) by omega,
          show Int.negSucc (k+2) + 2 = Int.negSucc k by omega,
          show Int.negSucc (k+2) + 1 = Int.negSucc (k+1) by omega, he]
      change reverseF a k = 2*(reverseF a (k+1)+reverseF a (k+2))-reverseF a (k+3)
      simp only [reverseF]
      ring

def claim_1 : Prop :=
  bothDirections ∧ ∀ a : ℕ → ℝ, forwardF a →
    isF (extendF a) ∧ ∀ n : ℕ, extendF a n = a n

theorem prove_claim_1 : claim_1 := ⟨prove_bothDirections, extendF_valid⟩

def claim_4 : Prop :=
  ∀ r : ℤ, 4 * (-1 : ℤ) ^ (3 - r).natAbs +
    Int.fib (r + 3) * Int.fib (r - 3) - Int.fib r ^ 2 = 0

def claim_5 : Prop :=
  ∀ n r : ℤ, Int.fib n ^ 2 - Int.fib (n + r) * Int.fib (n - r) =
    (-1 : ℤ) ^ (n - r).natAbs * Int.fib r ^ 2

theorem prove_claim_5 : claim_5 := by
  intro n r
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (n - r) r
  rw [sub_add_cancel, show n - r + 2 * r = n + r by ring,
    mul_comm (Int.fib (n - r)) (Int.fib (n + r))] at h
  exact h

theorem prove_claim_4 : claim_4 := by
  intro r
  have h := prove_claim_5 r 3
  rw [show Int.fib 3 = 2 by rfl] at h
  rw [show 3 - r = -(r - 3) by ring, Int.natAbs_neg]
  linarith only [h]

theorem fib_product_step (a b : ℤ) :
    Int.fib (a + 2) * Int.fib (b + 2) =
    Int.fib a * Int.fib b + Int.fib (a + b + 2) := by
  rw [show a + b + 2 = (a + 1) + (b + 1) by ring,
      Int.fib_add (a + 1) (b + 1), add_sub_cancel_right,
      show b + 1 + 1 = b + 2 by ring, Int.fib_add_two a, Int.fib_add_two b]
  ring

theorem fib_product_sum (m : ℕ) (a b : ℤ) :
    Int.fib (2 * (m : ℤ) + a) * Int.fib (2 * (m : ℤ) + b) =
    Int.fib a * Int.fib b +
      ∑ j ∈ Finset.range m, Int.fib (4 * (j : ℤ) + (a + b + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ,
        show 2 * ((m : ℤ) + 1) + a = 2 * (m : ℤ) + a + 2 by ring,
        show 2 * ((m : ℤ) + 1) + b = 2 * (m : ℤ) + b + 2 by ring,
        fib_product_step, ih,
        show 2 * (m : ℤ) + a + (2 * (m : ℤ) + b) + 2 =
          4 * (m : ℤ) + (a + b + 2) by ring, add_assoc]

def claim_6 : Prop :=
  (∀ n : ℤ, (Int.fib n * Int.fib (n + 1)) ^ 2 +
    (Int.fib n * Int.fib (n + 2)) ^ 2 + (Int.fib (n + 1) * Int.fib (n + 2)) ^ 2 =
    (Int.fib n ^ 2 + Int.fib (n + 1) * Int.fib (n + 2)) ^ 2) ∧
  ∀ m : ℕ,
    Int.fib (2 * (m : ℤ) - 1) * Int.fib (2 * (m : ℤ)) =
      (∑ j ∈ Finset.range m, Int.fib (4 * (j : ℤ) + 1)) ∧
    Int.fib (2 * (m : ℤ) - 1) * Int.fib (2 * (m : ℤ) + 1) =
      1 + (∑ j ∈ Finset.range m, Int.fib (4 * (j : ℤ) + 2)) ∧
    Int.fib (2 * (m : ℤ)) * Int.fib (2 * (m : ℤ) + 1) =
      (∑ j ∈ Finset.range m, Int.fib (4 * (j : ℤ) + 3)) ∧
    Int.fib (2 * (m : ℤ)) * Int.fib (2 * (m : ℤ) + 2) =
      (∑ j ∈ Finset.range m, Int.fib (4 * (j : ℤ) + 4))

theorem prove_claim_6 : claim_6 := by
  constructor
  · intro n
    rw [Int.fib_add_two n]
    ring
  · intro m
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := fib_product_sum m (-1) 0
      norm_num [sub_eq_add_neg] at h ⊢
      exact h
    · have h := fib_product_sum m (-1) 1
      norm_num [sub_eq_add_neg] at h ⊢
      exact h
    · have h := fib_product_sum m 0 1
      norm_num at h
      exact h
    · have h := fib_product_sum m 0 2
      norm_num at h
      exact h

def csL (n : ℤ) : ℤ := Int.fib (n - 1) + Int.fib (n + 1)

theorem csPrev (n : ℤ) : Int.fib (n - 1) = Int.fib (n + 1) - Int.fib n := by
  have h := Int.fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, sub_add_cancel] at h
  linarith only [h]

theorem csBack (n : ℤ) : Int.fib (n - 2) = Int.fib n - Int.fib (n - 1) := by
  have h := Int.fib_add_two (n - 2)
  rw [sub_add_cancel, show n - 2 + 1 = n - 1 by ring] at h
  linarith only [h]

theorem csSq (n : ℤ) : ((-1 : ℤ) ^ n.natAbs) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem csSign (n : ℤ) : (-1 : ℤ) ^ (n - 1).natAbs = -((-1 : ℤ) ^ n.natAbs) := by
  rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq, ← Int.fib_succ_mul_fib_pred_sub_fib_sq,
    sub_add_cancel, show n - 1 - 1 = n - 2 by ring, csBack, csPrev]
  ring

theorem cs42 (n r : ℤ) : Int.fib (n + 1) * Int.fib (n + r) -
    Int.fib n * Int.fib (n + r + 1) = (-1 : ℤ) ^ n.natAbs * Int.fib r := by
  rw [show n + r + 1 = n + 1 + r by ring, Int.fib_add (n + 1) r,
    add_sub_cancel_right, Int.fib_add n r, ← Int.fib_succ_mul_fib_pred_sub_fib_sq, csPrev]
  ring

theorem cs41 (m n : ℤ) : Int.fib m * Int.fib (n + 1) -
    Int.fib n * Int.fib (m + 1) = (-1 : ℤ) ^ n.natAbs * Int.fib (m - n) := by
  have h := cs42 n (m - n)
  rw [show n + (m - n) = m by ring, mul_comm (Int.fib (n + 1))] at h
  exact h

theorem csOne (n a b : ℤ) : Int.fib (n + a) * Int.fib (n + b) -
    Int.fib n * Int.fib (n + a + b) = (-1 : ℤ) ^ n.natAbs * Int.fib a * Int.fib b := by
  rw [← cs42 n a, add_comm n b, Int.fib_add b n, add_comm (n + a) b, Int.fib_add b (n + a)]
  ring

theorem csFive (m n : ℤ) : 5 * (Int.fib m * Int.fib n) =
    csL (m + n) - (-1 : ℤ) ^ n.natAbs * csL (m - n) := by
  have h := cs41 (m + 1) n
  rw [show m + 1 + 1 = m + 2 by ring, Int.fib_add_two m] at h
  unfold csL
  rw [csPrev (m + n), csPrev (m - n), show m - n + 1 = m + 1 - n by ring,
    show m + n + 1 = m + 1 + n by ring, Int.fib_add m n, Int.fib_add (m + 1) n,
    add_sub_cancel_right, csPrev m]
  rw [mul_add ((-1 : ℤ) ^ n.natAbs), mul_sub ((-1 : ℤ) ^ n.natAbs), ← h, ← cs41 m n]
  ring

theorem csNine (n k : ℤ) : Int.fib (n + k + 1) ^ 2 + Int.fib (n - k) ^ 2 =
    Int.fib (2 * k + 1) * Int.fib (2 * n + 1) := by
  have h := congrArg (fun x : ℤ => x ^ 2) (cs41 n k)

  rw [mul_pow, csSq, one_mul] at h
  rw [← h, show n + k + 1 = n + 1 + k by ring, Int.fib_add (n + 1) k,
    add_sub_cancel_right, Int.fib_two_mul_add_one, Int.fib_two_mul_add_one]
  ring

theorem csEleven (n r : ℤ) : Int.fib n ^ 2 + (-1 : ℤ) ^ (n + r - 1).natAbs *
    Int.fib r ^ 2 = Int.fib (n - r) * Int.fib (n + r) := by
  have h := prove_claim_5 n (-r)
  rw [sub_neg_eq_add, ← sub_eq_add_neg,
    show Int.fib (-r) ^ 2 = Int.fib r ^ 2 by rw [Int.fib_neg]; split <;> ring] at h
  rw [csSign, neg_mul]
  linarith only [h]

theorem csTwelve (n : ℤ) : Int.fib n ^ 4 - Int.fib (n - 2) * Int.fib (n - 1) *
    Int.fib (n + 1) * Int.fib (n + 2) = 1 := by
  refine Eq.trans ?_ (csSq n)
  rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq, csBack, csPrev, Int.fib_add_two]
  ring

def supplement_8 : Prop :=
  (∀ m n : ℤ, Int.fib m * Int.fib (n + 1) - Int.fib n * Int.fib (m + 1) =
    (-1 : ℤ) ^ n.natAbs * Int.fib (m - n)) ∧
  (∀ n r : ℤ, Int.fib (n + 1) * Int.fib (n + r) - Int.fib n * Int.fib (n + r + 1) =
    (-1 : ℤ) ^ n.natAbs * Int.fib r) ∧
  (∀ n a b : ℤ, Int.fib (n + a) * Int.fib (n + b) - Int.fib n * Int.fib (n + a + b) =
    (-1 : ℤ) ^ n.natAbs * Int.fib a * Int.fib b) ∧
  (∀ n : ℤ, Int.fib (n + 1) ^ 2 = 4 * Int.fib n * Int.fib (n - 1) + Int.fib (n - 2) ^ 2) ∧
  (∀ n : ℤ, csL n ^ 2 - 5 * Int.fib n ^ 2 = 4 * (-1 : ℤ) ^ n.natAbs) ∧
  (∀ m n : ℤ, 5 * (Int.fib m * Int.fib n) = csL (m + n) - (-1 : ℤ) ^ n.natAbs * csL (m - n)) ∧
  (∀ n : ℤ, 5 * Int.fib n ^ 2 = csL (2 * n) - 2 * (-1 : ℤ) ^ n.natAbs) ∧
  (∀ n m : ℤ, Int.fib (n + m) = Int.fib (n - 1) * Int.fib m + Int.fib n * Int.fib (m + 1)) ∧
  (∀ m n : ℤ, 2 * Int.fib (m + n) = Int.fib m * csL n + csL m * Int.fib n) ∧
  (∀ n k : ℤ, Int.fib (n + k + 1) ^ 2 + Int.fib (n - k) ^ 2 =
    Int.fib (2 * k + 1) * Int.fib (2 * n + 1)) ∧
  (∀ n r : ℤ, Int.fib n ^ 2 + (-1 : ℤ) ^ (n + r - 1).natAbs * Int.fib r ^ 2 =
    Int.fib (n - r) * Int.fib (n + r)) ∧
  (∀ n : ℤ, Int.fib n ^ 4 - Int.fib (n - 2) * Int.fib (n - 1) *
    Int.fib (n + 1) * Int.fib (n + 2) = 1)

theorem prove_supplement_8 : supplement_8 := by
  refine ⟨cs41, cs42, csOne, ?_, ?_, csFive, ?_, Int.fib_add, ?_, csNine, csEleven, csTwelve⟩
  · intro n
    rw [csBack, csPrev]
    ring
  · intro n
    unfold csL
    rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq, csPrev]
    ring
  · intro n
    have h := csFive n n
    rw [sub_self, show csL 0 = 2 by rfl, ← two_mul] at h
    rw [pow_two, h, mul_comm _ 2]
  · intro m n
    unfold csL
    rw [Int.fib_add m n, csPrev m, csPrev n]
    ring

def csFour : Prop := ∀ n : ℤ, Int.fib (n - 1) * Int.fib (n + 1) - Int.fib n ^ 2 =
  (-1 : ℤ) ^ (n - 1).natAbs
def csTen : Prop := ∀ n k : ℤ, csL (n + k + 1) ^ 2 + csL (n - k) ^ 2 =
  5 * csL (2 * k + 1) * csL (2 * n + 1)

theorem csFourFalse : ¬ csFour := by
  intro h
  have e := h 2
  change (1 : ℤ) = -1 at e
  norm_num at e

theorem csTenFalse : ¬ csTen := by
  intro h
  have e := h 2 1
  change (50 : ℤ) = 220 at e
  norm_num at e

def supplement_9 : Prop := csFour

theorem refute_supplement_9 : ¬ supplement_9 := csFourFalse

def supplement_15 : Prop := csTen

theorem refute_supplement_15 : ¬ supplement_15 := csTenFalse

def dsLucas (n : ℤ) := Int.fib (n-1) + Int.fib (n+1)

def dsA (n : ℤ) := dsLucas n ^ 2 - Int.fib (n-3) * Int.fib (n+1) + Int.fib (2*n-2)

def supplement_10 : Prop :=
  (∀ n : ℤ, Int.fib (2*n) = Int.fib (n+1)^2 - Int.fib (n-1)^2) ∧
  (∀ n : ℤ, Int.fib (2*n+1) = Int.fib (n+1)^2 + Int.fib n^2) ∧
  (∀ n : ℤ, Int.fib (n+2) * Int.fib (n-1) = Int.fib (n+1)^2 - Int.fib n^2) ∧
  (∀ n : ℤ, Int.fib n^2 - Int.fib (n-2) * Int.fib (n+2) = (-1 : ℤ)^n.natAbs) ∧
  (∀ n : ℕ, (∑ j ∈ Finset.range n, Int.fib ((j : ℤ)+1)^2) =
    Int.fib n * Int.fib ((n : ℤ)+1)) ∧
  (∀ n : ℤ, Int.fib n^2 - Int.fib (n-1) * Int.fib (n+1) = (-1 : ℤ)^(Int.natAbs (n-1))) ∧
  (∀ n : ℤ, Int.fib n * Int.fib (n+3) =
    Int.fib (n+1) * Int.fib (n+2) + (-1 : ℤ)^(Int.natAbs (n-1))) ∧
  (∀ n : ℤ, Int.fib n^2 - Int.fib (n-1)^2 =
    Int.fib n * Int.fib (n-1) + (-1 : ℤ)^(Int.natAbs (n-1))) ∧
  (∀ n : ℤ, Int.fib (2*n+1) + (-1 : ℤ)^n.natAbs =
    Int.fib (n-1) * Int.fib (n+1) + Int.fib (n+1)^2) ∧
  (∀ n : ℤ, dsLucas (2*n+1) - Int.fib (n+1)^2 - dsA n = (-1 : ℤ)^(Int.natAbs (n-1))) ∧
  (∀ n : ℤ, dsLucas (n-1)^2 - Int.fib (n-4) * Int.fib n -
    Int.fib n * Int.fib (n+1) = Int.fib (n-2)^2)

theorem dsNext (n : ℤ) : Int.fib (n+1) = Int.fib (n-1) + Int.fib n := by
  have h := Int.fib_add_two (n-1)
  rw [sub_add_cancel, show n-1+2 = n+1 by ring] at h
  exact h

theorem dsBack (n : ℤ) : Int.fib (n-2) = Int.fib (n-1) * (-1) + Int.fib n * 1 :=
  Int.fib_add n (-2)

theorem dsSign (n : ℤ) : Int.fib n^2 - Int.fib (n-1) * Int.fib (n+1) =
    (-1 : ℤ)^(Int.natAbs (n-1)) := by
  simpa only [Int.fib_one, one_pow, mul_one, mul_comm (Int.fib (n+1)) (Int.fib (n-1))]
    using prove_claim_5 n 1

theorem dsTen (n : ℤ) :
    dsLucas (2*n+1) - Int.fib (n+1)^2 - dsA n = (-1 : ℤ)^(Int.natAbs (n-1)) := by
  have ht : Int.fib (n-3) = Int.fib (n-1)*2 + Int.fib n*(-1) := Int.fib_add n (-3)
  unfold dsA dsLucas
  rw [← dsSign n, add_sub_cancel_right, show 2*n+1+1 = 2*n+2 by ring,
    Int.fib_two_mul_add_two, Int.fib_two_mul n, show 2*n-2 = 2*(n-1) by ring,
    Int.fib_two_mul (n-1), sub_add_cancel, ht, dsNext n]
  ring

theorem dsEleven (n : ℤ) : dsLucas (n-1)^2 - Int.fib (n-4) * Int.fib n -
    Int.fib n * Int.fib (n+1) = Int.fib (n-2)^2 := by
  have ht : Int.fib (n-4) = Int.fib (n-1)*(-3) + Int.fib n*2 := Int.fib_add n (-4)
  unfold dsLucas
  rw [show n-1-1 = n-2 by ring, sub_add_cancel, ht, dsNext n, dsBack n]
  ring

theorem prove_supplement_10 : supplement_10 := by
  refine ⟨?_, Int.fib_two_mul_add_one, ?_, ?_, ?_, dsSign, ?_, ?_, ?_, dsTen, dsEleven⟩
  · intro n
    rw [Int.fib_two_mul n, dsNext n]
    ring
  · intro n
    rw [Int.fib_add_two n, dsNext n]
    ring
  · intro n
    rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq n, dsBack n, Int.fib_add_two n, dsNext n]
    ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ,
        show (n : ℤ)+1+1 = (n : ℤ)+2 by ring, Int.fib_add_two]
      ring
  · intro n
    rw [← dsSign n, show n+3 = n+1+2 by ring, Int.fib_add_two (n+1),
      show n+1+1 = n+2 by ring, Int.fib_add_two n, dsNext n]
    ring
  · intro n
    rw [← dsSign n, dsNext n]
    ring
  · intro n
    rw [Int.fib_two_mul_add_one n, ← Int.fib_succ_mul_fib_pred_sub_fib_sq n]
    ring

def supplement_11 : Prop :=
  ∀ n : ℤ, Int.fib (2*n+1) = Int.fib (n+3) * Int.fib n - Int.fib (n+1) * Int.fib (n-1)

theorem refute_supplement_11 : ¬ supplement_11 := by
  intro h
  exact (by decide : (34 : ℤ) ≠ 29) (h 4)

theorem cb_m1 (n : ℤ) : Int.fib (n - 1) = (-1) * Int.fib n + 1 * Int.fib (n + 1) := by
  rw [show n - 1 = -1 + n by ring]
  exact Int.fib_add (-1) n

theorem cb_m2 (n : ℤ) : Int.fib (n - 2) = 2 * Int.fib n + (-1) * Int.fib (n + 1) := by
  rw [show n - 2 = -2 + n by ring]
  exact Int.fib_add (-2) n

theorem cb_m3 (n : ℤ) : Int.fib (n - 3) = (-3) * Int.fib n + 2 * Int.fib (n + 1) := by
  rw [show n - 3 = -3 + n by ring]
  exact Int.fib_add (-3) n

theorem cb_p3 (n : ℤ) : Int.fib (n + 3) = 1 * Int.fib n + 2 * Int.fib (n + 1) := by
  rw [add_comm n 3]
  exact Int.fib_add 3 n

theorem cb_p4 (n : ℤ) : Int.fib (n + 4) = 2 * Int.fib n + 3 * Int.fib (n + 1) := by
  rw [add_comm n 4]
  exact Int.fib_add 4 n

theorem cb_p5 (n : ℤ) : Int.fib (n + 5) = 3 * Int.fib n + 5 * Int.fib (n + 1) := by
  rw [add_comm n 5]
  exact Int.fib_add 5 n

theorem cb_p6 (n : ℤ) : Int.fib (n + 6) = 5 * Int.fib n + 8 * Int.fib (n + 1) := by
  rw [add_comm n 6]
  exact Int.fib_add 6 n

theorem cb_triple (n : ℤ) :
    Int.fib (3 * n) = Int.fib (n + 1) ^ 3 + Int.fib n ^ 3 - Int.fib (n - 1) ^ 3 := by
  rw [show 3 * n = n + 2 * n by ring, Int.fib_add n (2 * n),
      Int.fib_two_mul_add_one n, Int.fib_two_mul n, cb_m1 n]
  ring

def cbRec (x : ℤ → ℤ) : Prop :=
  ∀ n, x (n + 4) = 3 * x (n + 3) + 6 * x (n + 2) - 3 * x (n + 1) - x n

theorem cb_triple_rec : cbRec (fun n => Int.fib (3 * n)) := by
  simp only [cbRec]
  intro n
  have h : ∀ i : ℤ, Int.fib (3 * (i + 2)) = 4 * Int.fib (3 * (i + 1)) + Int.fib (3 * i) := by
    intro i
    rw [show 3 * (i + 2) = 3 * i + 6 by ring, show 3 * (i + 1) = 3 * i + 3 by ring,
        cb_p6, cb_p3]
    ring
  have h₁ := h (n + 1)
  have h₂ := h (n + 2)
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h₁
  rw [show n + 2 + 2 = n + 4 by ring, show n + 2 + 1 = n + 3 by ring] at h₂
  linarith only [h n, h₁, h₂]

theorem cb_fourth (n : ℤ) :
    Int.fib (n + 5) ^ 4 = 5 * Int.fib (n + 4) ^ 4 + 15 * Int.fib (n + 3) ^ 4 -
      15 * Int.fib (n + 2) ^ 4 - 5 * Int.fib (n + 1) ^ 4 + Int.fib n ^ 4 := by
  rw [cb_p5, cb_p4, cb_p3, Int.fib_add_two n]
  ring

def supplement_12 : Prop :=
  cbRec (fun n => Int.fib n ^ 3) ∧ cbRec (fun n => Int.fib (3 * n)) ∧
  ∀ n : ℤ,

    Int.fib (n - 3) * Int.fib (n + 1) ^ 3 - Int.fib n ^ 4 =
      (-1 : ℤ) ^ n.natAbs * (Int.fib (n - 1) * Int.fib (n + 3) + 2 * Int.fib n ^ 2) ∧
    Int.fib (3 * n) = Int.fib (n + 1) ^ 3 + Int.fib n ^ 3 - Int.fib (n - 1) ^ 3 ∧
    Int.fib n * Int.fib (n + 3) ^ 2 + Int.fib (n - 1) * Int.fib (n + 2) ^ 2 -
      Int.fib (n - 2) * Int.fib (n + 1) ^ 2 = Int.fib (3 * n + 3) ∧
    Int.fib (n + 1) * Int.fib (n + 2) * Int.fib (n + 6) - Int.fib (n + 3) ^ 3 =
      (-1 : ℤ) ^ n.natAbs * Int.fib n ∧
    Int.fib (n + 5) ^ 4 = 5 * Int.fib (n + 4) ^ 4 + 15 * Int.fib (n + 3) ^ 4 -
      15 * Int.fib (n + 2) ^ 4 - 5 * Int.fib (n + 1) ^ 4 + Int.fib n ^ 4

theorem prove_supplement_12 : supplement_12 := by
  refine ⟨?_, cb_triple_rec, ?_⟩
  · simp only [cbRec]
    intro n
    rw [cb_p4, cb_p3, Int.fib_add_two n]
    ring
  · intro n
    refine ⟨?_, cb_triple n, ?_, ?_, cb_fourth n⟩
    · rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq n, cb_m1, cb_m3, cb_p3]
      ring
    · rw [show 3 * n + 3 = 3 * (n + 1) by ring, cb_triple (n + 1),
          add_sub_cancel_right, show n + 1 + 1 = n + 2 by ring, cb_m1, cb_m2,
          cb_p3, Int.fib_add_two n]
      ring
    · rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq n, cb_m1, cb_p6, cb_p3, Int.fib_add_two n]
      ring

abbrev V3 := ℤ × ℤ × ℤ

def coord (v : V3) : ℤ := v.1 + v.2.1 + v.2.2
def innerV (u v : V3) : ℤ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def turnV (u v w : V3) : V3 :=
  (2*(u.1+v.1)-w.1, 2*(u.2.1+v.2.1)-w.2.1, 2*(u.2.2+v.2.2)-w.2.2)

def squareV (v : V3) : Prop :=
  (∃ k : ℕ, coord v = (k : ℤ)^2) ∧ innerV v v = coord v ^ 2
def balanceV (u v w : V3) : Prop :=
  2*innerV u v - innerV v w - innerV w u =
  2*coord u*coord v - coord v*coord w - coord w*coord u

def tripleV (u v w : V3) : Prop :=
  squareV u ∧ squareV v ∧ squareV w ∧
  balanceV u v w ∧ balanceV u w v ∧ balanceV v w u

def normMove (u v w : V3) : Prop :=
  innerV (turnV u v w) (turnV u v w) = (2*coord u + 2*coord v - coord w)^2

theorem move_formula {u v w : V3} (hu : squareV u) (hv : squareV v)
    (hw : squareV w) (h : balanceV u v w) : normMove u v w := by
  have a := hu.2
  have b := hv.2
  have c := hw.2
  simp only [normMove, balanceV, turnV, coord, innerV] at a b c h ⊢
  linarith only [a,b,c,h]

theorem move_norms (u v w : V3) (h : tripleV u v w) :
    normMove u v w ∧ normMove w v u ∧ normMove w u v := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨move_formula a b c h₁, move_formula c b a ?_, move_formula c a b ?_⟩
  · unfold balanceV innerV coord at h₃ ⊢
    linarith only [h₃]
  · unfold balanceV innerV coord at h₂ ⊢
    linarith only [h₂]

def integer_closure : Prop :=
  ∀ u v w : V3, tripleV u v w →
    (tripleV u v (turnV u v w) ∧ tripleV u w (turnV w u v) ∧
     tripleV v w (turnV w v u)) ∧
    (normMove u v w ∧ normMove w v u ∧ normMove w u v)

theorem refute_integer_closure : ¬ integer_closure := by
  intro h
  have start : tripleV (1,0,0) (0,1,0) (0,0,1) :=
    ⟨⟨⟨1, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨k,hk⟩ := (h _ _ _ start).1.1.2.2.1.1
  change (3 : ℤ) = (k : ℤ)^2 at hk
  by_cases hk' : (k : ℤ) ≤ 1
  · have hp : k = 0 ∨ k = 1 := by omega
    rcases hp with rfl | rfl <;> norm_num at hk
  · have hm : (2 : ℤ) ≤ k := by omega
    nlinarith only [hk, hm]

def supplement_13 : Prop :=
  ∀ x y z : ℤ, x^2+y^2+z^2 = (x+y+z)^2 ↔
    ∃ m n : ℤ, x = m*n ∧ y = m*(m+n) ∧ z = n*(m+n)

theorem refute_supplement_13 : ¬ supplement_13 := by
  intro h
  have bad := (h 1 2 2).mpr ⟨1, 1, rfl, rfl, rfl⟩
  norm_num at bad

theorem missing_integral_solution :
    (0:ℤ)^2 + 0^2 + (-1)^2 = (0+0+ -1)^2 ∧
    ¬ ∃ m n : ℤ, 0 = m*n ∧ 0 = m*(m+n) ∧ -1 = n*(m+n) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨m,n,hx,_,hz⟩
  nlinarith only [hx,hz,sq_nonneg n]

def supplement_14 : Prop :=
  ∀ n : ℤ, Int.fib (n - 2) * Int.fib (n + 1) ^ 2 - Int.fib n ^ 3 =
    (-1 : ℤ) ^ n.natAbs * Int.fib (n - 1)

theorem refute_supplement_14 : ¬ supplement_14 := by
  intro h
  exact (by decide : (-2 : ℤ) ≠ 2) (h 4)

theorem corrected_fg (n : ℤ) :
    Int.fib (n - 2) * Int.fib (n + 1) ^ 2 - Int.fib n ^ 3 =
    -((-1 : ℤ) ^ n.natAbs) * Int.fib (n - 1) := by
  rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq n, cb_m1, cb_m2]
  ring

def gsF (i : ℕ) : ℤ := Int.fib i

theorem gsRec (i : ℕ) : gsF (i+2) = gsF i + gsF (i+1) := by
  unfold gsF
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact Int.fib_add_two i

def supplement_16 : Prop :=
  ∀ m : ℕ,
    (∑ i ∈ Finset.range (2*m+1), -(gsF (i+1) * gsF (i+2))) = -(gsF (2*m+2)^2) ∧
    (∑ i ∈ Finset.range (2*m), gsF (i+1) * gsF (i+3)) = gsF (2*m) * gsF (2*m+3) ∧
    (∑ i ∈ Finset.range (2*m+1), gsF (i+1) * gsF (i+3)) = gsF (2*m+2) * gsF (2*m+3)

theorem prove_supplement_16 : supplement_16 := by
  have ha (i : ℕ) : -(gsF i^2) + -(gsF i * gsF (i+1)) +
      -(gsF (i+1) * gsF (i+2)) = -(gsF (i+2)^2) := by
    rw [gsRec i]
    ring
  have hb (i : ℕ) : gsF i * gsF (i+3) + gsF (i+1) * gsF (i+3) =
      gsF (i+2) * gsF (i+3) := by rw [gsRec i, add_mul]
  have hc (i : ℕ) : gsF (i+2) * gsF (i+3) + gsF (i+2) * gsF (i+4) =
      gsF (i+2) * gsF (i+5) := by
    rw [← mul_add]
    exact congrArg (gsF (i+2) * ·) (gsRec (i+3)).symm
  intro m
  induction m with
  | zero => simp [gsF]
  | succ m ih =>
    rw [show 2*m.succ = 2*m+1+1 by omega]
    have he : (∑ i ∈ Finset.range (2*m+1+1), gsF (i+1) * gsF (i+3)) =
        gsF (2*m+2) * gsF (2*m+2+3) := by
      rw [Finset.sum_range_succ, ih.2.2]
      exact hc (2*m)
    refine ⟨?_, he, ?_⟩
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1]
      exact ha (2*m+2)
    · rw [Finset.sum_range_succ, he]
      exact hb (2*m+2)

def tile (n : ℤ) : V3 :=
  (-(Int.fib n * Int.fib (n+1)), Int.fib n * Int.fib (n+2),
    Int.fib (n+1) * Int.fib (n+2))

def eVec (i : ℤ) : V3 := tile (i-3)

theorem tile_rec (n : ℤ) :
    tile (n+3) = turnV (tile (n+2)) (tile (n+1)) (tile n) := by
  simp only [tile, turnV, show n+3+1=n+4 by ring, show n+3+2=n+5 by ring,
    show n+2+1=n+3 by ring, show n+2+2=n+4 by ring,
    show n+1+1=n+2 by ring, show n+1+2=n+3 by ring,
    cb_p5, cb_p4, cb_p3, Int.fib_add_two n]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem tile_difference (n : ℤ) :
    (tile (n+2)).1 - (tile n).1 = -Int.fib (2*n+3) ∧
    (tile (n+2)).2.1 - (tile n).2.1 = Int.fib (2*n+4) ∧
    (tile (n+2)).2.2 - (tile n).2.2 = Int.fib (2*n+5) := by
  have a := fib_product_step n (n+1)
  have b := fib_product_step n (n+2)
  have c := fib_product_step (n+1) (n+2)
  rw [show n+(n+1)+2=2*n+3 by ring, show n+1+2=n+2+1 by ring] at a
  rw [show n+(n+2)+2=2*n+4 by ring] at b
  rw [show n+1+(n+2)+2=2*n+5 by ring, show n+1+2=n+2+1 by ring] at c
  simp only [tile]
  exact ⟨by linarith only [a], by linarith only [b], by linarith only [c]⟩

def supplement_17 : Prop :=
  eVec 1 = (1,0,0) ∧ eVec 2 = (0,1,0) ∧ eVec 3 = (0,0,1) ∧
  (∀ n, tile (n+3) = turnV (tile (n+2)) (tile (n+1)) (tile n)) ∧
  ∀ n : ℤ,
    (0 ≤ coord (tile n) ∧ innerV (tile n) (tile n) = coord (tile n)^2) ∧
    ((tile (n+2)).1 - (tile n).1 = -Int.fib (2*n+3) ∧
     (tile (n+2)).2.1 - (tile n).2.1 = Int.fib (2*n+4) ∧
     (tile (n+2)).2.2 - (tile n).2.2 = Int.fib (2*n+5)) ∧
    (tile n).2.2 - (tile n).2.1 + (tile n).1 = (-1 : ℤ)^n.natAbs ∧
    (tile (n+2)).2.2 - (tile n).2.2 =
      ((tile (n+2)).2.1 - (tile n).2.1) - ((tile (n+2)).1 - (tile n).1) ∧
    -(tile n).1 * (tile (n+2)).2.2 = Int.fib (n+2)^4 - 1

theorem prove_supplement_17 : supplement_17 := by
  refine ⟨rfl,rfl,rfl,tile_rec,?_⟩
  intro n
  refine ⟨?_,tile_difference n,?_,?_,?_⟩
  · simp only [coord,innerV,tile,Int.fib_add_two n]
    constructor
    · nlinarith only [sq_nonneg (Int.fib n),sq_nonneg (Int.fib (n+1)),
        sq_nonneg (Int.fib n + Int.fib (n+1))]
    · ring
  · simp only [tile,Int.fib_add_two n]
    rw [← Int.fib_succ_mul_fib_pred_sub_fib_sq,csPrev]
    ring
  · obtain ⟨a,b,c⟩ := tile_difference n
    rw [a,b,c, show 2*n+5 = 2*n+3+2 by ring, Int.fib_add_two,
        show 2*n+3+1=2*n+4 by ring]
    ring
  · have h := csTwelve (n+2)
    rw [add_sub_cancel_right,show n+2-1=n+1 by ring] at h
    simp only [tile]
    linarith only [h]

def supplement_18 : Prop :=
  ∀ n : ℤ, 4 ≤ n → eVec (n+1) = turnV (eVec n) (eVec (n-1)) (eVec (n-1))

theorem refute_supplement_18 : ¬ supplement_18 := by
  intro h
  have e := congrArg Prod.fst (h 5 (by decide))
  change (-6 : ℤ) = -5 at e
  norm_num at e

def supplement_19 : Prop :=
  ∀ n : ℤ, 1 ≤ n → n ≤ 9 → eVec n = tile n

theorem refute_supplement_19 : ¬ supplement_19 := by
  intro h
  have e := congrArg Prod.fst (h 4 (by decide) (by decide))
  change (-1 : ℤ) = -15 at e
  norm_num at e

def supplement_20 : Prop := (15 : ℤ) * 273 = 12^4 - 1

theorem refute_supplement_20 : ¬ supplement_20 := by norm_num [supplement_20]

theorem correct_number : (15 : ℤ) * 273 = 8^4 - 1 := by norm_num

theorem example_two_three :
    isF (fun n => fibR (n + 3) ^ 2) ∧
    isF (fun n => fibR (n + 3) * fibR (n + 4)) ∧
    isF (fun n => lucR (n + 3) ^ 2) ∧
    isF (fun n => fibR (n + 3) * lucR (n + 3)) :=
  ⟨square_isF (fibRec_shift fibR_rec 3),
   product_isF (fibRec_shift fibR_rec 3) (fibRec_shift fibR_rec 4),
   square_isF (fibRec_shift lucR_rec 3),
   product_isF (fibRec_shift fibR_rec 3) (fibRec_shift lucR_rec 3)⟩

abbrev RV3 := ℝ × ℝ × ℝ

def coordR (v : RV3) : ℝ := v.1 + v.2.1 + v.2.2
def innerR (u v : RV3) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def turnR (u v w : RV3) : RV3 :=
  (2*(u.1+v.1)-w.1, 2*(u.2.1+v.2.1)-w.2.1, 2*(u.2.2+v.2.2)-w.2.2)

def squareR (v : RV3) : Prop :=
  (∃ k : ℕ, coordR v = (k : ℝ)^2) ∧ innerR v v = coordR v ^ 2
def balanceR (u v w : RV3) : Prop :=
  2*innerR u v - innerR v w - innerR w u =
  2*coordR u*coordR v - coordR v*coordR w - coordR w*coordR u
def tripleR (u v w : RV3) : Prop :=
  squareR u ∧ squareR v ∧ squareR w ∧
  balanceR u v w ∧ balanceR u w v ∧ balanceR v w u
def normMoveR (u v w : RV3) : Prop :=
  innerR (turnR u v w) (turnR u v w) = (2*coordR u + 2*coordR v - coordR w)^2

theorem move_formula_real {u v w : RV3} (hu : squareR u) (hv : squareR v)
    (hw : squareR w) (h : balanceR u v w) : normMoveR u v w := by
  have a := hu.2
  have b := hv.2
  have c := hw.2
  simp only [normMoveR, balanceR, turnR, coordR, innerR] at a b c h ⊢
  linarith only [a,b,c,h]

theorem move_norms_real (u v w : RV3) (h : tripleR u v w) :
    normMoveR u v w ∧ normMoveR w v u ∧ normMoveR w u v := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨move_formula_real a b c h₁, move_formula_real c b a ?_, move_formula_real c a b ?_⟩
  · unfold balanceR innerR coordR at h₃ ⊢
    linarith only [h₃]
  · unfold balanceR innerR coordR at h₂ ⊢
    linarith only [h₂]

def claim_7 : Prop :=
  ∀ u v w : RV3, tripleR u v w →
    (tripleR u v (turnR u v w) ∧ tripleR u w (turnR w u v) ∧
     tripleR v w (turnR w v u)) ∧
    (normMoveR u v w ∧ normMoveR w v u ∧ normMoveR w u v)

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have start : tripleR (1,0,0) (0,1,0) (0,0,1) := by
    refine ⟨⟨⟨1, ?_⟩, ?_⟩, ⟨⟨1, ?_⟩, ?_⟩, ⟨⟨1, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;>
      norm_num [balanceR,coordR,innerR]
  obtain ⟨k,hk⟩ := (h _ _ _ start).1.1.2.2.1.1
  norm_num [coordR,turnR] at hk
  have hn : (3 : ℕ) = k^2 := by exact_mod_cast hk
  by_cases h' : k ≤ 1
  · have hp : k = 0 ∨ k = 1 := by omega
    rcases hp with rfl | rfl <;> norm_num at hn
  · have hm : 2 ≤ k := by omega
    nlinarith only [hn,hm]

end Audit.A4288
