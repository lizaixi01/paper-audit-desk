import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2532

open PowerSeries Finset

noncomputable def binP (x : ℝ) : ℝ⟦X⟧ := binomialSeries ℝ x
noncomputable def splitLog (a : ℝ) : ℝ⟦X⟧ := C a⁻¹ * (binP a - 1)
noncomputable def dropX (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.mk (fun i => coeff (i+1) f)
noncomputable def eg (f : ℝ⟦X⟧) (n : ℕ) : ℝ := n.factorial * coeff n f
noncomputable def conn (f : ℝ⟦X⟧) (n k : ℕ) : ℝ := eg (f^k) n / k.factorial

theorem binZ (x : ℝ) : constantCoeff (binP x) = 1 := by
  exact binomialSeries_constantCoeff x
theorem ez : constantCoeff (exp ℝ - 1) = 0 := by simp
theorem eo : IsUnit (coeff 1 (exp ℝ - 1)) := by simp [coeff_exp]

noncomputable def logD (a : ℝ) : ℝ⟦X⟧ :=
  if a = 0 then (exp ℝ - 1).substInvOfIsUnit eo else splitLog a

theorem logZ (a : ℝ) : constantCoeff (logD a) = 0 := by
  by_cases ha : a = 0
  · simp only [logD, ite_eq_left ha, constantCoeff_substInvOfIsUnit]
  · simp [logD, ha, splitLog, binZ]

theorem logO (a : ℝ) : coeff 1 (logD a) = 1 := by
  by_cases ha : a = 0
  · rw [logD, ite_eq_left ha, coeff_one_substInvOfIsUnit]
    have hu : eo.unit = 1 := by apply Units.ext; simp [coeff_exp]
    rw [hu, inv_one, Units.val_one]
  · simp [logD, ha, splitLog, binP, coeff_C_mul, binomialSeries_coeff]

theorem logUnit (a : ℝ) : IsUnit (coeff 1 (logD a)) := by
  rw [logO]
  exact isUnit_one

noncomputable def deltaE (a : ℝ) := (logD a).substInvOfIsUnit (logUnit a)
noncomputable def degE (a x : ℝ) : ℝ⟦X⟧ := (binP x).subst (deltaE a)
noncomputable def degenerateDaehee (a x : ℝ) (r : ℕ) := dropX (logD a)^r * binP x
noncomputable def degenerateBernoulli (a x : ℝ) (r : ℕ) := (dropX (deltaE a))⁻¹ ^ r * degE a x

theorem delZ (a : ℝ) : constantCoeff (deltaE a) = 0 := by
  rw [deltaE, constantCoeff_substInvOfIsUnit]

theorem delO (a : ℝ) : coeff 1 (deltaE a) = 1 := by
  rw [deltaE, coeff_one_substInvOfIsUnit]
  have hu : (logUnit a).unit = 1 := Units.ext (logO a)
  rw [hu, inv_one, Units.val_one]

theorem del0 : deltaE 0 = exp ℝ - 1 := by
  symm
  apply eq_substInvOfIsUnit_of_subst_eq_X _ (logZ 0) _ (HasSubst.of_constantCoeff_zero' ez)
  rw [logD, ite_eq_left rfl, subst_substInvOfIsUnit_left _ ez]

theorem hsL (a : ℝ) : HasSubst (logD a) := HasSubst.of_constantCoeff_zero' (logZ a)
theorem hsE (a : ℝ) : HasSubst (deltaE a) := HasSubst.of_constantCoeff_zero' (delZ a)
theorem leInv (a : ℝ) : (logD a).subst (deltaE a) = X :=
  subst_substInvOfIsUnit_right _ (logZ a) _
theorem elInv (a : ℝ) : (deltaE a).subst (logD a) = X :=
  subst_substInvOfIsUnit_left _ (logZ a) _

theorem dropId {f : ℝ⟦X⟧} (hf : constantCoeff f = 0) : X * dropX f = f := by
  ext n
  cases n with
  | zero => simp [hf]
  | succ m => rw [coeff_succ_X_mul, dropX, coeff_mk]

theorem dropZ (f : ℝ⟦X⟧) : constantCoeff (dropX f) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, dropX, coeff_mk]

theorem coeffSmall {b : ℝ⟦X⟧} (hb : constantCoeff b = 0) {i k : ℕ} (h : i < k) :
    coeff i (b^k) = 0 := by
  exact coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast h)
    (le_order_pow_of_constantCoeff_eq_zero k hb))

theorem compEG (f b : ℝ⟦X⟧) (hb : constantCoeff b = 0) (n : ℕ) :
    eg (f.subst b) n = ∑ l ∈ range (n+1), eg f l * conn b n l := by
  unfold conn eg
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hb),
    finsum_eq_sum_of_support_subset _ (s := range (n+1)), mul_sum]
  · apply sum_congr rfl
    intro l _
    rw [smul_eq_mul]
    have hz : (l.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · intro l hl
    change l ∈ range (n+1)
    rw [mem_range]
    by_contra! h
    exact hl (by simp [coeffSmall hb h])

theorem mulEG (f g : ℝ⟦X⟧) (n : ℕ) :
    eg (f*g) n = ∑ m ∈ range (n+1), eg f m * eg g (n-m) * (n.choose m : ℝ) := by
  unfold eg
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : (n.factorial:ℝ) = (n.choose i:ℝ) * i.factorial * (n-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))).symm
  rw [h]
  ring


theorem dropInv (a : ℝ) : deltaE a * (dropX (deltaE a))⁻¹ = X := by
  have h : constantCoeff (dropX (deltaE a)) ≠ 0 := by rw [dropZ, delO]; exact one_ne_zero
  calc
    _ = X * dropX (deltaE a) * (dropX (deltaE a))⁻¹ := by rw [dropId (delZ a)]
    _ = X := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one]

theorem daE (a x : ℝ) (r : ℕ) : (degenerateDaehee a x r).subst (deltaE a) = degenerateBernoulli a x r := by
  have h : (dropX (logD a)).subst (deltaE a) = (dropX (deltaE a))⁻¹ := by
    have hn : deltaE a ≠ 0 := by
      intro h
      have hd := delO a
      rw [h, map_zero] at hd
      exact zero_ne_one hd
    apply mul_left_cancel₀ hn
    rw [dropInv]
    have h := congrArg (PowerSeries.subst (deltaE a)) (dropId (logZ a))
    rw [subst_mul (hsE a), subst_X (hsE a), leInv] at h
    exact h
  rw [degenerateDaehee, subst_mul (hsE a), subst_pow (hsE a), h]
  rfl

theorem beL (a x : ℝ) (r : ℕ) : (degenerateBernoulli a x r).subst (logD a) = degenerateDaehee a x r := by
  rw [← daE a x r, subst_comp_subst_apply (hsE a) (hsL a), elInv, X_subst]

noncomputable def kernelK (a : ℝ) (k : ℤ) : ℝ⟦X⟧ :=
  PowerSeries.mk (fun m => a^m / (((m:ℝ)+1)^k) / m.factorial)

noncomputable def multiD (a : ℝ) (k : ℤ) : ℝ⟦X⟧ :=
  dropX ((X * kernelK a k).subst (logD 0))

def claim_1 : Prop :=
  ∀ (a : ℝ) (k : ℤ) (n : ℕ),
    let theorem7FirstSum := 1 / ((n:ℝ)+1) * ∑ m ∈ Icc 1 n,
      (m:ℝ) * eg (multiD a k) (m-1) * conn (deltaE 0) (n+1) m
    let last := 1 / ((n:ℝ)+1) * ∑ m ∈ range n,
      ((m:ℝ)+1) * eg (multiD a k) m * conn (deltaE 0) (n+1) (m+1)
    a^n / (((n:ℝ)+1)^k) = theorem7FirstSum ∧ theorem7FirstSum = last

def claim_2 : Prop :=
  ∀ a : ℝ, ∀ n : ℕ, eg (degenerateDaehee a 0 1) n =
    1 / ((n:ℝ)+1) * ∑ j ∈ range (n+1), a^j * conn (logD 0) (n+1) (j+1)

def claim_3 : Prop :=
  ∀ a x : ℝ, ∀ n : ℕ, eg (degenerateBernoulli a x 1) n =
    ∑ m ∈ range (n+1), eg (degenerateDaehee a x 1) m * conn (deltaE a) n m

def claim_4 : Prop :=
  ∀ a x : ℝ, ∀ n : ℕ, eg (degenerateDaehee a x 1) n =
    ∑ m ∈ range (n+1), eg (degenerateBernoulli a x 1) m * conn (logD a) n m

def claim_5 : Prop :=
  ∀ a x : ℝ, ∀ n : ℕ, eg (degenerateDaehee a x 1) n = 1 / ((n:ℝ)+1) *
    ∑ m ∈ range (n+1), ((m:ℝ)+1) * eg (degE a x) m * conn (logD a) (n+1) (m+1)

def claim_6 : Prop :=
  ∀ a : ℝ, ∀ k : ℤ, ∀ n : ℕ, eg (multiD a k) n = 1 / ((n:ℝ)+1) *
    ∑ j ∈ range (n+1), a^j / (((j:ℝ)+1)^(k-1)) * conn (logD 0) (n+1) (j+1)

def claim_7 : Prop :=
  ∀ a : ℝ, ∀ k : ℤ, ∀ n : ℕ,
    (∑ m ∈ range (n+1), eg (multiD a k) m * conn (deltaE 0) n m) =
      ∑ l ∈ range (n+1), (n.choose l:ℝ) * (a^(n-l) * eg (degenerateBernoulli 0 0 1) l /
        ((((n-l:ℕ):ℝ)+1)^k))

def claim_8 : Prop :=
  ∀ a : ℝ, ∀ n r : ℕ, eg (degenerateDaehee a 0 r) n =
    1 / ((n+r).choose n:ℝ) * conn (logD a) (n+r) r

def claim_9 : Prop :=
  ∀ a x : ℝ, ∀ n r : ℕ, eg (degenerateBernoulli a x r) n =
    ∑ k ∈ range (n+1), eg (degenerateDaehee a x r) k * conn (deltaE a) n k

def claim_10 : Prop :=
  ∀ a x : ℝ, ∀ n r : ℕ, eg (degenerateDaehee a x r) n =
    ∑ k ∈ range (n+1), eg (degenerateBernoulli a x r) k * conn (logD a) n k

theorem prove_claim_9 : claim_9 := by
  intro a x n r
  rw [← compEG _ _ (delZ a), daE]

theorem prove_claim_10 : claim_10 := by
  intro a x n r
  rw [← compEG _ _ (logZ a), beL]

theorem prove_claim_3 : claim_3 := fun a x n => prove_claim_9 a x n 1
theorem prove_claim_4 : claim_4 := fun a x n => prove_claim_10 a x n 1

theorem egShift (f : ℝ⟦X⟧) (n : ℕ) :
    eg (X*f) (n+1) = ((n:ℝ)+1) * eg f n := by
  rw [eg, coeff_succ_X_mul, eg, Nat.factorial_succ]
  push_cast
  ring

theorem shiftSub (f g : ℝ⟦X⟧) (a : ℝ) (h : X*g = (X*f).subst (logD a)) (n : ℕ) :
    eg g n = 1 / ((n:ℝ)+1) * ∑ m ∈ range (n+1),
      ((m:ℝ)+1) * eg f m * conn (logD a) (n+1) (m+1) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hh := compEG (X*f) (logD a) (logZ a) (n+1)
  rw [← h, egShift, sum_range_succ', show eg (X*f) 0 = 0 by simp [eg], zero_mul, add_zero] at hh
  simp only [egShift] at hh
  rw [← hh]
  field_simp

theorem prove_claim_5 : claim_5 := by
  intro a x n
  apply shiftSub (degE a x) (degenerateDaehee a x 1) a _ n
  rw [degenerateDaehee, pow_one, ← mul_assoc, dropId (logZ a), subst_mul (hsL a), subst_X (hsL a),
    degE, subst_comp_subst_apply (hsE a) (hsL a), elInv, X_subst]

theorem multiX (a : ℝ) (k : ℤ) :
    X * multiD a k = (X * kernelK a k).subst (logD 0) := by
  apply dropId
  rw [subst_mul (hsL 0), subst_X (hsL 0), map_mul, logZ, zero_mul]

theorem egK (a : ℝ) (k : ℤ) (n : ℕ) :
    eg (kernelK a k) n = a^n / (((n:ℝ)+1)^k) := by
  rw [eg, kernelK, coeff_mk]
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem sumFromOne (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Icc 1 n, f m = ∑ j ∈ range n, f (j+1) := by
  symm
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨Nat.succ_pos j, mem_range.mp hj⟩
  · intro i _ j _ he
    exact Nat.succ.inj he
  · intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    exact ⟨m-1, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

theorem eq219_final_coefficient (a : ℝ) (k : ℤ) (n : ℕ) :
    a^n / (((n:ℝ)+1)^k) = 1 / ((n:ℝ)+1) * ∑ m ∈ Icc 1 (n+1),
      (m:ℝ) * eg (multiD a k) (m-1) * conn (deltaE 0) (n+1) m := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have ht := congrArg (PowerSeries.subst (deltaE 0)) (multiX a k)
  rw [subst_comp_subst_apply (hsL 0) (hsE 0), leInv, X_subst] at ht
  have hh := compEG (X * multiD a k) (deltaE 0) (delZ 0) (n+1)
  rw [ht, egShift, egK, sum_range_succ', show eg (X * multiD a k) 0 = 0 by simp [eg],
      zero_mul, add_zero] at hh
  simp only [egShift] at hh
  rw [sumFromOne]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [← hh]
  field_simp

theorem thm27_omitted_summand (a : ℝ) (k : ℤ) (n : ℕ) :
    a^n / (((n:ℝ)+1)^k) =
      1 / ((n:ℝ)+1) * (∑ m ∈ Icc 1 n,
        (m:ℝ) * eg (multiD a k) (m-1) * conn (deltaE 0) (n+1) m) +
      eg (multiD a k) n * conn (deltaE 0) (n+1) (n+1) := by
  rw [eq219_final_coefficient, sumFromOne, sumFromOne, sum_range_succ, mul_add]
  congr 1
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hzero := (h 1 1 0).1
  simp at hzero

theorem prove_claim_6 : claim_6 := by
  intro a k n
  rw [shiftSub _ _ _ (multiX a k) n]
  congr 1
  apply sum_congr rfl
  intro j _
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  rw [egK, zpow_sub₀ hj, zpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem prove_claim_7 : claim_7 := by
  intro a k n
  have h : (multiD a k).subst (deltaE 0) = degenerateBernoulli 0 0 1 * kernelK a k := by
    have hh := congrArg (PowerSeries.subst (deltaE 0)) (multiX a k)
    rw [subst_mul (hsE 0), subst_X (hsE 0), subst_comp_subst_apply (hsL 0) (hsE 0),
        leInv, X_subst] at hh
    have hn : deltaE 0 ≠ 0 := by
      intro he
      have hd := delO 0
      rw [he, map_zero] at hd
      exact zero_ne_one hd
    have hz : degE 0 0 = 1 := by
      have hb : binP 0 = 1 := by simp [binP, binomialSeries_zero]
      rw [degE, hb]
      simpa using (subst_pow (hsE 0) (X:ℝ⟦X⟧) 0)
    apply mul_left_cancel₀ hn
    rw [hh, degenerateBernoulli, hz, pow_one, mul_one, ← mul_assoc, dropInv]
  rw [← compEG _ _ (delZ 0), h, mulEG]
  apply sum_congr rfl
  intro l _
  rw [egK]
  ring

theorem prove_claim_8 : claim_8 := by
  intro a n r
  have hz : binP 0 = 1 := by simp [binP, binomialSeries_zero]
  have hl : logD a ^ r = dropX (logD a)^r * X^r := by
    rw [← mul_pow, mul_comm (dropX _), dropId (logZ a)]
  rw [degenerateDaehee, hz, mul_one, conn, eg, eg, hl, coeff_mul_X_pow]
  have hn : ((n+r).choose n:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n r)).ne'
  have hr : (r.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n r)
  rw [Nat.add_sub_cancel_left] at hc
  rw [← hc]
  push_cast
  field_simp

noncomputable def tupleSum (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | r+1, m => ∑ i ∈ range (m+1),
      w i * tupleSum w r (m-i) * (m.choose i : ℝ)

def claim_11 : Prop :=
  ∀ a : ℝ, ∀ n r : ℕ, eg (degenerateDaehee a 0 r) n = tupleSum (eg (degenerateDaehee a 0 1)) r n

theorem prove_claim_11 : claim_11 := by
  intro a n r
  have hz : binP 0 = 1 := by simp [binP, binomialSeries_zero]
  induction r generalizing n with
  | zero =>
    cases n <;> simp [degenerateDaehee, hz, eg, tupleSum]
  | succ r ih =>
    have hr : degenerateDaehee a 0 (r+1) = degenerateDaehee a 0 1 * degenerateDaehee a 0 r := by
      simp [degenerateDaehee, hz, pow_succ']
    rw [hr, mulEG, tupleSum]
    apply sum_congr rfl
    intro i _
    rw [ih]

noncomputable def multinomialWithTop {r : ℕ} (top : ℕ) (l : Fin r → ℕ) : ℝ :=
  (top.factorial : ℝ) / ∏ i : Fin r, ((l i).factorial : ℝ)

noncomputable def printedDenominator {r : ℕ} (l : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, if i.val + 1 = r then (1 : ℝ) + 1 else (l i : ℝ) + 1

theorem lastFactorOnce (l : Fin 2 → ℕ) :
    printedDenominator l = ((l 0 : ℝ) + 1) * (1 + 1) := by
  simp [printedDenominator, Fin.prod_univ_two]

noncomputable def firstLine34 (a : ℝ) (n r freeM : ℕ) : ℝ :=
  ∑ l ∈ piAntidiag (univ : Finset (Fin r)) freeM,
    multinomialWithTop n l * ∏ i : Fin r, eg (degenerateDaehee a 0 1) (l i)

noncomputable def secondLine34 (a : ℝ) (n r : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), a^m *
    ∑ l ∈ piAntidiag (univ : Finset (Fin r)) m,
      multinomialWithTop m l * (conn (logD 0) (n+r) (m+r) / printedDenominator l) *
        (((m+r).choose r:ℝ) / ((n+r).choose r:ℝ))

def claim_12 : Prop :=
  ∀ a : ℝ, ∀ n r : ℕ, ∀ freeM : ℕ,
    eg (degenerateDaehee a 0 r) n = firstLine34 a n r freeM ∧
    firstLine34 a n r freeM = secondLine34 a n r

theorem endpointContradiction (middle : ℝ) :
    ¬ (eg (degenerateDaehee 1 0 2) 0 = middle ∧ middle = secondLine34 1 0 2) := by
  intro h
  have hs : conn (logD 0) 2 2 = 1 := by
    rw [conn, eg, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (logD 0) * coeff j (logD 0))]
    norm_num [sum_range_succ, coeff_zero_eq_constantCoeff_apply, logZ, logO, Nat.factorial]
  have he := h.1.trans h.2
  norm_num [secondLine34, lastFactorOnce, multinomialWithTop, Fin.prod_univ_two,
    degenerateDaehee, eg, dropZ, binZ, logO, hs, coeff_zero_eq_constantCoeff_apply] at he

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  exact endpointContradiction (firstLine34 1 0 2 0) (h 1 0 2 0)

end Audit.A2532
