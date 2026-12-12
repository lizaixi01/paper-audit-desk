import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2527

open PowerSeries Finset

noncomputable def binP (x : ℝ) : ℝ⟦X⟧ := binomialSeries ℝ x
noncomputable def logD (a : ℝ) : ℝ⟦X⟧ := C a⁻¹ * (binP a - 1)
noncomputable def dropX (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.mk (fun i => coeff (i+1) f)
noncomputable def eg (f : ℝ⟦X⟧) (n : ℕ) : ℝ := n.factorial * coeff n f
noncomputable def conn (f : ℝ⟦X⟧) (n k : ℕ) : ℝ := eg (f^k) n / k.factorial

theorem binZ (x : ℝ) : constantCoeff (binP x) = 1 := by
  exact binomialSeries_constantCoeff x
theorem logZ (a : ℝ) : constantCoeff (logD a) = 0 := by
  simp [logD, binZ]
theorem logO (a : ℝ) (ha : a ≠ 0) : coeff 1 (logD a) = 1 := by
  simp [logD, binP, coeff_C_mul, binomialSeries_coeff, ha]
theorem logUnit (a : ℝ) (ha : a ≠ 0) : IsUnit (coeff 1 (logD a)) := by
  rw [logO a ha]
  exact isUnit_one

noncomputable def deltaE (a : ℝ) : ℝ⟦X⟧ :=
  if ha : a ≠ 0 then (logD a).substInvOfIsUnit (logUnit a ha) else exp ℝ - 1

noncomputable def degE (a x : ℝ) : ℝ⟦X⟧ := (binP x).subst (deltaE a)
noncomputable def uD (a : ℝ) := (dropX (logD a))⁻¹
noncomputable def littleB (a x : ℝ) (k : ℕ) := uD a ^ k * binP x
noncomputable def starB (a x : ℝ) (k : ℕ) :=
  (dropX (binP 1 - binP (-1)) * uD a)^k * binP x
noncomputable def bigStar (x : ℝ) :=
  (dropX (exp ℝ - rescale (-1:ℝ) (exp ℝ)))⁻¹ * rescale x (exp ℝ)
noncomputable def negativeOrderBetaPolynomial (a x : ℝ) (k : ℕ) :=
  dropX (degE a 1 - degE a (-1)) ^ k * degE a x
noncomputable def midE (a : ℝ) := degE a (1/2) - degE a (-1/2)

theorem dropId {f : ℝ⟦X⟧} (hf : constantCoeff f = 0) : X * dropX f = f := by
  ext n
  cases n with
  | zero => simp [hf]
  | succ m => rw [coeff_succ_X_mul, dropX, coeff_mk]

theorem dropZ (f : ℝ⟦X⟧) : constantCoeff (dropX f) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, dropX, coeff_mk]

theorem logCancel (a : ℝ) (ha : a ≠ 0) : logD a * uD a = X := by
  have h : constantCoeff (dropX (logD a)) ≠ 0 := by rw [dropZ, logO a ha]; exact one_ne_zero
  calc
    _ = X * dropX (logD a) * uD a := by rw [dropId (logZ a)]
    _ = X := by rw [mul_assoc, uD, PowerSeries.mul_inv_cancel _ h, mul_one]

theorem expLog (a x : ℝ) (ha : a ≠ 0) : (degE a x).subst (logD a) = binP x := by
  rw [degE, deltaE, dite_eq_left ha, subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _)
    (HasSubst.of_constantCoeff_zero' (logZ a)), subst_substInvOfIsUnit_left _ (logZ a), X_subst]

theorem degZ (a x : ℝ) (ha : a ≠ 0) : constantCoeff (degE a x) = 1 := by
  have he : constantCoeff (deltaE a) = 0 := by
    rw [deltaE, dite_eq_left ha, constantCoeff_substInvOfIsUnit]
  unfold degE
  have h := constantCoeff_subst_of_constantCoeff_zero (a := deltaE a) he (binP x)
  rw [binZ, map_one] at h
  exact h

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

def claim_1 : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ x : ℝ, ∀ n : ℕ,
    eg (starB a x 1) n = eg (littleB a x 1) n + eg (littleB a (x-1) 1) n ∧
    ∀ r : ℕ, 1 ≤ r →
    (∑ m ∈ range (n+1), eg (littleB a x r) m * conn (exp ℝ - 1) n m) =
    ∑ m ∈ range (n+1), (n.choose m:ℝ) * eg (bigStar (2*x/a-r)) (n-m) *
      a^(n-m) * conn (exp ℝ - 1) (m+r) r / ((m+r).choose r : ℝ) *
        (2:ℝ)^((m:ℤ)+r-n)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have a := (h 1 one_ne_zero 0 0).2 2 (by decide)
  have hz : constantCoeff (uD 1) = 1 := by
    rw [uD, constantCoeff_inv, dropZ, logO _ one_ne_zero, inv_one]
  have h2 : coeff 2 ((exp ℝ - 1)^2) = 1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (exp ℝ - 1) * coeff j (exp ℝ - 1))]
    norm_num [sum_range_succ, coeff_exp, Nat.factorial]
  have re (x : ℝ) : constantCoeff ((rescale x) (exp ℝ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  norm_num [eg, conn, re, littleB, hz, binZ, bigStar, constantCoeff_inv, dropZ, coeff_rescale,
    coeff_exp, h2, Nat.factorial] at a

def claim_2 : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ k n : ℕ, ∀ x : ℝ,
    (∑ l ∈ range (n+1), eg (starB a x k) l * conn (deltaE a) n l) =
      (∑ l ∈ range (n+1), (n.choose l:ℝ) * 2^(l+k) / ((l+k).choose k:ℝ) *
        conn (deltaE (a/2)) (l+k) k * eg (degE a (x-k)) (n-l)) ∧
    2^(n+k) * conn (deltaE (a/2)) (n+k) k =
      ((n+k).choose k:ℝ) * ∑ l ∈ range (n+1), eg (starB a k k) l * conn (deltaE a) n l

def claim_3 : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ k n : ℕ, ∀ x : ℝ,
    eg (starB a x k) n =
      ∑ l ∈ range (n+1), eg (negativeOrderBetaPolynomial a x k) l * conn (logD a) n l

theorem prove_claim_3 : claim_3 := by
  intro a ha k n x
  have hs := HasSubst.of_constantCoeff_zero' (logZ a)
  have h0 : constantCoeff (degE a 1 - degE a (-1)) = 0 := by
    rw [map_sub, degZ a _ ha, degZ a _ ha, sub_self]
  have hb : constantCoeff (binP 1 - binP (-1)) = 0 := by
    rw [map_sub, binZ, binZ, sub_self]
  have he : (dropX (degE a 1 - degE a (-1))).subst (logD a) =
      dropX (binP 1 - binP (-1)) * uD a := by
    have hn : logD a ≠ 0 := by
      intro h
      have hd := logO a ha
      rw [h, map_zero] at hd
      exact zero_ne_one hd
    apply mul_left_cancel₀ hn
    rw [show logD a * (dropX (binP 1 - binP (-1)) * uD a) =
          logD a * uD a * dropX (binP 1 - binP (-1)) by ring,
        logCancel a ha, dropId hb]
    have h := congrArg (PowerSeries.subst (logD a)) (dropId h0)
    rw [subst_mul hs, subst_X hs, subst_sub hs, expLog a _ ha, expLog a _ ha] at h
    exact h
  rw [← compEG _ _ (logZ a), negativeOrderBetaPolynomial, subst_mul hs, subst_pow hs, he, expLog a _ ha]
  rfl

def claim_4 : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ n k : ℕ,
    (∑ m ∈ Icc k n, ∑ l ∈ Icc k m,
      conn (midE a) l k * conn (logD a) m l * (n.choose m:ℝ) *
        eg (binP ((k:ℝ)/2)) (n-m)) =
    ∑ m ∈ Icc k n, conn (logD a) m k * eg (littleB a 0 k) (n-m) * (n.choose m:ℝ)

theorem eq34_final_line_without_argument :
    ¬ (∀ a : ℝ, a ≠ 0 → ∀ k n : ℕ, ∀ x : ℝ,
      eg (starB a x k) n =
        ∑ l ∈ range (n+1), eg (negativeOrderBetaPolynomial a 0 k) l * conn (logD a) n l) := by
  intro h
  have he := (h 1 one_ne_zero 1 1 1).trans (h 1 one_ne_zero 1 1 0).symm
  let g := dropX (binP 1 - binP (-1)) * uD 1
  have hz : constantCoeff g = 2 := by
    have hu : constantCoeff (uD 1) = 1 := by
      rw [uD, constantCoeff_inv, dropZ, logO _ one_ne_zero, inv_one]
    change constantCoeff (dropX (binP 1 - binP (-1)) * uD 1) = 2
    rw [map_mul, hu, mul_one, dropZ, map_sub]
    norm_num [binP, binomialSeries_coeff]
  have hb : binP 1 = 1 + X := by
    simpa [binP] using (binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  have h0 : binP 0 = 1 := by simp [binP, binomialSeries_zero]
  change eg (g^1 * binP 1) 1 = eg (g^1 * binP 0) 1 at he
  rw [pow_one, hb, h0, mul_one, mul_add, mul_one, eg, eg, map_add,
      show coeff 1 (g * X) = constantCoeff g by
        simpa only [coeff_zero_eq_constantCoeff_apply] using coeff_succ_mul_X 0 g,
      hz] at he
  norm_num at he

theorem binAdd (x y : ℝ) : binP x * binP y = binP (x+y) := by
  exact (binomialSeries_add x y).symm

theorem binPow (x : ℝ) (k : ℕ) : binP x ^ k = binP (k*x) := by
  induction k with
  | zero => simp [binP,binomialSeries_zero]
  | succ k ih => rw [pow_succ, ih, binAdd, Nat.cast_succ, add_mul, one_mul]

theorem series4 (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    ((midE a)^k).subst (logD a) * binP ((k:ℝ)/2) =
      logD a ^ k * littleB a 0 k := by
  have hs := HasSubst.of_constantCoeff_zero' (logZ a)
  have hb : binP 1 = 1 + X := by
    simpa [binP] using (binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  have hz : binP 0 = 1 := by simp [binP, binomialSeries_zero]
  have hh : (binP (1/2) - binP (-1/2)) * binP (1/2) = X := by
    rw [sub_mul, binAdd, binAdd, show (1:ℝ)/2+1/2=1 by norm_num,
      show (-1:ℝ)/2+1/2=0 by norm_num, hb, hz]
    ring
  rw [subst_pow hs, midE, subst_sub hs, expLog a _ ha, expLog a _ ha,
    show (k:ℝ)/2 = k*(1/2:ℝ) by ring, ← binPow, ← mul_pow, hh, littleB, hz,
    mul_one, ← mul_pow, logCancel a ha]

theorem trimEG (f : ℕ → ℝ) (k n : ℕ) (hz : ∀ i, i < k → f i = 0) :
    ∑ i ∈ Icc k n, f i = ∑ i ∈ range (n+1), f i := by
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  · intro i hi h
    apply hz
    by_contra! h'
    exact h (mem_Icc.mpr ⟨h', Nat.le_of_lt_succ (mem_range.mp hi)⟩)

theorem divEGSum (n : ℕ) (f : ℕ → ℝ) (z : ℝ) :
    (∑ i ∈ range n, f i) / z = ∑ i ∈ range n, f i / z := by
  simp only [div_eq_mul_inv, sum_mul]

theorem subTerms (a : ℝ) (ha : a ≠ 0) (m k : ℕ) :
    (∑ l ∈ Icc k m, conn (midE a) l k * conn (logD a) m l) =
    eg (((midE a)^k).subst (logD a)) m / k.factorial := by
  have hm : constantCoeff (midE a) = 0 := by
    rw [midE, map_sub, degZ a _ ha, degZ a _ ha, sub_self]
  rw [trimEG _ k m, compEG _ _ (logZ a), divEGSum]
  · apply sum_congr rfl
    intro l _
    unfold conn
    ring
  · intro i hi
    simp [conn, eg, coeffSmall hm hi]

theorem prove_claim_4 : claim_4 := by
  intro a ha n k
  have he := congrArg (fun f => eg f n / (k.factorial:ℝ)) (series4 a ha k)
  rw [mulEG, mulEG, divEGSum, divEGSum] at he
  rw [trimEG _ k n, trimEG _ k n]
  · refine Eq.trans ?_ (Eq.trans he ?_)
    · apply sum_congr rfl
      intro m _
      rw [← sum_mul, ← sum_mul, subTerms a ha m k]
      ring
    · apply sum_congr rfl
      intro m _
      unfold conn
      ring
  · intro m hm'
    simp [conn, eg, coeffSmall (logZ a) hm']
  · intro m hm'
    have h : Icc k m = ∅ := Icc_eq_empty_of_lt hm'
    rw [h, sum_empty]

def claim_5 : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ x : ℝ,
    (∀ n : ℕ,
      eg (starB a x 1) n = ∑ l ∈ range (n+1),
        (n.choose l:ℝ) * eg (starB a 0 1) l * eg (binP x) (n-l)) ∧
    (∀ k : ℕ,
      PowerSeries.mk (fun n => eg (starB a x k) n / (n.factorial:ℝ)) =
        (dropX (binP 1 - binP (-1)) * (dropX (logD a))⁻¹)^k * binP x)

theorem prove_claim_5 : claim_5 := by
  intro a _ x
  constructor
  · intro n
    have hz : binP 0 = 1 := by simp [binP, binomialSeries_zero]
    have he : starB a x 1 = starB a 0 1 * binP x := by
      unfold starB
      rw [hz, mul_one]
    rw [he, mulEG]
    apply sum_congr rfl
    intro l _
    ring
  · intro k
    ext n
    rw [coeff_mk, eg]
    have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    change (n.factorial:ℝ) * coeff n (starB a x k) / n.factorial = coeff n (starB a x k)
    field_simp

end Audit.A2527
