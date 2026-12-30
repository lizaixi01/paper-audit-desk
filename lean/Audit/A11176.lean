import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11176

-- 1611.00429v3, Theorem 2 (thm:sk). All sums of squares are Euclidean.
noncomputable def qEnergy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j, x j ^ 2

noncomputable def qMin {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x

noncomputable def qMax {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x

noncomputable def qLevel (a h : ℝ) (r : ℕ) : ℝ := a + (r : ℝ) * h

-- [REPAIR] Close only the last interval at its right endpoint, omitted at line 993.
def qContains (m : ℕ) (a h x : ℝ) (r : ℕ) : Prop :=
  r < m ∧ qLevel a h r ≤ x ∧ x ≤ qLevel a h (r+1) ∧
    (x < qLevel a h (r+1) ∨ r+1 = m)

theorem qCovered (a h x : ℝ) (hl : a ≤ x) (m : ℕ) (hm : 0 < m)
    (hu : x ≤ qLevel a h m) : ∃ r, qContains m a h x r := by
  induction m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    by_cases hx : qLevel a h m ≤ x
    · exact ⟨m, Nat.lt_succ_self _, hx, hu, Or.inr rfl⟩
    · have hp : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro he
        subst m
        exact hx (by simpa [qLevel] using hl)
      obtain ⟨r, hr, hb, ht, hv⟩ := ih hp (le_of_not_ge hx)
      refine ⟨r, Nat.lt_succ_of_lt hr, hb, ht, Or.inl ?_⟩
      rcases hv with hv | hv
      · exact hv
      · rw [hv]
        exact lt_of_not_ge hx

structure QCell where
  lo : ℝ
  hi : ℝ
  x : ℝ

def qValid (c : QCell) : Prop := c.lo ≤ c.x ∧ c.x ≤ c.hi

noncomputable def qGrid (m : ℕ) (a h x : ℝ) : QCell :=
  let r := Classical.epsilon (qContains m a h x)
  ⟨qLevel a h r, qLevel a h (r+1), x⟩

theorem qGrid_valid (m : ℕ) (a h x : ℝ) (hm : 0 < m)
    (hl : a ≤ x) (hu : x ≤ qLevel a h m) : qValid (qGrid m a h x) := by
  have hr := Classical.epsilon_spec (qCovered a h x hl m hm hu)
  exact ⟨hr.2.1, hr.2.2.1⟩

theorem qWidth (m : ℕ) (a h x : ℝ) :
    (qGrid m a h x).hi - (qGrid m a h x).lo = h := by
  simp only [qGrid, qLevel, Nat.cast_add, Nat.cast_one]
  ring

-- [REPAIR] At zero width both values equal x. Assign probability zero to the upper bit.
noncomputable def qProb (c : QCell) : ℝ :=
  if c.lo = c.hi then 0 else (c.x - c.lo) / (c.hi - c.lo)

noncomputable def qMass (c : QCell) (b : Bool) : ℝ :=
  if b then qProb c else 1 - qProb c

noncomputable def qOut (c : QCell) (b : Bool) : ℝ := if b then c.hi else c.lo

noncomputable def qErr (c : QCell) (b : Bool) : ℝ := qOut c b - c.x

noncomputable def qVar (c : QCell) : ℝ := (c.hi - c.x) * (c.x - c.lo)

theorem qMass_nn (c : QCell) (hc : qValid c) (b : Bool) : 0 ≤ qMass c b := by
  have hp : 0 ≤ qProb c ∧ qProb c ≤ 1 := by
    unfold qProb
    split
    · exact ⟨le_rfl, zero_le_one⟩
    · rename_i he
      have hw := sub_pos.mpr (lt_of_le_of_ne (hc.1.trans hc.2) he)
      exact ⟨div_nonneg (sub_nonneg.mpr hc.1) hw.le,
        (div_le_one hw).mpr (sub_le_sub hc.2 le_rfl)⟩
  cases b
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem qMass_one (c : QCell) : ∑ b, qMass c b = 1 := by
  simp only [Fintype.sum_bool, qMass, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem qCentered (c : QCell) (hc : qValid c) :
    ∑ b, qMass c b * qErr c b = 0 := by
  have hm : qProb c * (c.hi - c.lo) = c.x - c.lo := by
    unfold qProb
    split
    · rename_i he
      rw [zero_mul, sub_eq_zero.mpr (le_antisymm (hc.2.trans he.ge) hc.1)]
    · rename_i he
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  simp only [Fintype.sum_bool, qMass, qErr, qOut, ite_true, Bool.false_eq_true, ite_false]
  linarith only [hm]

theorem qSecond (c : QCell) (hc : qValid c) :
    ∑ b, qMass c b * qErr c b ^ 2 = qVar c := by
  have hm := qCentered c hc
  simp only [Fintype.sum_bool, qMass, qErr, qOut, ite_true, Bool.false_eq_true, ite_false,
    qVar] at hm ⊢
  linear_combination (c.hi + c.lo - 2 * c.x) * hm

theorem qQuarter (c : QCell) : qVar c ≤ (c.hi - c.lo) ^ 2 / 4 := by
  unfold qVar
  linarith only [sq_nonneg (c.hi + c.lo - 2 * c.x)]

-- The sample space contains one independent private bit per client and coordinate.
noncomputable def qWeight {I : Type} [Fintype I] (c : I → QCell) (ω : I → Bool) : ℝ :=
  ∏ i, qMass (c i) (ω i)

noncomputable def qE {I : Type} [Fintype I] [DecidableEq I]
    (c : I → QCell) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ ω, qWeight c ω * f ω

theorem qLaw {I : Type} [Fintype I] [DecidableEq I] (c : I → QCell)
    (hc : ∀ i, qValid (c i)) :
    (∀ ω, 0 ≤ qWeight c ω) ∧ ∑ ω, qWeight c ω = 1 := by
  constructor
  · exact fun ω => Finset.prod_nonneg fun i _ => qMass_nn _ (hc i) (ω i)
  · unfold qWeight
    rw [← Fintype.prod_sum (fun i => qMass (c i))]
    exact Finset.prod_eq_one (fun i _ => qMass_one (c i))

theorem qFactor {I : Type} [Fintype I] [DecidableEq I] (c : I → QCell)
    (f : I → Bool → ℝ) :
    qE c (fun ω => ∏ i, f i (ω i)) = ∏ i, ∑ b, qMass (c i) b * f i b := by
  rw [Fintype.prod_sum (fun i b => qMass (c i) b * f i b)]
  simp only [qE, qWeight, Finset.prod_mul_distrib]

theorem qMarginal {I : Type} [Fintype I] [DecidableEq I] (c : I → QCell)
    (a : I) (g : Bool → ℝ) :
    qE c (fun ω => g (ω a)) = ∑ b, qMass (c a) b * g b := by
  have h := qFactor c (fun i b => if a = i then g b else 1)
  simp only [Fintype.prod_ite_eq] at h
  rw [h, Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp only [ite_eq_right (Ne.symm hi), mul_one, qMass_one]

theorem qUnbiased {I : Type} [Fintype I] [DecidableEq I] (c : I → QCell)
    (hc : ∀ i, qValid (c i)) (a : I) :
    qE c (fun ω => qOut (c a) (ω a)) = (c a).x := by
  rw [qMarginal c a (qOut (c a))]
  have h := qCentered _ (hc a)
  simp only [qErr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, qMass_one, one_mul] at h
  exact sub_eq_zero.mp h

theorem qCross {I : Type} [Fintype I] [DecidableEq I] (c : I → QCell)
    (hc : ∀ i, qValid (c i)) (a t : I) (hat : a ≠ t) :
    qE c (fun ω => qErr (c a) (ω a) * qErr (c t) (ω t)) = 0 := by
  have h := qFactor c (fun i b =>
    (if a = i then qErr (c a) b else 1) * (if t = i then qErr (c t) b else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simpa only [ite_true, ite_eq_right (Ne.symm hat), mul_one] using qCentered _ (hc a)

theorem qESum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (c : I → QCell) (g : J → (I → Bool) → ℝ) :
    qE c (fun ω => ∑ j, g j ω) = ∑ j, qE c (g j) := by
  simp only [qE, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem qEDiv {I : Type} [Fintype I] [DecidableEq I]
    (c : I → QCell) (g : (I → Bool) → ℝ) (a : ℝ) :
    qE c (fun ω => g ω / a) = qE c g / a := by
  simp only [qE, Finset.sum_div, mul_div_assoc]

theorem qAddVariance {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (c : I → QCell) (hc : ∀ i, qValid (c i)) (p : J → I) (hp : Function.Injective p) :
    qE c (fun ω => (∑ i, qErr (c (p i)) (ω (p i))) ^ 2) =
      ∑ i, qVar (c (p i)) := by
  classical
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [qESum]
  apply Finset.sum_congr rfl
  intro i _
  rw [qESum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [← sq]
    exact (qMarginal c (p i) (fun b => qErr (c (p i)) b ^ 2)).trans
      (qSecond _ (hc (p i)))
  · intro j _ hji
    exact qCross c hc _ _ (fun he => hji (hp he))

noncomputable def qCells {n d : ℕ} (hd : 0 < d) (k : ℕ) (X : Fin n → Fin d → ℝ)
    (s : Fin n → ℝ) (u : Fin n × Fin d) : QCell :=
  qGrid (k-1) (qMin hd (X u.1)) (s u.1 / ((k : ℝ) - 1)) (X u.1 u.2)

theorem qCells_valid {n d k : ℕ} (hd : 0 < d) (hk : 2 < k)
    (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ)
    (hl : ∀ i, qMax hd (X i) - qMin hd (X i) ≤ s i) :
    ∀ u, qValid (qCells hd k X s u) := by
  rintro ⟨i, j⟩
  apply qGrid_valid
  · omega
  · exact Finset.inf'_le (X i) (Finset.mem_univ j)
  · have h1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hw : ((↑(k-1 : ℕ) : ℝ) * (s i / ((k : ℝ) - 1))) = s i := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _
        (sub_ne_zero.mpr h1.ne')]
    change X i j ≤ qMin hd (X i) + ↑(k-1 : ℕ) * (s i / ((k : ℝ) - 1))
    rw [hw]
    have hx : X i j ≤ qMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
    linarith only [hl i, hx]

noncomputable def qMean {n d : ℕ} (X : Fin n → Fin d → ℝ) (j : Fin d) : ℝ :=
  (∑ i, X i j) / n

noncomputable def qEstimate {n d : ℕ} (c : Fin n × Fin d → QCell)
    (ω : Fin n × Fin d → Bool) (j : Fin d) : ℝ :=
  (∑ i, qOut (c (i,j)) (ω (i,j))) / n

noncomputable def qMSE {n d : ℕ} (X : Fin n → Fin d → ℝ) (c : Fin n × Fin d → QCell) : ℝ :=
  qE c (fun ω => ∑ j, (qEstimate c ω j - qMean X j) ^ 2)

theorem qEstimate_unbiased {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (c : Fin n × Fin d → QCell) (hc : ∀ u, qValid (c u))
    (hx : ∀ i j, (c (i,j)).x = X i j) (j : Fin d) :
    qE c (fun ω => qEstimate c ω j) = qMean X j := by
  unfold qEstimate qMean
  rw [qEDiv, qESum]
  simp only [qUnbiased c hc, hx]

theorem qMSE_exact {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (c : Fin n × Fin d → QCell) (hc : ∀ u, qValid (c u))
    (hx : ∀ i j, (c (i,j)).x = X i j) :
    qMSE X c = (∑ i, ∑ j, qVar (c (i,j))) / (n : ℝ) ^ 2 := by
  have he : ∀ ω j, (qEstimate c ω j - qMean X j) ^ 2 =
      (∑ i, qErr (c (i,j)) (ω (i,j))) ^ 2 / (n : ℝ) ^ 2 := by
    intro ω j
    simp only [qEstimate, qMean, qErr, hx, Finset.sum_sub_distrib, ← sub_div, div_pow]
  unfold qMSE
  simp only [he]
  rw [qESum, Finset.sum_comm (f := fun i j => qVar (c (i,j))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [qEDiv]
  exact congrArg (fun z : ℝ => z / (n : ℝ) ^ 2)
    (qAddVariance c hc (fun i : Fin n => (i,j)) (fun _ _ h => congrArg Prod.fst h))

theorem qLocal_bound {n d : ℕ} (hd : 0 < d) (k : ℕ) (X : Fin n → Fin d → ℝ)
    (s : Fin n → ℝ) (i : Fin n) (j : Fin d)
    (hl : qMax hd (X i) - qMin hd (X i) ≤ s i)
    (hu : s i ≤ Real.sqrt 2 * Real.sqrt (qEnergy (X i))) :
    qVar (qCells hd k X s (i,j)) ≤ qEnergy (X i) / (2 * ((k : ℝ) - 1) ^ 2) := by
  have hmin : qMin hd (X i) ≤ X i j := Finset.inf'_le (X i) (Finset.mem_univ j)
  have hmax : X i j ≤ qMax hd (X i) := Finset.le_sup' (X i) (Finset.mem_univ j)
  have hs := (sub_nonneg.mpr (hmin.trans hmax)).trans hl
  have hE : 0 ≤ qEnergy (X i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ hs hu 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hE] at h2
  apply (qQuarter _).trans
  unfold qCells
  rw [qWidth, div_pow]
  calc
    _ ≤ (2 * qEnergy (X i)) / ((k : ℝ) - 1) ^ 2 / 4 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

-- [REPAIR] Positive n and d are implicit in an empirical mean and finite extrema.
def claim_1 : Prop :=
  ∀ (n d k : ℕ), 0 < n → ∀ (hd : 0 < d), 2 < k →
  ∀ (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ),
    (∀ i, qMax hd (X i) - qMin hd (X i) ≤ s i ∧
      s i ≤ Real.sqrt 2 * Real.sqrt (qEnergy (X i))) →
    qMSE X (qCells hd k X s) ≤
      (d : ℝ) / (2 * n * ((k : ℝ) - 1) ^ 2) * (1 / (n : ℝ)) * ∑ i, qEnergy (X i)

theorem prove_claim_1 : claim_1 := by
  intro n d k _ hd hk X s hs
  rw [qMSE_exact X _ (qCells_valid hd hk X s (fun i => (hs i).1)) (fun _ _ => rfl)]
  calc
    _ ≤ (∑ i, ∑ _j : Fin d, qEnergy (X i) / (2 * ((k : ℝ) - 1) ^ 2)) / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        qLocal_bound hd k X s i j (hs i).1 (hs i).2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_div]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Audit.A11176
