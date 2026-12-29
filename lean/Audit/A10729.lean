import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10729

open Real

-- User and BS subproblems (sub1), (sub2). Prices have no sign restriction.
def userSet59 {n b : ℕ} (c : Fin n → Fin b → ℝ) (p : Fin b → ℝ) : Set ℝ :=
  {v | ∃ x : Fin n → Fin b → ℝ, (∀ i, ∑ j, x i j = 1) ∧
    (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
    v = ∑ i, ∑ j, x i j * (log (c i j) - p j)}

-- [REPAIR] IMPLICIT_GUARD The load remains nonnegative by (primal) since only the coupling equality is relaxed. At zero, K log K is zero by continuous extension.
def bsSet59 {b : ℕ} (n : ℕ) (p : Fin b → ℝ) : Set ℝ :=
  {v | ∃ k : Fin b → ℝ, (∀ j, 0 ≤ k j ∧ k j ≤ n) ∧
    v = ∑ j, k j * (p j - log (k j))}

noncomputable def dual59 {n b : ℕ} (c : Fin n → Fin b → ℝ) (p : Fin b → ℝ) : ℝ :=
  sSup (userSet59 c p) + sSup (bsSet59 n p)

noncomputable def cap59 (n : ℕ) (p : ℝ) : ℝ := min (n : ℝ) (exp (p - 1))

noncomputable def pair59 (a b : ℝ) (j : Fin 2) : ℝ := if j = 0 then a else b

lemma pairZero59 (a b : ℝ) : pair59 a b 0 = a := rfl
lemma pairOne59 (a b : ℝ) : pair59 a b 1 = b := rfl

noncomputable def L59 : ℝ := log 2
noncomputable def R59 : ℝ := log 3
noncomputable def rates59 (_ : Fin 1) : Fin 2 → ℝ :=
  pair59 (exp (-2 * L59)) (exp (-3 * L59 / 2))

lemma posL59 : 0 < L59 := Real.log_pos (by norm_num)

lemma lowerR59 : 3 * L59 < 2 * R59 := by
  have h := Real.log_lt_log (show (0 : ℝ) < 2 ^ 3 by norm_num)
    (show (2 : ℝ) ^ 3 < 3 ^ 2 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

lemma upperR59 : R59 < 2 * L59 := by
  have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  exact h


lemma userMax59 (p : Fin 2 → ℝ) :
    IsGreatest (userSet59 rates59 p) (max (-2*L59-p 0) (-3*L59/2-p 1)) := by
  constructor
  · rcases le_total (-2*L59-p 0) (-3*L59/2-p 1) with h | h
    · refine ⟨fun _ => pair59 0 1, ?_, ?_, ?_⟩
      · simp [pair59]
      · intro i j
        fin_cases j <;> norm_num [pair59]
      · rw [max_eq_right h]
        simp [pair59, rates59]
    · refine ⟨fun _ => pair59 1 0, ?_, ?_, ?_⟩
      · simp [pair59]
      · intro i j
        fin_cases j <;> norm_num [pair59]
      · rw [max_eq_left h]
        simp [pair59, rates59]
  · rintro v ⟨x, hs, hx, rfl⟩
    have hxsum := hs 0
    rw [Fin.sum_univ_two] at hxsum
    simp only [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [rates59, pairZero59, pairOne59, log_exp]
    generalize ha : -2*L59-p 0 = a
    generalize hb : -3*L59/2-p 1 = b
    have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) (hx 0 0).1)
      (mul_le_mul_of_nonneg_left (le_max_right a b) (hx 0 1).1)
    rw [← add_mul, hxsum, one_mul] at h
    exact h

noncomputable def bsVal59 (p : ℝ) := cap59 1 p * (p - log (cap59 1 p))

lemma bsCap59 (p : ℝ) : 0 < cap59 1 p ∧ cap59 1 p ≤ 1 := by
  unfold cap59
  rw [Nat.cast_one]
  exact ⟨lt_min zero_lt_one (exp_pos _), min_le_left _ _⟩

lemma bsMaxScalar59 (p k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) :
    k * (p - log k) ≤ bsVal59 p := by
  let a := cap59 1 p
  have ha : 0 < a := (bsCap59 p).1
  have ht : k * (log a - log k) ≤ a - k := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, sub_zero]
      exact ha.le
    · have g := Real.log_le_sub_one_of_pos (div_pos ha h)
      rw [Real.log_div ha.ne' h.ne', le_sub_iff_add_le, le_div_iff₀ h] at g
      linarith
  have hsign : (k-a)*(p-log a-1) ≤ 0 := by
    dsimp [a, cap59]
    rw [Nat.cast_one]
    rcases le_total 1 (exp (p-1)) with h | h
    · rw [min_eq_left h, log_one]
      have r := Real.log_le_log zero_lt_one h
      rw [log_one, log_exp] at r
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk') (by linarith)
    · rw [min_eq_right h, log_exp]
      linarith
  change k * (p - log k) ≤ a * (p - log a)
  linarith only [ht, hsign]

lemma bsMax59 (p : Fin 2 → ℝ) :
    IsGreatest (bsSet59 1 p) (bsVal59 (p 0) + bsVal59 (p 1)) := by
  constructor
  · refine ⟨fun j => cap59 1 (p j), ?_, ?_⟩
    · intro j
      rw [Nat.cast_one]
      exact ⟨(bsCap59 _).1.le, (bsCap59 _).2⟩
    · rw [Fin.sum_univ_two]
      rfl
  · rintro v ⟨k, hk, rfl⟩
    rw [Fin.sum_univ_two]
    exact add_le_add (bsMaxScalar59 _ _ (hk 0).1 (by simpa using (hk 0).2))
      (bsMaxScalar59 _ _ (hk 1).1 (by simpa using (hk 1).2))

lemma dualEq59 (p : Fin 2 → ℝ) :
    dual59 rates59 p = max (-2*L59-p 0) (-3*L59/2-p 1) + (bsVal59 (p 0) + bsVal59 (p 1)) := by
  unfold dual59
  rw [(userMax59 p).csSup_eq, (bsMax59 p).csSup_eq]

lemma bounded59 : BddBelow (Set.range (dual59 rates59)) := by
  refine ⟨-2*L59, ?_⟩
  rintro v ⟨p, rfl⟩
  rw [dualEq59]
  have h := bsMaxScalar59 (p 0) 1 zero_le_one le_rfl
  have h' := bsMaxScalar59 (p 1) 0 le_rfl zero_le_one
  rw [log_one, sub_zero, one_mul] at h
  rw [zero_mul] at h'
  linarith [le_max_left (-2*L59-p 0) (-3*L59/2-p 1)]


noncomputable def a59 := 1 - R59
noncomputable def b59 := 1 + L59 - R59
noncomputable def first59 := pair59 a59 b59
noncomputable def second59 := pair59 b59 a59
noncomputable def lo59 := R59 - 2*L59
noncomputable def hi59 := R59 - 3*L59/2
noncomputable def eps59 := (R59 - 3*L59/2)/2

lemma gap59 : lo59 < hi59 := by
  unfold lo59 hi59
  linarith [posL59]

lemma epsBounds59 : 0 < eps59 ∧ eps59 ≤ 3*L59/2 := by
  unfold eps59
  constructor <;> linarith [posL59, lowerR59, upperR59]

lemma atLog59 (p c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (he : p = 1 + log c) :
    cap59 1 p = c ∧ bsVal59 p = c := by
  have h : cap59 1 p = c := by
    unfold cap59
    rw [Nat.cast_one, he, add_sub_cancel_left, exp_log hc, min_eq_right hc']
  refine ⟨h, ?_⟩
  unfold bsVal59
  rw [h, he]
  ring

lemma atA59 : cap59 1 a59 = 1/3 ∧ bsVal59 a59 = 1/3 := by
  apply atLog59 _ _ (by norm_num) (by norm_num)
  unfold a59 R59
  rw [Real.log_div (by norm_num) (by norm_num), log_one]
  ring

lemma atB59 : cap59 1 b59 = 2/3 ∧ bsVal59 b59 = 2/3 := by
  apply atLog59 _ _ (by norm_num) (by norm_num)
  unfold b59 L59 R59
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

lemma firstStrict59 : -3*L59/2-b59 < -2*L59-a59 := by
  unfold a59 b59
  linarith [posL59]

lemma secondStrict59 : -2*L59-b59 < -3*L59/2-a59 := by
  unfold a59 b59
  linarith [posL59]

lemma dualFirst59 : dual59 rates59 first59 = lo59 := by
  rw [dualEq59]
  simp only [first59, pairZero59, pairOne59]
  rw [max_eq_left firstStrict59.le, atA59.2, atB59.2]
  unfold lo59 a59
  ring

lemma dualSecond59 : dual59 rates59 second59 = hi59 := by
  rw [dualEq59]
  simp only [second59, pairZero59, pairOne59]
  rw [max_eq_right secondStrict59.le, atB59.2, atA59.2]
  unfold hi59 a59
  ring

lemma dualTrial59 : dual59 rates59 (fun _ => 1 - L59) = -L59/2 := by
  have hm := atLog59 (1-L59) (1/2) (by norm_num) (by norm_num) (by
    rw [Real.log_div (by norm_num) (by norm_num), log_one]
    unfold L59
    ring)
  rw [dualEq59, max_eq_right (by linarith [posL59]), hm.2]
  ring

lemma strictMiss59 : (⨅ p, dual59 rates59 p) + eps59 < lo59 := by
  have hm := ciInf_le bounded59 (fun _ => 1 - L59)
  rw [dualTrial59] at hm
  unfold eps59 lo59
  linarith [lowerR59]


lemma positiveRates59 : ∀ i j, 0 < rates59 i j ∧ rates59 i j < 1 := by
  intro i j
  unfold rates59 pair59
  split <;> exact ⟨exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [posL59])⟩

lemma toSinr59 (r : ℝ) (hr : 0 < r ∧ r < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ log (1+x) / log 2 = r := by
  refine ⟨exp (r * L59) - 1, ?_, ?_, ?_⟩
  · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr.1 posL59))
  · have h := Real.exp_lt_exp.mpr (mul_lt_of_lt_one_left posL59 hr.2)
    rw [show exp L59 = 2 from exp_log (by norm_num)] at h
    linarith
  · rw [add_sub_cancel, log_exp]
    exact mul_div_cancel_right₀ _ posL59.ne'

-- Both rates arise simultaneously with unit gains, unit noise and Shannon spectral efficiency.
lemma physical59 : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
    log (1 + p/(q+1)) / log 2 = rates59 0 0 ∧
    log (1 + q/(p+1)) / log 2 = rates59 0 1 := by
  obtain ⟨x,hx,hx',rx⟩ := toSinr59 _ (positiveRates59 0 0)
  obtain ⟨y,hy,hy',ry⟩ := toSinr59 _ (positiveRates59 0 1)
  have hd : 0 < 1-x*y := sub_pos.mpr ((mul_lt_of_lt_one_right hx hy').trans hx')
  let p := x*(1+y)/(1-x*y)
  let q := y*(1+x)/(1-x*y)
  have hp : 0 < p := div_pos (mul_pos hx (by linarith)) hd
  have hq : 0 < q := div_pos (mul_pos hy (by linarith)) hd
  have ep : p/(q+1) = x := by
    apply (div_eq_iff (show q+1 ≠ 0 by linarith)).mpr
    unfold p q
    rw [div_eq_iff hd.ne', mul_assoc x, add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have eq : q/(p+1) = y := by
    apply (div_eq_iff (show p+1 ≠ 0 by linarith)).mpr
    unfold p q
    rw [div_eq_iff hd.ne', mul_assoc y, add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  exact ⟨p, q, hp, hq, ep.symm ▸ rx, eq.symm ▸ ry⟩


-- A user chooses a single maximizer, with arbitrary ties. The demand counts the selected BSs.
noncomputable def demand59 {n b : ℕ} (s : Fin n → Fin b) (j : Fin b) : ℝ :=
  ∑ i, if s i = j then (1 : ℝ) else 0

noncomputable def normSq59 {n b : ℕ} (s : Fin n → Fin b) (k : Fin b → ℝ) : ℝ :=
  ∑ j, (k j - demand59 s j)^2

def adjustments59 {n b : ℕ} (c : Fin n → Fin b → ℝ)
    (μ K : ℕ → Fin b → ℝ) (s : ℕ → Fin n → Fin b)
    (ε β ρ : ℝ) (e best : ℕ → ℝ) : Prop :=
  0 < ε ∧ 0 < β ∧ β < 1 ∧ 1 < ρ ∧
  (∀ t i j, log (c i j) - μ t j ≤ log (c i (s t i)) - μ t (s t i)) ∧
  (∀ t j, K (t+1) j = cap59 n (μ t j)) ∧
  (∀ t, IsLeast {v | ∃ r : ℕ, r ≤ t ∧ dual59 c (μ r) = v} (best t)) ∧
  (∀ t, e (t+1) = if dual59 c (μ (t+1)) ≤ dual59 c (μ t)
    then ρ * e t else max (β * e t) ε)

-- The arguments stepLoad and normLoad distinguish the direction in (muadjust) from the subgradient in (stepsize).
-- [REPAIR] IMPLICIT_GUARD The printed quotient requires a nonzero squared norm for a continuing step. The exhibited infinite run has it at every time, so no stopping convention is used.
def motion59 {n b : ℕ} (c : Fin n → Fin b → ℝ)
    (μ stepLoad normLoad : ℕ → Fin b → ℝ) (s : ℕ → Fin n → Fin b)
    (e best : ℕ → ℝ) (glo ghi : ℝ) (γ δ : ℕ → ℝ) : Prop :=
  0 < glo ∧ ghi < 2 ∧ (∀ t, glo ≤ γ t ∧ γ t ≤ ghi) ∧
  (∀ t, 0 < normSq59 (s t) (normLoad t)) ∧ (∀ t, 0 < δ t) ∧
  (∀ t, δ t = γ t * (dual59 c (μ t) - (best t - e t)) / normSq59 (s t) (normLoad t)) ∧
  (∀ t j, μ (t+1) j = μ t j - δ t * (stepLoad t j - demand59 (s t) j))

-- Subscripts are supplied explicitly. For the printed equations use (id, Nat.succ).
-- [REPAIR] IMPLICIT_GUARD The network has users and candidate BSs, and log(c_ij) requires positive static rates. The witness even realizes these rates via the SINR model with positive powers as proved in physical59.
def guarantee59 (directionIndex normIndex : ℕ → ℕ) : Prop :=
  ∀ (n b : ℕ) (c : Fin n → Fin b → ℝ) (μ K : ℕ → Fin b → ℝ)
    (s : ℕ → Fin n → Fin b) (ε β ρ : ℝ) (e best : ℕ → ℝ) (glo ghi : ℝ) (γ δ : ℕ → ℝ),
    0 < n → 0 < b → (∀ i j, 0 < c i j) →
    adjustments59 c μ K s ε β ρ e best →
    motion59 c μ (fun t => K (directionIndex t)) (fun t => K (normIndex t)) s e best glo ghi γ δ →
    BddBelow (Set.range (dual59 c)) →
    (⨅ t, dual59 c (μ t)) ≤ (⨅ p, dual59 c p) + ε


noncomputable def prices59 (t : ℕ) : Fin 2 → ℝ :=
  if t % 2 = 0 then first59 else second59

def picks59 (t : ℕ) (_ : Fin 1) : Fin 2 := if t % 2 = 0 then 0 else 1

noncomputable def levels59 (t : ℕ) : ℝ :=
  if t % 2 = 0 then 2*L59 else 3*L59/2

noncomputable def supply59 (x : ℝ) (t : ℕ) : Fin 2 → ℝ :=
  if t % 2 = 0 then pair59 (1-x) x else pair59 x (1-x)

lemma choices59 (t : ℕ) (i : Fin 1) (j : Fin 2) :
    log (rates59 i j) - prices59 t j ≤
      log (rates59 i (picks59 t i)) - prices59 t (picks59 t i) := by
  by_cases h : t % 2 = 0
  · fin_cases j <;> simp [picks59, prices59, h, rates59, first59, pair59]
    linarith [firstStrict59]
  · fin_cases j <;> simp [picks59, prices59, h, rates59, second59, pair59]
    linarith [secondStrict59]

lemma freshSupply59 : (fun t => supply59 (1/3) (t+1)) = supply59 (2/3) := by
  funext t
  by_cases h : t % 2 = 0
  · have h' : (t+1) % 2 ≠ 0 := by omega
    norm_num [supply59, h, h']
  · have h' : (t+1) % 2 = 0 := by omega
    norm_num [supply59, h, h']

lemma loads59 (t : ℕ) (j : Fin 2) :
    supply59 (1/3) (t+1) j = cap59 1 (prices59 t j) := by
  have hf := congrFun freshSupply59 t
  change supply59 (1/3) (t+1) = supply59 (2/3) t at hf
  rw [hf]
  by_cases h : t % 2 = 0
  · fin_cases j <;> norm_num [supply59, prices59, h, first59, pair59, atA59.1, atB59.1]
  · fin_cases j <;> norm_num [supply59, prices59, h, second59, pair59, atA59.1, atB59.1]

lemma values59 (t : ℕ) :
    dual59 rates59 (prices59 t) = if t % 2 = 0 then lo59 else hi59 := by
  unfold prices59
  split
  · exact dualFirst59
  · exact dualSecond59

lemma best59 (t : ℕ) : IsLeast
    {v | ∃ r : ℕ, r ≤ t ∧ dual59 rates59 (prices59 r) = v} lo59 := by
  refine ⟨⟨0, Nat.zero_le _, dualFirst59⟩, ?_⟩
  rintro v ⟨r, _, rfl⟩
  rw [values59]
  split
  · exact le_rfl
  · exact gap59.le

lemma update59 (t : ℕ) :
    levels59 (t+1) =
      if dual59 rates59 (prices59 (t+1)) ≤ dual59 rates59 (prices59 t)
      then 4/3 * levels59 t else max (3/4 * levels59 t) eps59 := by
  rw [values59, values59]
  by_cases h : t % 2 = 0
  · have h' : (t+1) % 2 ≠ 0 := by omega
    simp only [levels59, h, h', gap59.not_ge, ↓reduceIte]
    rw [max_eq_left (by linarith [epsBounds59.2])]
    ring
  · have h' : (t+1) % 2 = 0 := by omega
    simp only [levels59, h, h', gap59.le, ↓reduceIte]
    ring

lemma obeys59 : adjustments59 rates59 prices59 (supply59 (1/3)) picks59
    eps59 (3/4) (4/3) levels59 (fun _ => lo59) :=
  ⟨epsBounds59.1, by norm_num, by norm_num, by norm_num, choices59, loads59, best59, update59⟩

lemma numerator59 (t : ℕ) :
    dual59 rates59 (prices59 t) - (lo59 - levels59 t) = 2 * L59 := by
  rw [values59]
  unfold levels59 lo59 hi59
  split <;> ring

lemma cycleInf59 : (⨅ t, dual59 rates59 (prices59 t)) = lo59 := by
  have h : IsLeast (Set.range (fun t => dual59 rates59 (prices59 t))) lo59 := by
    refine ⟨⟨0, dualFirst59⟩, ?_⟩
    rintro v ⟨r, rfl⟩
    exact (best59 r).2 ⟨r, le_rfl, rfl⟩
  exact h.csInf_eq


lemma norm59 (x : ℝ) (t : ℕ) :
    normSq59 (picks59 t) (supply59 x t) = 2*x^2 := by
  by_cases h : t % 2 = 0 <;>
    simp [normSq59, picks59, supply59, demand59, pair59, h] <;> ring

lemma move59 (x d : ℝ) (hx : d*x = L59) (t : ℕ) (j : Fin 2) :
    prices59 (t+1) j = prices59 t j - d * (supply59 x t j - demand59 (picks59 t) j) := by
  by_cases h : t % 2 = 0
  · have h' : (t+1) % 2 ≠ 0 := by omega
    fin_cases j <;>
      simp [prices59, supply59, picks59, demand59, h, h', first59, second59, pair59, a59, b59] <;>
      linarith only [hx]
  · have h' : (t+1) % 2 = 0 := by omega
    fin_cases j <;>
      simp [prices59, supply59, picks59, demand59, h, h', first59, second59, pair59, a59, b59] <;>
      linarith only [hx]

lemma motionCycle59 (x y g d : ℝ) (hg : 1/3 ≤ g ∧ g ≤ 4/3)
    (hd : 0 < d) (hn : 0 < 2*y^2) (hx : d*x = L59) (hy : d*(2*y^2) = g*(2*L59)) :
    motion59 rates59 prices59 (supply59 x) (supply59 y) picks59
      levels59 (fun _ => lo59) (1/3) (4/3) (fun _ => g) (fun _ => d) := by
  refine ⟨by norm_num, by norm_num, fun _ => hg, ?_, fun _ => hd, ?_, move59 x d hx⟩
  · intro t
    rw [norm59]
    exact hn
  · intro t
    rw [numerator59, norm59, eq_div_iff hn.ne']
    exact hy

lemma fails59 (dir len : ℕ → ℕ) (x y g d : ℝ)
    (hdir : (fun t => supply59 (1/3) (dir t)) = supply59 x)
    (hlen : (fun t => supply59 (1/3) (len t)) = supply59 y)
    (hg : 1/3 ≤ g ∧ g ≤ 4/3) (hd : 0 < d) (hn : 0 < 2*y^2)
    (hx : d*x = L59) (hy : d*(2*y^2) = g*(2*L59)) :
    ¬ guarantee59 dir len := by
  intro h
  have motion := motionCycle59 x y g d hg hd hn hx hy
  rw [← hdir, ← hlen] at motion
  have bad := h 1 2 rates59 prices59 (supply59 (1/3)) picks59 eps59 (3/4) (4/3)
    levels59 (fun _ => lo59) (1/3) (4/3) (fun _ => g) (fun _ => d)
    (by decide) (by decide) (fun i j => (positiveRates59 i j).1) obeys59 motion bounded59
  rw [cycleInf59] at bad
  exact strictMiss59.not_ge bad

-- Even taking the fresh maximizer in both places as suggested by the subgradient proof gives a cycle.
lemma synchronousFails59 : ¬ guarantee59 Nat.succ Nat.succ := by
  exact fails59 Nat.succ Nat.succ (2/3) (2/3) (2/3) (3*L59/2)
    freshSupply59 freshSupply59 (by norm_num) (by linarith [posL59]) (by norm_num)
    (by ring) (by ring)

-- The same holds if the printed direction itself is also used to compute its squared norm.
lemma laggedNormFails59 : ¬ guarantee59 id id := by
  exact fails59 id id (1/3) (1/3) (1/3) (3*L59)
    rfl rfl (by norm_num) (by linarith [posL59]) (by norm_num) (by ring) (by ring)


-- Theorem 1, equation (21), arXiv:1205.2833v2. The BS rule stores the fresh maximizer
-- in K(t+1). The printed price update uses K(t), while the stepsize uses the current
-- subgradient K(μ(t)) - demand, i.e. K(t+1) - demand. The printed comparison is
-- D(μ(t+1)) ≤ D(μ(t)), irrespective of whether the target level was reached.
def claim_1 : Prop := guarantee59 id Nat.succ

theorem refute_claim_1 : ¬ claim_1 := by
  exact fails59 id Nat.succ (1/3) (2/3) (4/3) (3*L59)
    rfl freshSupply59 (by norm_num) (by linarith [posL59]) (by norm_num) (by ring) (by ring)

end Audit.A10729
