import Audit.A9083
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10136

/- Reddi, Kale, Kumar, arXiv:1904.09237v1, p. 8, Theorem 5.
   This refutes the fixed-horizon statement as printed (condition 1 uses
   the final step size α_T at every time). The coordinate is unique here.
   On [0,1], α = 8, β₁ = 0, ζ = 1, T = 128². Linear losses have slopes
   +1, -1, ... for 64 steps, then 0. The iterates alternate between
   endpoints and then stay at 1. Regret is 32, while the bound is ≤ 24.
   Using α_t instead would exclude this example already at t = 1.
   No claim is made here about the bound with that changed hypothesis. -/
open Audit.A9083
open scoped BigOperators

abbrev NCV := Fin 1 → ℝ

def boxNC : Set NCV := Set.Icc 0 1

def slopeNC (t : ℕ) : ℝ :=
  if t ≤ 64 then (if t%2=1 then 1 else -1) else 0

def pointNC (t : ℕ) : NCV := fun _ =>
  if t ≤ 64 ∧ t%2=0 then 0 else 1

def vecNC (t : ℕ) : NCV := fun _ => slopeNC t
def momNC (t : ℕ) : NCV := if t = 0 then 0 else vecNC t
def derivNC (t : ℕ) (_ : NCV) : NCV := vecNC t
noncomputable def lossNC (t : ℕ) (x : NCV) : ℝ := gradCLM (vecNC t) x

theorem evalLoss (t : ℕ) (x : NCV) : lossNC t x = slopeNC t * x 0 := by
  simp [lossNC,gradCLM,vecNC]

theorem memNC (n : ℕ) : pointNC n ∈ boxNC := by
  constructor
  · intro i
    change (0:ℝ) ≤ pointNC n i
    unfold pointNC
    split <;> norm_num
  · intro i
    change pointNC n i ≤ (1:ℝ)
    unfold pointNC
    split <;> norm_num

theorem problemNC (T : ℕ) (ht : 1 ≤ T) :
    IsFiniteOnlineConvexProblem T boxNC 1 1 lossNC derivNC := by
  have co : Convex ℝ boxNC := convex_Icc _ _
  refine ⟨by decide, ht, ⟨pointNC 1, memNC 1⟩, isClosed_Icc, co, ⟨by norm_num, ?_⟩,
    by norm_num, ?_, ?_, ?_⟩
  · intro x hx y hy i
    have hl : 0 ≤ x i := hx.1 i
    have hu : x i ≤ 1 := hx.2 i
    have kl : 0 ≤ y i := hy.1 i
    have ku : y i ≤ 1 := hy.2 i
    rw [abs_le]; constructor <;> linarith
  · intro t _ _
    refine ⟨co,?_⟩
    intro x _ y _ a b _ _ _
    unfold lossNC
    rw [map_add, map_smul, map_smul]
  · intro t _ _ x _
    exact (gradCLM (vecNC t)).hasFDerivAt
  · intro t _ _ x _ i
    change |slopeNC t| ≤ 1
    unfold slopeNC
    split_ifs <;> norm_num

noncomputable def varianceNC (t : ℕ) : ℝ :=
  if t = 0 then 0 else if t ≤ 64 then 1 else (1/2 + 32 / t)

noncomputable def coeffNC (t : ℕ) : ℝ :=
  if t ≤ 64 then 0 else varianceNC t / varianceNC (t-1)

lemma varRange {t : ℕ} (ht : 0 < t) :
    1/2 ≤ varianceNC t ∧ varianceNC t ≤ 1 := by
  unfold varianceNC
  rw [ite_eq_right (by omega)]
  split
  · norm_num
  · have hlo : (64:ℝ) ≤ t := by exact_mod_cast (by omega : 64 ≤ t)
    have hp : (0:ℝ) < t := by linarith
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have : 32 / (t:ℝ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
      linarith

lemma varPos {t : ℕ} (ht : 0 < t) : 0 < varianceNC t :=
  lt_of_lt_of_le (by norm_num) (varRange ht).1

lemma varFormula {t : ℕ} (ht : 64 ≤ t) : varianceNC t = 1/2 + 32 / t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    norm_num [varianceNC]
  · unfold varianceNC
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma coeffRange (t : ℕ) : 0 ≤ coeffNC t ∧ coeffNC t < 1 := by
  unfold coeffNC
  split
  · norm_num
  · have hp := varPos (t:=t-1) (by omega)
    refine ⟨(div_nonneg (varPos (t:=t) (by omega)).le hp.le), (div_lt_one hp).mpr ?_⟩
    rw [varFormula (by omega : 64 ≤ t), varFormula (by omega : 64 ≤ t-1)]
    exact add_lt_add_right (div_lt_div_of_pos_left (by norm_num)
      (by exact_mod_cast (by omega : 0 < t-1)) (by exact_mod_cast (by omega : t-1 < t))) _

lemma varianceStep (t : ℕ) :
    varianceNC (t+1) = coeffNC (t+1) * varianceNC t + (1 - coeffNC (t+1)) * (slopeNC (t+1))^2 := by
  by_cases ht : t+1 ≤ 64
  · simp [varianceNC, coeffNC, slopeNC,ht]
  · have hp : varianceNC t ≠ 0 := (varPos (by omega)).ne'
    simp [coeffNC,slopeNC,ht,hp]


lemma varianceSum (t : ℕ) :
    (∑ j ∈ Finset.Icc 1 t,
      (∏ k ∈ Finset.Icc (j+1) t, coeffNC k) * (1 - coeffNC j) * (slopeNC j)^2) =
      varianceNC t := by
  induction t with
  | zero => simp [varianceNC]
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega), varianceStep, ← ih, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_Icc.mp hj).2
      rw [Finset.prod_Icc_succ_top (by omega)]
      ring
    · rw [Finset.Icc_eq_empty_of_lt (by omega : t+1 < t+1+1), Finset.prod_empty,one_mul]

lemma varMono {t : ℕ} (hp : 1 ≤ t) :
    Real.sqrt (varianceNC (t+1)) / (8 / Real.sqrt ((t+1:ℕ):ℝ)) ≥
    Real.sqrt (varianceNC t) / (8 / Real.sqrt (t:ℝ)) := by
  have non : (t:ℝ)*varianceNC t ≤ ((t+1:ℕ):ℝ) * varianceNC (t+1) := by
    by_cases ht : t < 64
    · rw [show varianceNC t = 1 by simp [varianceNC, show t ≠ 0 by omega, ht.le],
        show varianceNC (t+1) = 1 by simp [varianceNC,show t+1 ≤ 64 by omega]]
      simp
    · have hp' : (t:ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have ht' : ((t+1:ℕ):ℝ) ≠ 0 := by positivity
      rw [varFormula (by omega : 64 ≤ t), varFormula (by omega : 64 ≤ t+1)]
      rw [mul_add, mul_add, mul_div_cancel₀ _ hp', mul_div_cancel₀ _ ht']
      push_cast
      linarith
  have sq := Real.sqrt_le_sqrt non
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : 0 ≤ ((t+1:ℕ):ℝ))] at sq
  rw [div_div_eq_mul_div,div_div_eq_mul_div, mul_comm (Real.sqrt (varianceNC t)),
    mul_comm (Real.sqrt (varianceNC (t+1)))]
  exact div_le_div_of_nonneg_right sq (by norm_num)

lemma sqTotal (t : ℕ) :
    (∑ j ∈ Finset.Icc 1 t, (slopeNC j)^2) = (min t 64 : ℕ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    by_cases h : t+1 ≤ 64
    · rw [min_eq_left (by omega : t ≤ 64), min_eq_left h, Nat.cast_add, Nat.cast_one]
      unfold slopeNC
      rw [ite_eq_left h]
      split <;> norm_num
    · rw [min_eq_right (by omega : 64 ≤ t), min_eq_right (by omega : 64 ≤ t+1)]
      simp [slopeNC,h]

lemma sqrtTerminal : Real.sqrt (16384:ℝ) = 128 := by
  apply le_antisymm
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · exact Real.le_sqrt_of_sq_le (by norm_num)

lemma sumBound {t : ℕ} (ht : 1 ≤ t) :
    (1/(8/Real.sqrt (16384:ℝ))) * Real.sqrt (varianceNC t) ≥
      (1/1) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (slopeNC j)^2) := by
  rw [sqrtTerminal,sqTotal]
  have a : (1:ℝ)/2 ≤ Real.sqrt (varianceNC t) :=
    Real.le_sqrt_of_sq_le (by linarith [(varRange ht).1])
  have b : Real.sqrt ((min t 64:ℕ):ℝ) ≤ 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by
      have cm : ((min t 64:ℕ):ℝ) ≤ 64 := by exact_mod_cast min_le_right t 64
      linarith⟩
  linarith


noncomputable def varVec (t : ℕ) : NCV := fun _ => varianceNC t

lemma projectNC (t : ℕ) (ht : 1 ≤ t) :
    IsWeightedProj boxNC
      (fun _ => Real.sqrt (varianceNC t))
      (fun i => pointNC t i - (8 / Real.sqrt (t:ℝ)) * momNC t i / Real.sqrt (varianceNC t))
      (pointNC (t+1)) := by
  refine ⟨memNC _, ?_⟩
  intro y hy
  have yl : 0 ≤ y 0 := hy.1 0
  have yu : y 0 ≤ 1 := hy.2 0
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have mn : momNC t 0 = slopeNC t := by simp [momNC,vecNC, show t ≠ 0 by omega]
  dsimp only
  rw [mn]
  by_cases ht' : t ≤ 64
  · have hs : 1 ≤ 8 / Real.sqrt (t:ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < t by omega))), one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by
        have hl : (t:ℝ) ≤ 64 := by exact_mod_cast ht'
        linarith⟩
    rw [show varianceNC t = 1 by simp [varianceNC,ht',show t ≠ 0 by omega], Real.sqrt_one,div_one]
    by_cases ho : t % 2 = 1
    · rw [show slopeNC t = 1 by simp [slopeNC,ht',ho], mul_one,
        show pointNC t 0 = 1 by simp [pointNC,ho],
        show pointNC (t+1) 0 = 0 by unfold pointNC; exact ite_eq_left (by omega)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    · rw [show slopeNC t = -1 by simp [slopeNC,ht',ho], mul_neg_one,
        show pointNC t 0 = 0 by unfold pointNC; exact ite_eq_left (by omega),
        show pointNC (t+1) 0 = 1 by unfold pointNC; exact ite_eq_right (by omega)]
      have flip_sq (a b : ℝ) : (a-b)^2=(b-a)^2 := by ring
      rw [flip_sq 1, flip_sq (y 0)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [show slopeNC t = 0 by simp [slopeNC, ht'],mul_zero,zero_div,sub_zero,
      show pointNC (t+1) 0 = pointNC t 0 by simp [pointNC, ht', show ¬t+1 ≤ 64 by omega],
      sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

lemma runNC (T : ℕ) : IsAdamNCRun T boxNC derivNC 8 (fun _ => 0) coeffNC
    pointNC vecNC momNC varVec := by
  refine ⟨memNC _, by simp [momNC], ?_, ?_⟩
  · funext i
    change varianceNC 0 = 0
    simp [varianceNC]
  · intro t _
    exact ⟨rfl, fun i => by simp [momNC], fun i => varianceStep t,
      fun i => varPos (by omega : 0 < t+1),projectNC _ (by omega)⟩


lemma costPairs (n : ℕ) (hn : n ≤ 32) (x : NCV) :
    (∑ j ∈ Finset.Icc 1 (2*n), lossNC j (pointNC j)) = (n:ℝ) ∧
    (∑ j ∈ Finset.Icc 1 (2*n), lossNC j x) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (by omega)
    have g1 : slopeNC (2*n+1) = 1 := by
      rw [slopeNC,ite_eq_left (by omega),ite_eq_left (by omega)]
    have g2 : slopeNC (2*n+1+1) = -1 := by
      rw [slopeNC,ite_eq_left (by omega),ite_eq_right (by omega)]
    have p1 : pointNC (2*n+1) 0 = 1 := by unfold pointNC; exact ite_eq_right (by omega)
    have p2 : pointNC (2*n+1+1) 0 = 0 := by unfold pointNC; exact ite_eq_left (by omega)
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    constructor
    · rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega),a.1,
        evalLoss, evalLoss, g1, g2, p1, p2]
      push_cast
      ring
    · rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega),a.2,
        evalLoss, evalLoss, g1,g2]
      ring

lemma costLate (z : ℕ → NCV) (T : ℕ) (ht : 64 ≤ T) :
    (∑ j ∈ Finset.Icc 1 T, lossNC j (z j)) = ∑ j ∈ Finset.Icc 1 64, lossNC j (z j) := by
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩
  · intro j hj h
    have ne : ¬j ≤ 64 := fun hl => h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,hl⟩)
    rw [evalLoss,slopeNC,ite_eq_right ne,zero_mul]

lemma regretNC (T : ℕ) (ht : 64 ≤ T) : regret lossNC pointNC boxNC T = 32 := by
  have he : (fun y => ∑ j ∈ Finset.Icc 1 T, lossNC j y) '' boxNC = {0} := by
    ext b
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (costLate (fun _ => x) T ht).trans (costPairs 32 le_rfl x).2
    · intro hb
      exact ⟨pointNC 1, memNC _, ((costLate (fun _ => pointNC 1) T ht).trans
        (costPairs 32 le_rfl _).2).trans (Eq.symm hb)⟩
  unfold regret
  rw [he, csInf_singleton, sub_zero, costLate pointNC T ht]
  exact (costPairs 32 le_rfl (pointNC 1)).1.trans (by norm_num)


lemma normBoundNC (T : ℕ) (i : Fin 1) : gradCoordNorm vecNC T i ≤ 8 := by
  change Real.sqrt (∑ j ∈ Finset.Icc 1 T, (slopeNC j)^2) ≤ 8
  rw [sqTotal, Real.sqrt_le_iff]
  have h : ((min T 64:ℕ):ℝ) ≤ 64 := by exact_mod_cast min_le_right T 64
  exact ⟨by norm_num,by linarith⟩

theorem solution : ¬ Audit.A9083.claim_6 := by
  intro H
  let T : ℕ := 16384
  have ht : 64 ≤ T := by decide
  have hpos : 0 < T := by omega
  have hT : Real.sqrt (T:ℝ) = 128 := by
    have hT0 : (T:ℝ) = 16384 := by unfold T; norm_num
    rw [hT0,sqrtTerminal]
  have bound := H 1 T boxNC 1 1 8 0 1 (fun _ => 0) coeffNC lossNC derivNC
    pointNC vecNC momNC varVec (problemNC T hpos) (by norm_num) le_rfl
    (by norm_num) (by norm_num) rfl (fun _ _ _ => ⟨le_rfl,le_rfl⟩)
    (fun t _ _ => coeffRange t) (runNC T)
  have cond := fun (t : ℕ) (h : 1 ≤ t) (_ : t ≤ T) (i : Fin 1) => show
      (1 / (8 / Real.sqrt (T:ℝ))) *
        Real.sqrt (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j+1) t, coeffNC l) * (1 - coeffNC j) * (vecNC j i)^2) ≥
      (1/1) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (vecNC j i)^2) from by
        unfold vecNC
        rw [varianceSum]
        have hT' : (T:ℝ) = 16384 := by unfold T; norm_num
        rw [hT']
        exact sumBound h
  have ub := bound cond (fun t h _ _ => varMono h)
  rw [regretNC T ht, Fin.sum_univ_one, hT] at ub
  simp only [zero_mul, zero_div, Finset.sum_const_zero, mul_zero, add_zero, Fin.sum_univ_one] at ub
  have v : Real.sqrt (varVec T 0) ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by rw [one_pow]; exact (varRange hpos).2⟩
  have nb := normBoundNC T 0
  linarith

end Sub.S10136
