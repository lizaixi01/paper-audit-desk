import Mathlib
import Audit.A1853

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8037

open Audit.A1853

-- Use exact rational coefficients for Gamma = 0.505. Set the first
-- seven budget constraints tight and spend the remaining balance at k=7.
def beta : ℕ → ℚ
  | 0 => 101/200
  | 1 => 103/400
  | 2 => 193/1600
  | 3 => 179/3200
  | 4 => 2617/102400
  | 5 => 569/51200
  | 6 => 26023/6553600
  | 7 => 419/13107200
  | _+8 => 0

def gain (k : ℕ) := beta k - beta (k+1)

theorem factor (k : ℕ) : 0 ≤ ocsFactor k ∧ ocsFactor k/2 ≤ ocsFactor (k+1) ∧
    ocsFactor (k+1) ≤ ocsFactor k := by
  induction k with
  | zero => norm_num [ocsFactor]
  | succ k ih =>
    have eq : ocsFactor (k+2) = ocsFactor (k+1)-ocsFactor k/16 := by rw [ocsFactor]
    rw [eq]
    constructor
    · linarith
    · constructor <;> linarith

theorem freeBudget (k : ℕ) : 0 ≤ budget k := by
  rw [budget,pow_succ,sub_nonneg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [factor k]

theorem balance (k : ℕ) : prefixTotal gain k + beta k = 505/1000 := by
  induction k with
  | zero => norm_num [prefixTotal,beta]
  | succ k ih => rw [prefixTotal,gain];linarith

theorem prove_claim_1 : Audit.A1853.claim_1 := by
  refine ⟨gain,beta,?_⟩
  intro k
  refine ⟨?_,(balance k).ge,?_⟩
  · by_cases h : k ≤ 7
    · interval_cases k <;> norm_num [gain,beta,budget,ocsFactor]
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
    rw [e,add_comm 8 r]
    change (0:ℚ)-0+0/2 ≤ budget (r+8)
    simpa using freeBudget (r+8)
  · by_cases h : k ≤ 7
    · interval_cases k <;> norm_num [gain,beta]
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
    rw [e,add_comm 8 r]
    change (0:ℚ) ≤ 0 ∧ 0 ≤ (0:ℚ)-0 ∧ (0:ℚ) ≤ 0
    norm_num

end Sub.S8037
