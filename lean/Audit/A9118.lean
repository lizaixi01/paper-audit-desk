import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9118

noncomputable def mgrsWord {F : Type} [Field F] (k : ℕ) (eta : F) (v : F → F) (f : Polynomial F) : F → F := by
  classical
  exact fun x => v x * (if x = 0 then f.eval 0 + eta * f.coeff (k - 1) else f.eval x)

noncomputable def mgrsCodewords {F : Type} [Field F] [Fintype F] (k : ℕ) (eta : F) (v : F → F) : Finset (F → F) := by
  classical
  exact Finset.univ.filter fun c => ∃ f : Polynomial F, f.natDegree < k ∧ c = mgrsWord k eta v f

noncomputable def mgrsWeightCount {F : Type} [Field F] [Fintype F] (k : ℕ) (eta : F) (v : F → F) (w : ℕ) : ℕ := by
  classical
  exact ((mgrsCodewords k eta v).filter fun c => (Finset.univ.filter fun x : F => c x ≠ 0).card = w).card

def mobiusWeightFormula (q k t : ℕ) : ℤ :=
  ∑ r ∈ (Nat.gcd (q - 1) (k - 1)).divisors,
    (-1 : ℤ) ^ (k - 1 + (k - 1) / r) *
      (Nat.choose ((q - 1) / r) ((k - 1) / r) : ℤ) *
      ∑ d ∈ r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ (t : ℤ) - ((k * (q - 1) / 2 : ℕ) : ℤ)),
        (ArithmeticFunction.moebius (r / d) : ℤ) * (d : ℤ)

def claim_1 : Prop :=
  ∀ (q k t : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → (∃ p m : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < m ∧ q = p ^ m) →
    2 ≤ k → k ≤ q → 1 ≤ t → t ≤ q - 1 →
    ∀ (omega : F) (eta : F) (v : F → F),
      orderOf omega = q - 1 → eta = omega ^ t → (∀ x, v x ≠ 0) →
      (∃ S : Finset F, S.card = k - 1 ∧ (∀ x ∈ S, x ≠ 0) ∧ eta = (-1 : F) ^ k * ∏ x ∈ S, x) →
      (mgrsWeightCount k eta v (q - k) : ℤ) = mobiusWeightFormula q k t

end Audit.A9118
