import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s11

def trm (p m : ℕ) (F : Type*) [Field F] (x : F) : F :=
  ∑ i ∈ Finset.range m, x ^ (p ^ i)

def qfun (p m : ℕ) (F : Type*) [Field F] (c x : F) : F :=
  trm p m F (c * x ^ (p ^ (m / 2) + 1))

def dqset (p m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] (c : F) : Finset F :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ qfun p m F c x = 0)

def codewordWeight (p m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] (c b : F) : ℕ :=
  ((dqset p m F c).filter (fun d => trm p m F (b * d) ≠ 0)).card

def weightDist (p m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] (c : F) (w : ℕ) : ℕ :=
  ∑ b : F, if codewordWeight p m F c b = w then 1 else 0

def codeFamily (p m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] (c : F) (b : F) : {x : F // x ∈ dqset p m F c} → F :=
  fun d => trm p m F (b * d.val)

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → Odd p → Even m → 0 < m → CharP F p → Fintype.card F = p ^ m →
    ∀ c : F, c + c ^ (p ^ (m / 2)) ≠ 0 →
    (dqset p m F c).card = p ^ (m - 1) - (p - 1) * p ^ ((m - 2) / 2) - 1 ∧
    Function.Injective (codeFamily p m F c) ∧
    weightDist p m F c 0 = 1 ∧
    weightDist p m F c ((p - 1) * p ^ (m - 2)) =
      p ^ (m - 1) - (p - 1) * p ^ ((m - 2) / 2) - 1 ∧
    weightDist p m F c ((p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2))) =
      (p - 1) * (p ^ (m - 1) + p ^ ((m - 2) / 2)) ∧
    ∀ w : ℕ, weightDist p m F c w ≠ 0 →
      w = 0 ∨ w = (p - 1) * p ^ (m - 2) ∨
      w = (p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2))

end Audit.A3140s11
