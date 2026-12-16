import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2443s2

def deltaF {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card { x : K // F (x + a) - F x = b }

def omegaF {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  Fintype.card { ab : K × K // deltaF F ab.1 ab.2 = i }

def differentialUniformityF {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : ℕ :=
  Finset.sup (Finset.univ.filter fun ab : K × K => ab.1 ≠ 0) (fun ab => deltaF F ab.1 ab.2)

def isAPNF {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : Prop :=
  differentialUniformityF F = 2

def claim_1 : Prop :=
  ∀ (p n : ℕ) (hp : p.Prime), Odd n → p % 2 = 1 → p ^ n % 4 = 3 → p ^ n = 7 →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = p ^ n →
        differentialUniformityF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2) = 2 ∧
        omegaF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2) 0 = 18 ∧
        omegaF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2) 1 = 12 ∧
        omegaF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2) 2 = 18 ∧
        omegaF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2) 7 = 1 ∧
        isAPNF (fun x : K => x ^ ((p ^ n + 3) / 2) + x ^ 2)

end Audit.A2443s2
