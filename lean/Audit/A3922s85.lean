import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s85

open Polynomial

noncomputable def wordDist {Fq : Type} [Field Fq] (D : Set Fq) (u w : Fq → Fq) : ℕ :=
  Set.ncard {x : Fq | x ∈ D ∧ u x ≠ w x}

noncomputable def minDist {Fq : Type} [Field Fq] (D : Set Fq) (u : Fq → Fq) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ v : Polynomial Fq, v.natDegree < k ∧
    wordDist D u (fun x => Polynomial.eval x v) = d}

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq],
    let q := Fintype.card Fq
    ∀ (D : Set Fq),
      let n := D.ncard
      n > 0 → q ≥ n → n ≥ q - 1 → q > 5 →
      ∀ (u : Fq → Fq) (P : Polynomial Fq),
        P.natDegree < n → (∀ x ∈ D, Polynomial.eval x P = u x) →
        ∀ k : ℕ, P.natDegree = k + 1 → 2 < k → k < q - 3 →
          minDist D u k ≠ n - k

end Audit.A3922s85
