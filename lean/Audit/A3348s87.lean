import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s87

noncomputable def interpolatingPolynomial {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (u : Fin n → F) : Polynomial F :=
  ∑ i : Fin n,
    Polynomial.C (u i) *
      ∏ j : Fin n,
        if j = i then 1
        else (Polynomial.X - Polynomial.C (x j)) /
          Polynomial.C (x i - x j)

noncomputable def associatedDegree {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (u : Fin n → F) : ℕ :=
  (interpolatingPolynomial x hx u).natDegree

noncomputable def evaluationDistance {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (u : Fin n → F) (k : ℕ) : ℕ :=
  sInf {r : ℕ |
    ∃ v : Polynomial F,
      v.natDegree < k ∧
      r = (Finset.univ.filter (fun i : Fin n =>
        v.eval (x i) ≠ u i)).card}

def isDeepHole {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (u : Fin n → F) (k : ℕ) : Prop :=
  evaluationDistance x hx u k = n - k

def claim_1 : Prop :=
  ∀ c : ℕ,
    ∃ Q : ℕ,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Q ≤ Fintype.card F →
        c < Fintype.card F →
        ∀ (x : Fin (Fintype.card F - c) → F),
          ∀ hx : Function.Injective x,
            ∀ (u : Fin (Fintype.card F - c) → F),
              ∀ k : ℕ,
                2 < k →
                k < Fintype.card F - 3 →
                associatedDegree x hx u = k + 1 →
                ¬ isDeepHole x hx u k

end Audit.A3348s87
