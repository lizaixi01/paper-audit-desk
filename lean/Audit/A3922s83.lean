import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s83

variable (p : ℕ) [Fact (Nat.Prime p)]

def evalPts (p : ℕ) (i : Fin (p - 1)) : ZMod p := ((i.val + 1 : ℕ) : ZMod p)

noncomputable def interpP (p : ℕ) [Fact (Nat.Prime p)]
    (u : Fin (p - 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin (p - 1),
    Polynomial.C (u i) *
      ((∏ j : Fin (p - 1),
          if j = i then 1 else (Polynomial.X - Polynomial.C (evalPts p j))) /
       Polynomial.C (∏ j : Fin (p - 1),
          if j = i then 1 else (evalPts p i - evalPts p j)))

noncomputable def degU (p : ℕ) [Fact (Nat.Prime p)]
    (u : Fin (p - 1) → ZMod p) : ℕ := (interpP p u).natDegree

def distW {n : ℕ} {F : Type*} (u v : Fin n → F) [DecidableEq F] : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

noncomputable def codewords (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    Finset (Fin (p - 1) → ZMod p) :=
  Finset.univ.image fun c : Fin k → ZMod p =>
    fun i : Fin (p - 1) =>
      (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).eval (evalPts p i)

noncomputable def dCode (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ)
    (u : Fin (p - 1) → ZMod p) : ℕ∞ :=
  (codewords p k).inf (fun v => (distW u v : ℕ∞))

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 →
    ∀ u : Fin (p - 1) → ZMod p,
      dCode p k u = ((p - 1 - k : ℕ) : ℕ∞) ↔ degU p u = k

end Audit.A3922s83
