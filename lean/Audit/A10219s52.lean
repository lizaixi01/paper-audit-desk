import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s52

open scoped Classical

def signValue : Bool → ℝ
  | true => 1
  | false => -1

def orthonormalFamily (n r : ℕ) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ (k l : Fin r),
    (∑ i : Fin n, u k i * u l i) =
      if k = l then (1 : ℝ) else 0

def incoherentEntries (n r : ℕ) (muB : ℝ) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ (k : Fin r) (i : Fin n), |u k i| ^ 2 ≤ muB / (n : ℝ)

def signedEntry (n r : ℕ) (u v : Fin r → Fin n → ℝ)
    (eps : Fin r → Bool) (i j : Fin n) : ℝ :=
  ∑ k : Fin r, signValue (eps k) * u k i * v k j

noncomputable def entryMaxAbs (n : ℕ) (M : Fin n → Fin n → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ i j : Fin n, x = |M i j|}

noncomputable def signedEntryNorm (n r : ℕ) (u v : Fin r → Fin n → ℝ)
    (eps : Fin r → Bool) : ℝ :=
  entryMaxAbs n (fun (i : Fin n) (j : Fin n) =>
    signedEntry n r u v eps i j)

noncomputable def uniformSignProb (r : ℕ)
    (P : (Fin r → Bool) → Prop) : ℝ :=
  (∑ eps : (Fin r → Bool), if P eps then (1 : ℝ) else 0) / (2 : ℝ) ^ r

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < r → r ≤ n →
  ∀ (muB beta : ℝ), 0 < muB → 0 < beta →
  ∀ (u v : Fin r → Fin n → ℝ),
    orthonormalFamily n r u →
    orthonormalFamily n r v →
    incoherentEntries n r muB u →
    incoherentEntries n r muB v →
    uniformSignProb r (fun (eps : Fin r → Bool) =>
      muB * Real.sqrt (8 * beta * (r : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤
        signedEntryNorm n r u v eps) ≤
      ((2 : ℝ) * (n : ℝ) ^ (2 : ℕ)) * Real.rpow (n : ℝ) (-beta)

end Audit.A10219s52
