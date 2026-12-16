import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s42

open Finset Filter
open scoped Classical Topology

abbrev Letter (d : ℕ) := Fin (d/2) × Bool
abbrev WordD (d k : ℕ) := Fin k → Letter d
abbrev MP (d : ℕ) := MvPolynomial (Option (Fin (d/2))) ℝ

variable {d k : ℕ}

def accepted (h : 0 < k) (σ τ : Letter d) (w : WordD d k) : Prop :=
  w ⟨0,h⟩ = σ ∧ w ⟨k-1,by omega⟩ = τ ∧
    ∀ i j : Fin k, i.val+1 = j.val → w j ≠ ((w i).1, !(w i).2)

noncomputable def weight (p : MP d) (w : WordD d k) : ℝ :=
  MvPolynomial.eval (fun x => match x with
    | none => (k:ℝ)
    | some j => ((univ.filter fun i => (w i).1 = j).card : ℝ)) p

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ (p : MP d) (σ τ : Letter d),
    ∃ P R S : Polynomial ℝ, P.natDegree ≤ p.totalDegree ∧ R.natDegree ≤ p.totalDegree ∧
    S.natDegree ≤ p.totalDegree ∧ ∀ k : ℕ, ∀ hk : 0 < k,
      (∑ w : WordD d k with accepted hk σ τ w, weight p w) =
        ((d:ℝ)-1)^k * P.eval (k:ℝ) + (-1:ℝ)^k * R.eval (k:ℝ) + S.eval (k:ℝ)

end Audit.A4292s42
