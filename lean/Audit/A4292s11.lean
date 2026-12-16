import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s11

open Finset Filter
open scoped Classical Topology

abbrev Draw (n d : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)

noncomputable def proportion {n d : ℕ} (D : Finset (Draw n d)) (P : Draw n d → Prop) : ℝ :=
  ((D.filter P).card : ℝ) / D.card

abbrev Letter (d : ℕ) := Fin (d/2) × Bool
abbrev WordD (d k : ℕ) := Fin k → Letter d

noncomputable def reducedWords (d k : ℕ) : Finset (WordD d k) :=
  univ.filter fun w => ∀ i j : Fin k, i.val+1 = j.val →
    w j ≠ ((w i).1, !(w i).2)

def runW {d n k : ℕ} (g : Draw n d) (w : WordD d k) (v : Fin n) :=
  (List.ofFn w).foldl (fun x a => if a.2 then g a.1 x else (g a.1).symm x) v

noncomputable def fixChance {d k : ℕ} (w : WordD d k) (n : ℕ) (v : Fin n) :=
  proportion (univ : Finset (Draw n d)) (fun g => runW g w v = v)

abbrev Coefs (d : ℕ) := (k : ℕ) → WordD d k → ℕ → ℝ

def expansion {d : ℕ} (a : Coefs d) : Prop :=
  ∀ k (w : WordD d k), ∀ᶠ n : ℕ in atTop, ∀ v : Fin n,
    HasSum (fun i => a k w i / (n:ℝ)^i) (fixChance w n v)

noncomputable def gCoeff {d : ℕ} (a : Coefs d) (i k : ℕ) :=
  ∑ w ∈ reducedWords d k, a k w (i+1)

def leading (d : ℕ) (f : ℕ → ℝ) (p : Polynomial ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    |f k - ((d:ℝ)-1)^k * p.eval (k:ℝ)| ≤ c * (k:ℝ)^c * ((d:ℝ)-1)^((k:ℝ)/2)

def claim_1 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → Even d → r ≤ d → ∀ a : Coefs d, expansion a →
    ∀ p : ℕ → Polynomial ℝ, (∀ i ≤ r, leading d (gCoeff a i) (p i)) →
    ∀ k : ℕ, 1 ≤ k →
      ((d:ℝ)-1)^k * (p 0).eval (k:ℝ) = d * ((d:ℝ)-1)^(k-1) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ r → ((d:ℝ)-1)^k * (p i).eval (k:ℝ) = 0

end Audit.A4292s11
