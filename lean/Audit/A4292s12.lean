import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s12

open Finset Filter
open scoped Classical Topology

abbrev Draw (n d : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)

noncomputable def occurrence {n d : ℕ} (g : Draw n d) (u v : Fin n) : ℝ :=
  ∑ j, if g j u = v then (1:ℝ) else 0

noncomputable def mat {n d : ℕ} (g : Draw n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => occurrence g u v + occurrence g v u

theorem symmetricDraw {n d : ℕ} (g : Draw n d) : (mat g).IsHermitian := by
  ext i j
  simp [mat,add_comm]

noncomputable def eig {n d : ℕ} (g : Draw n d) (i : Fin n) : ℝ :=
  (symmetricDraw g).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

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
    (∀ i ≤ r, ∃ p, leading d (gCoeff a i) p) →
    ∃ c : ℝ, ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
      let b := 2 * Real.sqrt ((d:ℝ)-1)
      let h := ((r:ℝ)+1) * Real.log n / Real.log ((d:ℝ) / b)
      let ρ := b * ((d:ℝ)/b)^(1/((r:ℝ)+1)) *
        (1 + c * Real.log (Real.log n) / Real.log n)
      (k:ℝ) ≤ h →
        (∑ g : Draw n d, ∑ i : Fin n, if i.val = 0 then 0 else (eig g i)^k) /
          (Fintype.card (Draw n d):ℝ) ≤ ρ^k

end Audit.A4292s12
