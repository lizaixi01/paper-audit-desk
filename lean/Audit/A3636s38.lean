import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s38

open Matrix
open scoped BigOperators Classical
abbrev SignedMatrix (V : Type) := Matrix V V ℝ

def signedEntry (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def signedAdj {V : Type} (A : SignedMatrix V) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ ∀ i j, signedEntry (A i j)
def incidence {V E : Type} [Fintype V] [Fintype E]
    (A : SignedMatrix V) (H : Matrix V E ℝ) : Prop :=
  signedAdj A ∧ (∀ i e, signedEntry (H i e)) ∧ (∀ e, ∑ i, |H i e| = 2) ∧
    ∀ i j, i ≠ j →
      (∑ e, |H i e| * |H j e|) = |A i j| ∧
      ∀ e, H i e ≠ 0 → H j e ≠ 0 → H i e * H j e = -A i j

noncomputable def signedLine {V E : Type} [Fintype V] [DecidableEq E]
    (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e = f then 0 else -(∑ i, H i e * H i f)
noncomputable def degree {V : Type} [Fintype V] (A : SignedMatrix V) (v : V) : ℝ :=
  ∑ w, |A v w|

noncomputable def complete (n : ℕ) : SignedMatrix (Fin n) :=
  Matrix.of fun i j => if i = j then 0 else 1
noncomputable def spectrum {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : Multiset ℝ := A.charpoly.roots
noncomputable def laplacian {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : SignedMatrix V := Matrix.diagonal (degree A) - A
noncomputable def energy {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : ℝ := ((spectrum A).map fun t => |t|).sum
noncomputable def lapEnergy {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : ℝ :=
  ((spectrum (laplacian A)).map fun t =>
    |t - (∑ w, degree A w) / (Fintype.card V : ℝ)|).sum


noncomputable def unsignedLine {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e=f then 0 else ∑ i, |H i e| * |H i f|

noncomputable def absoluteIncidence {V E : Type} (H : Matrix V E ℝ) : Matrix V E ℝ :=
  H.map (fun x => |x|)

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 0 < k → (∀ i, degree (complete n) i = (k:ℝ)) →
    spectrum (complete n) = Multiset.replicate (n-1) 0 + {((n:ℝ)-1)} ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin n) E ℝ), incidence (-complete n) H →
      let U := unsignedLine H
      let G := -U
      let m := Nat.choose (n-1) 2 - 1
      let x : ℝ := n
      let en := (x-1)*(2*x-5) + 2*(x-3)
      signedLine (absoluteIncidence H) = G ∧
      spectrum G = {-2*(x-2)} + Multiset.replicate (n-1) (-(x-3)) + Multiset.replicate m 2 ∧
      spectrum (laplacian G) = {4*x-8} + Multiset.replicate (n-1) (3*x-7) + Multiset.replicate m (2*x-6) ∧
      laplacian G = Matrix.diagonal (degree U) + U ∧
      energy G = en ∧ lapEnergy G = en ∧
      spectrum U = (spectrum G).map Neg.neg ∧
      spectrum U = {2*(x-2)} + Multiset.replicate (n-1) (x-3) + Multiset.replicate m (-2) ∧
      spectrum (laplacian U) = {2} + Multiset.replicate (n-1) (x+1) + Multiset.replicate m (2*x) ∧
      energy U = energy G ∧ lapEnergy U = energy G ∧ lapEnergy G = energy G

end Audit.A3636s38
