import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s3

open Finset Filter
open scoped Classical Topology

abbrev AM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def regularAt {n : ℕ} (A : AM n) (d : ℕ) : Prop :=
  A.IsHermitian ∧ (∀ x y, ∃ k : ℕ, A x y = k) ∧ (∀ x, ∑ y, A x y = d)

def goodAt {n : ℕ} (A : AM n) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ h : A.IsHermitian, ∀ i : Fin (Fintype.card (Fin n)), i.val ≠ 0 →
    |h.eigenvalues₀ i| ≤ 2*Real.sqrt ((d:ℝ)-1)+ε

abbrev Trial (n d : ℕ) (j : Fin 4) :=
  Fin (if j.val < 2 then d/2 else d) → Equiv.Perm (Fin n)

def admissible {n d : ℕ} {j : Fin 4} (t : Trial n d j) : Prop :=
  ∀ i, (j.val = 1 → (t i).IsCycle ∧ ∀ x, t i x ≠ x) ∧
    (2 ≤ j.val → Function.Involutive (t i) ∧
      (univ.filter (fun x => t i x = x)).card = j.val-2)

noncomputable def adjacency {n d : ℕ} {j : Fin 4} (t : Trial n d j) : AM n :=
  Matrix.of fun x y => ∑ i, ((if t i x = y then 1 else 0) +
    if j.val < 2 ∧ t i y = x then 1 else 0 : ℝ)

noncomputable def modelMass (d : ℕ) (j : Fin 4) (n : ℕ) (P : AM n → Prop) : ℝ :=
  let W := (univ : Finset (Trial n d j)).filter (fun t => admissible (d:=d) (j:=j) t)
  ((W.filter (fun t => P (adjacency (d:=d) (j:=j) t))).card : ℝ) / W.card

noncomputable def mass {n : ℕ} (p : PMF (AM n)) (P : AM n → Prop) : ℝ :=
  (∑' A, if P A then p A else 0).toReal

def valid (d : ℕ) (j : Fin 4) (S : Set ℕ) : Prop :=
  (j.val < 2 → Even d) ∧ (j.val = 2 → ∀ n ∈ S, Even n) ∧ (j.val = 3 → ∀ n ∈ S, Odd n)

def dominates (d : ℕ) (S : Set ℕ) (j : Fin 4) (μ : ∀ n, PMF (AM n)) : Prop :=
  ∀ P : ∀ n, AM n → Prop,
    Tendsto (fun n => modelMass d j n (P n)) (atTop ⊓ 𝓟 S) (𝓝 0) →
    Tendsto (fun n => mass (μ n) (P n)) (atTop ⊓ 𝓟 S) (𝓝 0)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, 2 ≤ d → ∀ (S : Set ℕ) (μ : ∀ n, PMF (AM n)),
    (∀ n ∈ S, ∀ A ∈ (μ n).support, regularAt A d) →
    (∃ j : Fin 4, valid d j S ∧ dominates d S j μ) →
    Tendsto (fun n => mass (μ n) (fun A => goodAt A d ε)) (atTop ⊓ 𝓟 S) (𝓝 1)

end Audit.A4292s3
