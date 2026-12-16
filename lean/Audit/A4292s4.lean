import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s4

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

def secondHigh {n : ℕ} (A : AM n) (d : ℕ) : Prop :=
  ∃ (h : A.IsHermitian) (i : Fin (Fintype.card (Fin n))), i.val = 1 ∧
    2*Real.sqrt ((d:ℝ)-1) < h.eigenvalues₀ i

def sizeOK (j : Fin 4) (n : ℕ) : Prop :=
  2 ≤ n ∧ (j.val = 2 → Even n) ∧ (j.val = 3 → Odd n)

def bothClaims (d : ℕ) (ε : ℝ) (j : Fin 4) (t s : ℕ) : Prop :=
  ∃ c c' : ℝ, 0 < c' ∧ ∀ n : ℕ, sizeOK j n →
    1-c/(n:ℝ)^t ≤ modelMass d j n (fun A => goodAt A d ε) ∧
    c'/(n:ℝ)^s ≤ modelMass d j n (fun A => secondHigh A d)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, 0 < d →
    let a := Real.sqrt ((d:ℝ)-1)
    bothClaims d ε 2 (⌈a⌉₊-1) ⌊a⌋₊ ∧
    bothClaims d ε 3 (⌈(a+1)/2⌉₊-1) ⌊(a+1)/2⌋₊

end Audit.A4292s4
