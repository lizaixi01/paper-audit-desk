import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8972

open Polynomial

abbrev ColoredPerm (n r : ℕ) := Equiv.Perm (Fin n) × (Fin n → Fin r)

def colVal {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (π ⟨i, h⟩ : ℕ) else n

def colColor {n r : ℕ} (c : Fin n → Fin r) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (c ⟨i, h⟩ : ℕ) else 0

def coloredDes {n r : ℕ} (w : ColoredPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    colColor w.2 i.castSucc > colColor w.2 i.succ ∨
    (colColor w.2 i.castSucc = colColor w.2 i.succ ∧
      colVal w.1 i.castSucc > colVal w.1 i.succ))).card

def coloredExc {n r : ℕ} (w : ColoredPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    (i : ℕ) < (w.1 i : ℕ) ∨ (w.1 i = i ∧ (w.2 i : ℕ) ≠ 0))).card

def isColoredDerangement {n r : ℕ} (w : ColoredPerm n r) : Prop :=
  ∀ i : Fin n, ¬ (w.1 i = i ∧ (w.2 i : ℕ) = 0)

def valueAt {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (π ⟨k, h⟩ : ℕ) else 0

def colorAt {n r : ℕ} (c : Fin n → Fin r) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (c ⟨k, h⟩ : ℕ) else 0

def isBad {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) : Prop :=
  let j : ℕ := (w.1.symm i : ℕ) + 1
  (∀ k : ℕ, j < k → k ≤ n → valueAt w.1 j < valueAt w.1 k) ∧
  (∀ k : ℕ, j - 1 < k → k ≤ n → valueAt w.1 (j - 1) < valueAt w.1 k) ∧
  colorAt w.2 j = colorAt w.2 (j - 1)

def lastColor {n r : ℕ} (c : Fin n → Fin r) : ℕ :=
  if h : n = 0 then 0 else (c ⟨n - 1, by omega⟩ : ℕ)

noncomputable def dPlus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 = 0 ∧ ∀ i, ¬ isBad w i),
    X ^ coloredDes w

noncomputable def dMinus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 ≠ 0 ∧ ∀ i, ¬ isBad w i),
    X ^ coloredDes w

noncomputable def AColored (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w : ColoredPerm n r, X ^ coloredDes w

noncomputable def ATildePlus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * dPlus k r

noncomputable def ATildeMinus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * dMinus k r

noncomputable def ATildeColored (n r : ℕ) : ℕ[X] :=
  ∑ m ∈ Finset.range (n + 1), C (n.choose m) * X ^ (n - m) * AColored m r

noncomputable def toRealPoly (p : ℕ[X]) : ℝ[X] := p.map (Nat.castRingHom ℝ)

noncomputable def rootsDesc (f : ℝ[X]) : List ℝ := (f.roots.sort (· ≤ ·)).reverse

def chainGe : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b ≤ a ∧ chainGe (b :: t)

def zipAlt : List ℝ → List ℝ → List ℝ
  | [], v => v
  | u, [] => u
  | u1 :: us, v1 :: vs => u1 :: v1 :: zipAlt us vs

noncomputable def interlaces (g f : ℝ[X]) : Prop :=
  (g = 0 ∧ f.Splits) ∨ (f = 0 ∧ g.Splits) ∨
    (g ≠ 0 ∧ f ≠ 0 ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
      ((rootsDesc g).length = (rootsDesc f).length ∨
        (rootsDesc g).length + 1 = (rootsDesc f).length) ∧
      chainGe (zipAlt (rootsDesc f) (rootsDesc g)))

def claim_1 : Prop :=
  ∀ n r, 1 ≤ n → 2 ≤ r →
    interlaces (toRealPoly (ATildePlus n r)) (toRealPoly (ATildeMinus n r)) ∧
    toRealPoly (ATildeColored n r) = toRealPoly (ATildePlus n r) + toRealPoly (ATildeMinus n r) ∧
    (toRealPoly (ATildeColored n r)).Splits

end Audit.A8972
