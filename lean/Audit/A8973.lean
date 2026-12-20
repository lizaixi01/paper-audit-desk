import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8973

open Polynomial

abbrev ColoredPerm (n r : ℕ) := Equiv.Perm (Fin n) × (Fin n → Fin r)

def colVal {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (π ⟨i, h⟩ : ℕ) + 1 else n + 1

def colColor {n r : ℕ} (c : Fin n → Fin r) (i : Fin (n + 1)) : ℕ :=
  if h : (i : ℕ) < n then (c ⟨i, h⟩ : ℕ) else 0

def coloredDes {n r : ℕ} (w : ColoredPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    colColor w.2 i.castSucc > colColor w.2 i.succ ∨
    (colColor w.2 i.castSucc = colColor w.2 i.succ ∧
      colVal w.1 i.castSucc > colVal w.1 i.succ))).card

def lastColor {n r : ℕ} (c : Fin n → Fin r) : ℕ :=
  if h : n = 0 then 0 else (c ⟨n - 1, by omega⟩ : ℕ)

def valueAt {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (π ⟨k, h⟩ : ℕ) + 1 else 0

def colorAt {n r : ℕ} (c : Fin n → Fin r) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < n then (c ⟨k, h⟩ : ℕ) else 0

def isBad {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) : Prop :=
  let j : ℕ := (w.1.symm i : ℕ) + 1
  (∀ k : ℕ, j < k → k ≤ n → valueAt w.1 j < valueAt w.1 k) ∧
  (∀ k : ℕ, j - 1 < k → k ≤ n → valueAt w.1 (j - 1) < valueAt w.1 k) ∧
  colorAt w.2 j = colorAt w.2 (j - 1)

noncomputable def badCount {n r : ℕ} (w : ColoredPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => isBad w i)).card

noncomputable def dPlus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 = 0 ∧ ∀ i, ¬ isBad w i),
    X ^ coloredDes w

noncomputable def dMinus (n r : ℕ) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 ≠ 0 ∧ ∀ i, ¬ isBad w i),
    X ^ coloredDes w

noncomputable def ATildePlus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * dPlus k r

noncomputable def ATildeMinus (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X) ^ (n - k) * dMinus k r

def claim_1 : Prop :=
  ∀ n r, 1 ≤ n → 1 ≤ r →
    ATildePlus n r =
      ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 = 0),
        (1 + X) ^ badCount w * X ^ coloredDes w ∧
    ATildeMinus n r =
      ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => lastColor w.2 ≠ 0),
        (1 + X) ^ badCount w * X ^ coloredDes w

end Audit.A8973
