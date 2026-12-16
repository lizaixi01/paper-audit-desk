import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s7

def betheTreeOrder (d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, d ^ i

def levelStart (d i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, d ^ j

def levelOfIndex (d k v : ℕ) : ℕ :=
  (Finset.filter (fun l => levelStart d (l + 1) ≤ v) (Finset.range k)).card

def parentBase (d k p : ℕ) : ℕ :=
  levelStart d (levelOfIndex d k p + 1) +
    (p - levelStart d (levelOfIndex d k p)) * d

def parentChildBool (d k p c : ℕ) : Bool :=
  (levelOfIndex d k c == levelOfIndex d k p + 1) &&
  decide (c - parentBase d k p < d) &&
  (c == parentBase d k p + (c - parentBase d k p))

def betheAdjacency (d k : ℕ) :
    Matrix (Fin (betheTreeOrder d k)) (Fin (betheTreeOrder d k)) ℝ :=
  fun i j =>
    if i = j then 0
    else if parentChildBool d k i.val j.val || parentChildBool d k j.val i.val then 1
    else 0

def betheDegree (d k v : ℕ) : ℕ :=
  let lv := levelOfIndex d k v
  if lv = 0 then d
  else if lv + 1 = k then 1
  else d + 1

noncomputable def Aα (α : ℝ) (d k : ℕ) :
    Matrix (Fin (betheTreeOrder d k)) (Fin (betheTreeOrder d k)) ℝ :=
  fun i j =>
    if i = j then α * (betheDegree d k i.val : ℝ)
    else (1 - α) * betheAdjacency d k i j

def β (α : ℝ) : ℝ :=
  1 - α

noncomputable def TMatrix (α : ℝ) (d k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 0 then α
      else if i.val + 1 = k then α * (d : ℝ)
      else α * ((d : ℝ) + 1)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
      β α * Real.sqrt (d : ℝ)
    else 0

noncomputable def TLeading (α : ℝ) (d k j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  fun i i' =>
    if i = i' then
      if i.val = 0 then α
      else if i.val + 1 = k then α * (d : ℝ)
      else α * ((d : ℝ) + 1)
    else if i.val + 1 = i'.val ∨ i'.val + 1 = i.val then
      β α * Real.sqrt (d : ℝ)
    else 0

def betheMultiplicity (d k j : ℕ) : ℕ :=
  if j < k then d ^ (k - j - 1) * (d - 1) else 1

noncomputable def eigenContribution (α : ℝ) (d k j : ℕ) (x : ℝ) : ℕ :=
  if (TLeading α d k j).charpoly.IsRoot x then
    betheMultiplicity d k j *
      (TLeading α d k j).charpoly.rootMultiplicity x
  else 0

def claim_1 : Prop :=
  ∀ (α : ℝ) (d k : ℕ),
    α ∈ Set.Ico 0 1 →
    let A := Aα α d k
    let Tk := TMatrix α d k
    (A.charpoly =
      ∏ j ∈ Finset.Icc 1 k,
        (TLeading α d k j).charpoly ^
          betheMultiplicity d k j) ∧
    (∀ x : ℝ,
      A.charpoly.rootMultiplicity x =
        ∑ j ∈ Finset.Icc 1 k,
          eigenContribution α d k j x) ∧
    (∃ x : ℝ,
      Tk.charpoly.IsRoot x ∧
      A.charpoly.IsRoot x ∧
      (∀ y : ℝ, A.charpoly.IsRoot y → y ≤ x) ∧
      (∀ y : ℝ, Tk.charpoly.IsRoot y → y ≤ x))

end Audit.A2192s7
