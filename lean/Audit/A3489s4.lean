import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s4

def spinVal (b : Bool) : ℤ := if b then 1 else -1

abbrev BinSeq (N : ℕ) : Type := Fin N → Bool

def spin (N : ℕ) (s : BinSeq N) (i : Fin N) : ℤ := spinVal (s i)

def Ck (N : ℕ) (s : BinSeq N) (k : ℕ) : ℤ :=
  ∑ i : Fin N, if h : i.1 + k < N then spin N s i * spin N s ⟨i.1 + k, h⟩ else 0

def energy (N : ℕ) (s : BinSeq N) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (Ck N s k) ^ 2

def completions (N m : ℕ) (t : BinSeq N) : Finset (BinSeq N) :=
  Finset.univ.filter (fun s : BinSeq N => ∀ i : Fin N, i.1 < m ∨ N - m ≤ i.1 → s i = t i)

def completions_nonempty (N m : ℕ) (t : BinSeq N) : (completions N m t).Nonempty :=
  ⟨t, by simp [completions]⟩

def energySet (N m : ℕ) (t : BinSeq N) : Finset ℤ :=
  (completions N m t).image (fun s : BinSeq N => energy N s)

def energySet_nonempty (N m : ℕ) (t : BinSeq N) : (energySet N m t).Nonempty :=
  (completions_nonempty N m t).image _

def Emin (N m : ℕ) (t : BinSeq N) : ℤ :=
  (energySet N m t).min' (energySet_nonempty N m t)

def absSet (N m : ℕ) (t : BinSeq N) (k : ℕ) : Finset ℤ :=
  (completions N m t).image (fun s : BinSeq N => |Ck N s k|)

def absSet_nonempty (N m : ℕ) (t : BinSeq N) (k : ℕ) : (absSet N m t k).Nonempty :=
  (completions_nonempty N m t).image _

def minAbsCk (N m : ℕ) (t : BinSeq N) (k : ℕ) : ℤ :=
  (absSet N m t k).min' (absSet_nonempty N m t k)

def sqSet (N m : ℕ) (t : BinSeq N) (k : ℕ) : Finset ℤ :=
  (completions N m t).image (fun s : BinSeq N => (Ck N s k) ^ 2)

def sqSet_nonempty (N m : ℕ) (t : BinSeq N) (k : ℕ) : (sqSet N m t k).Nonempty :=
  (completions_nonempty N m t).image _

def minSqCk (N m : ℕ) (t : BinSeq N) (k : ℕ) : ℤ :=
  (sqSet N m t k).min' (sqSet_nonempty N m t k)

def EminStar (N m : ℕ) (t : BinSeq N) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (minAbsCk N m t k) ^ 2

def claim_1 : Prop :=
  ∀ (N m : ℕ) (t : BinSeq N), 2 * m ≤ N →
    Emin N m t =
      (energySet N m t).min' (energySet_nonempty N m t) ∧
    EminStar N m t = ∑ k ∈ Finset.Icc 1 (N - 1), minSqCk N m t k ∧
    (∑ k ∈ Finset.Icc 1 (N - 1), minSqCk N m t k) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (minAbsCk N m t k) ^ 2 ∧
    EminStar N m t ≤ Emin N m t

end Audit.A3489s4
