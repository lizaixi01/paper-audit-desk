import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s9

noncomputable def eVec {N : ℕ} (B : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ B then 1 else 0

noncomputable def polyOfBases {N : ℕ} (Bases : Set (Finset (Fin N))) : Set (Fin N → ℝ) :=
  convexHull ℝ (eVec '' Bases)

open Classical in
noncomputable def indQ {N : ℕ} (P : Set (Fin N → ℝ)) (x : Fin N → ℝ) : ℚ :=
  if x ∈ P then 1 else 0

open Classical in
noncomputable def indZ {N : ℕ} (P : Set (Fin N → ℝ)) (x : Fin N → ℝ) : ℤ :=
  if x ∈ P then 1 else 0

def schubertBases {N k : ℕ} (S : Finset (Fin N)) : Set (Finset (Fin N)) :=
  {T | T.card = k ∧ ∀ p : Fin N, (S.filter (fun i => i ≤ p)).card ≤ (T.filter (fun i => i ≤ p)).card}

def catalanS (a b n : ℕ) : Finset (Fin (n * (a + b))) :=
  Finset.univ.filter (fun i => a ≤ i.val % (a + b))

def catalanBases (a b n : ℕ) : Set (Finset (Fin (n * (a + b)))) :=
  schubertBases (k := n * b) (catalanS a b n)

noncomputable def catalanPoly (a b n : ℕ) : Set (Fin (n * (a + b)) → ℝ) :=
  polyOfBases (catalanBases a b n)

def sortedParts {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  lam.parts.sort (· ≥ ·)

def zNat {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (lam.parts.count i) * (lam.parts.count i).factorial

def blockStart (a b : ℕ) (L : List ℕ) (i : ℕ) : ℕ :=
  (L.take i).sum * (a + b)

def uniformDirectSumBases (a b n : ℕ) (lam : Nat.Partition n) : Set (Finset (Fin (n * (a + b)))) :=
  let L := sortedParts lam
  {B | ∀ i : Fin L.length, (B.filter (fun idx : Fin (n * (a + b)) => blockStart a b L i.val ≤ idx.val ∧ idx.val < blockStart a b L i.val + (L.get i) * (a + b))).card = b * (L.get i)}

noncomputable def uniformDirectSumPoly (a b n : ℕ) (lam : Nat.Partition n) : Set (Fin (n * (a + b)) → ℝ) :=
  polyOfBases (uniformDirectSumBases a b n lam)

abbrev schubertIndex (a b n : ℕ) : Type :=
  {S : Finset (Fin (n * (a + b))) // S.card = n * b}

noncomputable def expands (a b n : ℕ) (Bases : Set (Finset (Fin (n * (a + b))))) (c : schubertIndex a b n → ℤ) : Prop :=
  ∀ x : Fin (n * (a + b)) → ℝ,
    indZ (polyOfBases Bases) x =
      ∑ S : schubertIndex a b n, c S * indZ (polyOfBases (schubertBases (k := n * b) S.val)) x

open Classical in
noncomputable def coeffVec (a b n : ℕ) (Bases : Set (Finset (Fin (n * (a + b))))) : schubertIndex a b n → ℝ :=
  fun S => if h : ∃! c : schubertIndex a b n → ℤ, expands a b n Bases c then ((Classical.choose h.exists S : ℤ) : ℝ) else 0

def isMatroidBases (a b n : ℕ) (Bases : Set (Finset (Fin (n * (a + b))))) : Prop :=
  Bases.Nonempty ∧
    (∀ B ∈ Bases, B.card = n * b) ∧
    ∀ B ∈ Bases, ∀ B' ∈ Bases, ∀ i ∈ B \ B', ∃ j ∈ B' \ B, insert j B ∈ Bases

noncomputable def omegaBar (a b n : ℕ) : Set (schubertIndex a b n → ℝ) :=
  convexHull ℝ {y | ∃ Bases : Set (Finset (Fin (n * (a + b)))), isMatroidBases a b n Bases ∧ y = coeffVec a b n Bases}

noncomputable def catalanPoint (a b n : ℕ) : schubertIndex a b n → ℝ :=
  coeffVec a b n (catalanBases a b n)

def claim_1 : Prop :=
  ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
    (∀ x : Fin (n * (a + b)) → ℝ,
      indQ (catalanPoly a b n) x =
        ∑ lam : Nat.Partition n, (1 / (zNat lam : ℚ)) * indQ (uniformDirectSumPoly a b n lam) x) ∧
    catalanPoint a b n ∈ interior (omegaBar a b n)

end Audit.A1640s9
