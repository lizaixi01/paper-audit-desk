import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s11

def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

def indicatorFromSeq : List ℕ → Bool → List Bool
  | [], _ => []
  | r :: rs, b => List.replicate r b ++ indicatorFromSeq rs (!b)

def listGetBool : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => listGetBool bs k

def setFromSeq (r : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 (listSum r)).filter (fun j => listGetBool (indicatorFromSeq r false) (j - 1) = true)

def strictlyInc : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ strictlyInc (y :: xs)

def listLe : List ℕ → List ℕ → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ listLe xs ys
  | _, _ => False

def schubertLe (T S : Finset ℕ) : Prop :=
  ∃ lT lS : List ℕ,
    strictlyInc lT ∧ (∀ x, x ∈ lT ↔ x ∈ T) ∧
    strictlyInc lS ∧ (∀ x, x ∈ lS ↔ x ∈ S) ∧
    listLe lT lS

def schubertBases (n : ℕ) (S : Finset ℕ) : Set (Finset ℕ) :=
  {T : Finset ℕ | T ⊆ Finset.Icc 1 n ∧ schubertLe T S}

def panhandleBases (k s n : ℕ) : Set (Finset ℕ) :=
  schubertBases n (setFromSeq [s + 1 - k, k - 1, n - s - 1, 1])

def uniformBases (k n : ℕ) : Set (Finset ℕ) :=
  {B : Finset ℕ | B ⊆ Finset.Icc 1 n ∧ B.card = k}

noncomputable def basisVec (n : ℕ) (B : Finset ℕ) : Fin n → ℝ :=
  fun j => if j.val + 1 ∈ B then 1 else 0

noncomputable def matroidPolytope (n : ℕ) (bases : Set (Finset ℕ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (basisVec n '' bases)

def dilate (n : ℕ) (t : ℕ) (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun x : Fin n → ℝ => (t : ℝ) • x) '' P

def intLattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℝ)}

noncomputable def ehrhartCount (n : ℕ) (P : Set (Fin n → ℝ)) (t : ℕ) : ℕ :=
  (dilate n t P ∩ intLattice n).ncard

noncomputable def ehrhartSeq (r : List ℕ) (t : ℕ) : ℕ :=
  ehrhartCount (listSum r) (matroidPolytope (listSum r) (schubertBases (listSum r) (setFromSeq r))) t

noncomputable def ehrhartPan (k s n t : ℕ) : ℕ :=
  ehrhartCount n (matroidPolytope n (panhandleBases k s n)) t

noncomputable def ehrhartUniform (k n t : ℕ) : ℕ :=
  ehrhartCount n (matroidPolytope n (uniformBases k n)) t

def claim_1 : Prop :=
  ∀ (a b t : ℕ), 0 < a → 0 < b → 0 < t →
    (ehrhartPan (b + 1) (a + b) (a + b + 2) t : ℝ) = (ehrhartSeq [1, 1, a, b] t : ℝ) ∧
    (ehrhartSeq [1, 1, a, b] t : ℝ) =
      (((a : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1) * (t : ℝ) + 1) *
        (ehrhartUniform b (a + b + 1) t : ℝ)

end Audit.A1640s11
