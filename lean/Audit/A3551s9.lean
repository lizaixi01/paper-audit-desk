import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s9

abbrev PaperSubsets (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = k}

def PaperOctSign (j : ℕ) (x : Fin j → Bool) : ℤ :=
  (-1 : ℤ) ^ (((Finset.univ : Finset (Fin j)).filter (fun i => x i = true)).card)

def PaperOctEdge (n j : ℕ) (φ : Fin j × Bool → Fin n)
    (x : Fin j → Bool) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin j)).image (fun i => φ (i, x i))

def PaperOctVertexSet (n j : ℕ) (φ : Fin j × Bool → Fin n) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin j × Bool)).image (fun p => φ p)

def PaperOctVector (n j : ℕ) (φ : Fin j × Bool → Fin n) :
    PaperSubsets n j → ℤ :=
  fun e =>
    (Finset.univ : Finset (Fin j → Bool)).sum (fun x =>
      if PaperOctEdge n j φ x = e.val then PaperOctSign j x else (0 : ℤ))

def PaperStarVector (n j q : ℕ) (φ : Fin j × Bool → Fin n)
    (Y : Finset (Fin n)) : PaperSubsets n q → ℤ :=
  fun S =>
    (Finset.univ : Finset (Fin j → Bool)).sum (fun x =>
      if PaperOctEdge n j φ x ∪ Y = S.val then PaperOctSign j x else (0 : ℤ))

def PaperShadow (n j q : ℕ) (Φ : PaperSubsets n q → ℤ) :
    PaperSubsets n j → ℤ :=
  fun f =>
    (Finset.univ : Finset (PaperSubsets n q)).sum (fun S =>
      if f.val ⊆ S.val then Φ S else (0 : ℤ))

def claim_1 : Prop :=
  ∀ (n q r j : ℕ),
    1 ≤ r → r < q → 1 ≤ j → j ≤ q →
    ∀ (φ : Fin j × Bool → Fin n),
      Function.Injective φ →
      ∀ (Y : Finset (Fin n)),
        Y.card = q - j →
        (∀ v : Fin n, v ∈ Y → v ∉ PaperOctVertexSet n j φ) →
        PaperShadow n j q (PaperStarVector n j q φ Y) = PaperOctVector n j φ

end Audit.A3551s9
