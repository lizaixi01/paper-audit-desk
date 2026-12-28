import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s10

def octSign (j : ℕ) (x : Fin j → Fin 2) : ℤ :=
  (-1 : ℤ) ^ ((Finset.univ : Finset (Fin j)).sum (fun i => (x i).val))

def octEdge (n j : ℕ) (φ : Fin j × Fin 2 → Fin n) (x : Fin j → Fin 2) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin j)).image (fun i => φ (i, x i))

def octVec (n j : ℕ) (φ : Fin j × Fin 2 → Fin n) :
    Finset (Fin n) → ℤ :=
  fun s =>
    (Finset.univ : Finset (Fin j → Fin 2)).sum
      (fun x => if s = octEdge n j φ x then octSign j x else (0 : ℤ))

def octSet (n j : ℕ) : Set (Finset (Fin n) → ℤ) :=
  {v | ∃ φ : Fin j × Fin 2 → Fin n,
      Function.Injective φ ∧ v = octVec n j φ}

def cycAdd (n : ℕ) (x : Fin n) (k : ℕ) : Fin n :=
  if h : n = 0 then x
  else ⟨(x.val + k) % n, Nat.mod_lt (x.val + k) (Nat.pos_of_ne_zero h)⟩

def thinMap (n j : ℕ) (f : Fin j → Fin n) (α : Fin j → Fin (2 * j))
    (p : Fin j × Fin 2) : Fin n :=
  if p.2.val = 0 then f p.1
  else cycAdd n (f p.1) ((α p.1).val + 1)

def thinOctSet (n j : ℕ) : Set (Finset (Fin n) → ℤ) :=
  {v | ∃ (f : Fin j → Fin n) (α : Fin j → Fin (2 * j)),
      Function.Injective (thinMap n j f α) ∧
        v = octVec n j (thinMap n j f α)}

def claim_1 : Prop :=
  ∀ (n j : ℕ), 0 < j →
    Submodule.span ℤ (thinOctSet n j) =
      Submodule.span ℤ (octSet n j)

end Audit.A3551s10
