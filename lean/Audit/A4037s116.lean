import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s116

-- A pair (a,b) denotes a + bω in GF(4), with ω² = 1 + ω.
abbrev Symbol116 := ZMod 2 × ZMod 2
abbrev Word116 (n : ℕ) := Fin n → Symbol116
abbrev Binary116 (m : ℕ) := Fin m → ZMod 2

def plus116 (a b : Symbol116) : Symbol116 :=
  (a.1 + b.1, a.2 + b.2)

def omega116 (a : Symbol116) : Symbol116 :=
  (a.2, a.1 + a.2)

-- Linear combinations of the two rows of the length-five generator matrix.
def five116 (a b : Symbol116) (i : Fin 5) : Symbol116 :=
  match i.val with
  | 0 => b
  | 1 => a
  | 2 => plus116 a b
  | 3 => plus116 a (omega116 b)
  | _ => plus116 a (omega116 (omega116 b))

def auto116 {m : ℕ} (f : Binary116 m → Binary116 m) : Prop :=
  Function.Bijective f ∧
  (∀ u v : Binary116 m, f (fun i => u i + v i) = (fun i => f u i + f v i)) ∧
  (∀ u, f u = u → u = (fun _ => 0))

-- The simplex coordinates are all nonzero binary columns t.
-- The extra column t = 0 gives the appended zero before translation.
def block116 {m : ℕ} (f : Binary116 m → Binary116 m)
    (u : Binary116 m) (a : Symbol116) (t : Binary116 m) : Symbol116 :=
  plus116 ((∑ i : Fin m, u i * t i), (∑ i : Fin m, f u i * t i)) a

-- Modulo the constant words, a block is indexed uniquely by u.
-- The map on D is an additive bijection to these coset indices.
def iso116 {p m : ℕ} (D : Finset (Word116 p))
    (φ : Word116 p → Binary116 m) : Prop :=
  (∀ u, ∃! v, v ∈ D ∧ φ v = u) ∧
  (∀ v ∈ D, ∀ w ∈ D,
    φ (fun i => plus116 (v i) (w i)) = (fun j => φ v j + φ w j))

-- Coordinate bijections allow arbitrary orderings of the same columns.
def extended116 (m : ℕ) : (n : ℕ) → Finset (Word116 n) → Prop :=
  match m with
  | 0 => fun _ _ => False
  | 1 => fun _ _ => False
  | 2 => fun n C =>
      ∃ e : Fin n ≃ Fin 5, ∀ w : Word116 n, w ∈ C ↔
        ∃ a b : Symbol116, ∀ i, w i = five116 a b (e i)
  | 3 => fun n C =>
      ∃ (e : Fin n ≃ Binary116 3) (f : Binary116 3 → Binary116 3),
        auto116 f ∧ ∀ w : Word116 n, w ∈ C ↔
          ∃ (u : Binary116 3) (a : Symbol116), ∀ i, w i = block116 f u a (e i)
  | k + 4 => fun n C =>
      ∃ (p : ℕ) (D : Finset (Word116 p)) (e : Fin n ≃ (Fin p ⊕ Binary116 (k + 4)))
        (f : Binary116 (k + 4) → Binary116 (k + 4))
        (φ : Word116 p → Binary116 (k + 4)),
        extended116 (k + 2) p D ∧ auto116 f ∧ iso116 D φ ∧
        ∀ w : Word116 n, w ∈ C ↔ ∃ v ∈ D, ∃ a : Symbol116, ∀ i,
          w i = Sum.elim v (block116 f (φ v) a) (e i)

def weight116 {n : ℕ} (w : Word116 n) : ℕ :=
  (Finset.univ.filter fun i => w i ≠ (0, 0)).card

def length116 (m : ℕ) : ℕ :=
  if m % 2 = 0 then ∑ i ∈ Finset.range (m / 2 + 1), 2 ^ (2 * i)
  else ∑ i ∈ Finset.range ((m - 1) / 2), 2 ^ (2 * (i + 1) + 1)

-- Polynomial identity evaluated at every pair of natural numbers.
def claim_1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n := length116 m
    ∀ C : Finset (Word116 n), extended116 m n C →
      C.card = 2 ^ (m + 2) ∧ ∀ x y : ℕ,
        (∑ w ∈ C, x ^ (n - weight116 w) * y ^ weight116 w) =
          if m % 2 = 0 then
            x ^ n + (2 ^ (m + 2) - 1) * x ^ (n - 2 ^ m) * y ^ (2 ^ m)
          else
            x ^ n + (2 ^ (m + 2) - 2 ^ m) * x ^ (n - 2 ^ m + 2) * y ^ (2 ^ m - 2)
              + (2 ^ m - 1) * x ^ (n - 2 ^ m) * y ^ (2 ^ m)

end Audit.A4037s116
