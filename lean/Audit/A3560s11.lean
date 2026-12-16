import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s11

def lapZ {V : Type} [Fintype V] (m : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (m v w : ℤ) * (f v - f w)

def lapQ {V : Type} [Fintype V] (m : V → V → ℕ) (f : V → ℚ) : V → ℚ :=
  fun v => ∑ w, (m v w : ℚ) * (f v - f w)

def degDiv {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v, D v

def singleDiv {V : Type} [DecidableEq V] (q : V) : V → ℤ :=
  fun v => if v = q then 1 else 0

noncomputable def potQ {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (D : V → ℚ) : V → ℚ :=
  letI : Decidable (∃ f : V → ℚ, lapQ m f = D ∧ f q = 0) := Classical.propDecidable _
  if h : ∃ f : V → ℚ, lapQ m f = D ∧ f q = 0 then Classical.choose h else 0

def shiftedQ {V : Type} [Fintype V] [DecidableEq V] (D : V → ℤ) (q : V) : V → ℚ :=
  fun v => (D v : ℚ) - (degDiv D : ℚ) * ((singleDiv q v : ℤ) : ℚ)

noncomputable def pairQ {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (A : V → ℤ) (B : V → ℤ) : ℚ :=
  ∑ v, potQ m q (shiftedQ A q) v * shiftedQ B q v

noncomputable def bq {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (D : V → ℤ) : ℚ :=
  pairQ m q (fun _ => 1) D

def outdegA {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (A : Finset V) (v : V) : ℤ :=
  ∑ w, if w ∈ A then 0 else (m v w : ℤ)

def isReduced {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
  (∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, D v < outdegA m A v)

def linEquiv {V : Type} [Fintype V] (m : V → V → ℕ) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, lapZ m f = fun v => D₁ v - D₂ v

def memAbsQ {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (D E : V → ℤ) : Prop :=
  linEquiv m E D ∧ ∀ v, v ≠ q → 0 ≤ E v

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : V → V → ℕ),
    (∀ a b, m a b = m b a) →
    (∀ a, m a a = 0) →
    (∀ u v : V, Relation.ReflTransGen (fun a b => m a b ≠ 0) u v) →
    ∀ (q : V) (D : V → ℤ),
      isReduced m q D ↔
        memAbsQ m q D D ∧
        (∀ D' : V → ℤ, D' ≠ D → memAbsQ m q D D' → bq m q D < bq m q D')

end Audit.A3560s11
