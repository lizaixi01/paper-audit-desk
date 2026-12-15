import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s10

structure PaperGraph (V : Type) [Fintype V] [DecidableEq V] where
  simple : SimpleGraph V
  connected : simple.Connected
  mult : V → V → ℕ
  mult_pos_iff : ∀ v w, 0 < mult v w ↔ simple.Adj v w
  mult_symm : ∀ v w, mult v w = mult w v
  mult_loop : ∀ v, mult v v = 0

def graphDegree {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V) (v : V) : ℕ :=
  ∑ w, G.mult v w

def graphOutdeg {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V)
    (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, G.mult v w

def graphLaplacian {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V)
    (f : V → ℤ) (v : V) : ℤ :=
  ∑ w, (G.mult v w : ℤ) * (f v - f w)

def Divisor (V : Type) : Type := V → ℤ

def divisorDegree {V : Type} [Fintype V] (D : Divisor V) : ℤ := ∑ v, D v

def LinearlyEquivalent {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V)
    (D E : Divisor V) : Prop :=
  ∃ f : V → ℤ, E = fun v => D v + graphLaplacian G f v

def EffectiveOutside {V : Type} (q : V) (D : Divisor V) : Prop :=
  ∀ v, v ≠ q → 0 ≤ D v

def QReduced {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V)
    (q : V) (D : Divisor V) : Prop :=
  EffectiveOutside q D ∧
    ∀ A : Finset V, A.Nonempty → q ∉ A →
      ∃ v ∈ A, D v < (graphOutdeg G A v : ℤ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : PaperGraph V)
    (q : V) (D : Divisor V),
    ∃! D' : Divisor V, QReduced G q D' ∧ LinearlyEquivalent G D D'

end Audit.A3560s10
