import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s10

noncomputable def AdjMat (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℂ := by
  classical
  exact fun u v => if G.Adj u v then 1 else 0

noncomputable def Umat (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (AdjMat V G) ^ k

def eVec (V : Type) [DecidableEq V] (u : V) : V → ℂ :=
  Pi.single u 1

def PSTAt (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V) (t : ℝ) : Prop :=
  ∃ lam : ℂ, Matrix.mulVec (Umat V G t) (eVec V u) = lam • eVec V v

def PST (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ u v τ, u ≠ v ∧ 0 ≤ τ ∧ PSTAt V G u v τ

def IsDistRegDiam2 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    (∀ u v : V, G.dist u v ≤ 2) ∧
    (∃ u v : V, G.dist u v = 2) ∧
    ∃ b c : ℕ → ℕ, ∀ u v : V, ∀ i : ℕ, G.dist u v = i →
      {w | G.Adj v w ∧ G.dist u w + 1 = i}.ncard = c i ∧
      {w | G.Adj v w ∧ G.dist u w = i + 1}.ncard = b i

def CompDisjK2 (m : ℕ) : SimpleGraph (Fin m × Bool) :=
  SimpleGraph.fromRel (fun x y => x.1 ≠ y.1)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsDistRegDiam2 V G →
    (PST V G ↔ ∃ m : ℕ, Even m ∧ Nonempty (SimpleGraph.Iso G (CompDisjK2 m))) ∧
    ((∃ m : ℕ, Even m ∧ Nonempty (SimpleGraph.Iso G (CompDisjK2 m))) →
      ∀ u : V, ∃ v : V, u ≠ v ∧ PSTAt V G u v (Real.pi / 2))

end Audit.A3528s10
