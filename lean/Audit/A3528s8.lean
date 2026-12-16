import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s8

noncomputable def adjMatC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℂ :=
  Matrix.of fun a b => if G.Adj a b then 1 else 0

noncomputable def Umat {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (adjMatC G) ^ k

noncomputable def neighCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (j : ℕ) : ℕ :=
  ((G.neighborFinset v).filter (fun w => G.dist u w = j)).card

def IsCover {V : Type} [Fintype V] [DecidableEq V] (n c : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  (∀ v : V, (G.neighborFinset v).card = n - 1) ∧
  (∀ u v : V, G.dist u v ≤ 3) ∧
  (∃ u v : V, G.dist u v = 3) ∧
  (∀ u v : V, G.dist u v = 1 → neighCount G u v 0 = 1 ∧ neighCount G u v 2 = c) ∧
  (∀ u v : V, G.dist u v = 2 → neighCount G u v 1 = c ∧ neighCount G u v 3 = 1) ∧
  (∀ u v : V, G.dist u v = 3 → neighCount G u v 2 = n - 1)

def PSTAt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Prop :=
  ∃ u v : V, u ≠ v ∧ ∃ lam : ℂ,
    (Umat G t).mulVec (Pi.single u (1 : ℂ)) = lam • Pi.single v (1 : ℂ)

def claim_1 : Prop :=
  ∀ (n c : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (X2 : SimpleGraph V) [DecidableRel X2.Adj],
    IsCover n c X → IsCover n (n - 2 - c) X2 → c + 2 ≤ n →
    ((n : ℤ) - 2 * (c : ℤ) - 2 ∉ ({0, -2, 2} : Set ℤ)) →
    (((n : ℤ) - 2 * (c : ℤ) - 2) % 4 = 2 →
      ∃ a : ℤ, Odd a ∧
        (PSTAt X (Real.pi / (2 * (a : ℝ))) ∨ PSTAt X2 (Real.pi / (2 * (a : ℝ))))) ∧
    ((Odd ((n : ℤ) - 2 * (c : ℤ) - 2) ∨ (4 : ℤ) ∣ ((n : ℤ) - 2 * (c : ℤ) - 2)) →
      (¬ ∃ t : ℝ, PSTAt X t) ∧ (¬ ∃ t : ℝ, PSTAt X2 t))

end Audit.A3528s8
