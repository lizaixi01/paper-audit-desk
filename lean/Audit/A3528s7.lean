import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s7

def AdjMat {V : Type} [DecidableEq V] [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj] : Matrix V V ℂ :=
  fun u v => if X.Adj u v then 1 else 0

noncomputable def UMat {V : Type} [DecidableEq V] [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj] (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, (((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (AdjMat X) ^ k)

def PSTAt {V : Type} [DecidableEq V] [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj] (u v : V) (t : ℝ) : Prop :=
  ∃ lam : ℂ, Matrix.mulVec (UMat X t) (Pi.single u (1 : ℂ) : V → ℂ) = lam • (Pi.single v (1 : ℂ) : V → ℂ)

def IsTwoFoldCover {V : Type} [DecidableEq V] [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj] {n : ℕ} (part : V → Fin n) (c : ℕ) : Prop :=
  (∀ i, (Finset.univ.filter (fun v => part v = i)).card = 2) ∧
  (∀ u v, part u = part v → ¬ X.Adj u v) ∧
  (∀ u i, part u ≠ i → ∃! v, part v = i ∧ X.Adj u v) ∧
  (∀ u v, part u = part v → u ≠ v → X.dist u v = 3) ∧
  (∀ u v, X.dist u v = 2 → (Finset.univ.filter (fun w => X.Adj u w ∧ X.Adj v w)).card = c)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj] (n c : ℕ) (part : V → Fin n),
    1 ≤ n →
    IsTwoFoldCover X part c →
    ((((n : ℤ) - 2 * (c : ℤ) - 2 = -2) →
      ∃ u v, part u = part v ∧ u ≠ v ∧ PSTAt X u v (Real.pi / Real.sqrt (n : ℝ))) ∧
    (((n : ℤ) - 2 * (c : ℤ) - 2 = 2) →
      ((∃ t : ℝ, 0 ≤ t ∧ ∃ u v, part u = part v ∧ u ≠ v ∧ PSTAt X u v t) ↔ 8 ∣ n) ∧
      (8 ∣ n → ∃ u v, part u = part v ∧ u ≠ v ∧ PSTAt X u v (Real.pi / 2))))

end Audit.A3528s7
