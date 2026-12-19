import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1681s19

noncomputable def paperAdjMat (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j => if G.Adj i j then (1 : ℤ) else 0

noncomputable def paperCompAdjMat (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j =>
    if i = j then (0 : ℤ) else 1 - paperAdjMat n G i j

noncomputable def paperWalkMat (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    ((paperAdjMat n G ^ j.val).mulVec (fun _ : Fin n => (1 : ℤ))) i

noncomputable def paperRankTwo (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range (fun j : Fin n =>
        (fun i : Fin n => (M i j : ZMod 2)))))

def paperIsUnimodular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Matrix.det M = 1 ∨ Matrix.det M = -1

def paperSquarefreeNat (b : ℕ) : Prop :=
  b ≠ 0 ∧ ∀ d : ℕ, d * d ∣ b → d = 1

def paperHasSNFForm (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ b : ℕ, paperSquarefreeNat b ∧
  ∃ l : ℕ → ℕ,
  ∃ d : Fin n → ℕ,
    (∀ i : Fin n,
      (if i.val < (n + 1) / 2 then d i = 1
       else if i.val = n - 1 then d i = 2 ^ (l i.val) * b
       else d i = 2 ^ (l i.val))) ∧
    (∀ i j : Fin n, i.val + 1 = j.val → d i ∣ d j) ∧
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,
      paperIsUnimodular U ∧ paperIsUnimodular V ∧
      M = U * Matrix.diagonal (fun i : Fin n => (d i : ℤ)) * V

def paperGraphIso (n m : ℕ) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) : Prop :=
  ∃ f : Fin n → Fin m,
    Function.Bijective f ∧
    ∀ i j : Fin n, G.Adj i j ↔ H.Adj (f i) (f j)

def paperIsDGS (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    Matrix.charpoly (paperAdjMat m H) =
      Matrix.charpoly (paperAdjMat n G) →
    Matrix.charpoly (paperCompAdjMat m H) =
      Matrix.charpoly (paperCompAdjMat n G) →
    paperGraphIso n m G H

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Matrix.det (paperWalkMat n G) ≠ 0 →
    paperRankTwo n (paperWalkMat n G) = (n + 1) / 2 →
    paperHasSNFForm n (paperWalkMat n G) →
    paperIsDGS n G

end Audit.A1681s19
