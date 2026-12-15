import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s12

noncomputable def indicatorVecP2503 (n : ℕ) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

def sortedLEP2503 (n : ℕ) (T S : Finset (Fin n)) : Prop :=
  if h : T.card = S.card then
    ∀ i : Fin T.card,
      (T.sort (· ≤ ·)).get ⟨i.val, by rw [Finset.length_sort]; exact i.isLt⟩ ≤
      (S.sort (· ≤ ·)).get ⟨i.val, by rw [Finset.length_sort, ← h]; exact i.isLt⟩
  else False

noncomputable def schubertBasesP2503 (n : ℕ) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Finset (Fin n))).filter (fun T => sortedLEP2503 n T S)

noncomputable def matroidPolytopeP2503 (n : ℕ) (bases : Finset (Finset (Fin n))) :
    Set (Fin n → ℝ) :=
  convexHull ℝ (indicatorVecP2503 n '' (bases : Set (Finset (Fin n))))

def catalanSetP2503 (n a b : ℕ) : Finset (Fin (n * (a + b))) :=
  (Finset.univ : Finset (Fin (n * (a + b)))).filter (fun i => a ≤ i.val % (a + b))

noncomputable def catalanMatroidPolytopeP2503 (n a b : ℕ) :
    Set (Fin (n * (a + b)) → ℝ) :=
  matroidPolytopeP2503 (n * (a + b))
    (schubertBasesP2503 (n * (a + b)) (catalanSetP2503 n a b))

noncomputable def descentCountP2503 (m : ℕ) (w : Equiv.Perm (Fin m)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).filter
    (fun i => if h : i.val + 1 < m then w ⟨i.val + 1, h⟩ < w i else False)).card

noncomputable def eulerianP2503 (m k : ℕ) : ℕ :=
  Nat.card {w : Equiv.Perm (Fin m) // descentCountP2503 m w + 1 = k}

noncomputable def volumeP2503 (N : ℕ) (P : Set (Fin N → ℝ)) : ℝ :=
  (MeasureTheory.volume
    {x : Fin (N - 1) → ℝ |
      ∃ y ∈ P, ∀ i : Fin (N - 1), x i = y (Fin.castLE (Nat.sub_le N 1) i)}).toReal

def claim_1 : Prop :=
  ∀ n a b : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
    volumeP2503 (n * (a + b)) (catalanMatroidPolytopeP2503 n a b) =
      1 / (n * (2 * n - 1).factorial) *
        (eulerianP2503 (n * (a + b) - 1) (n * b) : ℝ)

end Audit.A1640s12
