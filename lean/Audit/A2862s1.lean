import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s1

def InitDesc {n k : ℕ} (rk : Finset (Fin (n + 1)) → ℕ)
    (flats : Finset (Finset (Fin (n + 1))))
    (F : Fin k → Finset (Fin (n + 1))) : Prop :=
  StrictMono F ∧
  (∀ i, F i ∈ flats) ∧
  (∀ i, (∅ : Finset (Fin (n + 1))) < F i) ∧
  (∀ i, rk (F i) = i.val + 1) ∧
  (∀ i (hi : (F i).Nonempty), (0 : Fin (n + 1)) < (F i).min' hi) ∧
  (∀ i j, i < j → ∀ (hi : (F i).Nonempty) (hj : (F j).Nonempty),
    (F j).min' hj < (F i).min' hi)

def chiEval {n : ℕ} (r : ℕ) (rk : Finset (Fin (n + 1)) → ℕ)
    (flats : Finset (Finset (Fin (n + 1))))
    (mob : Finset (Fin (n + 1)) → ℤ) (q : ℤ) : ℤ :=
  ∑ F ∈ flats, mob F * q ^ (r + 1 - rk F)

def reducedEval (r : ℕ) (mu : ℕ → ℤ) (q : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ i * mu i * q ^ (r - i)

noncomputable def claim_1 : Prop :=
  ∀ (n r k : ℕ) (rk : Finset (Fin (n + 1)) → ℕ)
    (flats : Finset (Finset (Fin (n + 1))))
    (mob : Finset (Fin (n + 1)) → ℤ) (mu : ℕ → ℤ),
    (∅ : Finset (Fin (n + 1))) ∈ flats →
    Finset.univ ∈ flats →
    rk ∅ = 0 →
    rk Finset.univ = r + 1 →
    (∀ x, rk {x} = 1) →
    (∀ x y, x ≠ y → rk {x, y} ≠ 1) →
    (∀ q : ℤ, chiEval r rk flats mob q =
      (q - 1) * reducedEval r mu q) →
    k ≤ r →
    mu k = ↑(Nat.card {F : Fin k → Finset (Fin (n + 1)) // InitDesc rk flats F})

end Audit.A2862s1
