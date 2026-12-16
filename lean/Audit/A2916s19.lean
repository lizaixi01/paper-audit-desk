import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s19

def degreeOf {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card

noncomputable def adjacencyEntry {k n : ℕ} (E : Finset (Finset (Fin n))) (u : Fin k → Fin n) : ℝ :=
  if Finset.image u Finset.univ ∈ E then
    1 / (Nat.factorial (k - 1) : ℝ)
  else
    0

noncomputable def laplacianEntry {k n : ℕ} (hk : 0 < k) (E : Finset (Finset (Fin n)))
    (u : Fin k → Fin n) : ℝ :=
  (if ∀ j : Fin k, u j = u ⟨0, hk⟩ then (degreeOf E (u ⟨0, hk⟩) : ℝ) else 0) -
    adjacencyEntry E u

noncomputable def tensorApply {k n : ℕ} (hk : 0 < k) (T : (Fin k → Fin n) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ u : Fin k → Fin n,
    if u ⟨0, hk⟩ = i then
      T u * ∏ j ∈ Finset.univ.filter (fun j : Fin k => j ≠ ⟨0, hk⟩), x (u j)
    else
      0

def IsHEigenvalue {k n : ℕ} (hk : 0 < k) (E : Finset (Finset (Fin n)))
    (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ,
    x ≠ 0 ∧
    ∀ i : Fin n,
      lam * x i ^ (k - 1) = tensorApply hk (laplacianEntry hk E) x i

def canonicalEdge1 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => i.val < k

def canonicalEdge2 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => k - 1 ≤ i.val ∧ i.val < 2 * k - 1

def canonicalEdge3 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => 2 * k - 2 ≤ i.val

def IsHyperpathLength3 (k : ℕ) (E : Finset (Finset (Fin (3 * k - 2)))) : Prop :=
  ∃ p : Equiv.Perm (Fin (3 * k - 2)),
    E =
      {Finset.image (fun i => p i) (canonicalEdge1 k),
       Finset.image (fun i => p i) (canonicalEdge2 k),
       Finset.image (fun i => p i) (canonicalEdge3 k)}

def UniqueRootIn (f : ℝ → ℝ) (lam lo hi : ℝ) : Prop :=
  lo < lam ∧ lam < hi ∧ f lam = 0 ∧
    ∀ y : ℝ, lo < y → y < hi → f y = 0 → y = lam

def claim_1 : Prop :=
  ∀ (k : ℕ) (h3 : 3 ≤ k), Odd k →
    ∀ E : Finset (Finset (Fin (3 * k - 2))),
      IsHyperpathLength3 k E →
        ∀ lam : ℝ, lam ≠ 1 →
          (IsHEigenvalue (show 0 < k by omega) E lam ↔
            (lam = 2 ∨ lam = 0) ∨
            UniqueRootIn (fun y => (y - 2) * (1 - y) ^ (k - 1) + 1) lam 0 1 ∨
            UniqueRootIn (fun y => (y - 2) ^ 2 * (1 - y) ^ (k - 2) - 1) lam 0 1 ∨
            ((lam - 2) ^ 2 * (1 - lam) ^ (k - 1) + 2 * lam - 3 = 0 ∧
              0 < lam ∧ lam < 2))

end Audit.A2916s19
