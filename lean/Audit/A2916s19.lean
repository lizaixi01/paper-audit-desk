import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s19

noncomputable def hdegree (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

noncomputable def adjTensor (k n : ℕ) (E : Finset (Finset (Fin n))) :
    Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i t => if insert i (Finset.univ.image t) ∈ E then
    1 / (Nat.factorial (k - 1) : ℝ) else 0

noncomputable def degTensor (k n : ℕ) (E : Finset (Finset (Fin n))) :
    Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i t => if ∀ j, t j = i then (hdegree n E i : ℝ) else 0

noncomputable def lapTensor (k n : ℕ) (E : Finset (Finset (Fin n))) :
    Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i t => degTensor k n E i t - adjTensor k n E i t

noncomputable def tensorAct (k n : ℕ)
    (T : Fin n → (Fin (k - 1) → Fin n) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ t : Fin (k - 1) → Fin n, T i t * ∏ j : Fin (k - 1), x (t j)

def IsHEigenvalue (k n : ℕ)
    (T : Fin n → (Fin (k - 1) → Fin n) → ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = tensorAct k n T x i

def IsUniform (k n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def IsHyperpath (k n : ℕ) (E : Finset (Finset (Fin n))) (d : ℕ) : Prop :=
  ∃ v : ℕ → Fin n,
    (∀ i j, i < d * (k - 1) + 1 → j < d * (k - 1) + 1 → v i = v j → i = j) ∧
    (∀ w : Fin n, ∃ i, i < d * (k - 1) + 1 ∧ v i = w) ∧
    E = (Finset.range d).image
      (fun j => (Finset.range k).image (fun t => v (j * (k - 1) + t)))

def claim_1 : Prop :=
  ∀ (k : ℕ), Odd k → 3 ≤ k →
  ∀ (n : ℕ), k ≤ n →
  ∀ (E : Finset (Finset (Fin n))), IsUniform k n E → E.Nonempty →
    IsHyperpath k n E 3 →
  ∀ (lam : ℝ), lam ≠ 1 →
    (IsHEigenvalue k n (lapTensor k n E) lam ↔
      ((lam = 2 ∨ lam = 0) ∨
       ((0 < lam ∧ lam < 1) ∧ (lam - 2) * (1 - lam) ^ (k - 1) + 1 = 0 ∧
         ∀ mu : ℝ, (mu - 2) * (1 - mu) ^ (k - 1) + 1 = 0 → mu = lam) ∨
       ((0 < lam ∧ lam < 1) ∧ (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧
         ∀ mu : ℝ, (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 1 = 0 → mu = lam) ∨
       ((0 < lam ∧ lam < 2) ∧ (lam - 2) ^ 2 * (1 - lam) ^ (k - 1) + 2 * lam - 3 = 0)))

end Audit.A2916s19
