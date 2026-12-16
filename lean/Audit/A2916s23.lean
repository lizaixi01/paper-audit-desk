import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s23

noncomputable def tAct (k n : ℕ) (hk : 0 < k) (T : (Fin k → Fin n) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ f : Fin k → Fin n,
    if f ⟨0, hk⟩ = i then
      T f * ∏ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), x (f j)
    else 0

noncomputable def idTensor (k n : ℕ) : (Fin k → Fin n) → ℝ :=
  fun f => if ∀ a b : Fin k, f a = f b then 1 else 0

def IsHEigenvalue (k n : ℕ) (hk : 0 < k) (T : (Fin k → Fin n) → ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧
    ∀ i : Fin n,
      tAct k n hk (fun f => lam * idTensor k n f - T f) x i = 0

def vertexDegree (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun e : Finset (Fin n) => e ∈ E ∧ i ∈ e)).card

noncomputable def diagTensor (k n : ℕ) (hk : 0 < k) (E : Finset (Finset (Fin n))) :
    (Fin k → Fin n) → ℝ :=
  fun f => if ∀ a b : Fin k, f a = f b then (vertexDegree n E (f ⟨0, hk⟩) : ℝ) else 0

noncomputable def adjTensor (k n : ℕ) (E : Finset (Finset (Fin n))) :
    (Fin k → Fin n) → ℝ :=
  fun f =>
    if Finset.univ.image f ∈ E then 1 / (Nat.factorial (k - 1) : ℝ) else 0

noncomputable def lapTensor (k n : ℕ) (hk : 0 < k) (E : Finset (Finset (Fin n))) :
    (Fin k → Fin n) → ℝ :=
  fun f => diagTensor k n hk E f - adjTensor k n E f

def IsHypercycle3 (k n : ℕ) (hk : 1 < k) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ idx : Fin 3 → Fin (k - 1) → Fin n,
    Function.Bijective (fun p : Fin 3 × Fin (k - 1) => idx p.1 p.2) ∧
    E = { (Finset.univ.image (idx 0)) ∪ {idx 1 ⟨0, by omega⟩},
          (Finset.univ.image (idx 1)) ∪ {idx 2 ⟨0, by omega⟩},
          (Finset.univ.image (idx 2)) ∪ {idx 0 ⟨0, by omega⟩} }

def claim_1 : Prop :=
  ∀ (k n : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (hn : k ≤ n)
    (E : Finset (Finset (Fin n))),
    E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    IsHypercycle3 k n (by omega) E →
    ∀ lam : ℝ, lam ≠ 1 →
      (IsHEigenvalue k n (by omega) (lapTensor k n (by omega) E) lam ↔
        (lam = 2 ∨
          (∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (r - 2) ^ 2 * (1 - r) ^ (k - 2) - 1 = 0 ∧
            (∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
              (s - 2) ^ 2 * (1 - s) ^ (k - 2) - 1 = 0 → s = r) ∧
            lam = r) ∨
          (∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (r - 2) ^ 2 * (1 - r) ^ (k - 2) - 2 * (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = 0 ∧
            (∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
              (s - 2) ^ 2 * (1 - s) ^ (k - 2) - 2 * (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = 0 →
                s = r) ∧
            lam = r) ∨
          (lam ∈ Set.Ico (0 : ℝ) 1 ∧
            ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
              ((lam - 2) + (sgn * Real.sqrt (1 - lam)) ^ (k - 2)) * (2 - lam) + 2 = 0)))

end Audit.A2916s23
