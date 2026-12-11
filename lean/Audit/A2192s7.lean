import Mathlib

set_option autoImplicit false

namespace Audit.A2192s7

noncomputable def degOf {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  (Finset.univ.filter (fun u => G.Adj v u)).card

noncomputable def AalphaMat (α : ℝ) {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  fun u v => if u = v then α * (degOf G u : ℝ) else if G.Adj u v then 1 - α else 0

noncomputable def IsBetheTree (d k : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) : Prop :=
  G.IsTree ∧ ∃ root : Fin N, degOf G root = d ∧ (∀ v : Fin N, G.dist root v + 1 ≤ k) ∧
    (∀ v : Fin N, 2 ≤ G.dist root v + 1 → G.dist root v + 1 < k → degOf G v = d + 1) ∧
    (∀ v : Fin N, G.dist root v + 1 = k → degOf G v = 1)

noncomputable def TkMat (α : ℝ) (d k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if i = j then
      (if i.val = 0 then α else if i.val + 1 = k then α * (d : ℝ) else α * ((d : ℝ) + 1))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 - α) * Real.sqrt (d : ℝ)
    else 0

noncomputable def TjMat (α : ℝ) (d k : ℕ) (j : Fin k) : Matrix (Fin (j.val + 1)) (Fin (j.val + 1)) ℝ :=
  (TkMat α d k).submatrix
    (fun i : Fin (j.val + 1) => (⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩ : Fin k))
    (fun i : Fin (j.val + 1) => (⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩ : Fin k))

noncomputable def specMultiset {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Multiset ℝ :=
  M.charpoly.roots

def multFactor (d k j : ℕ) : ℕ :=
  if j = k then 1 else d ^ (k - j - 1) * (d - 1)

def claim_1 : Prop :=
  ∀ (α : ℝ) (d k N : ℕ) (G : SimpleGraph (Fin N)),
    0 ≤ α → α < 1 → IsBetheTree d k G →
    (specMultiset (AalphaMat α G) =
      ∑ j : Fin k, multFactor d k (j.val + 1) • specMultiset (TjMat α d k j)) ∧
    (∀ (j : Fin k) (lam : ℝ), lam ∈ specMultiset (TjMat α d k j) →
      Multiset.count lam (specMultiset (AalphaMat α G)) =
        ∑ j' : Fin k, multFactor d k (j'.val + 1) * Multiset.count lam (specMultiset (TjMat α d k j'))) ∧
    (∃ m : ℝ, m ∈ specMultiset (TkMat α d k) ∧ m ∈ specMultiset (AalphaMat α G) ∧
      (∀ lam : ℝ, lam ∈ specMultiset (AalphaMat α G) → lam ≤ m) ∧
      (∀ lam : ℝ, lam ∈ specMultiset (TkMat α d k) → lam ≤ m))

end Audit.A2192s7
