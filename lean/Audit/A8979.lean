import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8979

open Polynomial

noncomputable def pa_partZ (r i : ℕ) (p : ℤ[X]) : ℤ[X] :=
  p.sum fun m a => if m % r = i then monomial (m / r) a else 0

noncomputable def pa_Er (r : ℕ) (p : ℤ[X]) : ℤ[X] :=
  p.sum fun m a => if r ∣ m then monomial (m / r) a else 0

noncomputable def pa_toRealZ (p : ℤ[X]) : ℝ[X] := p.map (Int.castRingHom ℝ)

def pa_zero (r : ℕ) : Fin (r + 1) := ⟨0, by omega⟩

def pa_lastIdx (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

def pa_prefix {n r : ℕ} (a : Fin n → Fin (r + 1)) (i : Fin n) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≤ i), ((a k : ℕ) : ℤ)

def pa_le01 {n : ℕ} (d : Fin n → ℤ) : Prop := ∀ i, d i = 0 ∨ d i = 1

def pa_comp {n r : ℕ} (a b : Fin n → Fin (r + 1)) : Prop :=
  pa_le01 (fun i => pa_prefix a i - pa_prefix b i) ∨
  pa_le01 (fun i => pa_prefix b i - pa_prefix a i)

def pa_isLat {n r : ℕ} (F : Finset (Fin n)) (a : Fin n → Fin (r + 1)) : Prop :=
  (∀ i, i ∉ F → a i = 0) ∧ ∑ i ∈ F, (a i : ℕ) = r

def pa_isFace {n r : ℕ} (F : Finset (Fin n)) (G : Finset (Fin n → Fin (r + 1))) : Prop :=
  (∀ a ∈ G, pa_isLat F a) ∧ (∀ a ∈ G, ∀ b ∈ G, pa_comp a b)

noncomputable def pa_faceCount (n r j : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n → Fin (r + 1)))).filter
    (fun P : Finset (Fin n) × Finset (Fin n → Fin (r + 1)) => pa_isFace P.1ᶜ P.2 ∧ P.1.card + P.2.card = j)).card

noncomputable def pa_hDelta (n r : ℕ) : ℤ[X] :=
  (1 - X) ^ n + ∑ j ∈ Finset.range n,
    (pa_faceCount n r (j + 1) : ℤ[X]) * X ^ (j + 1) * (1 - X) ^ (n - (j + 1))

def pa_wordSet (n r : ℕ) : Finset (Fin (n + 2) → Fin (r + 1)) := by
  classical
  exact Finset.univ.filter (fun w : Fin (n + 2) → Fin (r + 1) =>
    w ⟨0, by omega⟩ = pa_zero r ∧ w (pa_lastIdx n) = pa_zero r ∧ ∀ i, (w i : ℕ) < r)

noncomputable def pa_wordAsc (n r : ℕ) (w : Fin (n + 2) → Fin (r + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (n + 2) =>
    if h : i.val + 1 < n + 2 then w i < w ⟨i.val + 1, h⟩ else False)).card

noncomputable def pa_wordCol (n r : ℕ) (w : Fin (n + 2) → Fin (r + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (n + 2) =>
    if h : i.val + 1 < n + 2 then w i = w ⟨i.val + 1, h⟩ else False)).card

noncomputable def pa_wordSum (n r : ℕ) : ℤ[X] := by
  classical
  exact ∑ w ∈ pa_wordSet n r, (1 + X) ^ pa_wordCol n r w * X ^ pa_wordAsc n r w

def claim_1 : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    pa_hDelta n r = pa_wordSum n r ∧
      (pa_toRealZ (pa_hDelta n r)).Splits ∧
      (pa_toRealZ (pa_wordSum n r)).Splits

end Audit.A8979
