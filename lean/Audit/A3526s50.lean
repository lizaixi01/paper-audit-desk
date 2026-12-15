import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s50

def hyperDegree {n : ℕ} (edges : Multiset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (edges.filter (fun e => v ∈ e)).card

def hyperCodegree {n : ℕ} (edges : Multiset (Finset (Fin n))) (u v : Fin n) : ℕ :=
  (edges.filter (fun e => u ∈ e ∧ v ∈ e)).card

def hyperMaxDegree {n : ℕ} (edges : Multiset (Finset (Fin n))) : ℕ :=
  if hn : n = 0 then 0
  else Finset.univ.sup'
    (show Finset.univ.Nonempty from ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩)
    (fun v => hyperDegree edges v)

def hyperMinDegree {n : ℕ} (edges : Multiset (Finset (Fin n))) : ℕ :=
  if hn : n = 0 then 0
  else Finset.univ.inf'
    (show Finset.univ.Nonempty from ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩)
    (fun v => hyperDegree edges v)

def claim_1 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∀ edges : Multiset (Finset (Fin n)),
          (∀ e ∈ edges, e.card = k) →
          (hyperMinDegree edges : ℝ) ≥ (1 - ε) * (hyperMaxDegree edges : ℝ) →
          (∀ u v : Fin n, u ≠ v →
            (hyperCodegree edges u v : ℝ) ≤ ε * (hyperMaxDegree edges : ℝ)) →
          ∃ t : ℕ, (t : ℝ) = (1 + δ) * (hyperMaxDegree edges : ℝ) ∧
            ∃ color : {e // e ∈ edges} → Fin t,
              ∀ a b : {e // e ∈ edges}, color a = color b → Disjoint a.val b.val

end Audit.A3526s50
