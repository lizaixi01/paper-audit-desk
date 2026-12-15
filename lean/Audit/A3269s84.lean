import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s84

open Finset Polynomial

noncomputable def evalWord (p : ℕ) (f : Polynomial (ZMod p)) : ZMod p → ZMod p :=
  fun x => f.eval x

noncomputable def wordDeg (p : ℕ) (u : ZMod p → ZMod p) : ℕ :=
  sInf {d : ℕ | ∃ f : Polynomial (ZMod p), f.natDegree ≤ d ∧
    ∀ x : ZMod p, x ≠ 0 → f.eval x = u x}

noncomputable def hamDist {p : ℕ} [Fact p.Prime]
    (u v : ZMod p → ZMod p) : ℕ :=
  (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ u x ≠ v x)).card

noncomputable def codeDist {p : ℕ} [Fact p.Prime]
    (u : ZMod p → ZMod p) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ f : Polynomial (ZMod p), f.natDegree < k ∧
    hamDist u (evalWord p f) = d}

def claim_1 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), 1 ≤ k → k < p → c k ≤ p →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ u : ZMod p → ZMod p, wordDeg p u = k ↔ codeDist u k = p - 1 - k

end Audit.A3269s84
