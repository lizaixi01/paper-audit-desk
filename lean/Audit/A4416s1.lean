import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4416s1

open Filter
open scoped Classical Topology

structure Market where
  n : ℕ
  pos : 0 < n
  ads : ℕ
  types : ℕ
  name : Fin n → Fin types
  edge : Finset (Fin ads × Fin types)

abbrev Ad (M : Market) := Fin M.ads
abbrev Ticket (M : Market) := Fin M.n
abbrev Draws (M : Market) := Ticket M → Ticket M
abbrev Decisions (M : Market) := Ticket M → Option (Ad M)

variable {M : Market}

noncomputable def avg (M : Market) (X : Draws M → ℝ) : ℝ :=
  (∑ w, X w) / Fintype.card (Draws M)

noncomputable def mass (M : Market) (P : Draws M → Prop) : ℝ :=
  avg M (fun w => if P w then 1 else 0)

def valid (M : Market) (w : Draws M) (x : Decisions M) : Prop :=
  (∀ t a, x t = some a → (a,M.name (w t)) ∈ M.edge) ∧
  ∀ t u a, x t = some a → x u = some a → t = u

def wins (M : Market) (x : Decisions M) : ℕ :=
  (Finset.univ.filter fun t => (x t).isSome).card

noncomputable def best (M : Market) (w : Draws M) : ℕ :=
  (Finset.univ.filter (valid M w)).sup (wins M)

noncomputable def score (a b : ℕ) : ℝ := if b = 0 then 1 else (a : ℝ)/b

abbrev Plan (M : Market) := Draws M → Decisions M

def causal (M : Market) (f : Plan M) :=
  (∀ w, valid M w (f w)) ∧
  ∀ t w v, (∀ j ≤ t, M.name (w j) = M.name (v j)) → f w t = f v t

def holds (M : Market) (b : ℝ) : Prop :=
  ∀ d : Plan M → ℝ, (∀ f, 0 ≤ d f) → (∑ f, d f) = 1 →
    (∀ f, 0 < d f → causal M f) →
    (∑ f, d f * avg M (fun w => score (wins M (f w)) (best M w))) ≤ b

def claim_1 : Prop :=
  (∃ M, holds M (26/27)) ∧
  ∃ (S : ℕ → Market) (δ : ℝ), 0 < δ ∧ Tendsto (fun k => (S k).n) atTop atTop ∧
    ∀ᶠ k in atTop, holds (S k) (1-δ)

end Audit.A4416s1
