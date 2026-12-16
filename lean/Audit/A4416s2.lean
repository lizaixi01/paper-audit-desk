import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4416s2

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

abbrev Edges (M : Market) := Finset (Ad M × Fin M.types)

def feasible (M : Market) (F : Edges M) :=
  F ⊆ M.edge ∧ (∀ a, (F.filter fun e => e.1 = a).card ≤ 1) ∧
    ∀ i, (F.filter fun e => e.2 = i).card ≤ (Finset.univ.filter fun t => M.name t = i).card

def suggested (M : Market) (x : Ticket M → Option (Ad M)) : Prop :=
  ∃ F : Edges M, feasible M F ∧ (∀ G, feasible M G → G.card ≤ F.card) ∧
    ∀ i a, (Finset.univ.filter fun t => M.name t = i ∧ x t = some a).card =
      if (a,i) ∈ F then 1 else 0

def received (M : Market) (x : Ticket M → Option (Ad M)) (w : Draws M) : ℕ :=
  (Finset.univ.filter fun a : Ad M => ∃ t, x (w t) = some a).card

structure Run where
  m : Market
  x : Ticket m → Option (Ad m)
  ok : suggested m x

noncomputable def bound := 1 - 1 / Real.exp 1

def claim_1 : Prop :=
  (∀ S : ℕ → Run, Tendsto (fun k => (S k).m.n) atTop atTop →
    Tendsto (fun k => let r := S k
                      mass r.m fun w => bound ≤ score (received r.m r.x w) (best r.m w))
      atTop (𝓝 1)) ∧
  (∃ S : ℕ → Run, Tendsto (fun k => (S k).m.n) atTop atTop ∧
    (∀ k, 0 < avg (S k).m (fun w => best (S k).m w)) ∧
    Tendsto (fun k => let r := S k
                      avg r.m (fun w => received r.m r.x w) / avg r.m (fun w => best r.m w))
      atTop (𝓝 bound))

end Audit.A4416s2
