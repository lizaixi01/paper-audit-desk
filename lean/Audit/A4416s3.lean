import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4416s3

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

abbrev EdgeSet (M : Market) := Finset (Ad M × Ticket M)
abbrev Vertex (M : Market) := Ad M ⊕ Ticket M

def available (M : Market) (a : Ad M) (i : Ticket M) := (a,M.name i) ∈ M.edge

def boosted (M : Market) (F : EdgeSet M) : Prop :=
  (∀ e ∈ F, available M e.1 e.2) ∧
  (∀ a, (F.filter fun e => e.1 = a).card ≤ 2) ∧
  (∀ i, (F.filter fun e => e.2 = i).card ≤ 2)

def spans (M : Market) (e : Ad M × Ticket M) (x y : Vertex M) : Prop :=
  (x = .inl e.1 ∧ y = .inr e.2) ∨ (y = .inl e.1 ∧ x = .inr e.2)

def blueAt (M : Market) (v : ℕ → Vertex M) (k j : ℕ) : Prop :=
  if v k ≠ v 0 ∧ k % 2 = 0 ∧ (v 0).isRight then j = 0 ∨ j % 2 = 1 else j % 2 = 0

def component (M : Market) (F B : EdgeSet M) (v : ℕ → Vertex M) (k : ℕ) : Prop :=
  0 < k ∧ Set.InjOn v (Set.Iio k) ∧
  ((v k = v 0 ∧ 3 ≤ k) ∨ (∀ j < k, v j ≠ v k)) ∧
  (∀ j < k, ∃ e ∈ F, spans M e (v j) (v (j+1)) ∧ (e ∈ B ↔ blueAt M v k j)) ∧
  ∀ e ∈ F, (∃ j ≤ k, v j = .inl e.1 ∨ v j = .inr e.2) →
    ∃ j < k, spans M e (v j) (v (j+1))

def colored (M : Market) (F B : EdgeSet M) : Prop :=
  boosted M F ∧ (∀ G, boosted M G → G.card ≤ F.card) ∧ B ⊆ F ∧
  ∀ e ∈ F, ∃ v k, component M F B v k ∧ ∃ j < k, spans M e (v j) (v (j+1))

structure TSM where
  m : Market
  F : EdgeSet m
  B : EdgeSet m
  ok : colored m F B

def proposed (u : TSM) (w : Draws u.m) (a : Ad u.m) : Prop :=
  ∃ t, let num := (Finset.univ.filter fun j => j < t ∧ w j = w t).card
       (num = 0 ∧ (a,w t) ∈ u.B) ∨ (num = 1 ∧ (a,w t) ∈ u.F \ u.B)

noncomputable def result (u : TSM) (w : Draws u.m) : ℕ :=
  (Finset.univ.filter (proposed u w)).card

noncomputable def alpha : ℝ :=
  (1 - 2 / (Real.exp 1)^2) / (4/3 - 2/(3*Real.exp 1))

def claim_1 : Prop :=
  |alpha - 0.67029| < 0.000005 ∧ 1 - 1 / Real.exp 1 < alpha ∧
  ∀ ε : ℝ, 0 < ε →
    (∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ u : TSM, N ≤ u.m.n →
      1 - Real.exp (-d * u.m.n) ≤ mass u.m (fun w =>
        c * u.m.n ≤ (best u.m w : ℝ) → score (result u w) (best u.m w) - ε ≥ alpha)) ∧
    (∃ S : ℕ → TSM, Tendsto (fun k => (S k).m.n) atTop atTop ∧
      ∀ᶠ k in atTop, let u := S k
                     avg u.m (fun w => score (result u w) (best u.m w)) ≤ alpha + ε)

end Audit.A4416s3
