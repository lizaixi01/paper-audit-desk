import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s2

abbrev t2Edge (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

def t2HasEdge {n : ℕ} (E : Finset (t2Edge n)) (a b : Fin n) : Prop :=
  (∃ h : a < b, (⟨(a, b), h⟩ : t2Edge n) ∈ E) ∨
    (∃ h : b < a, (⟨(b, a), h⟩ : t2Edge n) ∈ E)

def t2SpineCount (n Δ : ℕ) : ℕ := (n + Δ - 2) / (Δ - 1)

def t2ROf (n Δ : ℕ) : ℕ := (Δ - 1) * t2SpineCount n Δ - n

def t2LeafCount (n Δ : ℕ) (i : Fin (t2SpineCount n Δ)) : ℕ :=
  if i.val + 1 < t2SpineCount n Δ then Δ - 2 else Δ - 2 - t2ROf n Δ

def t2TreeVertex (n Δ : ℕ) : Type :=
  Fin (t2SpineCount n Δ) ⊕
    (Σ i : Fin (t2SpineCount n Δ), Fin (t2LeafCount n Δ i))

def t2TreeAdj (n Δ : ℕ) : t2TreeVertex n Δ → t2TreeVertex n Δ → Prop
  | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | Sum.inl i, Sum.inr p => i = p.1
  | Sum.inr p, Sum.inl i => i = p.1
  | Sum.inr _, Sum.inr _ => False

def t2ContainsTree (n Δ : ℕ) (E : Finset (t2Edge n)) : Prop :=
  ∃ f : t2TreeVertex n Δ → Fin n,
    Function.Injective f ∧
      ∀ u v : t2TreeVertex n Δ, t2TreeAdj n Δ u v →
        t2HasEdge E (f u) (f v)

noncomputable def t2GraphWeight (n : ℕ) (p : ℝ)
    (E : Finset (t2Edge n)) : ℝ :=
  p ^ E.card * (1 - p) ^ (Fintype.card (t2Edge n) - E.card)

noncomputable def t2GraphProb (n : ℕ) (p : ℝ)
    (P : Finset (t2Edge n) → Prop) : ℝ := by
  classical
  exact (Finset.univ : Finset (Finset (t2Edge n))).sum
    (fun E => if P E then t2GraphWeight n p E else 0)

def t2Whp (q : ℕ → ℝ) : Prop :=
  Filter.Tendsto q Filter.atTop (nhds (1 : ℝ))

noncomputable def t2EdgeProb (δ : ℝ) (n : ℕ) (Δ : ℕ) : ℝ :=
  δ * (Δ : ℝ) * Real.log (n : ℝ) / (n : ℝ)

def t2Admissible (ε : ℝ) (Δ : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop,
    3 ≤ Δ n ∧ Δ n ≤ n ∧
      Real.rpow (n : ℝ) ε ≤ (Δ n : ℝ) ∧
      (Δ n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)

def t2ProbInRange (δ : ℝ) (Δ : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop,
    0 ≤ t2EdgeProb δ n (Δ n) ∧ t2EdgeProb δ n (Δ n) ≤ 1

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    (∀ Δ : ℕ → ℕ, t2Admissible ε Δ →
      t2ProbInRange δ Δ ∧
      t2Whp (fun n =>
        t2GraphProb n (t2EdgeProb δ n (Δ n))
          (fun E => ¬ t2ContainsTree n (Δ n) E)))

end Audit.A3506s2
