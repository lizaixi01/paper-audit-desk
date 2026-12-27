import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s4

abbrev RGEdgeSlot (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

abbrev RGGraphOn (n : ℕ) := RGEdgeSlot n → Bool

def rgAdj {n : ℕ} (G : RGGraphOn n) (u v : Fin n) : Prop :=
  if h : u < v then G ⟨(u, v), h⟩ = true
  else if h' : v < u then G ⟨(v, u), h'⟩ = true
  else False

def rgEdgeCount {n : ℕ} (G : RGGraphOn n) : ℕ :=
  (Finset.univ.filter (fun e : RGEdgeSlot n => G e = true)).card

noncomputable def rgDegree {n : ℕ} (G : RGGraphOn n) (v : Fin n) : ℕ :=
  letI : DecidablePred (fun u : Fin n => rgAdj G v u) :=
    fun u => Classical.propDecidable (rgAdj G v u)
  (Finset.univ.filter (fun u : Fin n => rgAdj G v u)).card

def rgIsTree {n : ℕ} (G : RGGraphOn n) : Prop :=
  1 ≤ n ∧
  (∀ u v : Fin n,
    Relation.ReflTransGen (fun x y : Fin n => rgAdj G x y) u v) ∧
  rgEdgeCount G = n - 1

def rgHasMaxDegree {n : ℕ} (G : RGGraphOn n) (delta : ℕ) : Prop :=
  (∀ v : Fin n, rgDegree G v ≤ delta) ∧
  (∃ v : Fin n, rgDegree G v = delta)

def rgContainsCopy {m n : ℕ} (G : RGGraphOn n) (F : RGGraphOn m) : Prop :=
  ∃ f : Fin m → Fin n,
    Function.Injective f ∧
      (∀ {u v : Fin m}, rgAdj F u v → rgAdj G (f u) (f v))

def rgSlotCount (n : ℕ) : ℕ := Fintype.card (RGEdgeSlot n)

def rgGraphProb {n : ℕ} (p : ℝ) (G : RGGraphOn n) : ℝ :=
  p ^ (rgEdgeCount G) * (1 - p) ^ (rgSlotCount n - rgEdgeCount G)

noncomputable def rgEventProb {n : ℕ} (p : ℝ)
    (E : RGGraphOn n → Prop) : ℝ :=
  letI : DecidablePred E := fun G => Classical.propDecidable (E G)
  ∑ G : RGGraphOn n, if E G then rgGraphProb p G else 0

def rgWithHighProb (q : ℕ → ℝ) : Prop :=
  Filter.Tendsto q Filter.atTop (nhds (1 : ℝ))

def rgEventuallyAtTop (P : ℕ → Prop) : Prop :=
  Filter.Eventually P Filter.atTop

noncomputable def rgVertexCount (a : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((1 - a) * (n : ℝ))

def claim_1 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 →
  ∀ (delta : ℕ → ℕ) (p : ℕ → ℝ)
    (F : (n : ℕ) → RGGraphOn (rgVertexCount a n)),
    (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
    rgEventuallyAtTop (fun n : ℕ => rgIsTree (F n)) →
    rgEventuallyAtTop (fun n : ℕ => rgHasMaxDegree (F n) (delta n)) →
    rgEventuallyAtTop (fun n : ℕ =>
      a * (n : ℝ) * p n ≥
        3 * (delta n : ℝ) + 5 * Real.log (n : ℝ)) →
    rgWithHighProb (fun n : ℕ =>
      rgEventProb (p n) (fun G : RGGraphOn n => rgContainsCopy G (F n)))

end Audit.A3506s4
