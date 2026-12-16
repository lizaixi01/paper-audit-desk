import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3776s13

noncomputable def adjW (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (w : V × V → ℝ) (u v : V) : ℝ :=
  if (u, v) ∈ E then w (u, v) else if (v, u) ∈ E then w (v, u) else 0

noncomputable def lapW (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (w : V × V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun u => ∑ v ∈ Finset.univ.erase u, adjW V E w u v) -
    Matrix.of (fun u v => adjW V E w u v)

noncomputable def incB (V : Type) [DecidableEq V] (E : Finset (V × V)) :
    Matrix E V ℝ :=
  Matrix.of (fun e v => if v = e.1.2 then 1 else if v = e.1.1 then -1 else 0)

noncomputable def unitCurr (V : Type) [DecidableEq V] (u v : V) : V → ℝ :=
  fun i => (if i = v then (1 : ℝ) else 0) - (if i = u then (1 : ℝ) else 0)

noncomputable def effRes (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (w : V × V → ℝ) (u v : V) : ℝ :=
  let pot : V → ℝ :=
    @Classical.epsilon (V → ℝ) ⟨fun _ => 0⟩
      (fun p : V → ℝ => (lapW V E w).mulVec p = unitCurr V u v ∧ ∑ i, p i = 0)
  pot v - pot u

noncomputable def resApprox (k : ℕ) (V : Type) [Fintype V] (Z : Matrix (Fin k) V ℝ)
    (u v : V) : ℝ :=
  ∑ i, (Z i u - Z i v) ^ 2

noncomputable def sampleProb (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (p : V × V → ℝ) (q : ℕ) (P : (Fin q → E) → Prop) : ℝ :=
  ∑ s : Fin q → E,
    @ite ℝ (P s) (Classical.propDecidable (P s)) (∏ i : Fin q, p (s i).1) 0

noncomputable def sparsWeight (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (w : V × V → ℝ) (p : V × V → ℝ) (q : ℕ) (s : Fin q → E) (e : V × V) : ℝ :=
  ((Finset.univ.filter (fun i : Fin q => (s i).1 = e)).card : ℝ) * w e / ((q : ℝ) * p e)

def claim_1 : Prop :=
  ∃ C : ℝ, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (w : V × V → ℝ),
    ∀ (hloop : ∀ e ∈ E, e.1 ≠ e.2)
      (hsym : ∀ u v : V, (u, v) ∈ E ↔ (v, u) ∈ E)
      (hwpos : ∀ e ∈ E, 0 < w e)
      (hconn : ∀ u v : V, ∃ l : List (V × V), (∀ e ∈ l, e ∈ E) ∧
        ∃ p : List V, p.head? = some u ∧ p.getLast? = some v ∧
          ∀ i : Fin (p.length - 1),
            (p.get ⟨i.val, by omega⟩, p.get ⟨i.val + 1, by omega⟩) ∈ E),
    let n : ℕ := Fintype.card V
    ∀ (ε : ℝ), 1 / Real.sqrt (n : ℝ) < ε → ε ≤ 1 → (n : ℝ) ≥ N →
    ∀ (k : ℕ) (Z : Matrix (Fin k) V ℝ),
    (∀ u v : V, (1 - ε) * effRes V E w u v ≤ resApprox k V Z u v ∧
      resApprox k V Z u v ≤ (1 + ε) * effRes V E w u v) →
    let Ze : V × V → ℝ := fun e => resApprox k V Z e.1 e.2
    let deg : V → ℕ := fun v => (Finset.univ.filter (fun u : V => (v, u) ∈ E)).card
    let p : V × V → ℝ := fun e =>
      (1 / 2) * ((resApprox k V Z e.1 e.2 * w e) /
        (∑ f ∈ E, resApprox k V Z f.1 f.2 * w f) +
        1 / ((n : ℝ) * (min (deg e.1) (deg e.2) : ℝ)))
    let q : ℕ := Nat.ceil (9 * C ^ 2 * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2)
    (∀ e ∈ E, Ze e ≥ effRes V E w e.1 e.2 / 2) ∧
    (∑ e ∈ E, w e * Ze e ≤ 2 * ∑ e ∈ E, w e * effRes V E w e.1 e.2) ∧
    (∀ e ∈ E, p e ≥ (1 / 2) / ((n : ℝ) * (min (deg e.1) (deg e.2) : ℝ))) ∧
    ((q : ℝ) > 4 * (n : ℝ) * Real.log (n : ℝ) / (1 / 2)) ∧
    sampleProb V E p q
      (fun s =>
        (∀ x : V → ℝ,
          (1 - ε) * (∑ i, x i * ((lapW V E w).mulVec x) i) ≤
            ∑ i, x i * ((lapW V E (sparsWeight V E w p q s)).mulVec x) i ∧
          ∑ i, x i * ((lapW V E (sparsWeight V E w p q s)).mulVec x) i ≤
            (1 + ε) * (∑ i, x i * ((lapW V E w).mulVec x) i)) ∧
        (∀ v : V,
          ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v),
            (sparsWeight V E w p q s e) / w e ≤ 2 * (deg v : ℝ))) ≥ 1 / 2

end Audit.A3776s13
