import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s11

noncomputable def edgeDeg (n m : ℕ) (ends : Fin m → Fin n × Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)).card

noncomputable def sampledCount (q m : ℕ) (s : Fin q → Fin m) (e : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => s i = e)).card

noncomputable def tildeW (q m : ℕ) (w p : Fin m → ℝ) (s : Fin q → Fin m) (e : Fin m) : ℝ :=
  (sampledCount q m s e : ℝ) * w e / ((q : ℝ) * p e)

noncomputable def incident (n m : ℕ) (ends : Fin m → Fin n × Fin n) (v : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (w : Fin m → ℝ),
    (∀ e, 0 < w e) →
    (∀ u v : Fin n,
      Relation.ReflTransGen
        (fun a b => ∃ e, ends e = (a, b) ∨ ends e = (b, a)) u v) →
    ∀ (β : ℝ), 0 < β → β < 1 →
    ∀ (q : ℕ), (4 * (n : ℝ) * Real.log (n : ℝ)) / β < (q : ℝ) →
    ∀ (p : Fin m → ℝ),
      (∀ e, 0 ≤ p e) →
      (∑ e : Fin m, p e) = 1 →
      (∀ e : Fin m,
        β / ((n : ℝ) * ((min (edgeDeg n m ends (ends e).1)
          (edgeDeg n m ends (ends e).2) : ℕ) : ℝ)) ≤ p e) →
      (∑ s : Fin q → Fin m,
        if (∀ v : Fin n,
          (∑ e ∈ incident n m ends v, tildeW q m w p s e / w e)
            ≤ 2 * (edgeDeg n m ends v : ℝ))
        then ∏ i : Fin q, p (s i)
        else 0) ≥ 1 - 1 / (n : ℝ)

end Audit.A3808s11
