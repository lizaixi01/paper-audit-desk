import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3525s15

open scoped Pointwise

def coordinateBox (M : ℤ) : Finset ℤ :=
  (Finset.Icc (-M) M).filter (fun t => -M<2*t ∧ 2*t<M)

def box {r : ℕ} (M : Fin r → ℤ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => coordinateBox (M i))

def evaluation {G : Type} [AddCommGroup G] {r : ℕ} (v : Fin r → G) (z : Fin r → ℤ) : G :=
  ∑ j, z j • v j

def progression {G : Type} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (M : Fin r → ℤ) (v : Fin r → G) : Finset G :=
  (box M).image (evaluation v)

def proper {G : Type} [AddCommGroup G] {r : ℕ} (M : Fin r → ℤ) (v : Fin r → G) : Prop :=
  Set.InjOn (evaluation v) (box M : Set (Fin r → ℤ))

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [DecidableEq G],
    ∀ (d : ℕ) (M : Fin d → ℤ) (v : Fin d → G), 1≤d →
      (∀ g : G, g≠0 → ∀ k : ℕ, 0<k →
        (k:ℝ)<(d:ℝ)^(C*(d:ℝ)^3)*(progression M v).card → k • g≠0) →
      ∃ (r : ℕ) (N : Fin r → ℤ) (w : Fin r → G),
        proper N w ∧ r≤d ∧ progression M v⊆progression N w ∧
          ((progression N w).card : ℝ) ≤ (d:ℝ)^(C*(d:ℝ)^3)*(progression M v).card

end Audit.A3525s15
