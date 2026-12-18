import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s10

open scoped BigOperators

def ballNat {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n+1 => ballNat S n ∪ (ballNat S n).biUnion (fun x => S.image (fun s => x+s))

noncomputable def ball {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (R : ℝ) : Finset G :=
  if 0 ≤ R then ballNat S ⌊R⌋₊ else ∅

def generators {G : Type} [AddCommGroup G] [DecidableEq G] {d : ℕ} (e : Fin d → G) : Finset G :=
  Finset.univ.image e ∪ Finset.univ.image (fun i => -e i)

def quantitativeSubgroup {G : Type} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (K R : ℝ) : Prop :=
  0 < K ∧ 0 < R ∧ T.Nonempty ∧ (∀ t ∈ T, -t ∈ T) ∧
  (∀ t ∈ T, t ∈ ball S R) ∧
  (∀ g ∈ ball S (K+1), ∃ x ∈ ball S K, ∃ y ∈ ball T K, g = x+y)

def boundedCoefficientInjective {G : Type} [AddCommGroup G] {d : ℕ}
    (f : Fin d → G) (M : ℝ) : Prop :=
  Set.InjOn (fun a : Fin d → ℤ => ∑ i : Fin d, a i • f i)
    {a : Fin d → ℤ | (∑ i : Fin d, |(a i : ℝ)|) ≤ M}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : (ℝ → ℝ) → ℕ → ℝ,
    ∀ F : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < F x) →
    ∀ D : ℕ, 1 ≤ D →
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (e : Fin D → G),
      AddSubgroup.closure (generators e : Set G) = ⊤ →
      ∃ (M d : ℕ) (f : Fin d → G), 1 ≤ M ∧ (M : ℝ) ≤ C F D ∧
        1 ≤ d ∧ d ≤ D ∧ quantitativeSubgroup (generators e) (generators f) M 1 ∧
        boundedCoefficientInjective f (F M)

end Audit.A2948s10
