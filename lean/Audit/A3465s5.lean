import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s5

noncomputable def edgeCount (n : ℕ) (G : SimpleGraph (Fin n))
    (X Y : Finset (Fin n)) : ℕ :=
  letI : DecidableRel G.Adj :=
    fun x y => Classical.propDecidable (G.Adj x y)
  Finset.sum X (fun x =>
    Finset.sum Y (fun y =>
      if G.Adj x y then (1 : ℕ) else 0))

noncomputable def edgeDensity (n : ℕ) (G : SimpleGraph (Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (edgeCount n G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

noncomputable def epsilonRegular (n : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ)
    (U W : Finset (Fin n)) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧
    ∀ X Y : Finset (Fin n),
      X ⊆ U → Y ⊆ W →
      ε * (U.card : ℝ) ≤ (X.card : ℝ) →
      ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
      |edgeDensity n G X Y - edgeDensity n G U W| ≤ ε

def isEquitablePartition (n m : ℕ) (parts : Fin m → Finset (Fin n)) : Prop :=
  (∀ i : Fin m, (parts i).Nonempty) ∧
  (∀ v : Fin n, ∃! i : Fin m, v ∈ parts i) ∧
  (∀ i j : Fin m, (parts i).card ≤ (parts j).card + 1)

noncomputable def regularPairCondition (n m : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ)
    (parts W : Fin m → Finset (Fin n)) (i j : Fin m) : Prop :=
  epsilonRegular n G ε (parts i) (parts j) ∧
  epsilonRegular n G ε (W i) (parts j) ∧
  epsilonRegular n G ε (W i) (W j) ∧
  |edgeDensity n G (W i) (parts j) - edgeDensity n G (parts i) (parts j)| ≤ ε ∧
  |edgeDensity n G (W i) (W j) - edgeDensity n G (parts i) (parts j)| ≤ ε

noncomputable def atMostBadPairs (n m : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ)
    (parts W : Fin m → Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin m × Fin m),
    (∀ p ∈ S, p.1 ≠ p.2 ∧ ¬ regularPairCondition n m G ε parts W p.1 p.2) →
    (S.card : ℝ) ≤ ε * ((m : ℝ) ^ 2)

noncomputable def claim_1 : Prop :=
  ∀ (ε : ℝ) (m0 : ℕ), 0 < ε → ε < 1 →
    ∃ M : ℕ,
      ∀ (n : ℕ), m0 ≤ n →
        ∀ G : SimpleGraph (Fin n),
          ∃ m : ℕ, m0 ≤ m ∧ m ≤ M ∧
            ∃ parts : Fin m → Finset (Fin n),
              ∃ W : Fin m → Finset (Fin n),
                isEquitablePartition n m parts ∧
                (∀ i : Fin m, W i ⊆ parts i) ∧
                (∀ i : Fin m, epsilonRegular n G ε (W i) (W i)) ∧
                atMostBadPairs n m G ε parts W

end Audit.A3465s5
