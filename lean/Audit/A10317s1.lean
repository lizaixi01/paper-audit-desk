import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10317s1

structure SimpleFiniteGraph (n : ℕ) where
  Adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, Adj u v → Adj v u
  loopless : ∀ u : Fin n, ¬ Adj u u

def IsCopy {h n : ℕ} (H : SimpleFiniteGraph h) (G : SimpleFiniteGraph n)
    (f : Fin h → Fin n) : Prop :=
  Function.Injective f ∧
    ∀ ⦃u v : Fin h⦄, H.Adj u v → G.Adj (f u) (f v)

noncomputable def copyCount {h n : ℕ} (H : SimpleFiniteGraph h)
    (G : SimpleFiniteGraph n) : ℕ :=
  Nat.card {f : Fin h → Fin n // IsCopy H G f}

def IsRemoved {n : ℕ} (F : Finset (Fin n × Fin n)) (x y : Fin n) : Prop :=
  (x.val < y.val ∧ (x, y) ∈ F) ∨ (y.val < x.val ∧ (y, x) ∈ F)

def IsEdgeSet {n : ℕ} (G : SimpleFiniteGraph n)
    (F : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ F, p.1.val < p.2.val ∧ G.Adj p.1 p.2

def IsCopyAfterRemoving {h n : ℕ} (H : SimpleFiniteGraph h)
    (G : SimpleFiniteGraph n) (F : Finset (Fin n × Fin n))
    (f : Fin h → Fin n) : Prop :=
  Function.Injective f ∧
    ∀ ⦃u v : Fin h⦄, H.Adj u v →
      G.Adj (f u) (f v) ∧ ¬ IsRemoved F (f u) (f v)

def HFreeAfterRemoving {h n : ℕ} (H : SimpleFiniteGraph h)
    (G : SimpleFiniteGraph n) (F : Finset (Fin n × Fin n)) : Prop :=
  ∀ f : Fin h → Fin n, ¬ IsCopyAfterRemoving H G F f

noncomputable def towerOfTwos : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.rpow 2 (towerOfTwos k)

noncomputable def towerOfTwosOfRealHeight (t : ℝ) : ℝ :=
  towerOfTwos (Int.toNat (Int.ceil t))

def IsTowerOfTwosOfHeight (x t : ℝ) : Prop :=
  x = towerOfTwosOfRealHeight t

def claim_1 : Prop :=
  ∀ (h : ℕ) (H : SimpleFiniteGraph h) (ε δ : ℝ),
    0 < ε →
    0 < δ →
    IsTowerOfTwosOfHeight δ⁻¹
      ((5 : ℝ) * (h : ℝ) ^ 4 * Real.log (ε⁻¹)) →
      ∀ (n : ℕ) (G : SimpleFiniteGraph n),
        (copyCount H G : ℝ) ≤ δ * (n : ℝ) ^ h →
          ∃ F : Finset (Fin n × Fin n),
            IsEdgeSet G F ∧
            (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
            HFreeAfterRemoving H G F

end Audit.A10317s1
