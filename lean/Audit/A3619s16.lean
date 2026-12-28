import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s16

def isStochastic {m : ℕ} (v : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ v j) ∧ ((∑ j : Fin m, v j) = 1)

def weightRule {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧
    (∀ (i : Fin m) (k : ℕ), η ≤ a i i k) ∧
    (∀ (i j : Fin m) (k : ℕ), 0 < a i j k → η ≤ a i j k)

def weightsStochastic {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  ∀ (i : Fin m) (k : ℕ),
    (∀ j : Fin m, 0 ≤ a i j k) ∧ ((∑ j : Fin m, a i j k) = 1)

def edgeInfinitelyOften {m : ℕ}
    (a : Fin m → Fin m → ℕ → ℝ) (source target : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a target source k

def stronglyConnectedInf {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  ∀ u v : Fin m,
    Relation.ReflTransGen (fun (x y : Fin m) => edgeInfinitelyOften a x y) u v

def boundedIntercommunication {m : ℕ}
    (a : Fin m → Fin m → ℕ → ℝ) (B : ℕ) : Prop :=
  1 ≤ B ∧
    ∀ (source target : Fin m),
      edgeInfinitelyOften a source target →
        ∀ k : ℕ,
          ∃ r : ℕ, k ≤ r ∧ r < k + B ∧ 0 < a target source r

def weightMatrix {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun row col => a col row k

def phiMatrix {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) (k s : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if s ≤ k then
    List.foldl
      (fun (M : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) =>
        M * weightMatrix a (s + r + 1))
      (weightMatrix a s)
      (List.range (k - s))
  else 1

def bZero (m B : ℕ) : ℕ :=
  (m - 1) * B

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  ∀ (a : Fin m → Fin m → ℕ → ℝ) (η : ℝ) (B : ℕ),
    weightRule a η →
    weightsStochastic a →
    stronglyConnectedInf a →
    boundedIntercommunication a B →
    ∃ φ : ℕ → Fin m → ℝ,
      (∀ s : ℕ, isStochastic (φ s)) ∧
      ∀ (s k : ℕ), s ≤ k →
        ∀ (i j : Fin m),
          |(phiMatrix a k s) j i - φ s j| ≤
            2 * ((1 + (η ^ (bZero m B))⁻¹) / (1 - η ^ (bZero m B))) *
              (1 - η ^ (bZero m B)) ^
                (((k - s : ℕ) : ℝ) / (bZero m B : ℝ))

end Audit.A3619s16
