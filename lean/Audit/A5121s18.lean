import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s18

def vecSupp {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def IsKCoreLiteral {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (L : Submodule F (Fin n → F)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ (vecSupp v ⊆ S)

/-- Equation (15) with the universal vector quantifier of Definition 12 (pp. 9, 11)
of arXiv:1106.3625v1: under the setup of Theorem 15, a k-element subset K of [n]
is a k-core for L (literally: for all v in L, supp(v) is not a subset of K,
including v = 0) iff for all i in [t], P_i is not a subset of K, and either M is
not a subset of K, or M is a subset of K and there exists i in [t] such that
|P_i ∩ P_0 ∩ K| < r - d + 2, or |P_i ∩ P_0 ∩ K| = r - d + 2 and P_i \ P_0 is not
a subset of K. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k r d : ℕ),
    2 < d → d < r + 3 → r < k → r ∣ k →
    k * n ^ k < Fintype.card F →
    n + 2 = k + k / r + d →
    let t := k / r
    ∀ (P0 : Finset (Fin n)) (P : Fin t → Finset (Fin n)),
      P0.card + (t - 1) * (d - 3) = k + 1 →
      (∀ i : Fin t, (P i).card = r + 1) →
      (∀ i j : Fin t, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i : Fin t, (P0 ∩ P i).card + d = r + 3) →
      ∀ (v0 : Fin n → F) (v : Fin t → Fin n → F),
        vecSupp v0 = P0 →
        (∀ a ∈ P0, ∀ b ∈ P0, v0 a = v0 b) →
        (∀ i : Fin t, vecSupp (v i) = P i) →
        (∀ i : Fin t, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → v i a ≠ v i b) →
        let L : Submodule F (Fin n → F) := Submodule.span F ({v0} ∪ Set.range v)
        let M : Finset (Fin n) := P0 \ Finset.univ.biUnion P
        ∀ K : Finset (Fin n),
          K.card = k →
          (IsKCoreLiteral L k K ↔
            (∀ i : Fin t, ¬ (P i ⊆ K)) ∧
            (¬ (M ⊆ K) ∨
              (M ⊆ K ∧ ∃ i : Fin t,
                (P i ∩ P0 ∩ K).card + d < r + 2 ∨
                ((P i ∩ P0 ∩ K).card + d = r + 2 ∧ ¬ (P i \ P0 ⊆ K)))))

end Audit.A5121s18
