import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7349

open scoped BigOperators

def maxDeg2 {n : ℕ} (D : Fin n → ℕ) : ℕ := Finset.univ.sup D

def Dstar2 {n : ℕ} (D : Fin n → ℕ) : ℕ :=
  ∑ t ∈ Finset.range (maxDeg2 D),
    min (maxDeg2 D) ((Finset.univ.filter (fun v => t + 1 ≤ D v)).card)

-- 半边的度数
def halfEdgeDegree {n m : ℕ} (owner : Fin (2*m) → Fin n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun a => owner a = u)).card

-- 匹配：对合且无不动点
def IsMatching {m : ℕ} (partner : Fin (2*m) → Fin (2*m)) : Prop :=
  (∀ a, partner (partner a) = a) ∧ (∀ a, partner a ≠ a)

-- 顶点对 u v 之间的边重数
noncomputable def edgeMultiplicity {n m : ℕ} (owner : Fin (2*m) → Fin n)
    (partner : Fin (2*m) → Fin (2*m)) (u v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => owner a = u ∧ owner (partner a) = v)).card

-- 简单匹配：无自环、无重边
def IsSimpleMatching {n m : ℕ} (owner : Fin (2*m) → Fin n)
    (partner : Fin (2*m) → Fin (2*m)) : Prop :=
  IsMatching partner ∧ (∀ a, owner (partner a) ≠ owner a) ∧
    ∀ u v, edgeMultiplicity owner partner u v ≤ 1

noncomputable def simpleMatchings {n m : ℕ} (owner : Fin (2*m) → Fin n) :
    Finset (Fin (2*m) → Fin (2*m)) := by
  classical
  exact Finset.univ.filter (fun p => IsSimpleMatching owner p)

-- 部分匹配（不动点表示未匹配）
def Submatching {m : ℕ} (np : Fin (2*m) → Fin (2*m)) : Prop := ∀ a, np (np a) = a

def submatchingSize {m : ℕ} (np : Fin (2*m) → Fin (2*m)) : ℕ :=
  (Finset.univ.filter (fun a => np a ≠ a)).card / 2

-- 顶点 v 的邻点度数和 D(v)
noncomputable def nbDegreeSum {n m : ℕ} (owner : Fin (2*m) → Fin n)
    (partner : Fin (2*m) → Fin (2*m)) (v : Fin n) : ℕ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => owner a = v),
    halfEdgeDegree owner (owner (partner a))

-- 条件概率 P(E(R) | N ⊆ R)
noncomputable def condProb {n m : ℕ} (owner : Fin (2*m) → Fin n)
    (np : Fin (2*m) → Fin (2*m)) (E : (Fin (2*m) → Fin (2*m)) → Prop) : ℚ := by
  classical
  exact ((simpleMatchings owner).filter (fun p => (∀ a, np a ≠ a → p a = np a) ∧ E p)).card /
    ((simpleMatchings owner).filter (fun p => ∀ a, np a ≠ a → p a = np a)).card

-- 引理 1.4：给定子匹配 N ⊆ R 的条件概率上界 4/(3m)
def claim_1 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ (n m : ℕ) (D : Fin n → ℕ) (owner : Fin (2*m) → Fin n),
    0 < m → M ≤ m →
    (∀ u, halfEdgeDegree owner u = D u) →
    ∀ (np : Fin (2*m) → Fin (2*m)), Submatching np → submatchingSize np ≤ m / 8 →
      (∃ p ∈ simpleMatchings owner, ∀ a, np a ≠ a → p a = np a) →
      ∀ (hv hw : Fin (2*m)) (v w : Fin n),
        owner hv = v → owner hw = w → v ≠ w → np hv = hv → np hw = hw →
        ((halfEdgeDegree owner w : ℝ) ≤ Real.sqrt m / 10 ∨
          (Dstar2 D : ℝ) ≤ (m : ℝ) / 100) →
        condProb owner np
          (fun p => p hv = hw ∧ (nbDegreeSum owner p v : ℝ) < (m : ℝ) / 100) ≤
          4 / (3 * (m : ℚ))

end Audit.A7349
