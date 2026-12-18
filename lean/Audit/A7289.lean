import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7289

/- 图论基础定义：子图、同构、并、联、完全图、空图、匹配、路径族 -/

def HasSubgraph {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ ∀ a b : β, H.Adj a b → G.Adj (f a) (f b)

def GraphIsoExists {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ e : α ≃ β, ∀ a b : α, G.Adj a b ↔ H.Adj (e a) (e b)

def unionG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => False

def joinG {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => True

def completeG (k : ℕ) : SimpleGraph (Fin k) := ⊤

def emptyG (k : ℕ) : SimpleGraph (Fin k) := ⊥

def matchingG (t : ℕ) : SimpleGraph (Fin t) :=
  SimpleGraph.fromRel fun a b : Fin t => b.val = a.val + 1 ∧ a.val % 2 = 0

def forestVertex (ks : List ℕ) := Σ i : Fin ks.length, Fin (ks.get i)

def forestRel (ks : List ℕ) (a b : forestVertex ks) : Prop :=
  a.1 = b.1 ∧ a.2.val + 1 = b.2.val

def forestG (ks : List ℕ) : SimpleGraph (forestVertex ks) := SimpleGraph.fromRel (forestRel ks)

def IsExtremalFor {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ¬ HasSubgraph G H ∧
    ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → ¬ HasSubgraph G' H →
      Nat.card G'.edgeSet ≤ Nat.card G.edgeSet

def IsConExtremalFor {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  G.Connected ∧ ¬ HasSubgraph G H ∧
    ∀ (γ : Type) (G' : SimpleGraph γ), Nat.card γ = Nat.card α → G'.Connected → ¬ HasSubgraph G' H →
      Nat.card G'.edgeSet ≤ Nat.card G.edgeSet

def IsMaximumMatching {α : Type} (G : SimpleGraph α) : Prop :=
  (∀ a b c : α, G.Adj a b → G.Adj a c → b = c) ∧ Nat.card G.edgeSet = Nat.card α / 2

def bracketThree (n m l : ℕ) : ℕ :=
  if n ≤ m - 1 then n.choose 2
  else (m - 1).choose 2 + ((n - (m - 1)) / (l - 1)) * (l - 1).choose 2 +
    ((n - (m - 1)) % (l - 1)).choose 2

def bracketTwo (n m : ℕ) : ℕ :=
  (m / 2 - 1).choose 2 + ((m - 2) / 2) * (n - m / 2 + 1)

noncomputable def exN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

noncomputable def exConN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

noncomputable def oddCount (ks : List ℕ) : ℕ := by
  classical
  exact (ks.filter fun k => decide (Odd k)).length

def prefixMaximum (n : ℕ) (ks : List ℕ) : ℕ :=
  (List.range ks.length).foldr (fun j acc => max acc (bracketThree n ((ks.take (j + 1)).sum) (ks.getD j 0))) 0

/-- 定理 1.7：m 条互不相交路径的并的 Turán 数，至多一个奇长度。 -/
def claim_1 : Prop :=
  ∀ (ks : List ℕ), 1 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k) → ks.Pairwise (fun a b => b ≤ a) →
    oddCount ks ≤ 1 → ∀ n, ks.sum ≤ n →
      exN n (forestG ks) = max (prefixMaximum n ks) (bracketTwo n ks.sum)

/-- 定理 1.9：P5 与 P5 的不交并的 Turán 数及极值图。 -/
def claim_2 : Prop :=
  ∀ n, 10 ≤ n →
    exN n (forestG [5, 5]) = max (bracketThree n 10 5) (3 * n - 5) ∧
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG [5, 5]) →
      (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n - 9 ∧ IsExtremalFor G0 (SimpleGraph.pathGraph 5) ∧
        GraphIsoExists G (unionG (completeG 9) G0)) ∨
      GraphIsoExists G (joinG (completeG 3) (unionG (completeG 2) (emptyG (n - 5)))))

/-- 引理 2.1：连通图的 F_m 极值数（三种情形）。 -/
def claim_3 : Prop :=
  ∀ (m : ℕ) (ks : List ℕ), 2 ≤ m → ks.length = m → (∀ k ∈ ks, 3 ≤ k) →
  ks.Pairwise (fun a b => b ≤ a) → ∀ n,
    ((∀ k ∈ ks, Even k) →
      exConN n (forestG ks) = exConN n (SimpleGraph.pathGraph ks.sum) ∧
      (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n →
        (IsConExtremalFor G (forestG ks) ↔ IsConExtremalFor G (SimpleGraph.pathGraph ks.sum)))) ∧
    (oddCount ks = 1 → 3 < ks.getD (m - 1) 0 →
      exConN n (forestG ks) = max ((ks.sum - 2).choose 2 + (n - ks.sum + 2)) (bracketTwo n ks.sum)) ∧
    ((∀ k ∈ ks.take (m - 1), Even k) → ks.getD (m - 1) 0 = 3 →
      exConN n (forestG ks) ≤ exConN n (SimpleGraph.pathGraph ks.sum) - 1 ∧
      exConN n (SimpleGraph.pathGraph ks.sum) - 1 =
        max (((ks.sum - 2).choose 2 + (n - ks.sum + 2)) - 1) (bracketTwo n ks.sum))

/-- 引理 2.2：两条路径并的 Turán 数；k1、k2 全偶时刻画极值图。 -/
def claim_4 : Prop :=
  ∀ k1 k2 n, 3 ≤ k2 → k2 ≤ k1 → k1 + k2 ≤ n → ¬ (Odd k1 ∧ Odd k2) →
    exN n (forestG [k1, k2]) =
      max (max (bracketThree n k1 k1) (bracketThree n (k1 + k2) k2)) (bracketTwo n (k1 + k2)) ∧
    ((Even k1 ∧ Even k2) →
      ∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG [k1, k2]) →
        (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n ∧ IsExtremalFor G0 (SimpleGraph.pathGraph k1) ∧
          GraphIsoExists G G0) ∨
        (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n - k1 - k2 + 1 ∧
          IsExtremalFor G0 (SimpleGraph.pathGraph k2) ∧
          GraphIsoExists G (unionG (completeG (k1 + k2 - 1)) G0)) ∨
        GraphIsoExists G (joinG (completeG ((k1 + k2) / 2 - 1)) (emptyG (n - (k1 + k2) / 2 + 1))))

/-- 引理 2.3：连通情形与一般情形极值数的合并上界。 -/
def claim_5 : Prop :=
  ∀ (s km n : ℕ) (ls : Fin s → List ℕ) (ns : Fin s → ℕ),
    (∀ i, (ls i).Pairwise (fun a b => b ≤ a)) →
    (∀ i, ∀ x ∈ ls i, km ≤ x) →
    oddCount ((List.ofFn ls).flatten ++ [km]) ≤ 1 →
    (∀ i, (ls i).sum ≤ ns i) →
    (∑ i, ns i) ≤ n →
      (∑ i, exConN (ns i) (forestG (ls i ++ [km]))) + exN (n - ∑ i, ns i) (SimpleGraph.pathGraph km) ≤
        max (bracketThree n ((∑ i, (ls i).sum) + km) km) (bracketTwo n ((∑ i, (ls i).sum) + km))

/-- 推论 3.1：k 条等长偶路径的并的 Turán 数及极值图。 -/
def claim_6 : Prop :=
  ∀ k l n, 2 ≤ k → 4 ≤ l → Even l → k * l ≤ n →
    exN n (forestG (List.replicate k l)) = max (bracketThree n (k * l) l) (bracketTwo n (k * l)) ∧
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG (List.replicate k l)) →
      (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n - k * l + 1 ∧
        IsExtremalFor G0 (SimpleGraph.pathGraph l) ∧
        GraphIsoExists G (unionG (completeG (k * l - 1)) G0)) ∨
      GraphIsoExists G (joinG (completeG (k * l / 2 - 1)) (emptyG (n - k * l / 2 + 1))))

/-- 推论 3.2：两个路径族的 Turán 数恒等，并刻画 n ≥ 14k 时的极值图。 -/
def claim_7 : Prop :=
  (∀ n k, exN n (forestG [6 * k, 6 * k, 4 * k]) = exN n (forestG [8 * k, 4 * k, 4 * k])) ∧
  (∀ n k, 1 ≤ k → 14 * k ≤ n →
    ∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG [6 * k, 6 * k, 4 * k]) →
      (∃ (β : Type) (G0 : SimpleGraph β), Nat.card β = n - 16 * k + 1 ∧
        IsExtremalFor G0 (SimpleGraph.pathGraph (4 * k)) ∧
        GraphIsoExists G (unionG (completeG (16 * k - 1)) G0)) ∨
      GraphIsoExists G (joinG (completeG (8 * k - 1)) (emptyG (n - 8 * k + 1))))

/-- 引理 4.1：P5 与 P3 的不交并的 Turán 数及极值图。 -/
def claim_8 : Prop :=
  ∀ n, 8 ≤ n →
    exN n (forestG [5, 3]) = max (21 + (n - 7) / 2) (2 * (n - 1)) ∧
    (∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsExtremalFor G (forestG [5, 3]) →
      (∃ (β : Type) (M : SimpleGraph β), Nat.card β = n - 7 ∧ IsMaximumMatching M ∧
        GraphIsoExists G (unionG (completeG 7) M)) ∨
      GraphIsoExists G (joinG (completeG 2) (unionG (completeG 2) (emptyG (n - 4)))))

/-- 引理 4.2：含长圈时必含 P_{2l+1} 与 P3 的不交并。 -/
def claim_9 : Prop :=
  ∀ (l n : ℕ) (α : Type) (G : SimpleGraph α), Nat.card α = n →
    ¬ GraphIsoExists G (unionG (completeG (2 * l + 3)) (matchingG (n - (2 * l + 3)))) →
    (2 * l + 3).choose 2 + (n - (2 * l + 3)) / 2 ≤ Nat.card G.edgeSet →
    (HasSubgraph G (SimpleGraph.cycleGraph (2 * l + 2)) ∨
      HasSubgraph G (SimpleGraph.cycleGraph (2 * l + 3))) →
    HasSubgraph G (forestG [2 * l + 1, 3])

/-- 引理 5.1：连通图的 P5 与 P5 不交并的极值数上界。 -/
def claim_10 : Prop :=
  ∀ n, 10 ≤ n →
    exConN n (forestG [5, 5]) ≤ max (bracketThree n 10 5) (3 * n - 5) ∧
    (exConN n (forestG [5, 5]) = 3 * n - 5 →
      ∀ (α : Type) (G : SimpleGraph α), Nat.card α = n → IsConExtremalFor G (forestG [5, 5]) →
        Nat.card G.edgeSet = 3 * n - 5 →
        GraphIsoExists G (joinG (completeG 3) (unionG (completeG 2) (emptyG (n - 5)))))

end Audit.A7289
