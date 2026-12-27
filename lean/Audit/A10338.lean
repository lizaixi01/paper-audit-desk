import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10338

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)

def isBooleanValued {α : Type} (f : α → ℝ) : Prop :=
  ∀ x, f x = 0 ∨ f x = 1

abbrev CosetIndex (n k : ℕ) := (Fin k ↪ Fin n) × (Fin k ↪ Fin n)

def inCoset {n k : ℕ} (a : CosetIndex n k) (π : PermN n) : Prop :=
  ∀ t, π (a.1 t) = a.2 t

noncomputable def cosetInd {n k : ℕ} (a : CosetIndex n k) (π : PermN n) : ℝ := by
  classical exact if inCoset a π then 1 else 0

noncomputable def Vk (n k : ℕ) :=
  Submodule.span ℝ (Set.range (cosetInd (n := n) (k := k)))

-- Theorem 27 是 Filmus 引述并在第 3 节反驳的 EFP 命题。这里只记录被反驳的原句。
-- [REPAIR] SAFE_GENERALIZATION: 量化所有自然数 n 和 k。k 为零时空元组确定整个置换群，k 大于 n 时张成空间只含零函数。
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ f : PermN n → ℝ, f ∈ Vk n k → (∀ π, 0 ≤ f π) →
    (∃ b : CosetIndex n k → ℝ, (∀ a, 0 ≤ b a) ∧
      ∀ π, f π = ∑ a, b a * cosetInd a π) ∧
    (isBooleanValued f →
      ∃ A : Finset (CosetIndex n k),
        (∀ π, f π = ∑ a ∈ A, cosetInd a π) ∧
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ π, ¬ (inCoset a π ∧ inCoset b π))

abbrev Others {n : ℕ} (i : Fin n) := {u : Fin n // i ≠ u}

abbrev OrderedPairN (n : ℕ) := (i : Fin n) × Others i

abbrev PairMatrix (n : ℕ) := OrderedPairN n → OrderedPairN n → ℝ

def bistochastic {α β : Type} [Fintype α] [Fintype β] (R : α → β → ℝ) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ (∀ i, ∑ j, R i j = 1) ∧ (∀ j, ∑ i, R i j = 1)

-- [REPAIR] TYPO_FIX: 第 4 节 S1 和 S2 的 rows and vertices 按矩阵的行和列读，分别用删去相应下标后的集合编号。
def hasBlocks {n : ℕ} (M : PairMatrix n) : Prop :=
  ∃ (R : Fin n → Fin n → ℝ) (B : (i j : Fin n) → Others i → Others j → ℝ),
    bistochastic R ∧ (∀ i j, bistochastic (B i j)) ∧
    ∀ p q, M p q = R p.1 q.1 * B p.1 q.1 p.2 q.2

def swapPair {n : ℕ} (p : OrderedPairN n) : OrderedPairN n :=
  ⟨p.2.val, ⟨p.1, p.2.property.symm⟩⟩

def convexPerm {n : ℕ} (M : PairMatrix n) : Prop :=
  ∃ b : PermN n → ℝ, (∀ π, 0 ≤ b π) ∧ (∑ π, b π) = 1 ∧
    ∀ p q, M p q = ∑ π, if π p.1 = q.1 ∧ π p.2.val = q.2.val then b π else 0

-- Theorem 29 是 Filmus 在第 4 节引述并给出反例的 EFP 命题。这里只记录引文中的双向断言。
-- [REPAIR] TYPO_FIX: S2 末式的块矩阵漏撇号。按 S2 自己引入的矩阵族分解，交换行列各自的两个坐标，独立于 S1。
-- [REPAIR] SAFE_GENERALIZATION: 保留所有自然数 n。n 为零或一时没有异元有序对，空矩阵按空指标集解释，无须自然数减法。
def claim_2 : Prop :=
  ∀ n : ℕ, ∀ M : PairMatrix n,
    (hasBlocks M ∧ hasBlocks (fun p q => M (swapPair p) (swapPair q))) ↔ convexPerm M

abbrev SliceN (n k : ℕ) :=
  {x : Fin n → ℝ // (∀ i, x i = 0 ∨ x i = 1) ∧ (∑ i, x i) = (k : ℝ)}

-- [REPAIR] SAFE_GENERALIZATION: 用自然数总次数，零多项式的次数取零。零函数也可用空和表示。
def sliceDegree {n k : ℕ} (f : SliceN n k → ℝ) (d : ℕ) : Prop :=
  IsLeast {e : ℕ | ∃ P : MvPolynomial (Fin n) ℝ,
    P.totalDegree = e ∧ ∀ x : SliceN n k, MvPolynomial.eval x.val P = f x} d

-- 长度正好为 d 的因子表。原文没有要求因子互异，次数按代入零一向量前的形式乘积计。
abbrev Factors (n d : ℕ) := Fin d → Fin n × Bool

noncomputable def monomialValue {n k d : ℕ} (L : Factors n d) (x : SliceN n k) : ℝ :=
  ∏ t, if (L t).2 then x.val (L t).1 else 1 - x.val (L t).1

-- Theorem 27J 是 Filmus 从 27 引出并在第 5 节随即反驳的讨论对象。这里只记录其正面表述。
-- [REPAIR] SAFE_GENERALIZATION: 包括空向量与所有自然数 k。k 大于 n 时切片为空，两个表示都可取空和。次数为零时空乘积为一。
def claim_3 : Prop :=
  ∀ n k d : ℕ, ∀ f : SliceN n k → ℝ, sliceDegree f d →
    ((∀ x, 0 ≤ f x) →
      ∃ b : Factors n d → ℝ, (∀ L, 0 ≤ b L) ∧
        ∀ x, f x = ∑ L, b L * monomialValue L x) ∧
    (isBooleanValued f →
      ∃ A : Finset (Factors n d),
        (∀ x, f x = ∑ L ∈ A, monomialValue L x) ∧
        ∀ L ∈ A, ∀ K ∈ A, L ≠ K → ∀ x : SliceN n k,
          ¬ (monomialValue L x = 1 ∧ monomialValue K x = 1))

end Audit.A10338
