import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7341

/-- 循环移位：每个坐标向后挪一位。 -/
def spShift {n : ℕ} [NeZero n] {p : ℕ} (x : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- 符号对重量：循环相邻坐标对中非零对的个数。 -/
def spWeight {n : ℕ} [NeZero n] {p : ℕ} (x : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter fun i => (x i, spShift x i) ≠ (0, 0)).card

/-- 循环卷积，即商环里的乘法。 -/
def spConv {n : ℕ} [NeZero n] {p : ℕ} (q g : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => ∑ j : Fin n, q j * g ⟨(i.val + n - j.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- 循环幂。 -/
def spPow {n : ℕ} [NeZero n] {p : ℕ} (g : Fin n → ZMod p) : ℕ → Fin n → ZMod p
  | 0 => fun i => if i.val = 0 then 1 else 0
  | k + 1 => spConv (spPow g k) g

/-- 多项式 X - a 对应的向量。 -/
def spVecXSub {n : ℕ} {p : ℕ} (a : ZMod p) : Fin n → ZMod p :=
  fun i => if i.val = 0 then -a else if i.val = 1 then 1 else 0

/-- 多项式 X + 1 对应的向量。 -/
def spVecXAdd {n : ℕ} {p : ℕ} : Fin n → ZMod p :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0

/-- 生成元 (x-1)^r1 (x+1)^r2 (x-ω)^r3 对应的向量。 -/
def spGenLp {n : ℕ} [NeZero n] {p : ℕ} (r1 r2 r3 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  spConv (spConv (spPow (spVecXSub 1) r1) (spPow spVecXAdd r2)) (spPow (spVecXSub ω) r3)

/-- 生成元 (x-1)^r1 (x-ω)^r2 (x-ω^2)^r3 对应的向量。 -/
def spGen3p {n : ℕ} [NeZero n] {p : ℕ} (r1 r2 r3 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  spConv (spConv (spPow (spVecXSub 1) r1) (spPow (spVecXSub ω) r2)) (spPow (spVecXSub (ω ^ 2)) r3)

/-- 生成元 (x-ω^t1)^r1 (x-ω^t2)^r2 对应的向量。 -/
def spGenA {n : ℕ} [NeZero n] {p : ℕ} (t1 t2 r1 r2 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  spConv (spPow (spVecXSub (ω ^ t1)) r1) (spPow (spVecXSub (ω ^ t2)) r2)

/-- 生成元 g 张成的循环码。 -/
def spCodeOf {n : ℕ} [NeZero n] {p : ℕ} (g : Fin n → ZMod p) : Set (Fin n → ZMod p) :=
  {c | ∃ q : Fin n → ZMod p, c = spConv q g}

/-- 最小符号对距离恰为 d。 -/
def spPairMinEq {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ spWeight c) ∧ ∃ c ∈ C, c ≠ 0 ∧ spWeight c = d

/-- 引理 2.1 的 MDS 定义：最小符号对距离为 d，且码字数等于 p 的 n-d+2 次幂。 -/
def spMdsTarget {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  spPairMinEq C d ∧ Nat.card C = p ^ (n - d + 2)

/-- 定理 3.1：表 1 的四行都是 MDS 符号对码。 -/
def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l) [NeZero p] [NeZero (l * p)] [NeZero (Nat.lcm 2 l * p)],
    spMdsTarget (spCodeOf (spGenLp (n := p) 4 0 0 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := l * p) 3 0 1 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 2 1 1 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := l * p) 2 0 2 ω)) 6

/-- 命题 3.2：三根重数为 (2,1,1) 的三种排列时是 MDS 符号对码。 -/
def claim_2 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l) [NeZero (Nat.lcm 2 l * p)],
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 2 1 1 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 1 2 1 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 1 1 2 ω)) 6

/-- 命题 3.3：重数 (1,0,3)、(0,3,1)、(0,1,3) 时是 MDS 符号对码。 -/
def claim_3 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l) [NeZero (l * p)] [NeZero (Nat.lcm 2 l * p)],
    spMdsTarget (spCodeOf (spGenLp (n := l * p) 1 0 3 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 0 3 1 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 0 1 3 ω)) 6

/-- 命题 3.4：重数 (2,0,2)、(0,2,2) 时是 MDS 符号对码。 -/
def claim_4 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l) [NeZero (l * p)] [NeZero (Nat.lcm 2 l * p)],
    spMdsTarget (spCodeOf (spGenLp (n := l * p) 2 0 2 ω)) 6 ∧
    spMdsTarget (spCodeOf (spGenLp (n := Nat.lcm 2 l * p) 0 2 2 ω)) 6

/-- 推论 3.6：两根重数都非零时 C_a 是 MDS 符号对码。 -/
def claim_5 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (l : ℕ) (hl : 0 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω (p - 1)) (t1 t2 m1 m2 r1 r2 : ℕ)
    (ht : t2 ≤ t1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hord1 : IsPrimitiveRoot (ω ^ t1) m1) (hord2 : IsPrimitiveRoot (ω ^ t2) m2)
    (hlcm : Nat.lcm m1 m2 = l) (hgcd : Nat.gcd (t1 - t2) l = 1)
    (hrsum : 3 ≤ r1 + r2 ∧ r1 + r2 ≤ 4)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) [NeZero (l * p)],
    spMdsTarget (spCodeOf (spGenA (n := l * p) t1 t2 r1 r2 ω)) (r1 + r2 + 2)

/-- 定理 3.9：长度为 3p 的 C_{r1r2r3} 在两个条件下是 MDS 符号对码。 -/
def claim_6 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) (ω : ZMod p) (hω : IsPrimitiveRoot ω 3)
    (r1 r2 r3 : ℕ) (hord : r3 ≤ r2 ∧ r2 ≤ r1) (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    [NeZero (3 * p)],
    ((r1 ≤ 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3) ∨
      (r1 < 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3 + 1)) →
    spMdsTarget (spCodeOf (spGen3p (n := 3 * p) r1 r2 r3 ω)) (r1 + r2 + r3 + 2)

end Audit.A7341
