import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7280

open Filter Polynomial
open scoped BigOperators Topology Polynomial

/-- 整系数多项式在实数中的不同实根个数。 -/
noncomputable def realRootCount (P : ℤ[X]) : ℕ := by
  classical
  exact (P.map (Int.castRingHom ℝ)).roots.toFinset.card

/-- 定理 1.1 用的谓词：n 次首一不可约整系数多项式，恰有 r 个实根，判别式平方自由且不被 S 中素数整除。 -/
def goodPoly (n r : ℕ) (S : Finset ℕ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧ realRootCount P = r ∧
    Squarefree P.discr ∧ ∀ p ∈ S, ¬ ((p : ℤ) ∣ P.discr)

/-- 区间 [-N,N] 内由 goodPoly 产生的不同判别式构成的有限集。 -/
noncomputable def discSet (n r : ℕ) (S : Finset ℕ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun d => ∃ P : ℤ[X], goodPoly n r S P ∧ P.discr = d)

/-- 定理 1.1：对 n ≥ 2、r + 2s = n 与有限素数集 S，存在无穷多个 n 次首一不可约整系数多项式，
恰有 r 个实根，判别式平方自由且不被 S 中素数整除；且存在 c > 0，使 [-N,N] 内产生的不同判别式个数
至少为 c·N^{1/(n-1)}。 -/
def claim_1 : Prop :=
  ∀ (n r s : ℕ) (S : Finset ℕ), 2 ≤ n → r + 2 * s = n → (∀ p ∈ S, p.Prime) →
    {P : ℤ[X] | goodPoly n r S P}.Infinite ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
        c * (N : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ ((discSet n r S N).card : ℝ)

/-- 命题 2.1 用的谓词：n 次首一不可约整系数多项式，判别式平方自由且不被 S 中素数整除。 -/
def goodPolySF (n : ℕ) (S : Finset ℕ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧ Squarefree P.discr ∧
    ∀ p ∈ S, ¬ ((p : ℤ) ∣ P.discr)

/-- 区间 [-N,N] 内由 goodPolySF 产生的不同判别式构成的有限集。 -/
noncomputable def discSetSF (n : ℕ) (S : Finset ℕ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun d => ∃ P : ℤ[X], goodPolySF n S P ∧ P.discr = d)

/-- 命题 2.1：对 n ≥ 2 与有限素数集 S，存在无穷多个 n 次首一不可约整系数多项式，
判别式平方自由且不被 S 中素数整除；且存在 c > 0，使 [-N,N] 内产生的不同判别式个数
至少为 c·N^{1/(n-1)}。 -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 2 ≤ n → (∀ p ∈ S, p.Prime) →
    {P : ℤ[X] | goodPolySF n S P}.Infinite ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
        c * (N : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ ((discSetSF n S N).card : ℝ)

/-- 线性因子乘积的整数值 A(x) = (c₁x + d₁)⋯(c_k x + d_k)。 -/
def linProd (c d : ℕ → ℤ) (k : ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ Finset.range k, (c i * x + d i)

/-- A 作为整系数多项式 ∏ (c_i X + d_i)。 -/
noncomputable def linProdPoly (c d : ℕ → ℤ) (k : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range k, (C (c i) * X + C (d i))

/-- 引理 2.2 的 a(p) = #{x ∈ {0,…,p²−1}: A(x) 不被 p² 整除} / p²。 -/
noncomputable def ap (c d : ℕ → ℤ) (k p : ℕ) : ℝ :=
  (((Finset.range (p ^ 2)).filter (fun (x : ℕ) => ¬ ((p : ℤ) ^ 2 ∣ linProd c d k (x : ℤ)))).card : ℝ) /
    ((p : ℝ) ^ 2)

/-- [-N,N] 中使 A(x) 平方自由的整数个数。 -/
noncomputable def sqfreeCount (c d : ℕ → ℤ) (k N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x => Squarefree (linProd c d k x))).card

/-- 引理 2.2：A(x) = ∏(c_i x + d_i) 平方自由，若对每个素数 p 有 a(p) > 0，
则 [-N,N] 上 A(x) 平方自由的比例趋于 ∏_p a(p) > 0。m 为印刷版中未使用的正整数参数，照写。 -/
def claim_5 : Prop :=
  ∀ (m : ℕ) (c d : ℕ → ℤ) (k : ℕ), 0 < m →
    Squarefree (linProdPoly c d k) →
    (∀ p : ℕ, p.Prime → 0 < ap c d k p) →
    Tendsto (fun N : ℕ => (sqfreeCount c d k N : ℝ) / (2 * (N : ℝ) + 1)) atTop
        (𝓝 (∏' p : Nat.Primes, ap c d k (p : ℕ))) ∧
      0 < ∏' p : Nat.Primes, ap c d k (p : ℕ)

/-- R(x) = x^n − p₀^{n−1}x + p₀。 -/
noncomputable def Rpoly (n p0 : ℕ) : ℤ[X] :=
  X ^ n - C ((p0 : ℤ) ^ (n - 1)) * X + C (p0 : ℤ)

/-- R 在 ZMod p₁ 上的像。 -/
noncomputable def Rmod (n p0 p1 : ℕ) : (ZMod p1)[X] :=
  (Rpoly n p0).map (Int.castRingHom (ZMod p1))

/-- 导数 R′ 在 ZMod p₁ 上的像。 -/
noncomputable def RderivMod (n p0 p1 : ℕ) : (ZMod p1)[X] :=
  (Rpoly n p0).derivative.map (Int.castRingHom (ZMod p1))

/-- 引理 2.3：p₀ 为不整除 n(n−1) 的素数时，存在无穷多个素数 p₁，使 R 在 ZMod p₁ 上不可约，
且 R′ 在 ZMod p₁ 上分解为互不相同的线性因子之积。 -/
def claim_6 : Prop :=
  ∀ n p0 : ℕ, 2 ≤ n → p0.Prime → ¬ p0 ∣ n * (n - 1) →
    {p1 : ℕ | p1.Prime ∧ Irreducible (Rmod n p0 p1) ∧
      ∃ r : Fin (n - 1) → ZMod p1, Function.Injective r ∧
        RderivMod n p0 p1 = C (n : ZMod p1) * ∏ i, (X - C (r i))}.Infinite

/-- 式 (1.1)：Q_a(x) = n(x − a₁/n)(x − a₂)⋯(x − a_{n−1})，一般在特征零域 F 上。 -/
noncomputable def Qa {F : Type} [Field F] (n : ℕ) (a : ℕ → F) : F[X] :=
  C (n : F) * (X - C (a 1 / (n : F))) * ∏ i ∈ Finset.Icc 2 (n - 1), (X - C (a i))

/-- Q 的原函数（常数项为 0），即 ∫₀ˣ Q。 -/
noncomputable def antideriv {F : Type} [Field F] (Q : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), C (Q.coeff k / ((k : F) + 1)) * X ^ (k + 1)

/-- P_{a,b}(x) = b + ∫₀ˣ Q_a。 -/
noncomputable def Pab {F : Type} [Field F] (n : ℕ) (a : ℕ → F) (b x : F) : F :=
  b + (antideriv (Qa n a)).eval x

/-- 第 i 个取值点：i = 1 时取 a₁/n，其余取 a_i。 -/
noncomputable def valPt {F : Type} [Field F] (n : ℕ) (a : ℕ → F) (i : ℕ) : F :=
  Pab n a 0 (if i = 1 then a 1 / (n : F) else a i)

/-- 引理 2.4：对任意特征零域 F，存在 a₁,…,a_{n−1} ∈ F，使 P_{a,0}(a₁/n), P_{a,0}(a₂),…,P_{a,0}(a_{n−1}) 两两不同。 -/
def claim_7 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], ∀ n : ℕ, 2 ≤ n →
    ∃ a : ℕ → F, ∀ i ∈ Finset.Icc 1 (n - 1), ∀ j ∈ Finset.Icc 1 (n - 1), i ≠ j →
      valPt n a i ≠ valPt n a j

end Audit.A7280
