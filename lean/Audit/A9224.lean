import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Chain
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Finset.CastCard
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9224

noncomputable abbrev auditSpectralRadius67 := @spectralRadius
noncomputable abbrev auditBernoulli17 : ℕ → ℚ := bernoulli

open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020SpectrumReadback.rayleigh29 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (x : E) : ℝ := ⟪T x,x⟫ / ‖x‖^2

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.rayleigh29OfSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hdim : Module.finrank ℝ E = n+2) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ⟪u,v⟫ = 0) (hTuv : ⟪T u,v⟫ = 0) :
    min (rayleigh29 T u) (rayleigh29 T v) ≤ hT.eigenvalues hdim 1 := by
  let B := hT.eigenvectorBasis hdim
  let r := min (rayleigh29 T u) (rayleigh29 T v)
  have hru : r*‖u‖^2 ≤ ⟪T u,u⟫ :=
    (le_div_iff₀ (by positivity : 0 < ‖u‖^2)).mp (min_le_left _ _)
  have hrv : r*‖v‖^2 ≤ ⟪T v,v⟫ :=
    (le_div_iff₀ (by positivity : 0 < ‖v‖^2)).mp (min_le_right _ _)
  obtain ⟨a,b,hab,htop⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ B.repr (a • u + b • v) 0 = 0 := by
    by_cases h0 : B.repr u 0 = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simpa using h0⟩
    · refine ⟨B.repr v 0,-B.repr u 0,Or.inr (neg_ne_zero.mpr h0),?_⟩
      simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
  let w := a • u + b • v
  have hvu : ⟪v,u⟫ = 0 := by rwa [real_inner_comm]
  have hTvu : ⟪T v,u⟫ = 0 := (hT v u).trans (by rwa [real_inner_comm])
  have hnorm : ‖w‖^2 = a^2*‖u‖^2+b^2*‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq w]
    simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,huv,hvu,
      real_inner_self_eq_norm_sq,mul_zero,add_zero,zero_add]
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  have hnormPos : 0 < ‖w‖^2 := by
    rw [hnorm]
    rcases hab with h | h <;> positivity
  have hquad : ⟪T w,w⟫ = a^2*⟪T u,u⟫+b^2*⟪T v,v⟫ := by
    simp only [w,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hTuv,hTvu,mul_zero,add_zero,zero_add]
    ring
  have hlow : r*‖w‖^2 ≤ ⟪T w,w⟫ := by
    rw [hquad,hnorm,mul_add]
    exact add_le_add (by convert mul_le_mul_of_nonneg_left hru (sq_nonneg a) using 1; ring)
      (by convert mul_le_mul_of_nonneg_left hrv (sq_nonneg b) using 1; ring)
  have hrepr (i : Fin (n+2)) : B.repr (T w) i = hT.eigenvalues hdim i * B.repr w i :=
    hT.eigenvectorBasis_apply_self_apply hdim w i
  have htop' : B.repr w 0 = 0 := htop
  have hhigh : ⟪T w,w⟫ ≤ hT.eigenvalues hdim 1 * ‖w‖^2 := by
    rw [← B.repr.inner_map_map (T w) w,← B.repr.norm_map w,PiLp.inner_apply,
      EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hrepr]
    by_cases hi : i = 0
    · subst i
      simp [htop']
    · have h1i : (1:Fin (n+2)) ≤ i := by
        change 1 ≤ i.val
        exact Nat.one_le_iff_ne_zero.mpr (fun hh => hi (Fin.ext hh))
      have he := hT.eigenvalues_antitone hdim h1i
      simp only [RCLike.inner_apply,conj_trivial,Real.norm_eq_abs,sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (B.repr w i))]
  exact le_of_mul_le_mul_right (hlow.trans hhigh) hnormPos

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020SpectrumReadback.orderedEig {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin i


open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.lemma29 (n : ℕ) {A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ} (hA : A.IsHermitian)
    {u v : EuclideanSpace ℝ (Fin (n+2))} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ⟪u,v⟫ = 0) (hAuv : ⟪A.toEuclideanLin u,v⟫ = 0) :
    min (rayleigh29 A.toEuclideanLin u) (rayleigh29 A.toEuclideanLin v) ≤ orderedEig hA 1 := by
  exact rayleigh29OfSymmetric (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace_fin hu hv huv hAuv

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.permMatrix22 {N : ℕ} (p : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if p i = j then 1 else 0

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.A22 {N : ℕ} (p q : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  permMatrix22 p + permMatrix22 p.symm + permMatrix22 q + permMatrix22 q.symm

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.permTranspose22 {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : Fin N) :
    permMatrix22 p j i = permMatrix22 p.symm i j := by
  have heq : p j = i ↔ p.symm i = j := by
    constructor <;> intro h
    · rw [← h,p.symm_apply_apply]
    · rw [← h,p.apply_symm_apply]
  simp only [permMatrix22,heq]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.hermitian22 {N : ℕ} (p q : Equiv.Perm (Fin N)) : (A22 p q).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [A22,Matrix.add_apply,star_trivial]
  have hp : permMatrix22 p.symm j i = permMatrix22 p i j := by simpa using permTranspose22 p.symm i j
  have hq : permMatrix22 q.symm j i = permMatrix22 q i j := by simpa using permTranspose22 q.symm i j
  linarith only [permTranspose22 p i j,permTranspose22 q i j,hp,hq]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.mulPerm22 {N : ℕ} (p : Equiv.Perm (Fin N)) (f : Fin N → ℝ) (i : Fin N) :
    (permMatrix22 p *ᵥ f) i = f (p i) := by
  simp only [Matrix.mulVec,dotProduct,permMatrix22,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq]
  simp

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.twoEigenvectors22 (n : ℕ) (p q : Equiv.Perm (Fin (n+2))) (hp : p 0 = 0) (hq : q 0 = 0) :
    4 ≤ orderedEig (hermitian22 p q) 1 := by
  let N := n+2
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => if i=0 then 1 else 0)
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => if i=0 then 0 else 1)
  have hu : u ≠ 0 := by intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin N) => x 0) h; simp [u] at this
  have hv : v ≠ 0 := by intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin N) => x 1) h; simp [v,N] at this
  have huv : ⟪u,v⟫ = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 0 <;> simp [u,v,hi]
  have hFix (r : Equiv.Perm (Fin N)) (hr : r 0 = 0) (i : Fin N) : r i = 0 ↔ i = 0 :=
    ⟨fun hh => r.injective (hh.trans hr.symm),fun hh => hh.symm ▸ hr⟩
  have hp' : p.symm 0=0 := p.symm_apply_eq.mpr hp.symm
  have hq' : q.symm 0=0 := q.symm_apply_eq.mpr hq.symm
  have hcoord (f : Fin N → ℝ) (i : Fin N) :
      ((A22 p q).toEuclideanLin (WithLp.toLp 2 f)) i = f (p i)+f (p.symm i)+f (q i)+f (q.symm i) := by
    change ((A22 p q) *ᵥ f) i = _
    simp only [A22,Matrix.add_mulVec,Pi.add_apply,mulPerm22]
  have hU : (A22 p q).toEuclideanLin u = (4:ℝ) • u := by
    ext i
    change ((A22 p q).toEuclideanLin u) i = _
    rw [show u = WithLp.toLp 2 (fun i => if i=0 then 1 else 0) by rfl,hcoord]
    by_cases hi : i = 0 <;>
      norm_num [PiLp.smul_apply,hFix p hp,hFix p.symm hp',hFix q hq,hFix q.symm hq',hi]
  have hV : (A22 p q).toEuclideanLin v = (4:ℝ) • v := by
    ext i
    change ((A22 p q).toEuclideanLin v) i = _
    rw [show v = WithLp.toLp 2 (fun i => if i=0 then 0 else 1) by rfl,hcoord]
    by_cases hi : i = 0 <;>
      norm_num [PiLp.smul_apply,hFix p hp,hFix p.symm hp',hFix q hq,hFix q.symm hq',hi]
  have hR (x : EuclideanSpace ℝ (Fin N)) (hx : x ≠ 0)
      (he : (A22 p q).toEuclideanLin x = (4:ℝ) • x) : rayleigh29 (A22 p q).toEuclideanLin x = 4 := by
    rw [rayleigh29,he,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have h := lemma29 n (hermitian22 p q) hu hv huv (by rw [hU,real_inner_smul_left,huv,mul_zero])
  rwa [hR u hu hU,hR v hv hV,min_self] at h

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.fixesZero22 (N : ℕ) [NeZero N] : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun p => p 0 = 0

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.fixedZeroEquiv22 (n : ℕ) :
    {p : Equiv.Perm (Fin (n+1)) // p 0=0} ≃ Equiv.Perm (Fin n) where
  toFun p := (Equiv.Perm.decomposeFin p.val).2
  invFun q := ⟨Equiv.Perm.decomposeFin.symm (0,q),by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.decomposeFin.injective
    rw [Equiv.apply_symm_apply]
    have h0 := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin p.val).1
      (Equiv.Perm.decomposeFin p.val).2
    rw [Prod.mk.eta,Equiv.symm_apply_apply] at h0
    exact Prod.ext (p.property.symm.trans h0) rfl
  right_inv q := by simp

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.fixesZeroCard22 (n : ℕ) : (fixesZero22 (n+1)).card = n.factorial := by
  unfold fixesZero22
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (fixedZeroEquiv22 n),Fintype.card_perm,Fintype.card_fin]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020SpectrumReadback.Pairs22 (n : ℕ) := Equiv.Perm (Fin (n+2)) × Equiv.Perm (Fin (n+2))

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020SpectrumReadback.good22 (n : ℕ) (η : ℝ) : Finset (Pairs22 n) := by
  classical
  exact Finset.univ.filter fun p =>
    orderedEig (hermitian22 p.1 p.2) 1 ≤ 4-η ∧
      -orderedEig (hermitian22 p.1 p.2) (Fin.last (n+1)) ≤ 4-η

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020SpectrumReadback.goodProb22 (n : ℕ) (η : ℝ) : ℝ :=
  ((good22 n η).card:ℝ) / Fintype.card (Pairs22 n)

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.goodProbUpper22 (n : ℕ) (η : ℝ) (hη : 0 < η) :
    goodProb22 n η ≤ 1-1/((n:ℝ)+2)^2 := by
  classical
  let bad := (fixesZero22 (n+2)) ×ˢ (fixesZero22 (n+2))
  have hdis : Disjoint (good22 n η) bad := by
    refine Finset.disjoint_left.mpr (fun p hg hb => ?_)
    have hh := Finset.mem_filter.mp hg
    have hbad := Finset.mem_product.mp hb
    have hp := (Finset.mem_filter.mp hbad.1).2
    have hq := (Finset.mem_filter.mp hbad.2).2
    linarith [hh.2.1,twoEigenvectors22 n p.1 p.2 hp hq]
  have hc := Finset.card_le_card (Finset.subset_univ ((good22 n η) ∪ bad))
  rw [Finset.card_union_of_disjoint hdis,Finset.card_univ] at hc
  have hb : bad.card = ((n+1).factorial)^2 := by simp [bad,Finset.card_product,fixesZeroCard22,pow_two]
  have hn : Fintype.card (Pairs22 n) = ((n+2).factorial)^2 := by simp [Fintype.card_perm,pow_two]
  have hpos : (0:ℝ) < Fintype.card (Pairs22 n) := by rw [hn]; positivity
  have hcast : ((good22 n η).card:ℝ) + bad.card ≤ Fintype.card (Pairs22 n) := by exact_mod_cast hc
  have hprob : goodProb22 n η + (bad.card:ℝ)/Fintype.card (Pairs22 n) ≤ 1 := by
    unfold goodProb22
    rw [← add_div]
    exact (div_le_one hpos).2 hcast
  have hratio : (bad.card:ℝ)/Fintype.card (Pairs22 n) = 1/((n:ℝ)+2)^2 := by
    rw [hb,hn,show (n+2).factorial = (n+2)*(n+1).factorial from Nat.factorial_succ _]
    push_cast
    field_simp
  linarith


open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.printedLemma22AtFour : Prop :=
  ∃ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    |goodProb22 n η - (1-1/((n:ℝ)+2)^3)| ≤ C/((n:ℝ)+2)^6

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.refutePrintedLemma22AtFour : ¬ printedLemma22AtFour := by
  rintro ⟨η,hη,C,_,n₀,h⟩
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let n := max n₀ m
  let N : ℝ := (n:ℝ)+2
  have hN : 0 < N := by dsimp [N]; positivity
  have h1N : 1 ≤ N := by
    dsimp [N]
    have : (0:ℝ) ≤ n := by positivity
    linarith
  have hNC : C < N-1 := by
    have hmN : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ m)
    dsimp [N]
    linarith
  have hf := (abs_le.mp (h n (le_max_left n₀ m))).1
  have hu := goodProbUpper22 n η hη
  have hh : 1/N^2 ≤ 1/N^3+C/N^6 := by dsimp [N]; linarith only [hf,hu]
  have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ N^6 by positivity)
  have hleft : 1/N^2*N^6 = N^4 := by field_simp
  have hright : (1/N^3+C/N^6)*N^6 = N^3+C := by field_simp
  rw [hleft,hright] at hprod
  have hN3 : 1 ≤ N^3 := one_le_pow₀ h1N
  have hs := mul_le_mul_of_nonneg_right hN3 (sub_nonneg.mpr h1N)
  nlinarith only [hprod,hs,hNC]





open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020SpectrumReadback.PermSamples (m n : ℕ) := Fin m → Equiv.Perm (Fin (n+2))

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.regularAdj {m n : ℕ} (p : PermSamples m n) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  ∑ j, (permMatrix22 (p j) + permMatrix22 (p j).symm)

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.regularAdj_hermitian {m n : ℕ} (p : PermSamples m n) :
    (regularAdj p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [regularAdj, Matrix.sum_apply, Matrix.add_apply, star_trivial]
  exact Finset.sum_congr rfl fun j _ => by
    rw [permTranspose22 (p j) x y, permTranspose22 (p j).symm x y, Equiv.symm_symm, add_comm]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.spectralGapEvent22 {m n : ℕ} (η : ℝ) (p : PermSamples m n) : Prop :=
  max (orderedEig (regularAdj_hermitian p) 1)
    (-orderedEig (regularAdj_hermitian p) (Fin.last (n+1))) ≤ (2*m : ℕ) - η

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.equalityEvent22 {m n : ℕ} (p : PermSamples m n) : Prop :=
  orderedEig (regularAdj_hermitian p) 1 = (2*m : ℕ)

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020SpectrumReadback.permutationProbability {m n : ℕ} (P : PermSamples m n → Prop) : ℝ := by
  classical
  exact (((Finset.univ : Finset (PermSamples m n)).filter P).card : ℝ) / Fintype.card (PermSamples m n)


open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020SpectrumReadback.printedLemma22 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ η : ℝ, 0 < η ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |permutationProbability (spectralGapEvent22 (m := m) (n := n) η) -
        (1 - 1 / ((n : ℝ) + 2) ^ (2*m-1))| ≤ C / ((n : ℝ) + 2) ^ (4*m-2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |permutationProbability (equalityEvent22 (m := m) (n := n)) -
        1 / ((n : ℝ) + 2) ^ (2*m-1)| ≤ C / ((n : ℝ) + 2) ^ (4*m-2))

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.regularAdj_two {n : ℕ} (p : PermSamples 2 n) :
    regularAdj p = A22 (p 0) (p 1) := by
  rw [regularAdj, Fin.sum_univ_two]
  simp only [A22, add_assoc]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.sameOrderedEig22 {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    orderedEig hA = orderedEig hB := by subst B; rfl

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.probabilityAtFour22 (n : ℕ) (η : ℝ) :
    permutationProbability (spectralGapEvent22 (m := 2) (n := n) η) = goodProb22 n η := by
  classical
  let e : PermSamples 2 n ≃ Pairs22 n := finTwoArrowEquiv _
  have hE (p : PermSamples 2 n) : spectralGapEvent22 η p ↔ e p ∈ good22 n η := by
    have hEq := sameOrderedEig22 (regularAdj_two p) (regularAdj_hermitian p) (hermitian22 (p 0) (p 1))
    simp [spectralGapEvent22, good22, e, hEq, max_le_iff, finTwoArrowEquiv]
  have hCard : ((Finset.univ : Finset (PermSamples 2 n)).filter (spectralGapEvent22 η)).card =
      (good22 n η).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    exact Fintype.card_congr (e.subtypeEquiv hE)
  rw [permutationProbability, goodProb22, hCard, Fintype.card_congr e]

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020SpectrumReadback.refutePrintedLemma22 : ¬ printedLemma22 := by
  intro h
  obtain ⟨η, hη, hFirst, _⟩ := h 2 (by decide)
  exact refutePrintedLemma22AtFour ⟨η, hη, by simpa only [probabilityAtFour22] using hFirst⟩






open scoped BigOperators Matrix RealInnerProductSpace in
structure Friedman0405020GraphReadback.Graph (nv ne : ℕ) where
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv
  label : Fin ne → Bool

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.degree {nv ne : ℕ} (G : Graph nv ne) (v : Fin nv) : ℕ :=
  (Finset.univ.filter (fun e => G.src e = v)).card +
    (Finset.univ.filter (fun e => G.dst e = v)).card

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.pruned {nv ne : ℕ} (G : Graph nv ne) : Prop := ∀ v, degree G v ≠ 1
open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.order (nv ne : ℕ) : ℤ := (ne:ℤ) - nv

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.includes {nv ne mv me : ℕ} (X : Graph nv ne) (Y : Graph mv me)
    (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me) : Prop :=
  ∀ e, fv (X.src e) = Y.src (fe e) ∧ fv (X.dst e) = Y.dst (fe e) ∧ X.label e = Y.label (fe e)

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.proper {nv ne mv me : ℕ} (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me) : Prop :=
  ¬ Function.Surjective fv ∨ ¬ Function.Surjective fe

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.Adj {nv ne : ℕ} (G : Graph nv ne) (u v : Fin nv) : Prop :=
  ∃ e, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.connected {nv ne : ℕ} (G : Graph nv ne) : Prop :=
  ∃ root, ∀ v, Relation.ReflTransGen (Adj G) root v

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.realized {nv ne : ℕ} (G : Graph nv ne) : Prop :=
  ∃ p q : Equiv.Perm (Fin nv), ∀ e, (if G.label e then q else p) (G.src e) = G.dst e

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.printedLemma410 : Prop :=
  ∀ (nv ne mv me : ℕ) (X : Graph nv ne) (Y : Graph mv me) (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me),
    pruned X → pruned Y → includes X Y fv fe →
      order nv ne ≤ order mv me ∧ (proper fv fe → order nv ne < order mv me)

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.triangle : Graph 3 3 := ⟨![0,1,2],![1,2,0],![false,false,false]⟩
open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.triangleAndIsolate : Graph 4 3 := ⟨![0,1,2],![1,2,0],![false,false,false]⟩
open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.twoTriangles : Graph 6 6 :=
  ⟨![0,1,2,3,4,5],![1,2,0,4,5,3],![false,false,false,false,false,false]⟩

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.refutePrintedLemma410 : ¬ printedLemma410 := by
  intro h
  have hle := (h 3 3 4 3 triangle triangleAndIsolate (Fin.castAddEmb 1) (Function.Embedding.refl _)
    (by unfold pruned; decide) (by unfold pruned; decide) (by unfold includes; decide)).1
  norm_num [order] at hle

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.refuteStrictLemma410WithoutIsolates :
    ∃ (X : Graph 3 3) (Y : Graph 6 6) (fv : Fin 3 ↪ Fin 6) (fe : Fin 3 ↪ Fin 6),
      (∀ v, 2 ≤ degree X v) ∧ (∀ v, 2 ≤ degree Y v) ∧ includes X Y fv fe ∧
        proper fv fe ∧ ¬ (order 3 3 < order 6 6) := by
  refine ⟨triangle,twoTriangles,Fin.castAddEmb 3,Fin.castAddEmb 3,
    by decide,by decide,by unfold includes; decide,Or.inl ?_,by decide⟩
  intro hs
  obtain ⟨x,hx⟩ := hs 3
  fin_cases x <;> contradiction

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.componentCondition {nv ne : ℕ} (G : Graph nv ne) (side : Fin nv → Bool) : Prop :=
  (∃ u v, side u = false ∧ side v = true ∧ ∀ w,
    Relation.ReflTransGen (Adj G) (if side w then v else u) w) ∧
  (∀ e, side (G.src e) = side (G.dst e))

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.componentOrder {nv ne : ℕ} (G : Graph nv ne) (side : Fin nv → Bool) (b : Bool) : ℤ :=
  ((Finset.univ.filter (fun e => side (G.src e) = b)).card:ℤ) -
    (Finset.univ.filter (fun v => side v = b)).card

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.delete {nv ne : ℕ} (G : Graph nv (ne+1)) (e : Fin (ne+1)) : Graph nv ne :=
  ⟨G.src ∘ e.succAbove, G.dst ∘ e.succAbove, G.label ∘ e.succAbove⟩

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.printedLemma49 : Prop :=
  ∀ (nv ne : ℕ) (G : Graph nv (ne+1)) (e : Fin (ne+1)) (side : Fin nv → Bool),
    pruned G → componentCondition (delete G e) side → ∀ b, 0 ≤ componentOrder (delete G e) side b

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.twoSides : Fin 4 → Bool := ![false,false,false,true]

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.twoSidesWitness : componentCondition (delete triangleAndIsolate (2:Fin 3)) twoSides := by
  refine ⟨⟨0,3,by decide,by decide,?_⟩,by decide⟩
  intro w
  fin_cases w
  · change Relation.ReflTransGen _ (0:Fin 4) 0
    exact Relation.ReflTransGen.refl
  · change Relation.ReflTransGen _ (0:Fin 4) 1
    exact Relation.ReflTransGen.single ⟨0,by decide⟩
  · change Relation.ReflTransGen _ (0:Fin 4) 2
    have h01 : Adj (delete triangleAndIsolate (2:Fin 3)) 0 1 := ⟨0,by decide⟩
    exact (Relation.ReflTransGen.single h01).tail ⟨1,by decide⟩
  · change Relation.ReflTransGen _ (3:Fin 4) 3
    exact Relation.ReflTransGen.refl

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.refutePrintedLemma49 : ¬ printedLemma49 := by
  intro h
  have he := h 4 2 triangleAndIsolate 2 twoSides (by unfold pruned; decide) twoSidesWitness true
  have hneg : componentOrder (delete triangleAndIsolate (2:Fin 3)) twoSides true = -1 := by decide
  rw [hneg] at he
  norm_num at he

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.printedLemma411 : Prop :=
  ∀ (nv ne mv me : ℕ) (X : Graph nv ne) (Y : Graph mv me)
    (fv₁ fv₂ : Fin nv ↪ Fin mv) (fe₁ fe₂ : Fin ne ↪ Fin me),
    realized X → connected X → connected Y → includes X Y fv₁ fe₁ → includes X Y fv₂ fe₂ →
      (∀ v, (∃ x, fv₁ x = v) ∨ (∃ x, fv₂ x = v)) →
      (∀ e, (∃ x, fe₁ x = e) ∨ (∃ x, fe₂ x = e)) → proper fv₁ fe₁ → order nv ne < order mv me

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.tangle411 : Graph 4 4 := ⟨![0,1,2,0],![1,2,0,3],![false,false,false,true]⟩
open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.union411 : Graph 5 5 := ⟨![0,1,2,0,1],![1,2,0,3,4],![false,false,false,true,true]⟩
open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020GraphReadback.rotate411 : Fin 4 ↪ Fin 5 :=
  ⟨![1,2,0,4],by intro a b; fin_cases a <;> fin_cases b <;> decide⟩

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.tangleRealized411 : realized tangle411 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.swap 0 3,?_⟩
  decide

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.unionRealized411 : realized union411 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.swap 1 4 * Equiv.swap 0 3,?_⟩
  decide

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.tangleConnected411 : connected tangle411 := by
  refine ⟨0,fun v => ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0,by decide⟩
  · exact Relation.ReflTransGen.single ⟨2,by decide⟩
  · exact Relation.ReflTransGen.single ⟨3,by decide⟩

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.unionConnected411 : connected union411 := by
  refine ⟨0,fun v => ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0,by decide⟩
  · exact Relation.ReflTransGen.single ⟨2,by decide⟩
  · exact Relation.ReflTransGen.single ⟨3,by decide⟩
  · have h01 : Adj union411 0 1 := ⟨0,by decide⟩
    exact (Relation.ReflTransGen.single h01).tail ⟨4,by decide⟩

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020GraphReadback.refutePrintedLemma411 : ¬ printedLemma411 := by
  intro h
  have hlt := h 4 4 5 5 tangle411 union411 (Fin.castAddEmb 1) rotate411
    (Fin.castAddEmb 1) rotate411 tangleRealized411 tangleConnected411 unionConnected411
    (by unfold includes; decide) (by unfold includes; decide) (by decide) (by decide) (Or.inl ?_)
  · norm_num [order] at hlt
  · intro hs
    obtain ⟨v,hv⟩ := hs 4
    fin_cases v <;> contradiction






open Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020ChebyshevReadback.q23 (d : ℝ) : ℕ → ℝ[X]
  | 0 => C (d/(d-1))
  | 1 => X
  | n+2 => X*q23 d (n+1)-C (d-1)*q23 d n

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.qOne23 (d : ℝ) : q23 d 1 = X := rfl

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.qTwo23 (d : ℝ) (hd : 1 < d) : q23 d 2 = X^2-C d := by
  have h : (d-1)*(d/(d-1)) = d := by field_simp
  simp only [q23,← C_mul,h,pow_two]

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020ChebyshevReadback.trig23 (d θ : ℝ) (n : ℕ) : ℝ :=
  (√(d-1))^n*(2/(d-1)*Real.cos ((n:ℝ)*θ) +
    (d-2)/(d-1)*(Real.sin (((n:ℝ)+1)*θ)/Real.sin θ))

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.cosStep23 (x θ : ℝ) :
    Real.cos (x+θ) = 2*Real.cos θ*Real.cos x-Real.cos (x-θ) := by
  rw [Real.cos_add,Real.cos_sub]
  ring

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.sinStep23 (x θ : ℝ) :
    Real.sin (x+θ) = 2*Real.cos θ*Real.sin x-Real.sin (x-θ) := by
  rw [Real.sin_add,Real.sin_sub]
  ring

open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.trigStep23 (d θ : ℝ) (hd : 1 < d) (n : ℕ) :
    trig23 d θ (n+2) = (2*√(d-1)*Real.cos θ)*trig23 d θ (n+1)-(d-1)*trig23 d θ n := by
  have hs : (√(d-1))^2 = d-1 := Real.sq_sqrt (by linarith)
  have hc0 : (((n:ℝ)+1)*θ)-θ = (n:ℝ)*θ := by ring
  have hc2 : (((n:ℝ)+1)*θ)+θ = (((n:ℝ)+2)*θ) := by ring
  have hs0 : (((n:ℝ)+1+1)*θ)-θ = (((n:ℝ)+1)*θ) := by ring
  have hs2 : (((n:ℝ)+1+1)*θ)+θ = (((n:ℝ)+2+1)*θ) := by ring
  have hc := cosStep23 (((n:ℝ)+1)*θ) θ
  have hsin := sinStep23 (((n:ℝ)+1+1)*θ) θ
  rw [hc0,hc2] at hc
  rw [hs0,hs2] at hsin
  unfold trig23
  push_cast
  rw [hc,hsin,pow_add (√(d-1)) n 2,pow_succ (√(d-1)) n]
  linear_combination (norm := ring_nf)
    (-(√(d-1))^n * (2/(d-1)*Real.cos ((n:ℝ)*θ) +
      (d-2)/(d-1)*(Real.sin (((n:ℝ)+1)*θ)/Real.sin θ))) * hs


open Friedman0405020ChebyshevReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020ChebyshevReadback.qTrig23 (d θ : ℝ) (hd : 1 < d) (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    (q23 d n).eval (2*√(d-1)*Real.cos θ) = trig23 d θ n := by
  have hd0 : d-1 ≠ 0 := by linarith
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [q23,trig23,hθ]
    field_simp
    ring
  | one =>
    simp only [q23,eval_X,trig23,Nat.cast_one,pow_one,one_mul]
    rw [show (1:ℝ)+1=2 by norm_num,Real.sin_two_mul]
    field_simp
    ring
  | more n h0 h1 =>
    rw [q23,eval_sub,eval_mul,eval_mul,eval_X,eval_C,h0,h1,trigStep23 d θ hd]






open Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
structure Friedman0405020FiniteTypesReadback.Endpoints (nv ne : ℕ) where
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.adjacent {nv ne : ℕ} (G : Endpoints nv ne) (v w : Fin nv) : Prop :=
  ∃ e, (G.src e = v ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = v)

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.connected {nv ne : ℕ} (G : Endpoints nv ne) : Prop :=
  ∃ u, ∀ v, Relation.ReflTransGen (adjacent G) u v

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.order (nv ne : ℕ) : ℤ := (ne : ℤ) - nv

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.edgeCrosses48 {nv ne : ℕ} (G : Endpoints nv ne) (hc : connected G)
    (S : Finset (Fin nv)) (i o : Fin nv) (hi : i ∈ S) (ho : o ∉ S) :
    ∃ e, (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.dst e ∈ S ∧ G.src e ∉ S) := by
  classical
  by_contra h
  have he (e : Fin ne) : G.src e ∈ S ↔ G.dst e ∈ S := by
    constructor
    · intro hs
      by_contra ht
      exact h ⟨e, Or.inl ⟨hs, ht⟩⟩
    · intro ht
      by_contra hs
      exact h ⟨e, Or.inr ⟨ht, hs⟩⟩
  obtain ⟨root, hr⟩ := hc
  have hp (v : Fin nv) : root ∈ S ↔ v ∈ S := by
    induction hr v with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
      · exact ih.trans (he e)
      · exact ih.trans (he e).symm
  exact ho ((hp o).mp ((hp i).mpr hi))

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.verticesAddAtMostEdges48 {nv ne : ℕ} (G : Endpoints nv ne) (hc : connected G)
    (S : Finset (Fin nv)) (T : Finset (Fin ne)) (hS : S.Nonempty)
    (hST : ∀ e ∈ T, G.src e ∈ S ∧ G.dst e ∈ S) :
    nv + T.card ≤ ne + S.card := by
  classical
  have aux (m : ℕ) : ∀ (S : Finset (Fin nv)) (T : Finset (Fin ne)), nv - S.card = m →
      S.Nonempty → (∀ e ∈ T, G.src e ∈ S ∧ G.dst e ∈ S) → nv + T.card ≤ ne + S.card := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S T hm hS hST
      by_cases hFull : S = Finset.univ
      · rw [hFull, Finset.card_univ, Fintype.card_fin]
        have ht : T.card ≤ ne := le_trans (Finset.card_le_univ T) (by simp)
        omega
      · have ho : ∃ o, o ∉ S := by
          by_contra! h
          exact hFull (Finset.eq_univ_of_forall h)
        obtain ⟨i, hi⟩ := hS
        obtain ⟨o, ho⟩ := ho
        obtain ⟨e, he⟩ := edgeCrosses48 G hc S i o hi ho
        have advance (i o : Fin nv) (hi : i ∈ S) (ho : o ∉ S)
            (he : (G.src e = i ∧ G.dst e = o) ∨ (G.dst e = i ∧ G.src e = o)) :
            nv + T.card ≤ ne + S.card := by
          have heT : e ∉ T := by
            intro heT
            obtain ⟨hs, ht⟩ := hST e heT
            rcases he with ⟨_, h⟩ | ⟨_, h⟩
            · exact ho (h ▸ ht)
            · exact ho (h ▸ hs)
          have hin : ∀ f ∈ insert e T, G.src f ∈ insert o S ∧ G.dst f ∈ insert o S := by
            intro f hf
            rcases Finset.mem_insert.mp hf with rfl | hf
            · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact ⟨Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
              · rw [h1, h2]; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hi⟩
            · exact ⟨Finset.mem_insert_of_mem (hST f hf).1, Finset.mem_insert_of_mem (hST f hf).2⟩
          have hoC : (insert o S).card ≤ nv := le_trans (Finset.card_le_univ _) (by simp)
          have hSmall : nv - (insert o S).card < m := by
            rw [Finset.card_insert_of_notMem ho] at hoC ⊢
            omega
          have h := ih _ hSmall (insert o S) (insert e T) rfl
            ⟨o, Finset.mem_insert_self _ _⟩ hin
          rw [Finset.card_insert_of_notMem ho, Finset.card_insert_of_notMem heT] at h
          omega
        rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · exact advance (G.src e) (G.dst e) hs ht (Or.inl ⟨rfl, rfl⟩)
        · exact advance (G.dst e) (G.src e) ht hs (Or.inr ⟨rfl, rfl⟩)
  exact aux _ S T rfl hS hST


open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.lemma48 : Prop :=
  ∀ nv ne mv me : ℕ, ∀ X : Endpoints nv ne, ∀ G : Endpoints mv me,
    0 < nv → connected G → ∀ (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me),
      (∀ e, fv (X.src e) = G.src (fe e) ∧ fv (X.dst e) = G.dst (fe e)) →
      order nv ne ≤ order mv me

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.proveLemma48 : lemma48 := by
  intro nv ne mv me X G hn hc fv fe hfg
  let S := (Finset.univ : Finset (Fin nv)).map fv
  let T := (Finset.univ : Finset (Fin ne)).map fe
  have hS : S.Nonempty :=
    ⟨fv ⟨0, hn⟩, Finset.mem_map.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  have hST : ∀ e ∈ T, G.src e ∈ S ∧ G.dst e ∈ S := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    exact ⟨Finset.mem_map.mpr ⟨X.src f, Finset.mem_univ _, (hfg f).1⟩,
      Finset.mem_map.mpr ⟨X.dst f, Finset.mem_univ _, (hfg f).2⟩⟩
  have h := verticesAddAtMostEdges48 G hc S T hS hST
  simp only [S, T, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  unfold order
  omega

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.degree {nv ne : ℕ} (G : Endpoints nv ne) (v : Fin nv) : ℕ :=
  (Finset.univ.filter fun e => G.src e = v).card +
  (Finset.univ.filter fun e => G.dst e = v).card

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.isType {nv ne : ℕ} (G : Endpoints nv ne) : Prop :=
  connected G ∧ ∀ v, v.val ≠ 0 → 3 ≤ degree G v

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020FiniteTypesReadback.NumberedType := Σ nv : ℕ, Σ ne : ℕ, Endpoints nv ne

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.endpointEquiv (nv ne : ℕ) :
    Endpoints nv ne ≃ (Fin ne → Fin nv) × (Fin ne → Fin nv) :=
  ⟨fun G => (G.src, G.dst), fun x => ⟨x.1, x.2⟩, fun ⟨_,_⟩ => rfl, fun ⟨_,_⟩ => rfl⟩

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
instance Friedman0405020FiniteTypesReadback.finiteEndpoints (nv ne : ℕ) : Fintype (Endpoints nv ne) :=
  Fintype.ofEquiv _ (endpointEquiv nv ne).symm

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.countSources {v e : ℕ} (f : Fin e → Fin v) :
    (∑ a : Fin v, (Finset.univ.filter (fun b => f b = a)).card) = e := by
  classical
  have h (a : Fin v) :
      (Finset.univ.filter (fun b => f b = a)).card = ∑ b : Fin e, if f b = a then 1 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.typeSize {nv ne : ℕ} (G : Endpoints nv ne) (hG : isType G)
    (R : ℕ) (hr : order nv ne ≤ (R : ℤ)) :
    nv ≤ 2*R+3 ∧ ne ≤ 3*R+3 := by
  classical
  obtain ⟨⟨a, ha⟩, _⟩ := hG.1
  let u : Fin nv := ⟨0, by omega⟩
  have hs : ∑ v ∈ (Finset.univ : Finset (Fin nv)).erase u, 3 ≤
      ∑ v ∈ (Finset.univ : Finset (Fin nv)).erase u, degree G v := by
    refine Finset.sum_le_sum fun v hv => hG.2 v ?_
    intro he
    apply (Finset.mem_erase.mp hv).1
    exact Fin.ext he
  have ht : ∑ v ∈ (Finset.univ : Finset (Fin nv)).erase u, degree G v ≤ ∑ v, degree G v :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hd : (∑ v, degree G v) = 2 * ne := by
    simp only [degree, Finset.sum_add_distrib, countSources]
    omega
  have hu : ((Finset.univ : Finset (Fin nv)).erase u).card = nv - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ u)]
  have hs' : 3 * (nv-1) ≤ 2 * ne := by
    have hh := hs.trans ht
    rw [hd] at hh
    simpa [hu, Nat.mul_comm] using hh
  have ht' : ne ≤ nv + R := by
    have ht'' : (ne : ℤ) ≤ (nv : ℤ) + (R : ℤ) := by unfold order at hr; omega
    exact_mod_cast ht''
  omega


open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
structure Friedman0405020FiniteTypesReadback.NewTypeData (α : Type) (ne : ℕ) where
  first : Fin ne → α
  last : Fin ne → α
  fixed : Fin ne → Option (List α)

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.admissibleData {α : Type} {ne : ℕ} (B : ℝ) (N : NewTypeData α ne) : Prop :=
  ∀ i w, N.fixed i = some w → 0 < w.length ∧ (w.length : ℝ) < B

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020FiniteTypesReadback.theorem520 : Prop :=
  (∀ r : ℝ, 0 < r →
    Set.Finite {T : NumberedType | isType T.2.2 ∧ (order T.1 T.2.1 : ℝ) ≤ r}) ∧
  (∀ (nv ne : ℕ) (T : Endpoints nv ne), isType T →
    ∀ (α : Type) [Fintype α] (B : ℝ), 0 < B →
      Set.Finite {N : NewTypeData α ne | admissibleData B N})

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020FiniteTypesReadback.proveTheorem520 : theorem520 := by
  constructor
  · intro r _
    obtain ⟨R : ℕ, hR⟩ := exists_nat_ge r
    let Bounded := Σ v : Fin (2*R+4), Σ e : Fin (3*R+4), Endpoints v.val e.val
    let unpack (T : Bounded) : NumberedType := ⟨T.1.val, T.2.1.val, T.2.2⟩
    refine (Set.finite_range unpack).subset ?_
    intro T hT
    obtain ⟨nv,ne,G⟩ := T
    change isType G ∧ (order nv ne : ℝ) ≤ r at hT
    have hOrd : order nv ne ≤ (R : ℤ) := by exact_mod_cast (hT.2.trans hR)
    obtain ⟨hv, he⟩ := typeSize G hT.1 R hOrd
    exact ⟨⟨⟨nv, by omega⟩, ⟨ne, by omega⟩, G⟩, rfl⟩
  · intro _ ne _ _ α _ B _
    obtain ⟨R : ℕ, hR⟩ := exists_nat_ge B
    let ShortWord := Σ len : Fin (R+1), Fin len.val → α
    let finiteWords : Fintype ShortWord := by dsimp [ShortWord]; infer_instance
    let decodeWord (w : ShortWord) : List α := List.ofFn w.2
    let decode (N : (Fin ne → α) × (Fin ne → α) × (Fin ne → Option ShortWord)) :
        NewTypeData α ne := ⟨N.1, N.2.1, fun i => (N.2.2 i).map decodeWord⟩
    refine (Set.finite_range decode).subset ?_
    intro N hN
    have hEach (i : Fin ne) : ∃ x : Option ShortWord, x.map decodeWord = N.fixed i := by
      cases h : N.fixed i with
      | none => exact ⟨none, rfl⟩
      | some w =>
        have hw : w.length ≤ R := by
          exact_mod_cast (le_of_lt ((hN i w h).2.trans_le hR))
        exact ⟨some ⟨⟨w.length, by omega⟩, w.get⟩, by simp [decodeWord, List.ofFn_get]⟩
    choose x hx using hEach
    refine ⟨(N.first,N.last,x), ?_⟩
    cases N
    simp only [decode, NewTypeData.mk.injEq, true_and]
    exact funext hx






open Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.Letter (s : ℕ) := Fin s × Bool
open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.Word (s k : ℕ) := Fin k → Letter s
open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.Itinerary (n k : ℕ) := Fin (k + 1) → Fin n

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.source {s n k : ℕ} (w : Word s k) (t : Itinerary n k) (i : Fin k) : Fin n :=
  if (w i).2 then t i.succ else t i.castSucc

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.target {s n k : ℕ} (w : Word s k) (t : Itinerary n k) (i : Fin k) : Fin n :=
  if (w i).2 then t i.castSucc else t i.succ

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.stepPositions {s k : ℕ} (w : Word s k) (j : Fin s) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (w i).1 = j)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.prescribed {s n k : ℕ} (w : Word s k) (t : Itinerary n k) (j : Fin s) : ℕ :=
  ((stepPositions w j).image (source w t)).card

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.visited {n k : ℕ} (t : Itinerary n k) : ℕ := (Finset.univ.image t).card

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.forced {s n k : ℕ} (w : Word s k) (t : Itinerary n k) : ℕ :=
  ∑ j, prescribed w t j

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.order {s n k : ℕ} (w : Word s k) (t : Itinerary n k) : ℤ :=
  (forced w t : ℤ) - visited t

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.satisfying {s n k : ℕ} (w : Word s k) (t : Itinerary n k)
    (j : Fin s) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => ∀ i ∈ stepPositions w j, p (source w t i) = target w t i


open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.walkProbability {s n k : ℕ} (w : Word s k) (t : Itinerary n k) : ℝ :=
  ∏ j, ((satisfying w t j).card : ℝ) / n.factorial

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.walkProbability_nonnegative {s n k : ℕ} (w : Word s k) (t : Itinerary n k) :
    0 ≤ walkProbability w t := by
  unfold walkProbability
  exact Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)


open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.symmetrized {s n k : ℕ} (w : Word s k) (t : Itinerary n k) : ℝ :=
  (n.descFactorial (visited t) : ℝ) * walkProbability w t

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.linearFactor (i : ℕ) : PowerSeries ℝ :=
  1 - PowerSeries.C (i : ℝ) * PowerSeries.X

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.coefficient {s n k : ℕ} (w : Word s k) (t : Itinerary n k) (r : ℕ) : ℝ :=
  PowerSeries.coeff r
    ((∏ i ∈ Finset.range (visited t), linearFactor i) *
      (∏ j, ∏ i ∈ Finset.range (prescribed w t j), (linearFactor i)⁻¹))

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.coefficient_zero {s n k : ℕ} (w : Word s k) (t : Itinerary n k) :
    coefficient w t 0 = 1 := by
  simp [coefficient, linearFactor, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.printedTheorem55 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k →
    ∀ (w : Word s k) (t : Itinerary n k), 0 < walkProbability w t → ∀ q : ℕ, ∃ error : ℝ,
      symmetrized w t = (n : ℝ) ^ (-order w t) *
        ((∑ i ∈ Finset.range (q+1), coefficient w t i / (n : ℝ) ^ i) +
          error / (n : ℝ) ^ (q+1)) ∧
      |error| ≤ Real.exp (((q+1 : ℕ) : ℝ) * (k : ℝ) / ((n : ℝ) - k)) * (k : ℝ) ^ (2*q+2)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.highOrderSum {s n k : ℕ} (w : Word s k) (r : ℕ) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset (Itinerary n k)).filter (fun t => (r : ℤ) ≤ order w t),
    walkProbability w t

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.orderTailBound (n k r : ℕ) : ℝ :=
  (n : ℝ) * k.choose (r+1) * ((k : ℝ) / ((n : ℝ) - k)) ^ (r+1)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.printedLemma57 : Prop :=
  ∀ s r : ℕ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → 0 < k → ∀ w : Word s k,
    highOrderSum (n := n) w r ≤ orderTailBound n k r ∧
    (k ≤ n / 2 → orderTailBound n k r ≤ C * (k : ℝ) ^ (2*r+2) * (n : ℝ) ^ (-(r : ℤ)))

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.refutePrintedLemma57 : ¬ printedLemma57 := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 2 (by decide)
  let w : Word 2 3 := fun _ => (0, false)
  have hb := (hC 2 3 (by decide) (by decide) w).1
  have hNN : 0 ≤ highOrderSum (n := 2) w 2 :=
    Finset.sum_nonneg fun t _ => walkProbability_nonnegative w t
  have hR : orderTailBound 2 3 2 = -54 := by norm_num [orderTailBound]
  rw [hR] at hb
  linarith

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.permMapsZeroEquiv (n : ℕ) (z : Fin (n+1)) :
    {p : Equiv.Perm (Fin (n+1)) // p 0 = z} ≃ Equiv.Perm (Fin n) where
  toFun p := (Equiv.Perm.decomposeFin p.1).2
  invFun q := ⟨Equiv.Perm.decomposeFin.symm (z,q), by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.decomposeFin.injective
    rw [Equiv.apply_symm_apply]
    have hz := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin p.val).1
      (Equiv.Perm.decomposeFin p.val).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at hz
    exact Prod.ext (p.property.symm.trans hz) rfl
  right_inv q := by simp

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.permMapsEquiv (n : ℕ) (a b : Fin (n+1)) :
    {p : Equiv.Perm (Fin (n+1)) // p a = b} ≃ Equiv.Perm (Fin n) :=
  (show {p : Equiv.Perm (Fin (n+1)) // p a = b} ≃ {p : Equiv.Perm (Fin (n+1)) // p 0 = b} from
    { toFun := fun p => ⟨(Equiv.swap 0 a).trans p.1, by simp [p.property]⟩
      invFun := fun p => ⟨(Equiv.swap 0 a).trans p.1, by simp [p.property]⟩
      left_inv := fun p => Subtype.ext (Equiv.ext fun x => by simp)
      right_inv := fun p => Subtype.ext (Equiv.ext fun x => by simp) }).trans (permMapsZeroEquiv n b)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.permMapsCard (n : ℕ) (a b : Fin (n+1)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (n+1)))).filter (fun p => p a = b)).card = n.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (permMapsEquiv n a b), Fintype.card_perm, Fintype.card_fin]

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.word55 : Word 2 8 := ![(0,false),(1,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,false)]
open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.tour55 : Itinerary 7 8 := ![0,1,0,1,0,1,0,1,0]

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.tourCounts55 :
    order word55 tour55 = 0 ∧ visited tour55 = 2 := by decide

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.satisfying55 (j : Fin 2) :
    satisfying word55 tour55 j =
      Finset.univ.filter (fun p : Equiv.Perm (Fin 7) => p ⟨j.val, by omega⟩ = ⟨1-j.val, by omega⟩) := by
  classical
  ext p
  fin_cases j <;>
    simp only [satisfying, Finset.mem_filter, Finset.mem_univ, true_and, stepPositions] <;>
    constructor
  · intro hp
    exact hp 0 (by decide)
  · intro hp i hi
    fin_cases i <;> first | exact hp | exact False.elim (by revert hi; decide)
  · intro hp
    exact hp 1 (by decide)
  · intro hp i hi
    fin_cases i <;> first | exact hp | exact False.elim (by revert hi; decide)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.probability55 : walkProbability word55 tour55 = (1:ℝ)/49 := by
  unfold walkProbability
  simp_rw [satisfying55, permMapsCard 6]
  norm_num [Fin.prod_univ_two, Nat.factorial]

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.expSmall55 : Real.exp (-8) * 64 < 1 := by
  have h := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  have h2 : (2:ℝ) < Real.exp 1 := by linarith
  have h8 := pow_lt_pow_left₀ h2 (by norm_num : (0:ℝ) ≤ 2) (by decide : (8:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at h8
  norm_num only [Nat.cast_ofNat, mul_one] at h8
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  linarith

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.refutePrintedTheorem55 : ¬ printedTheorem55 := by
  intro h
  obtain ⟨err, hEq, hBound⟩ := h 2 7 8 (by decide) (by decide) (by decide)
    word55 tour55 (by rw [probability55]; norm_num) 0
  have hw : symmetrized word55 tour55 = (6:ℝ)/7 := by
    rw [symmetrized, tourCounts55.2, probability55, Nat.cast_descFactorial_two]
    norm_num
  rw [hw, tourCounts55.1] at hEq
  norm_num [coefficient_zero] at hEq hBound
  have hErr : err = -1 := by linarith
  rw [hErr, abs_neg, abs_one] at hBound
  exact (not_le_of_gt expSmall55) hBound






open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.WalkPair (s n k : ℕ) := Word s k × Itinerary n k
open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.Collection (s : ℕ) := (n k : ℕ) → Set (WalkPair s n k)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.symmetricCollection {s : ℕ} (W : Collection s) : Prop :=
  ∀ (n k : ℕ) (x : WalkPair s n k) (p : Equiv.Perm (Fin n)),
    x ∈ W n k → (x.1, p ∘ x.2) ∈ W n k

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.invariantCollection {s : ℕ} (W : Collection s) : Prop :=
  ∀ (n N k : ℕ) (h : n ≤ N) (x : WalkPair s n k), 0 < walkProbability x.1 x.2 →
    (x ∈ W n k ↔ (x.1, Fin.castLE h ∘ x.2) ∈ W N k)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.feasibleCollection {s : ℕ} (W : Collection s) : Prop :=
  ∀ (n k : ℕ) (x : WalkPair s n k), x ∈ W n k → 0 < walkProbability x.1 x.2

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
structure Friedman0405020WalkReadback.Form (s nv ne : ℕ) where
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv
  label : Fin ne → Letter s

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
abbrev Friedman0405020WalkReadback.FormWalk (nv ne k : ℕ) := Itinerary nv k × (Fin k → Fin ne × Bool)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.Form.legal {s nv ne k : ℕ} (F : Form s nv ne) (W : FormWalk nv ne k) : Prop :=
  (W.1 0).val = 0 ∧
  (∀ i, let e := (W.2 i).1
    W.1 i.castSucc = (if (W.2 i).2 then F.dst e else F.src e) ∧
    W.1 i.succ = (if (W.2 i).2 then F.src e else F.dst e)) ∧
  (∃ first : Fin nv → Fin (k+1), StrictMono first ∧
    ∀ v, W.1 (first v) = v ∧ ∀ i, W.1 i = v → first v ≤ i) ∧
  (∃ first : Fin ne → Fin k, StrictMono first ∧
    ∀ e, W.2 (first e) = (e,false) ∧ ∀ i, (W.2 i).1 = e → first e ≤ i)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.Form.trace {s nv ne k : ℕ} (F : Form s nv ne) (W : FormWalk nv ne k) : WalkPair s nv k :=
  (fun i => let l := F.label (W.2 i).1
    (l.1, if (W.2 i).2 then !l.2 else l.2), W.1)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.Form.orientedStart {s nv ne : ℕ} (F : Form s nv ne) (e : Fin ne × Bool) : Fin nv :=
  if e.2 then F.dst e.1 else F.src e.1

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.Form.orientedLetter {s nv ne : ℕ} (F : Form s nv ne) (e : Fin ne × Bool) : Letter s :=
  let l := F.label e.1
  (l.1, if e.2 then !l.2 else l.2)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.Form.isForm {s nv ne : ℕ} (F : Form s nv ne) : Prop :=
  Function.Injective (fun e => (F.orientedStart e, F.orientedLetter e)) ∧
  ∃ k : ℕ, ∃ W : FormWalk nv ne k, F.legal W ∧
    0 < walkProbability (F.trace W).1 (F.trace W).2

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.Form.legalWalks {s nv ne : ℕ} (F : Form s nv ne) (k : ℕ) :
    Finset (FormWalk nv ne k) := by
  classical
  exact Finset.univ.filter F.legal


open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def Friedman0405020WalkReadback.Form.classCount {s nv ne : ℕ} (F : Form s nv ne) (W : Collection s) (k : ℕ) : ℕ := by
  classical
  exact (((F.legalWalks k).image F.trace).filter (fun c => c ∈ W nv k)).card

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.printedProposition515 : Prop :=
  ∀ s nv ne k : ℕ, 0 < s → 0 < k → ∀ (F : Form s nv ne), F.isForm →
    ∀ W : Collection s, feasibleCollection W → symmetricCollection W → invariantCollection W →
      F.classCount W k = (F.legalWalks k).card

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.form515 : Form 2 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ => (0,false)⟩
open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
def Friedman0405020WalkReadback.walk515 : FormWalk 1 1 1 := (fun _ => 0, fun _ => (0,false))

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.legal515 : form515.legal walk515 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl,rfl⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a b h
      exact False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) h)
    · intro v
      exact ⟨Subsingleton.elim _ _, fun i _ => Fin.zero_le i⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a b h
      exact False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) h)
    · intro e
      exact ⟨Prod.ext (Subsingleton.elim _ _) rfl, fun i _ => Fin.zero_le i⟩

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.form515_actual : form515.isForm := by
  refine ⟨?_, 1, walk515, legal515, ?_⟩
  · intro ⟨e,b⟩ ⟨f,c⟩ h
    have hbc := congrArg (fun x : Fin 1 × Letter 2 => x.2.2) h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases b <;> cases c <;> first | rfl | simp [Form.orientedLetter, form515] at hbc
  unfold walkProbability
  refine Finset.prod_pos fun j _ => ?_
  have hPerm : (satisfying (form515.trace walk515).1 (form515.trace walk515).2 j).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => Subsingleton.elim _ _⟩⟩
  exact div_pos (by exact_mod_cast hPerm.card_pos) (by norm_num)

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
theorem Friedman0405020WalkReadback.refutePrintedProposition515 : ¬ printedProposition515 := by
  classical
  intro h
  let W : Collection 2 := fun _ _ => ∅
  have hF : feasibleCollection W := by intro _ _ _ h; exact h.elim
  have hS : symmetricCollection W := by intro _ _ _ _ h; exact h.elim
  have hI : invariantCollection W := by intro _ _ _ _ _ _; exact Iff.rfl
  have hEq := h 2 1 1 1 (by decide) (by decide) form515 form515_actual W hF hS hI
  have hNonempty : (form515.legalWalks 1).Nonempty :=
    ⟨walk515, Finset.mem_filter.mpr ⟨Finset.mem_univ _, legal515⟩⟩
  have hPos := hNonempty.card_pos
  have hz : form515.classCount W 1 = 0 := by simp [Form.classCount, W]
  rw [hz] at hEq
  omega







open Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def Friedman0405020PolynomialReadback.coefficientNorm (P : ℝ[X]) : ℝ :=
  (↑(P.support.sup (fun i => Real.toNNReal |P.coeff i|)) : ℝ)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.abs_coeff_le_coefficientNorm (P : ℝ[X]) (i : ℕ) :
    |P.coeff i| ≤ coefficientNorm P := by
  classical
  by_cases hi : i ∈ P.support
  · have h : Real.toNNReal |P.coeff i| ≤ P.support.sup (fun j => Real.toNNReal |P.coeff j|) :=
      Finset.le_sup (f := fun j => Real.toNNReal |P.coeff j|) hi
    simpa only [coefficientNorm, Real.coe_toNNReal', max_eq_left (abs_nonneg (P.coeff i))] using
      NNReal.coe_le_coe.mpr h
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact NNReal.coe_nonneg (P.support.sup (fun j => Real.toNNReal |P.coeff j|))


open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
def Friedman0405020PolynomialReadback.coefficientLimit (series : ℕ → ℝ[X]) (P : ℝ[X]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, coefficientNorm (series n - P) < ε

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def Friedman0405020PolynomialReadback.translatePart (Q : ℝ[X]) (g : ℕ → ℝ) (u n : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.Ico (u+1) (n+1), Q.comp (X - C (r : ℝ)) * C (g r)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
def Friedman0405020PolynomialReadback.printedLemma88 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ C₂ C₂tail : ℝ, 0 < C₂ ∧ 0 < C₂tail ∧
    ∀ (C₁ ρ : ℝ) (g : ℕ → ℝ) (Q : ℝ[X]), ρ < 1 →
      (∀ r : ℕ, |g r| ≤ C₁ * (r : ℝ) ^ D * ρ ^ r) → Q.degree ≤ D →
    (∃ H : ℝ[X], coefficientLimit (translatePart Q g 0) H ∧ H.degree = Q.degree ∧
      coefficientNorm H ≤ C₁ * C₂ * (1-ρ) ^ (-(2*D : ℤ)) * coefficientNorm Q) ∧
    (∀ u : ℕ, 0 < u → ∃ H : ℝ[X], coefficientLimit (translatePart Q g u) H ∧ H.degree = Q.degree ∧
      coefficientNorm H ≤ C₁ * C₂tail * (u : ℝ) ^ (2*D) *
        (1-ρ) ^ (-(2*D : ℤ)) * ρ ^ u * coefficientNorm Q)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.coefficientLimit_of_eventually_constant {f : ℕ → ℝ[X]} {normalize P : ℝ[X]}
    (h : coefficientLimit f P) (hconst : ∃ K : ℕ, ∀ n ≥ K, f n = normalize) : P = normalize := by
  obtain ⟨K, hk⟩ := hconst
  ext i
  by_contra hne
  have ha : 0 < |normalize.coeff i - P.coeff i| := by
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N, hN⟩ := h |normalize.coeff i - P.coeff i| ha
  have hlt := hN (max K N) (le_max_right _ _)
  rw [hk _ (le_max_left _ _)] at hlt
  have hle := abs_coeff_le_coefficientNorm (normalize - P) i
  rw [coeff_sub] at hle
  exact (not_le_of_gt hlt) hle

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def Friedman0405020PolynomialReadback.g88 (r : ℕ) : ℝ := if r=1 then 1/4 else if r=2 then -1/4 else 0

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.g88_bound (r : ℕ) : |g88 r| ≤ (1:ℝ) * (r : ℝ) ^ (1:ℕ) * (1/2 : ℝ)^r := by
  by_cases hr1 : r=1
  · subst r
    norm_num [g88]
  · by_cases hr2 : r=2
    · subst r
      norm_num [g88]
    · simp only [g88, hr1, hr2, ite_false, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg r) _))
        (pow_nonneg (by norm_num) _)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.translatePart88_tail (n : ℕ) (hn : 2 ≤ n) :
    translatePart (X : ℝ[X]) g88 0 n = C (1/4 : ℝ) := by
  classical
  unfold translatePart
  have hsub : ({1,2} : Finset ℕ) ⊆ Finset.Ico (0+1) (n+1) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Ico]
    omega
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      X_comp]
    norm_num [g88]
    ring_nf
    norm_num [← map_mul, ← map_neg, ← map_add]
  · intro r _ hr
    have hr1 : r ≠ 1 := fun he => hr (by simp [he])
    have hr2 : r ≠ 2 := fun he => hr (by simp [he])
    simp [g88, hr1, hr2]

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.refutePrintedLemma88 : ¬ printedLemma88 := by
  intro h
  obtain ⟨C₂,C₂tail,_,_,hh⟩ := h 1 (by decide)
  obtain ⟨⟨H,hLimit,hDegree,_⟩,_⟩ :=
    hh 1 (1/2) g88 X (by norm_num) g88_bound (by simp)
  have hH := coefficientLimit_of_eventually_constant hLimit ⟨2,translatePart88_tail⟩
  rw [hH, degree_C (by norm_num : (1/4 : ℝ) ≠ 0), degree_X] at hDegree
  exact (by decide : ¬ ((0 : WithBot ℕ) = (1 : WithBot ℕ))) hDegree


open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def Friedman0405020PolynomialReadback.compositionWeight {s : ℕ} (ℓ : Fin s → ℕ) (k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin s → Fin (k+1))).filter
    (fun a => (∀ i, 0 < (a i).val) ∧ (∑ i, (a i).val) = k),
    ∏ i, ((a i).val : ℝ) ^ ℓ i

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
def Friedman0405020PolynomialReadback.printedLemma87 : Prop :=
  ∀ s : ℕ, ∀ ℓ : Fin s → ℕ, ∃ Q : ℝ[X], ∀ k : ℕ, s ≤ k →
    compositionWeight ℓ k = Q.eval (k : ℝ)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.compositionWeight_empty (ℓ : Fin 0 → ℕ) (k : ℕ) :
    compositionWeight ℓ k = if k=0 then 1 else 0 := by
  classical
  unfold compositionWeight
  have h (a : Fin 0 → Fin (k+1)) : (∀ i, 0 < (a i).val) ∧ (∑ i, (a i).val) = k ↔ k = 0 := by
    simp only [Fin.forall_fin_zero, Fin.sum_univ_zero, true_and, eq_comm]
  simp only [h, Fin.prod_univ_zero]
  by_cases hk : k=0
  · simp [hk]
  · simp [hk]

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
theorem Friedman0405020PolynomialReadback.refuteEmptyBoundaryLemma87 : ¬ printedLemma87 := by
  intro h
  obtain ⟨Q,hQ⟩ := h 0 Fin.elim0
  have hr (n : ℕ) : Q.IsRoot (((n+1 : ℕ) : ℝ)) := by
    rw [IsRoot, ← hQ (n+1) (Nat.zero_le _), compositionWeight_empty]
    simp
  have hQzero : Q = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => ((n+1 : ℕ) : ℝ)) ?_).mono
    · rintro _ ⟨n,rfl⟩
      exact hr n
    · intro a b h
      change (((a+1 : ℕ) : ℝ)) = (((b+1 : ℕ) : ℝ)) at h
      have he : a+1 = b+1 := by exact_mod_cast h
      omega
  have hbad := hQ 0 (Nat.zero_le _)
  simp [hQzero, compositionWeight_empty] at hbad

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
def Friedman0405020PolynomialReadback.ramanujanOrder (d : ℕ) (α : ℝ) (f : ℕ → ℝ) : Prop :=
  0 < α ∧ ∃ P : ℝ[X], ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    |f k - ((d : ℝ) - 1) ^ k * P.eval (k : ℝ)| ≤ C * (k : ℝ) ^ C * α ^ k

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def Friedman0405020PolynomialReadback.convolution (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 k, f j * g (k-j)

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
def Friedman0405020PolynomialReadback.theorem72 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f g : ℕ → ℝ), α < (d : ℝ) - 1 →
    ramanujanOrder d α f → ramanujanOrder d α g → ramanujanOrder d α (convolution f g)






open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.ramanujanPrincipalWitness (d : ℕ) (α : ℝ) (f : ℕ → ℝ) (P : ℝ[X]) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    |f k - ((d : ℝ)-1)^k * P.eval (k : ℝ)| ≤ C*(k : ℝ)^C*α^k

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.definition71Uniqueness : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f : ℕ → ℝ) (P Q : ℝ[X]), 0 < α → α < (d : ℝ)-1 →
    ramanujanPrincipalWitness d α f P → ramanujanPrincipalWitness d α f Q →
    ∀ k : ℕ, 0 < k →
      ((d : ℝ)-1)^k * P.eval (k : ℝ) = ((d : ℝ)-1)^k * Q.eval (k : ℝ) ∧
      f k - ((d : ℝ)-1)^k * P.eval (k : ℝ) = f k - ((d : ℝ)-1)^k * Q.eval (k : ℝ)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.ramanujanErrorTendsToZero {d : ℕ} {α : ℝ} {f : ℕ → ℝ} {P : ℝ[X]}
    (hα : 0 < α) (hαb : α < (d : ℝ)-1) (hf : ramanujanPrincipalWitness d α f P) :
    Tendsto (fun k : ℕ => f k / (((d : ℝ)-1)^k) - P.eval (k : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := hf
  let b := (d : ℝ)-1
  let q := α/b
  have hb : 0 < b := lt_trans hα hαb
  have hq : 0 < q := div_pos hα hb
  have hq1 : q < 1 := (div_lt_one hb).2 hαb
  have hExpo : Tendsto (fun k : ℕ => C*(k : ℝ)^C*q^k) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (-Real.log q)
      (neg_pos.mpr (Real.log_neg hq hq1))).comp tendsto_natCast_atTop_atTop
    have he (k : ℕ) : Real.exp (-(-Real.log q) * k) = q^k := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq]
    simpa only [Function.comp_apply, he, mul_assoc, mul_zero] using h.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hExpo
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hp : 0 < b^k := pow_pos hb _
  have hd : f k/b^k - P.eval (k : ℝ) = (f k - b^k*P.eval (k : ℝ))/b^k := by
    field_simp
  change |f k/b^k - P.eval (k : ℝ)| ≤ C*(k : ℝ)^C*q^k
  rw [hd, abs_div, abs_of_pos hp, show q=α/b from rfl, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hbound k (by omega)) hp.le

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.proveDefinition71Uniqueness : definition71Uniqueness := by
  intro d α f P Q hα hb hP hQ k hk
  have hlim := (ramanujanErrorTendsToZero hα hb hQ).sub
    (ramanujanErrorTendsToZero hα hb hP)
  have he : (fun j : ℕ =>
      (f j/(((d : ℝ)-1)^j)-Q.eval (j : ℝ))-(f j/(((d : ℝ)-1)^j)-P.eval (j : ℝ))) =
      (fun j : ℕ => (P-Q).eval (j : ℝ)) := by
    funext j
    rw [Polynomial.eval_sub]
    ring
  rw [he,sub_zero] at hlim
  have hdeg : (P-Q).degree ≤ 0 := by
    by_contra! h
    have hTop := (Polynomial.abs_tendsto_atTop_iff.mpr h).comp tendsto_natCast_atTop_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hlim.abs hTop
  have hconst := Polynomial.degree_le_zero_iff.mp hdeg
  have heval : (fun j : ℕ => (P-Q).eval (j : ℝ)) = fun _ => (P-Q).coeff 0 := by
    funext j
    conv_lhs => rw [hconst]
    simp
  rw [heval] at hlim
  have hc : (P-Q).coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hpq : P = Q := sub_eq_zero.mp (by rw [hconst,hc,map_zero])
  subst Q
  exact ⟨rfl,rfl⟩

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.ramanujanAddition : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f g : ℕ → ℝ),
    ramanujanOrder d α f → ramanujanOrder d α g →
    ramanujanOrder d α (fun k => f k + g k)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.proveRamanujanAddition : ramanujanAddition := by
  intro d α f g hf hg
  obtain ⟨hα,P,C,hC,hf⟩ := hf
  obtain ⟨_,Q,D,hD,hg⟩ := hg
  refine ⟨hα,P+Q,C+D,by positivity,fun k hk => ?_⟩
  let v := ((d : ℝ)-1)^k
  have hK : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hC' : (k : ℝ)^C ≤ (k : ℝ)^(C+D) :=
    Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hD' : (k : ℝ)^D ≤ (k : ℝ)^(C+D) :=
    Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  change |f k + g k - v*(P+Q).eval (k : ℝ)| ≤ _
  rw [Polynomial.eval_add, mul_add]
  have he : f k + g k - (v*P.eval (k : ℝ) + v*Q.eval (k : ℝ)) =
      (f k-v*P.eval (k : ℝ)) + (g k-v*Q.eval (k : ℝ)) := by ring
  rw [he]
  calc
    _ ≤ |f k-v*P.eval (k : ℝ)|+|g k-v*Q.eval (k : ℝ)| := abs_add_le ..
    _ ≤ C*(k : ℝ)^C*α^k + D*(k : ℝ)^D*α^k := add_le_add (hf k hk) (hg k hk)
    _ ≤ C*(k : ℝ)^(C+D)*α^k + D*(k : ℝ)^(C+D)*α^k :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' hC.le)
        (pow_nonneg hα.le k)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD' hD.le) (pow_nonneg hα.le k))
    _ = _ := by ring





open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020PolynomialReadback.Tuple (b : ℕ) := Fin b → ℕ

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.below (b t : ℕ) : Finset (Fin b) := Finset.univ.filter (fun j => j.val < t)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.beyond (b t : ℕ) : Finset (Fin b) := Finset.univ.filter (fun j => t ≤ j.val)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.tupleSum {b : ℕ} (A : Finset (Fin b)) (x : Tuple b) : ℕ := ∑ i ∈ A, x i

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.fixedLengthsValid {b : ℕ} (t B : ℕ) (fixed : Tuple b) : Prop :=
  ∀ j ∈ beyond b t, 0 < fixed j ∧ fixed j < B

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.lengthsValid {b : ℕ} (t B : ℕ) (fixed a : Tuple b) : Prop :=
  (∀ j, 0 < a j) ∧ (∀ j ∈ below b t, B ≤ a j) ∧ (∀ j ∈ beyond b t, a j = fixed j)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.betaCondition {b : ℕ} (u : ℕ) (β : Tuple b → ℝ) : Prop :=
  (∀ a a', (∀ j ∈ beyond b u, a j = a' j) → β a = β a') ∧
   ∃ C : ℝ, 0 < C ∧ ∀ a, |β a| ≤ C * (tupleSum (beyond b u) a : ℝ) ^ C

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.vectorSummand {b : ℕ} (d u : ℕ) (ℓ : Tuple b)
    (β : Tuple b → ℝ) (a : Tuple b) : ℝ :=
  ((d : ℝ)-1) ^ tupleSum (below b u) a *
    (∏ i ∈ below b u, (a i : ℝ) ^ ℓ i) * β a

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.vectorFunction {b : ℕ} (d t u B : ℕ) (ℓ fixed m : Tuple b)
    (β : Tuple b → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin b → Fin (k+1))).filter
    (fun a => lengthsValid t B fixed (fun j => (a j).val) ∧ (∑ j, (a j).val * m j) = k),
      vectorSummand d u ℓ β (fun j => (a j).val)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.principalWitness (d : ℕ) (α : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    |f k - ((d : ℝ)-1) ^ k * P.eval (k : ℝ)| ≤ C * (k : ℝ) ^ C * α ^ k


open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.printedTheorem85 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ nv b t u : ℕ, u ≤ t → t ≤ b →
    ∀ T : Friedman0405020FiniteTypesReadback.Endpoints nv b,
      Friedman0405020FiniteTypesReadback.isType T →
    ∀ (ℓ : Tuple b) (β : Tuple b → ℝ), betaCondition u β →
      ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, 0 < B → ∀ fixed m : Tuple b,
        fixedLengthsValid t B fixed → (∀ j, 0 < m j) →
      let M₁ := (tupleSum (below b t) m : ℝ)
      let M₂ := (tupleSum (beyond b t) m : ℝ)
      let f := vectorFunction d t u B ℓ fixed m β
      ∃ P : ℝ[X], principalWitness d (Real.sqrt ((d : ℝ)-1)) P f ∧
        coefficientNorm P ≤ c * ((d : ℝ)-1) ^ ((-(B : ℝ)*M₁ - M₂ + c)/2) ∧
        ∀ k : ℕ, 0 < k →
          |f k - ((d : ℝ)-1)^k * P.eval (k : ℝ)| ≤ c * (k : ℝ)^c *
            ((d : ℝ)-1) ^ (((k : ℝ) - (B : ℝ)*M₁ - M₂ + (B : ℝ)*c)/2)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.twoLoops85 : Friedman0405020FiniteTypesReadback.Endpoints 1 2 :=
  ⟨fun _ => 0, fun _ => 0⟩

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.twoLoopsType85 : Friedman0405020FiniteTypesReadback.isType twoLoops85 := by
  refine ⟨⟨0, fun v => ?_⟩, fun v hv => ?_⟩
  · have he : v = 0 := Subsingleton.elim _ _
    subst v
    exact Relation.ReflTransGen.refl
  · exact False.elim (hv (Fin.val_eq_zero v))

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.below_two85 : below 2 1 = {(0 : Fin 2)} := by decide
open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.beyond_two85 : beyond 2 1 = {(1 : Fin 2)} := by decide

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.beta85 (a : Tuple 2) : ℝ := a 1

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.beta85_valid : betaCondition 1 beta85 := by
  constructor
  · intro a a' h
    simp [beta85, h 1 (by rw [beyond_two85]; simp)]
  · refine ⟨1, by norm_num, fun a => ?_⟩
    simp [beta85, tupleSum, beyond_two85, abs_of_nonneg (Nat.cast_nonneg (a 1) : (0:ℝ) ≤ a 1)]

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.f85 (B k : ℕ) : ℝ :=
  vectorFunction 4 1 1 B (fun _ : Fin 2 => 0) (fun _ => 1) (fun _ => 1) beta85 k

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.f85_tail (B k : ℕ) (hk : B+1 ≤ k) (hB : 0 < B) :
    f85 B k = (3:ℝ)^k * (1/3) := by
  classical
  have hK : 1 ≤ k := by omega
  let v₀ : Fin (k+1) := ⟨k-1, by omega⟩
  let v₁ : Fin (k+1) := ⟨1, by omega⟩
  let A : Fin 2 → Fin (k+1) := ![v₀,v₁]
  let walks := Finset.univ.filter (fun (a : Fin 2 → Fin (k+1)) =>
    lengthsValid 1 B (fun _ => 1) (fun j => (a j).val) ∧ (∑ j, (a j).val * 1) = k)
  have hA : A ∈ walks := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      fin_cases j
      · change 0 < k-1
        omega
      · exact Nat.zero_lt_one
    · simpa [below_two85, A, v₀] using (show B ≤ k-1 by omega)
    · simp [beyond_two85, A, v₁]
    · simp [Fin.sum_univ_two, A, v₀, v₁]
      omega
  have hall (x : Fin 2 → Fin (k+1)) (hx : x ∈ walks) : x = A := by
    have hs := (Finset.mem_filter.mp hx).2.2
    have hf := (Finset.mem_filter.mp hx).2.1.2.2 1 (by rw [beyond_two85]; simp)
    have h0 : (x 0).val = k-1 := by simp [Fin.sum_univ_two, hf] at hs; omega
    funext j
    fin_cases j
    · exact Fin.ext h0
    · exact Fin.ext hf
  unfold f85 vectorFunction
  change (∑ a ∈ walks, vectorSummand 4 1 (fun _ => 0) beta85 (fun j => (a j).val)) = _
  rw [Finset.sum_eq_single_of_mem A hA (fun x hx hne => (hne (hall x hx)).elim)]
  simp [vectorSummand, below_two85, tupleSum, beta85, A, v₀, v₁]
  have hK' : k = (k-1)+1 := by omega
  conv_rhs => rw [hK', pow_succ]
  ring

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.coefficient85 (B : ℕ) (hB : 0 < B) (P : ℝ[X])
    (hp : principalWitness 4 (Real.sqrt (4-1)) P (f85 B)) : (1:ℝ)/3 ≤ coefficientNorm P := by
  obtain ⟨C,hC,hPc⟩ := hp
  let q : ℝ := Real.sqrt 3 / 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hpos := Real.sqrt_nonneg (3:ℝ)
    dsimp [q]
    nlinarith
  have hEv : ∀ᶠ k : ℕ in atTop,
      |P.eval (k : ℝ) - 1/3| ≤ C*(k : ℝ)^C*q^k := by
    filter_upwards [eventually_ge_atTop (B+1)] with k hk
    have hb := hPc k (by omega)
    norm_num only [Nat.cast_ofNat, show (4:ℝ)-1=3 by norm_num] at hb
    rw [f85_tail B k hk hB, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)^k),
      abs_sub_comm] at hb
    have hDiv : |P.eval (k : ℝ)-1/3| ≤ (C*(k : ℝ)^C*Real.sqrt 3 ^ k)/(3:ℝ)^k :=
      (le_div_iff₀ (by positivity : 0 < (3:ℝ)^k)).2 (by rwa [mul_comm |P.eval (k : ℝ)-1/3|])
    simpa only [q, div_pow, ← mul_div_assoc] using hDiv
  have hExpo : Tendsto (fun k : ℕ => C*(k : ℝ)^C*q^k) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (-Real.log q)
      (neg_pos.mpr (Real.log_neg hq hq1))).comp tendsto_natCast_atTop_atTop
    have he (k : ℕ) : Real.exp (-(-Real.log q) * k) = q^k := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq]
    simpa only [Function.comp_apply, he, mul_assoc, mul_zero] using hh.const_mul C
  have hz : Tendsto (fun k : ℕ => |P.eval (k : ℝ)-1/3|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hEv hExpo
  have hQ : Tendsto (fun k : ℕ => P.eval (k : ℝ)) atTop (𝓝 (1/3)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hz
  have hdeg : P.degree ≤ 0 := by
    by_contra! h
    have hup := (Polynomial.abs_tendsto_atTop_iff.mpr h).comp tendsto_natCast_atTop_atTop
    exact not_tendsto_atTop_of_tendsto_nhds (hQ.abs) hup
  have hPC : P = Polynomial.C (P.coeff 0) := degree_le_zero_iff.mp hdeg
  have hval : P.coeff 0 = 1/3 := by
    have he : (fun k : ℕ => P.eval (k : ℝ)) = fun _ => P.coeff 0 := by
      funext k
      conv_lhs => rw [hPC]
      simp
    rw [he] at hQ
    exact tendsto_nhds_unique (tendsto_const_nhds) hQ
  have hCoeff := abs_coeff_le_coefficientNorm P 0
  rw [hval, abs_of_pos (by norm_num : 0 < (1:ℝ)/3)] at hCoeff
  exact hCoeff

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.refutePrintedTheorem85 : ¬ printedTheorem85 := by
  intro h
  obtain ⟨c,hc,hUniform⟩ := h 4 (by decide) (by decide) 1 2 1 1 (by decide) (by decide)
    twoLoops85 twoLoopsType85 (fun _ => 0) beta85 beta85_valid
  let A := Real.log (1/(3*c)) / Real.log 3
  obtain ⟨B,hB⟩ := exists_nat_gt (c + 2 + 2*|A|)
  have hB2 : 1 < B := by
    have hn : (1:ℝ) < B := by linarith [abs_nonneg A]
    exact_mod_cast hn
  obtain ⟨P,hP,hBound,_⟩ := hUniform B (by omega) (fun _ => 1) (fun _ => 1)
    (by intro _ _; exact ⟨Nat.zero_lt_one, hB2⟩) (fun _ => Nat.zero_lt_one)
  have hLower := coefficient85 B (by omega) P hP
  have hExpo : ((-(B : ℝ)-1+c)/2) < A := by linarith [neg_abs_le A]
  have hbase : (1:ℝ) < 3 := by norm_num
  have hpos : (0:ℝ) < 3 := by norm_num
  have hb : (3:ℝ) ^ ((-(B : ℝ)-1+c)/2) < 1/(3*c) := by
    have he := (Real.rpow_lt_rpow_left_iff hbase).2 hExpo
    have ha : (3:ℝ)^A = 1/(3*c) := by
      rw [Real.rpow_def_of_pos hpos]
      dsimp [A]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos hbase))]
      rw [Real.exp_log (by positivity)]
    exact ha ▸ he
  have hsmall := mul_lt_mul_of_pos_left hb hc
  have he : c*(1/(3*c)) = 1/3 := by field_simp
  rw [he] at hsmall
  simp [tupleSum, below_two85, beyond_two85] at hBound
  norm_num at hBound
  linarith


open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.remainderLengthsValid {b : ℕ} (split t B : ℕ) (fixed a : Tuple b) : Prop :=
  (∀ j ∈ below b split, a j = 0) ∧
  (∀ j ∈ beyond b split, 0 < a j) ∧
  (∀ j, split ≤ j.val → j.val < t → B ≤ a j) ∧
  (∀ j ∈ beyond b t, a j = fixed j)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.remainderFunction {b : ℕ} (d split t u B : ℕ) (fixed m : Tuple b)
    (β : Tuple b → ℝ) (r : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin b → Fin (r+1))).filter
    (fun a => remainderLengthsValid split t B fixed (fun j => (a j).val) ∧
      (∑ j ∈ beyond b split, (a j).val * m j) = r),
      ((d : ℝ)-1) ^ (∑ j ∈ below b u ∩ beyond b split, (a j).val) * β (fun j => (a j).val)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.printedLemma86 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ nv b t : ℕ, t ≤ b →
    ∀ T : Friedman0405020FiniteTypesReadback.Endpoints nv b,
      Friedman0405020FiniteTypesReadback.isType T →
    ∀ B : ℕ, 0 < B → ∀ fixed : Tuple b, fixedLengthsValid t B fixed →
    ∃ c : ℝ, 0 < c ∧ ∀ split u : ℕ, split ≤ u → u ≤ t →
      ∀ β : Tuple b → ℝ, betaCondition u β →
      ∀ m : Tuple b, (∀ j, 0 < m j) →
      (∀ j ∈ below b split, m j = 1) →
      (∀ j, split ≤ j.val → j.val < u → 2 ≤ m j) → ∀ r : ℕ,
      let M₁ := (tupleSum (below b t) m : ℝ)
      let M₂ := (tupleSum (beyond b t) m : ℝ)
      |remainderFunction d split t u B fixed m β r| ≤ c * (r : ℝ)^c *
        ((d : ℝ)-1)^(((r : ℝ)-(B : ℝ)*M₁-M₂+(B : ℝ)*c)/2)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.oneLoop86 : Friedman0405020FiniteTypesReadback.Endpoints 1 1 :=
  ⟨fun _ => 0, fun _ => 0⟩

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.oneLoopType86 : Friedman0405020FiniteTypesReadback.isType oneLoop86 := by
  refine ⟨⟨0, fun v => ?_⟩, fun v hv => ?_⟩
  · have he : v = 0 := Subsingleton.elim _ _
    subst v
    exact Relation.ReflTransGen.refl
  · exact False.elim (hv (Fin.val_eq_zero v))

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.beta86 (A : ℝ) (a : Tuple 1) : ℝ := A * a 0

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.beta86_valid (A : ℝ) (hA : 1 ≤ A) : betaCondition 0 (beta86 A) := by
  constructor
  · intro a a' h
    unfold beta86
    rw [h 0 (by simp [beyond])]
  · refine ⟨A, by linarith, fun a => ?_⟩
    have he : tupleSum (beyond 1 0) a = a 0 := by simp [tupleSum, beyond]
    rw [he, beta86, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    by_cases ha : a 0 = 0
    · simp [ha, Real.zero_rpow (ne_of_gt (by linarith : 0 < A))]
    · have h1 : (1:ℝ) ≤ a 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hA

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.remainder86 (A : ℝ) :
    remainderFunction 4 0 0 0 2 (fun _ : Fin 1 => 1) (fun _ => 1) (beta86 A) 1 = A := by
  classical
  let a : Fin 1 → Fin 2 := fun _ => 1
  unfold remainderFunction
  rw [Finset.sum_eq_single a]
  · simp [a, below, beta86]
  · intro x hx hxa
    have he := (Finset.mem_filter.mp hx).2.1.2.2.2 0 (by simp [beyond])
    exact (hxa (funext fun j => Fin.ext (by rw [Subsingleton.elim j 0]; exact he))).elim
  · intro ha
    exact (ha (by simp [a, remainderLengthsValid, below, beyond])).elim

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.refuteUniformReadingLemma86 : ¬ printedLemma86 := by
  intro h
  obtain ⟨c,hc,hh⟩ := h 4 (by decide) (by decide) 1 1 0 (by decide) oneLoop86 oneLoopType86
    2 (by decide) (fun _ => 1) (fun _ _ => ⟨Nat.zero_lt_one, Nat.lt_succ_self 1⟩)
  let A := c*(3:ℝ)^c + 1
  have hA : 1 ≤ A := by
    dsimp [A]
    have ha : 0 ≤ c * (3:ℝ)^c := by positivity
    linarith
  have hr := hh 0 0 (by decide) (by decide) (beta86 A) (beta86_valid A hA)
    (fun _ => 1) (fun _ => Nat.zero_lt_one) (by intro _ _; rfl) (by intro j _ hj; omega) 1
  rw [remainder86 A, abs_of_nonneg (by linarith : 0 ≤ A)] at hr
  simp [tupleSum, below, beyond] at hr
  dsimp [A] at hr
  
  ring_nf at hr
  linarith







open Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
structure Friedman0405020TangleReadback.PairedGraph (V E : Type) where
  source : E → V
  opposite : E → E
  opposite_involutive : Function.Involutive opposite

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.target {V E : Type} (G : PairedGraph V E) (e : E) : V :=
  G.source (G.opposite e)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.adjacent {V E : Type} (G : PairedGraph V E) (v w : V) : Prop :=
  ∃ e, G.source e = v ∧ G.target e = w

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.connected {V E : Type} (G : PairedGraph V E) : Prop :=
  ∃ root, ∀ v, Relation.ReflTransGen G.adjacent root v

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.edgePairSetoid {V E : Type} (G : PairedGraph V E) : Setoid E where
  r := fun e f => f = e ∨ f = G.opposite e
  iseqv := by
    refine ⟨fun e => Or.inl rfl, ?_, ?_⟩
    · intro e f h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (G.opposite_involutive e).symm
    · intro e f g h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (G.opposite_involutive e)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.PairedGraph.order {V E : Type} (G : PairedGraph V E) : ℤ :=
  (Nat.card (Quotient G.edgePairSetoid) : ℤ) - Nat.card V

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.PairedGraph.nonbacktracking {V E : Type} (G : PairedGraph V E) : Matrix E E ℂ := by
  classical
  exact fun e f => if G.target e = G.source f ∧ G.opposite e ≠ f then 1 else 0


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.PairedGraph.irredRadius {V E : Type} [Fintype E] (G : PairedGraph V E) : ℝ :=
  sSup (insert 0 {r | ∃ z : ℂ, ∃ f : E → ℂ,
    f ≠ 0 ∧ G.nonbacktracking *ᵥ f = z • f ∧ r = ‖z‖})

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.includes {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F) : Prop :=
  ∃ (v : V ↪ W) (e : E ↪ F),
    (∀ a, v (G.source a) = H.source (e a)) ∧
    (∀ a, e (G.opposite a) = H.opposite (e a))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.supercritical {V E : Type} [Fintype E] (G : PairedGraph V E) (d : ℕ) : Prop :=
  Real.sqrt ((d : ℝ)-1) ≤ G.irredRadius

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.PairedGraph.foldDeletion {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F)
    (u v : V) (drop : E) : Prop :=
  ∃ (q : V → W) (a : {e : E // e ≠ drop ∧ e ≠ G.opposite drop} ≃ F),
    Function.Surjective q ∧
    (∀ x y, q x = q y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
    (∀ e, H.source (a e) = q (G.source e.val)) ∧
    (∀ e f, f.val = G.opposite e.val → H.opposite (a e) = a f)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.lemma67 : Prop :=
  ∀ (V E W F : Type) [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (e : E),
    let u := G.source e
    let v := G.target e
    u ≠ v → G.foldDeletion H u v e → G.irredRadius ≤ H.irredRadius

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.lemma69 : Prop :=
  ∀ (V E W F : Type) [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (u v w : V) (e f drop : E),
    u ≠ v → u ≠ w → v ≠ w → ¬ G.adjacent u v →
    G.source e = w → G.target e = u → G.source f = w → G.target f = v →
    (drop = e ∨ drop = G.opposite e ∨ drop = f ∨ drop = G.opposite f) →
    G.foldDeletion H u v drop → G.irredRadius ≤ H.irredRadius


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.permutationGraph {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) :
    PairedGraph (Fin n) ((Fin s × Fin n) × Bool) where
  source e := if e.2 then p e.1.1 e.1.2 else e.1.2
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨q,d⟩ => by cases d <;> rfl


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.matchingGraph {d n : ℕ} (p : Fin d → Equiv.Perm (Fin n))
    (hp : ∀ j, Function.Involutive (p j)) : PairedGraph (Fin n) (Fin d × Fin n) where
  source e := e.2
  opposite e := (e.1, p e.1 e.2)
  opposite_involutive := fun e => Prod.ext rfl (hp e.1 e.2)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.isFullCycle {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, ∃ k : ℕ, (p ^ k) a = b

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
inductive Friedman0405020TangleReadback.Model where
  | permutations | cyclicPermutations | matchings | nearMatchings


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.realizable (model : Model) (d : ℕ) {V E : Type} (G : PairedGraph V E) : Prop :=
  match model with
  | .permutations => ∃ (n : ℕ) (p : Fin (d/2) → Equiv.Perm (Fin n)),
      0 < n ∧ G.includes (permutationGraph p)
  | .cyclicPermutations => ∃ (n : ℕ) (p : Fin (d/2) → Equiv.Perm (Fin n)),
      0 < n ∧ (∀ j, isFullCycle (p j)) ∧ G.includes (permutationGraph p)
  | .matchings => ∃ (n : ℕ) (p : Fin d → Equiv.Perm (Fin n))
      (h : ∀ j, Function.Involutive (p j)),
      0 < n ∧ Even n ∧ (∀ j a, p j a ≠ a) ∧ G.includes (matchingGraph p h)
  | .nearMatchings => ∃ (n : ℕ) (p : Fin d → Equiv.Perm (Fin n))
      (h : ∀ j, Function.Involutive (p j)),
      0 < n ∧ Odd n ∧ (∀ j, ∃! a, p j a = a) ∧ G.includes (matchingGraph p h)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.supercriticalOrders (model : Model) (d : ℕ) : Set ℤ :=
  {r | ∃ (v e : ℕ) (G : PairedGraph (Fin v) (Fin e)),
    G.connected ∧ realizable model d G ∧ G.supercritical d ∧ G.order = r}

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.theorem68 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    IsLeast (supercriticalOrders .permutations d) (⌈(Real.sqrt ((d : ℝ)-1)+1)/2⌉ - 1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.theorem610 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    IsLeast (supercriticalOrders .cyclicPermutations d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.theorem611 : Prop :=
  ∀ d : ℕ, 3 ≤ d → IsLeast (supercriticalOrders .matchings d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.theorem612 : Prop :=
  ∀ d : ℕ, 3 ≤ d → IsLeast (supercriticalOrders .nearMatchings d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)






open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.PairedGraph.rowWeighted {V E : Type} [Fintype E] (G : PairedGraph V E)
    (w : E → ℝ) (i : E) : ℝ := by
  classical
  exact ∑ j, if G.target i = G.source j ∧ G.opposite i ≠ j then w j else 0

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.PairedGraph.irredRadius_of_positive_vector {V E : Type} [Fintype E] [Nonempty E]
    (G : PairedGraph V E) (r : ℝ) (hr : 0 ≤ r) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    (hRow : ∀ i, G.rowWeighted w i = r*w i) : G.irredRadius = r := by
  classical
  let A := G.nonbacktracking
  let B : Set ℝ := insert 0 {u | ∃ z : ℂ, ∃ f : E → ℂ,
    f ≠ 0 ∧ A *ᵥ f = z • f ∧ u = ‖z‖}
  have hBound (u : ℝ) (hu : u ∈ B) : u ≤ r := by
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hr
    obtain ⟨z,f,hf,hAz,rfl⟩ := hu
    obtain ⟨e,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset E)
      (fun e => ‖f e‖ / w e) Finset.univ_nonempty
    let R := ‖f e‖ / w e
    have hR : 0 ≤ R := div_nonneg (norm_nonneg _) (hw e).le
    have hAll (a : E) : ‖f a‖ ≤ R*w a := (div_le_iff₀ (hw a)).mp (he a (Finset.mem_univ _))
    have hp : 0 < ‖f e‖ := by
      by_contra! hh
      have he0 : ‖f e‖ = 0 := le_antisymm hh (norm_nonneg _)
      apply hf
      funext a
      have hfa := hAll a
      change ‖f a‖ ≤ (‖f e‖ / w e) * w a at hfa
      simp [he0] at hfa
      exact hfa
    have hcalc : ‖z‖ * ‖f e‖ ≤ r * ‖f e‖ := by
      calc
        ‖z‖ * ‖f e‖ = ‖(A *ᵥ f) e‖ := by
          rw [hAz, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ∑ j, if G.target e = G.source j ∧ G.opposite e ≠ j then ‖f j‖ else 0 := by
          change ‖∑ j, A e j * f j‖ ≤ _
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : G.target e = G.source j ∧ G.opposite e ≠ j
          · simp [A, PairedGraph.nonbacktracking, hj]
          · simp [A, PairedGraph.nonbacktracking, hj]
        _ ≤ ∑ j, if G.target e = G.source j ∧ G.opposite e ≠ j then R*w j else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split
          · exact hAll j
          · exact le_rfl
        _ = R*G.rowWeighted w e := by
          unfold PairedGraph.rowWeighted
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split <;> simp
        _ = r*‖f e‖ := by
          rw [hRow]
          dsimp [R]
          rw [mul_comm r (w e), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (hw e)), mul_comm]
    exact le_of_mul_le_mul_right hcalc hp
  have hMem : r ∈ B := by
    apply Set.mem_insert_iff.mpr
    right
    let f (i : E) : ℂ := (w i : ℂ)
    refine ⟨(r : ℂ), f, ?_, ?_, by simp [abs_of_nonneg hr]⟩
    · intro hf
      obtain ⟨e⟩ := ‹Nonempty E›
      have h := congrFun hf e
      change ((w e : ℝ) : ℂ) = 0 at h
      have he : w e = 0 := by exact_mod_cast h
      exact (ne_of_gt (hw e)) he
    · funext e
      change (∑ j, A e j * (w j : ℂ)) = (r : ℂ)*(w e : ℂ)
      have hAux (j : E) : A e j * (w j : ℂ) =
          ((if G.target e = G.source j ∧ G.opposite e ≠ j then w j else 0 : ℝ) : ℂ) := by
        by_cases hj : G.target e = G.source j ∧ G.opposite e ≠ j
        · simp [A, PairedGraph.nonbacktracking, hj]
        · simp [A, PairedGraph.nonbacktracking, hj]
      simp_rw [hAux]
      rw [← Complex.ofReal_sum]
      change ((G.rowWeighted w e : ℝ) : ℂ) = (r : ℂ)*(w e : ℂ)
      rw [hRow, Complex.ofReal_mul]
  change sSup B = r
  exact le_antisymm (csSup_le ⟨r,hMem⟩ hBound) (le_csSup ⟨r,hBound⟩ hMem)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.degree6Graph : PairedGraph (Fin 3) (Fin 5 × Bool) where
  source e := if e.2 then 1 else if e.1.val < 3 then 0 else 2
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨i,b⟩ => by cases b <;> rfl

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.upper6 : ℝ := (5 + Real.sqrt 57)/2
open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.radius6 : ℝ := Real.sqrt upper6

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.upper6_gt_six : 6 < upper6 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 57)
  have hn := Real.sqrt_nonneg 57
  unfold upper6
  nlinarith

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.radius6_pos : 0 < radius6 := Real.sqrt_pos.2 (by linarith [upper6_gt_six])

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.radius6_sq : radius6^2 = upper6 :=
  Real.sq_sqrt (by linarith [upper6_gt_six])

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.upper6_char : upper6^2 - 5*upper6 - 8 = 0 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 57)
  unfold upper6
  nlinarith

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.degree6Weight (e : Fin 5 × Bool) : ℝ :=
  if e.2 then
    if e.1.val < 3 then 4/radius6 else (upper6-4)/radius6
  else if e.1.val < 3 then 2 else upper6-4

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6Row (e : Fin 5 × Bool) :
    degree6Graph.rowWeighted degree6Weight e = radius6*degree6Weight e := by
  have A : 4/radius6 + 4/radius6 + ((upper6-4)/radius6 + (upper6-4)/radius6) =
      radius6*2 := by
    field_simp [ne_of_gt radius6_pos]
    nlinarith [radius6_sq]
  have B : 4/radius6 + 4/radius6 + (4/radius6 + (upper6-4)/radius6) =
      radius6*(upper6-4) := by
    field_simp [ne_of_gt radius6_pos]
    nlinarith [radius6_sq, upper6_char, congrArg (fun x : ℝ => x*upper6) radius6_sq]
  have H₁ : 2+2 = radius6*(4/radius6) := by field_simp [ne_of_gt radius6_pos]; ring
  have H₂ : upper6-4 = radius6*((upper6-4)/radius6) := by field_simp [ne_of_gt radius6_pos]
  obtain ⟨e,b⟩ := e
  fin_cases e <;> cases b <;>
    norm_num [PairedGraph.rowWeighted, degree6Weight, PairedGraph.target, degree6Graph,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ] <;> ring_nf at A B H₁ H₂ ⊢ <;>
    first | exact A | exact B | exact H₁ | exact H₂

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6RadiusExactly :
    degree6Graph.irredRadius = Real.sqrt ((5 + Real.sqrt 57)/2) := by
  apply PairedGraph.irredRadius_of_positive_vector _ radius6 (radius6_pos.le)
    degree6Weight _ degree6Row
  intro ⟨e,b⟩
  have hu : 0 < upper6-4 := by linarith [upper6_gt_six]
  have hden := radius6_pos
  unfold degree6Weight
  split <;> split <;> positivity

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.printedDegree6Identification : Prop :=
  degree6Graph.irredRadius = (5 + Real.sqrt 57)/2

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.refutePrintedDegree6Identification : ¬ printedDegree6Identification := by
  intro h
  have he : radius6 = upper6 := degree6RadiusExactly.symm.trans h
  nlinarith [radius6_sq, upper6_gt_six]

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6StillSupercritical : Real.sqrt 5 < degree6Graph.irredRadius := by
  rw [degree6RadiusExactly]
  change Real.sqrt 5 < Real.sqrt upper6
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [upper6_gt_six])

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.degree6Cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6FullCycle : isFullCycle degree6Cycle := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.degree6ArcCode (e : Fin 5 × Bool) : (Fin 3 × Fin 3) × Bool :=
  if h : e.1.val < 3 then ((⟨e.1.val, h⟩, 0), e.2)
  else ((⟨e.1.val-3, by omega⟩, 1), !e.2)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6ArcCode_injective : Function.Injective degree6ArcCode := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h₁ := congrArg (fun f : (Fin 3 × Fin 3) × Bool => f.1.1.val) h
  have h₂ := congrArg (fun f : (Fin 3 × Fin 3) × Bool => f.1.2.val) h
  have h₃ := congrArg (fun f : (Fin 3 × Fin 3) × Bool => f.2) h
  simp only [degree6ArcCode] at h₁ h₂ h₃
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
    simp [hi,hj] at h₁ h₂ h₃
  · exact Prod.ext (Fin.ext h₁) h₃
  · have hsub : i.val-3 = j.val-3 := h₁
    have hs : i.val = j.val := by omega
    exact Prod.ext (Fin.ext hs) h₃

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.degree6Realizable : realizable .cyclicPermutations 6 degree6Graph := by
  refine ⟨3, fun _ => degree6Cycle, by decide, fun _ => degree6FullCycle,
    Function.Embedding.refl (Fin 3), ⟨degree6ArcCode,degree6ArcCode_injective⟩, ?_, ?_⟩
  · rintro ⟨i,a⟩
    fin_cases i <;> cases a <;> decide
  · rintro ⟨i,a⟩
    fin_cases i <;> cases a <;> decide





open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.squareWalk : PairedGraph (Fin 4) (Fin 4 × Bool) where
  source e := if e.2 then e.1 + 1 else e.1
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨i,b⟩ => by cases b <;> rfl

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.identifyOuter (v : Fin 4) : Fin 3 :=
  if v = 3 then 2 else if v = 1 then 1 else 0

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020TangleReadback.RemainingSquareArcs := {e : Fin 4 × Bool // e.1 ≠ 1}

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.afterFold : PairedGraph (Fin 3) RemainingSquareArcs where
  source e := identifyOuter (squareWalk.source e.val)
  opposite e := ⟨squareWalk.opposite e.val, e.property⟩
  opposite_involutive := by
    intro e
    exact Subtype.ext (squareWalk.opposite_involutive e.val)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.isReducedStep {V E : Type} (G : PairedGraph V E) (e f : E) : Prop :=
  G.target e = G.source f ∧ G.opposite e ≠ f

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.foldOfSquare : squareWalk.foldDeletion afterFold 0 2 (1,false) := by
  refine ⟨identifyOuter, ?_, ?_, ?_, ?_, ?_⟩
  · refine { toFun := fun e => ⟨e.val, ?_⟩
             invFun := fun e => ⟨e.val, ?_⟩
             left_inv := fun e => Subtype.ext rfl
             right_inv := fun e => Subtype.ext rfl }
    · intro h
      rcases e with ⟨⟨i,b⟩,hn,hp⟩
      change i = 1 at h
      subst i
      cases b
      · exact hn rfl
      · exact hp rfl
    · exact ⟨fun h => e.property (congrArg Prod.fst h),
        fun h => e.property (congrArg Prod.fst h)⟩
  · intro x
    fin_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> decide
  · intro e
    rfl
  · intro e f hf
    exact Subtype.ext hf.symm


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.squareFoldBlockObstruction :
    squareWalk.foldDeletion afterFold 0 2 (1,false) ∧
    isReducedStep squareWalk (3,false) (0,false) ∧
    isReducedStep squareWalk (0,false) (1,false) ∧
    isReducedStep squareWalk (1,false) (2,false) ∧
    ∀ e f : RemainingSquareArcs, e.val.1 = 0 → f.val.1 = 0 →
      ¬ isReducedStep afterFold e f := by
  refine ⟨foldOfSquare, ?_, ?_, ?_, ?_⟩
  · constructor <;> decide
  · constructor <;> decide
  · constructor <;> decide
  · rintro ⟨⟨i,b⟩,hi⟩ ⟨⟨j,c⟩,hj⟩ h₁ h₂
    change i = 0 at h₁
    change j = 0 at h₂
    subst i
    subst j
    cases b <;> cases c <;> intro h
    · exact (show (1 : Fin 3) ≠ 0 by decide) h.1
    · exact h.2 rfl
    · exact h.2 rfl
    · exact (show (0 : Fin 3) ≠ 1 by decide) h.1

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.foldReturn2 (s t k : ℕ) := (s+t-1)*(s+t-2)^(k-1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020TangleReadback.refutePrintedFoldComparisonEquality :
    ¬ (∀ s t k : ℕ, 2 ≤ s → 2 ≤ t → 2 ≤ k → Even k →
      foldReturn2 s t 2 * ((s+t-2)^2)^((k-2)/2) * foldReturn2 s t k =
        foldReturn2 s t k) := by
  intro h
  have h₂ := h 2 2 2 (by decide) (by decide) (by decide) ⟨1,rfl⟩
  norm_num [foldReturn2] at h₂





open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020TangleReadback.Sig (s : ℕ) := Fin s × Bool

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.inverseSig {s : ℕ} (x : Sig s) : Sig s := (x.1,!x.2)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
structure Friedman0405020TangleReadback.TaggedGraph (s : ℕ) (V E : Type) extends PairedGraph V E where
  tag : E → Sig s
  tag_opposite : ∀ e, tag (opposite e) = inverseSig (tag e)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020TangleReadback.TangleSet (s : ℕ) := (v e : ℕ) → Set (TaggedGraph s (Fin v) (Fin e))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.TaggedGraph.inclusionOn {s : ℕ} {V E W F : Type}
    (G : TaggedGraph s V E) (H : TaggedGraph s W F) (vSet : Set W) (eSet : Set F) : Prop :=
  ∃ (fv : V ↪ W) (fe : E ↪ F),
    (∀ v, fv v ∈ vSet) ∧
    (∀ e, fe e ∈ eSet ∧ fv (G.source e) = H.source (fe e) ∧
      fe (G.opposite e) = H.opposite (fe e) ∧ G.tag e = H.tag (fe e))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.TaggedGraph.includes {s : ℕ} {V E W F : Type}
    (G : TaggedGraph s V E) (H : TaggedGraph s W F) : Prop :=
  G.inclusionOn H Set.univ Set.univ

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.taggedPermutationGraph {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) :
    TaggedGraph s (Fin n) ((Fin s × Fin n) × Bool) where
  toPairedGraph := permutationGraph p
  tag e := (e.1.1,e.2)
  tag_opposite _ := rfl

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.TaggedGraph.isPermutationTangle {s : ℕ} {V E : Type} (G : TaggedGraph s V E) : Prop :=
  G.toPairedGraph.connected ∧ ∃ (n : ℕ) (p : Fin s → Equiv.Perm (Fin n)), 0 < n ∧
    G.includes (taggedPermutationGraph p)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020TangleReadback.EdgeWalk (V E : Type) (k : ℕ) := (Fin (k+1) → V) × (Fin k → E)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.isWalk {V E : Type} {k : ℕ} (X : EdgeWalk V E k) (G : PairedGraph V E) : Prop :=
  ∀ i, X.1 i.castSucc = G.source (X.2 i) ∧ X.1 i.succ = G.target (X.2 i)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.isIrreducible {V E : Type} {k : ℕ} (X : EdgeWalk V E k) (G : PairedGraph V E) : Prop :=
  ∀ i j, j.val = i.val+1 → X.2 j ≠ G.opposite (X.2 i)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.isClosed {V E : Type} {k : ℕ} (X : EdgeWalk V E k) : Prop :=
  X.1 0 = X.1 (Fin.last k)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.visitedVertices {V E : Type} {k : ℕ} (X : EdgeWalk V E k)
    (start length : ℕ) : Set V :=
  {v | ∃ i : Fin (k+1), start ≤ i.val ∧ i.val ≤ start+length ∧ X.1 i = v}

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.visitedEdges {V E : Type} {k : ℕ} (X : EdgeWalk V E k)
    (G : PairedGraph V E) (start length : ℕ) : Set E :=
  {e | ∃ i : Fin k, start ≤ i.val ∧ i.val < start+length ∧
    (X.2 i = e ∨ G.opposite (X.2 i) = e)}

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.EdgeWalk.selective {s k : ℕ} {V E : Type} (X : EdgeWalk V E k)
    (G : TaggedGraph s V E) (S : ℕ) (Θ : TangleSet s) : Prop :=
  ∀ start length : ℕ, start+length ≤ k → length ≤ S →
    ∀ (v e : ℕ) (ψ : TaggedGraph s (Fin v) (Fin e)), ψ ∈ Θ v e →
      ¬ ψ.inclusionOn G (X.visitedVertices start length)
        (X.visitedEdges G.toPairedGraph start length)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.selectiveTrace {s k : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : TaggedGraph s V E) (S : ℕ) (Θ : TangleSet s) : ℕ := by
  classical
  exact ((Finset.univ : Finset (EdgeWalk V E k)).filter (fun X =>
    X.isWalk G.toPairedGraph ∧ X.isIrreducible G.toPairedGraph ∧ X.isClosed ∧ X.selective G S Θ)).card

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020TangleReadback.expSelectiveTrace (s n k S : ℕ) (Θ : TangleSet s) : ℝ :=
  (∑ p : Fin s → Equiv.Perm (Fin n), (selectiveTrace (k := k) (taggedPermutationGraph p) S Θ : ℝ)) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.allIncludedBelow {s : ℕ} (Θ : TangleSet s) (r : ℕ) : Prop :=
  ∀ (v e : ℕ) (ψ : TaggedGraph s (Fin v) (Fin e)), ψ.isPermutationTangle →
    ψ.toPairedGraph.supercritical (2*s) → ψ.toPairedGraph.order < (r : ℤ) → ψ ∈ Θ v e


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020TangleReadback.theorem81 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → 0 < r → ∃ S₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (S : ℕ) (Θ : TangleSet s), 0 < S → S₀ ≤ S →
    (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) → allIncludedBelow Θ r →
    ∃ f : Fin r → ℕ → ℝ,
      (∀ i, Friedman0405020PolynomialReadback.ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1)) (f i)) ∧
      ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 → ∃ error : ℝ,
        expSelectiveTrace s n k S Θ =
          (∑ i : Fin r, f i k / (n : ℝ)^i.val) + error/(n : ℝ)^r ∧
        |error| ≤ C*(k : ℝ)^(4*r)*((2*s : ℕ)-1)^k







open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
abbrev Friedman0405020TangleReadback.SubVertex (nv b : ℕ) (L : Tuple b) := Sum (Fin nv) (Σ i : Fin b, Fin (L i - 1))
open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
abbrev Friedman0405020TangleReadback.SubEdge (b : ℕ) (L : Tuple b) := (Σ i : Fin b, Fin (L i)) × Bool

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.forwardFirst {nv b : ℕ} (T : Endpoints nv b) {L : Tuple b}
    (e : Σ i : Fin b, Fin (L i)) : SubVertex nv b L :=
  if zero : e.2.val = 0 then Sum.inl (T.src e.1)
  else Sum.inr ⟨e.1, ⟨e.2.val-1, by have h := e.2.isLt; omega⟩⟩

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.forwardLast {nv b : ℕ} (T : Endpoints nv b) {L : Tuple b}
    (e : Σ i : Fin b, Fin (L i)) : SubVertex nv b L :=
  if last : e.2.val + 1 = L e.1 then Sum.inl (T.dst e.1)
  else Sum.inr ⟨e.1, ⟨e.2.val, by have h := e.2.isLt; omega⟩⟩

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.beadedGraph {s nv b : ℕ} (T : Endpoints nv b) (L : Tuple b)
    (label : ∀ j, Fin (L j) → Sig s) : TaggedGraph s (SubVertex nv b L) (SubEdge b L) where
  source e := if e.2 then forwardLast T e.1 else forwardFirst T e.1
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨i,d⟩ => by cases d <;> rfl
  tag e := if e.2 then inverseSig (label e.1.1 e.1.2) else label e.1.1 e.1.2
  tag_opposite := fun ⟨i,d⟩ => by
    cases d
    · rfl
    · simp [inverseSig]

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.irreducibleEdgeLabel {s n : ℕ} (L : Fin n → Sig s) : Prop :=
  ∀ i j, j.val = i.val+1 → L j ≠ inverseSig (L i)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.compatible {s n : ℕ} (ends : Sig s × Sig s) (word : Fin n → Sig s) : Prop :=
  irreducibleEdgeLabel word ∧
  (∀ i, i.val = 0 → word i = ends.1) ∧ (∀ i, i.val+1 = n → word i = ends.2)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
abbrev Friedman0405020TangleReadback.Lettering (s b : ℕ) := Fin b → Sig s × Sig s

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.validFixed {s b : ℕ} (B t : ℕ) (ℓ : Lettering s b) (fixed : Fin b → List (Sig s)) : Prop :=
  ∀ j ∈ beyond b t, 0 < (fixed j).length ∧ (fixed j).length < B ∧
    compatible (ℓ j) (fixed j).get

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.representative {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (B t : ℕ) (fixed : Fin b → List (Sig s)) (L : Tuple b)
    (label : ∀ j, Fin (L j) → Sig s) : Prop :=
  (∀ j, 0 < L j ∧ compatible (ℓ j) (label j)) ∧ (∀ j ∈ below b t, B ≤ L j) ∧
  (∀ j ∈ beyond b t, List.ofFn (label j) = fixed j) ∧ (beadedGraph T L label).isPermutationTangle

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.directedBeads {b : ℕ} (L : Tuple b) (token : Fin b × Bool) : List (SubEdge b L) :=
  List.ofFn (fun j : Fin (L token.1) => (⟨token.1, if token.2 then Fin.rev j else j⟩, token.2))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.compressedForm {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b) : Form s nv b :=
  ⟨T.src,T.dst,fun i => (ℓ i).1⟩

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.expandedEdges {b k : ℕ} (L : Tuple b) (x : Fin k → Fin b × Bool) : List (SubEdge b L) :=
  (List.ofFn x).flatMap (directedBeads L)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.listEdgeWalk {V E : Type} (G : PairedGraph V E) (first : V) (ls : List E) :
    EdgeWalk V E ls.length :=
  (fun i => if h : i.val = 0 then first else G.target (ls.get ⟨i.val-1, by have hh := i.isLt; omega⟩),
    ls.get)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.sameMultiplicities {nv b k : ℕ} (X : FormWalk nv b k) (m : Tuple b) : Prop :=
  ∀ j, (Finset.univ.filter (fun i => (X.2 i).1 = j)).card = m j

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.representativeCount {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (L : Tuple b) (label : ∀ j, Fin (L j) → Sig s) (m : Tuple b) (S : ℕ) (Θ : TangleSet s) : ℕ := by
  classical
  let k := ∑ j, m j
  let G := beadedGraph T L label
  exact ((Finset.univ : Finset (FormWalk nv b k)).filter (fun X =>
    (compressedForm T ℓ).legal X ∧ X.1 0 = X.1 (Fin.last k) ∧ sameMultiplicities X m ∧
      let expansion := listEdgeWalk G.toPairedGraph (Sum.inl (X.1 0)) (expandedEdges L X.2)
      expansion.isWalk G.toPairedGraph ∧ expansion.isIrreducible G.toPairedGraph ∧
        expansion.isClosed ∧ expansion.selective G S Θ)).card


open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.newTypeCount {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (B t : ℕ) (fixed : Fin b → List (Sig s)) (m : Tuple b) (S : ℕ) (Θ : TangleSet s) : ℕ := by
  classical
  exact if h : ∃ (L : Tuple b) (label : ∀ j, Fin (L j) → Sig s),
    representative T ℓ B t fixed L label then
      representativeCount T ℓ (Classical.choose h) (Classical.choose (Classical.choose_spec h)) m S Θ
    else 0

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.countWithTotals {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (B t : ℕ) (fixed : Fin b → List (Sig s)) (S M₁ M₂ : ℕ) (Θ : TangleSet s) : ℕ := by
  classical
  exact ∑ a ∈ (Finset.univ : Finset (Fin b → Fin (M₁+M₂+1))).filter
    (fun a => (∀ j, 0 < (a j).val) ∧
      tupleSum (below b t) (fun j => (a j).val) = M₁ ∧ tupleSum (beyond b t) (fun j => (a j).val) = M₂),
    newTypeCount T ℓ B t fixed (fun j => (a j).val) S Θ

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.allSupercriticalInType {s nv b : ℕ} (T : Endpoints nv b) (Θ : TangleSet s) : Prop :=
  ∀ (v e : ℕ) (ψ : TaggedGraph s (Fin v) (Fin e)), ψ.isPermutationTangle →
    ψ.toPairedGraph.supercritical (2*s) →
    (∃ (L : Tuple b) (label : ∀ j, Fin (L j) → Sig s),
      (∀ j, 0 < L j ∧ irreducibleEdgeLabel (label j)) ∧
      (beadedGraph T L label).isPermutationTangle ∧ ψ.includes (beadedGraph T L label)) →
    ψ ∈ Θ v e

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.countEstimate {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (t S₀ : ℕ) (C ε : ℝ) : Prop :=
  ∀ S : ℕ, 0 < S → S₀ ≤ S → ∀ Θ : TangleSet s,
    (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) →
    allSupercriticalInType T Θ →
    ∀ (B : ℕ) (fixed : Fin b → List (Sig s)), S < B → validFixed B t ℓ fixed →
    ∀ M₁ M₂ : ℕ, let a := Real.sqrt ((2*s : ℕ)-1) - ε
      (countWithTotals T ℓ B t fixed S M₁ M₂ Θ : ℝ) ≤ C*a^((S₀+1)*M₁+M₂) ∧
      C*a^((S₀+1)*M₁+M₂) ≤ C*a^(B*M₁+M₂)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.theorem66 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b →
    ∀ T : Endpoints nv b, isType T → ∀ ℓ : Lettering s b,
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∃ S₀ : ℕ, countEstimate T ℓ t S₀ C ε

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.countRange {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b) (t S : ℕ) : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∃ S₀ : ℕ, S₀ ≤ S ∧ countEstimate T ℓ t S₀ C ε

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.wordWeights {s b : ℕ} (ℓ : Lettering s b)
    (e : Fin s → ℕ) (L : Tuple b) : ℝ := by
  classical
  exact ∑ word ∈ (Finset.univ : Finset (∀ j, Fin (L j) → Sig s)).filter
    (fun w => ∀ j, compatible (ℓ j) (w j)),
      ∏ a : Fin s, ((∑ j : Fin b, (Finset.univ.filter (fun i => (word j i).1 = a)).card) : ℝ)^e a

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.weightedTypeSum {s nv b : ℕ} (T : Endpoints nv b) (ℓ : Lettering s b)
    (B t : ℕ) (fixed : Fin b → List (Sig s)) (S : ℕ) (Θ : TangleSet s)
    (R : Tuple b → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ x ∈ (Finset.univ : Finset ((Fin b → Fin (k+1)) × (Fin b → Fin (k+1)))).filter
    (fun x => (∀ j, 0 < (x.1 j).val ∧ 0 < (x.2 j).val) ∧
      (∑ j, (x.1 j).val*(x.2 j).val) = k ∧
      (∀ j ∈ below b t, B ≤ (x.2 j).val) ∧
      (∀ j ∈ beyond b t, (x.2 j).val = (fixed j).length)),
    (newTypeCount T ℓ B t fixed (fun j => (x.1 j).val) S Θ : ℝ) * R (fun j => (x.2 j).val)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.theorem82 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b → ∀ (T : Endpoints nv b), isType T →
    ∃ B₀ : ℕ, ∀ (ℓ : Lettering s b) (e : Fin s → ℕ) (S : ℕ) (Θ : TangleSet s),
      0 < S → countRange T ℓ t S → (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) →
      allSupercriticalInType T Θ →
      ∀ (B : ℕ) (fixed : Fin b → List (Sig s)), B₀ ≤ B → S < B → validFixed B t ℓ fixed →
      ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1)) (weightedTypeSum T ℓ B t fixed S Θ (wordWeights ℓ e))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.partitionPart {b : ℕ} (P : Fin b → Fin 3) (i : Fin 3) : Finset (Fin b) :=
  Finset.univ.filter (fun j => P j = i)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.specificWeight {b : ℕ} (s : ℕ) (P : Fin b → Fin 3) (ℓ : Tuple b)
    (L : Tuple b) : ℝ :=
  ((2*s : ℕ)-1 : ℝ)^tupleSum (partitionPart P 0) L *
    (-1:ℝ)^tupleSum (partitionPart P 1) L *
    ∏ i, (L i : ℝ)^ℓ i

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def Friedman0405020TangleReadback.generalWeight {b : ℕ} (s u : ℕ) (P : Fin b → Fin 3) (ℓ : Tuple b)
    (β : Tuple b → ℝ) (L : Tuple b) : ℝ :=
  ((2*s : ℕ)-1 : ℝ)^tupleSum (partitionPart P 0) L *
    (∏ i ∈ below b u, (L i : ℝ)^ℓ i) * β L

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
def Friedman0405020TangleReadback.theorem83 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b → ∀ T : Endpoints nv b, isType T →
    ∃ B₀ : ℕ, ∀ (ℓ : Lettering s b) (S : ℕ) (Θ : TangleSet s),
      0 < S → countRange T ℓ t S → (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) →
      allSupercriticalInType T Θ →
      ∀ (B : ℕ) (fixed : Fin b → List (Sig s)), B₀ ≤ B → S < B → validFixed B t ℓ fixed →
      ∀ (P : Fin b → Fin 3) (power : Tuple b),
        ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1))
          (weightedTypeSum T ℓ B t fixed S Θ (specificWeight s P power)) ∧
        (∀ u : ℕ, below b u = below b t ∩ partitionPart P 0 →
          ∀ β : Tuple b → ℝ, betaCondition u β →
            ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1))
              (weightedTypeSum T ℓ B t fixed S Θ (generalWeight s u P power β)))






open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.powerSumPolynomial (d : ℕ) : ∃ P : ℝ[X], ∀ n : ℕ,
    P.eval (n : ℝ) = ∑ i ∈ Finset.range n, (i : ℝ)^d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    classical
    choose Q hQ using fun j : Fin d => ih j.val j.isLt
    let p : ℝ[X] := C (((d+1 : ℕ) : ℝ)⁻¹) *
      (X^(d+1) - ∑ j : Fin d, C (((d+1).choose j.val : ℕ) : ℝ) * Q j)
    have hs (a : ℝ) : (a+1)^(d+1) - a^(d+1) =
        (∑ j : Fin d, (((d+1).choose j.val : ℕ) : ℝ) * a^j.val) + ((d+1 : ℕ) : ℝ)*a^d := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.choose_succ_self_right]
      have he : (∑ j : Fin d, (((d+1).choose j.val : ℕ) : ℝ) * a^j.val) =
          ∑ j ∈ Finset.range d, a^j * (((d+1).choose j : ℕ) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ => (((d+1).choose j : ℕ) : ℝ) * a^j)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [he]
      push_cast
      ring
    have ht (n : ℕ) : (∑ j ∈ Finset.range n, (((j : ℝ)+1)^(d+1)-(j : ℝ)^(d+1))) = (n : ℝ)^(d+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    refine ⟨p, fun n => ?_⟩
    simp only [p, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_finsetSum, hQ]
    have hh := ht n
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    rw [Finset.sum_comm] at hh
    simp_rw [← Finset.mul_sum] at hh
    field_simp
    linarith

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.polynomialConvolutionRange (P Q : ℝ[X]) :
    ∃ R : ℝ[X], ∀ n : ℕ, R.eval (n : ℝ) =
      ∑ j ∈ Finset.range (n+1), P.eval (j : ℝ) * Q.eval ((n : ℝ)-j) := by
  classical
  let A : ℝ[X][X] := P.map C * (Q.map C).comp (C (X : ℝ[X]) - X)
  choose S hS using powerSumPolynomial
  let R := ∑ i ∈ Finset.range (A.natDegree+1), A.coeff i * (S i).comp (X+1)
  have hA (x y : ℝ) :
      A.eval₂ (evalRingHom x) y = P.eval y * Q.eval (x-y) := by
    have hC : (evalRingHom x).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by
      ext r
      simp
    simp only [A, eval₂_mul, eval₂_comp, eval₂_sub, eval₂_C, eval₂_X, coe_evalRingHom, eval_X]
    simp [eval₂_map, hC]
  refine ⟨R, fun n => ?_⟩
  simp only [R, eval_finsetSum, eval_mul, eval_comp, eval_add, eval_X, eval_one]
  simp_rw [← Nat.cast_succ, hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← hA]
    exact (eval₂_eq_sum_range (f := evalRingHom (n : ℝ)) (x := (j : ℝ)) (p := A)).symm

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.weakWeighted {s : ℕ} (P : Fin s → ℝ[X]) (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Nat.antidiagonalTuple s n, ∏ i, (P i).eval (a i : ℝ)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.weakWeighted_succ {s : ℕ} (P : Fin (s+1) → ℝ[X]) (n : ℕ) :
    weakWeighted P n =
      ∑ j ∈ Finset.range (n+1), (P 0).eval (j : ℝ) * weakWeighted (fun i => P i.succ) (n-j) := by
  classical
  let B := (Finset.range (n+1)).sigma (fun j => Finset.Nat.antidiagonalTuple s (n-j))
  let attend : (Σ _ : ℕ, Fin s → ℕ) ↪ (Fin (s+1) → ℕ) :=
    ⟨fun u => Fin.cons u.1 u.2, fun a b hab => by
      rcases a with ⟨j,f⟩; rcases b with ⟨j',f'⟩
      have hJ : j=j' := congrFun hab 0
      have hF : f=f' := funext fun i => congrFun hab i.succ
      subst j'; subst f'; rfl⟩
  have hB : Finset.Nat.antidiagonalTuple (s+1) n = B.map attend := by
    ext a
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    constructor
    · intro h
      refine Finset.mem_map.mpr ⟨⟨a 0, fun j => a j.succ⟩, ?_, ?_⟩
      · rw [show (⟨a 0, fun j => a j.succ⟩ : Σ _ : ℕ, Fin s → ℕ) ∈ B ↔
          a 0 ∈ Finset.range (n+1) ∧ (fun j : Fin s => a j.succ) ∈ Finset.Nat.antidiagonalTuple s (n-a 0)
          from Finset.mem_sigma]
        rw [Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
        omega
      · exact Fin.cons_self_tail a
    · rintro hmem
      obtain ⟨⟨j,f⟩, hf, rfl⟩ := Finset.mem_map.mp hmem
      obtain ⟨hJ,hF⟩ := Finset.mem_sigma.mp hf
      change (Fin.cons (α := fun _ : Fin (s+1) => ℕ) j f) 0 +
        (∑ x : Fin s, (Fin.cons (α := fun _ : Fin (s+1) => ℕ) j f) x.succ) = n
      simp only [Fin.cons_zero, Fin.cons_succ]
      change j ∈ Finset.range (n+1) at hJ
      change f ∈ Finset.Nat.antidiagonalTuple s (n-j) at hF
      rw [Finset.mem_range] at hJ
      rw [Finset.Nat.mem_antidiagonalTuple] at hF
      omega
  simp only [weakWeighted, hB, Finset.sum_map, B, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (x : Fin s → ℕ) : attend ⟨j,x⟩ = Fin.cons j x := rfl
  simp only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.weakWeighted_polynomial (s : ℕ) (P : Fin (s+1) → ℝ[X]) :
    ∃ Q : ℝ[X], ∀ n : ℕ, weakWeighted P n = Q.eval (n : ℝ) := by
  induction s with
  | zero =>
    refine ⟨P 0, fun n => ?_⟩
    simp [weakWeighted]
  | succ s ih =>
    obtain ⟨R,hR⟩ := ih (fun j => P j.succ)
    obtain ⟨Q,hQ⟩ := polynomialConvolutionRange (P 0) R
    refine ⟨Q, fun n => ?_⟩
    rw [weakWeighted_succ, hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [hR, Nat.cast_sub hj']

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.compositionShift {s : ℕ} (ℓ : Fin s → ℕ) (k : ℕ) (hk : s ≤ k) :
    compositionWeight ℓ k =
      weakWeighted (fun i => (X+1)^ℓ i) (k-s) := by
  classical
  unfold compositionWeight weakWeighted
  refine Finset.sum_bij (fun a _ i => (a i).val-1) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, hall, htot⟩ := Finset.mem_filter.mp ha
    rw [Finset.Nat.mem_antidiagonalTuple]
    have he (i : Fin s) : (a i).val-1+1 = (a i).val := by have := hall i; omega
    have hSum : (∑ i : Fin s, ((a i).val-1+1)) = k := by simpa only [he] using htot
    have h : (∑ i : Fin s, ((a i).val-1)) + s = k := by
      simpa [Finset.sum_add_distrib] using hSum
    omega
  · intro a ha a' ha' he
    funext i
    have h₁ := (Finset.mem_filter.mp ha).2.1 i
    have h₂ := (Finset.mem_filter.mp ha').2.1 i
    have h₃ := congrFun he i
    exact Fin.ext (by omega)
  · intro a ha
    have hs := Finset.Nat.mem_antidiagonalTuple.mp ha
    have ha' (i : Fin s) : a i + 1 < k + 1 := by
      have h := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hs] at h
      have hpos : 0 < s := Nat.zero_lt_of_lt i.isLt
      omega
    let b : Fin s → Fin (k+1) := fun i => ⟨a i+1, ha' i⟩
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact fun i => Nat.succ_pos (a i)
    · change (∑ i, (a i + 1)) = k
      simp [Finset.sum_add_distrib, hs]
      omega
    · funext i
      exact Nat.add_sub_cancel _ _
  · intro a ha
    have hpa := (Finset.mem_filter.mp ha).2.1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_pow, eval_add, eval_X, eval_one]
    have h : (a j).val-1+1 = (a j).val := by have := hpa j; omega
    exact congrArg (fun x : ℝ => x ^ ℓ j) (by exact_mod_cast h.symm)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.provePositiveLemma87 (s : ℕ) (hs : 0 < s) (ℓ : Fin s → ℕ) :
    ∃ Q : ℝ[X], ∀ k : ℕ, s ≤ k → compositionWeight ℓ k = Q.eval (k : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨Q,hQ⟩ := weakWeighted_polynomial m (fun i => (X+1)^ℓ i)
  refine ⟨Q.comp (X - C ((m+1 : ℕ) : ℝ)), fun k hk => ?_⟩
  rw [compositionShift ℓ k hk, hQ, eval_comp, eval_sub, eval_X, eval_C, Nat.cast_sub hk]







open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020PolynomialReadback.geometricError (q : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ k : ℕ, |f k| ≤ C * ((k : ℝ)+1)^D * q^k

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.polynomialGrowth (P : ℝ[X]) : ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ,
    |P.eval x| ≤ A * (|x|+1)^P.natDegree := by
  let A := ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨A+1, by linarith, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * x^i| ≤
      ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i * x^i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| * (|x|+1)^P.natDegree := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (abs_nonneg x) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
        (abs_nonneg _)
    _ = A*(|x|+1)^P.natDegree := (Finset.sum_mul ..).symm
    _ ≤ (A+1)*(|x|+1)^P.natDegree := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.summableShiftPow (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (D : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^D*q^n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one D
    (r := q) (by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq1)
  have hShift := (summable_nat_add_iff 1).2 hs
  have h' := hShift.mul_left q⁻¹
  have hEq (n : ℕ) : q⁻¹ * ((((n+1 : ℕ) : ℝ))^D * q^(n+1)) = ((n:ℝ)+1)^D*q^n := by
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = (q⁻¹*q)*(((n:ℝ)+1)^D*q^n) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq.ne', one_mul]
  exact h'.congr hEq

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.momentSummable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {f : ℕ → ℝ}
    (hf : geometricError q f) (i : ℕ) : Summable (fun n : ℕ => (n:ℝ)^i*f n) := by
  obtain ⟨C,D,hC,h⟩ := hf
  refine ((summableShiftPow q hq hq1 (i+D)).mul_left C).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  calc
    _ ≤ (((n : ℝ)+1)^i)*(C*((n:ℝ)+1)^D*q^n) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) i) (h n)
        (abs_nonneg _) (by positivity)
    _ = C*(((n:ℝ)+1)^(i+D)*q^n) := by rw [pow_add]; ring

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.tailEstimate {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (P : ℝ[X]) {f : ℕ → ℝ}
    (hf : geometricError q f) :
    geometricError q (fun k => ∑' t : ℕ, P.eval (-(t:ℝ)) * f (k+t)) := by
  obtain ⟨C,D,hC,h⟩ := hf
  obtain ⟨A,hA,hP⟩ := polynomialGrowth P
  let F : ℕ → ℝ := fun t => ((t:ℝ)+1)^(P.natDegree+D)*q^t
  have hF : Summable F := summableShiftPow q hq hq1 _
  have hG : ∀ k t : ℕ, ‖P.eval (-(t:ℝ)) * f (k+t)‖ ≤
      (A*C*((k:ℝ)+1)^D*q^k) * F t := by
    intro k t
    have hNext : ((k:ℝ)+(t:ℝ)+1) ≤ ((k:ℝ)+1)*((t:ℝ)+1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    have hp := hP (-(t:ℝ))
    have he : |-(t:ℝ)| = (t:ℝ) := by simp
    rw [he] at hp
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (A*((t:ℝ)+1)^P.natDegree) * (C*((((k+t : ℕ):ℝ))+1)^D*q^(k+t)) :=
        mul_le_mul hp (h _) (abs_nonneg _) (by positivity)
      _ ≤ (A*((t:ℝ)+1)^P.natDegree) * (C*((k:ℝ)+1)^D*((t:ℝ)+1)^D*(q^k*q^t)) := by
        rw [Nat.cast_add, pow_add q]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc C (((k:ℝ)+1)^D) (((t:ℝ)+1)^D), ← mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (k:ℝ)+(t:ℝ)+1) hNext _) hC.le)
          (by positivity)
      _ = _ := by unfold F; rw [pow_add]; ring
  let M : ℝ := ∑' t, F t
  have hM : 0 ≤ M := tsum_nonneg fun _ => by dsimp [F]; positivity
  refine ⟨A*C*M+1,D,by positivity,fun k => ?_⟩
  have hs := (hF.mul_left (A*C*((k:ℝ)+1)^D*q^k))
  have hb := tsum_of_norm_bounded hs.hasSum (hG k)
  simp only [Real.norm_eq_abs, tsum_mul_left] at hb
  calc
    _ ≤ (A*C*((k:ℝ)+1)^D*q^k)*M := hb
    _ = (A*C*M)*((k:ℝ)+1)^D*q^k := by ring
    _ ≤ (A*C*M+1)*((k:ℝ)+1)^D*q^k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.polynomialCrossTerm {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (P : ℝ[X])
    (f : ℕ → ℝ) (hf : geometricError q f) (hzero : f 0 = 0) :
    ∃ Q : ℝ[X], geometricError q (fun k => convolution (fun j => P.eval (j:ℝ)) f k - Q.eval (k:ℝ)) := by
  classical
  let A : ℝ[X][X] := (P.map C).comp (C (X : ℝ[X]) - X)
  let μ (i : ℕ) := ∑' j : ℕ, (j:ℝ)^i * f j
  let Q := ∑ i ∈ Finset.range (A.natDegree+1), A.coeff i * C (μ i)
  have hA (x y : ℝ) : A.eval₂ (evalRingHom x) y = P.eval (x-y) := by
    have he : (evalRingHom x).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by ext r; simp
    simp [A, eval₂_comp, eval₂_map, he]
  have hb (x : ℝ) (j : ℕ) : P.eval (x-j) * f j =
      ∑ i ∈ Finset.range (A.natDegree+1), (A.coeff i).eval x * ((j:ℝ)^i*f j) := by
    rw [← hA x (j:ℝ), eval₂_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]
  have hS (x : ℝ) : Summable (fun j : ℕ => P.eval (x-j)*f j) := by
    simp_rw [hb x]
    exact summable_sum fun i (_ : i ∈ Finset.range (A.natDegree+1)) =>
      (momentSummable hq hq1 hf i).mul_left _
  have hMu (x : ℝ) : Q.eval x = ∑' j : ℕ, P.eval (x-j)*f j := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, μ, hb x]
    rw [Summable.tsum_finsetSum (fun i _ => (momentSummable hq hq1 hf i).mul_left _)]
    simp only [tsum_mul_left]
  refine ⟨Q, ?_⟩
  obtain ⟨C,D,hC,hE⟩ := tailEstimate hq hq1 P hf
  refine ⟨C,D,hC,fun k => ?_⟩
  have hsum : convolution (fun j => P.eval (j:ℝ)) f k =
      ∑ j ∈ Finset.range k, P.eval ((k:ℝ)-j) * f j := by
    unfold convolution
    have hrev : (∑ j ∈ Finset.Ico 1 k, P.eval (j:ℝ)*f (k-j)) =
        ∑ j ∈ Finset.Ico 1 k, P.eval ((k:ℝ)-j)*f j := by
      refine Finset.sum_bij (fun j _ => k-j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j hj i hi he
        rw [Finset.mem_Ico] at hj hi
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨k-j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Nat.cast_sub (by omega)]
        congr 2
        ring
    rw [hrev]
    by_cases hk : k = 0
    · simp [hk]
    · have hSet : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      simp [hSet, Finset.sum_insert (by simp : 0 ∉ Finset.Ico 1 k), hzero]
  have hSplit := (hS (k:ℝ)).sum_add_tsum_nat_add k
  change |convolution (fun j => P.eval (j:ℝ)) f k - Q.eval (k:ℝ)| ≤ _
  rw [hMu, hsum, ← hSplit]
  simp only [sub_add_cancel_left, abs_neg]
  have he (j : ℕ) : P.eval ((k:ℝ)-((j+k : ℕ):ℝ))*f (j+k) = P.eval (-(j:ℝ))*f (k+j) := by
    simp [Nat.cast_add, add_comm j k]
  simp_rw [he]
  exact hE k






open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.geometricError_add {q : ℝ} (hq : 0 < q) {f g : ℕ → ℝ}
    (hf : geometricError q f) (hg : geometricError q g) :
    geometricError q (fun k => f k+g k) := by
  obtain ⟨C,D,hC,hf⟩ := hf
  obtain ⟨C',D',hC',hg⟩ := hg
  refine ⟨C+C',max D D',by positivity, fun k => ?_⟩
  have hN : 1 ≤ (k:ℝ)+1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hp := pow_le_pow_right₀ hN (le_max_left D D')
  have hp' := pow_le_pow_right₀ hN (le_max_right D D')
  calc
    _ ≤ |f k| + |g k| := abs_add_le ..
    _ ≤ C*((k:ℝ)+1)^D*q^k + C'*((k:ℝ)+1)^D'*q^k := add_le_add (hf k) (hg k)
    _ ≤ C*((k:ℝ)+1)^(max D D')*q^k + C'*((k:ℝ)+1)^(max D D')*q^k :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hC'.le) (by positivity))
    _ = _ := by ring

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.convolutionComm (f g : ℕ → ℝ) (k : ℕ) :
    convolution f g k = convolution g f k := by
  unfold convolution
  refine Finset.sum_bij (fun j _ => k-j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  · intro j hj i hi he
    rw [Finset.mem_Ico] at hj hi
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨k-j, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [show k-(k-j)=j by omega, mul_comm]

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.convolutionGeometric {q : ℝ} (hq : 0 < q) {f g : ℕ → ℝ}
    (hf : geometricError q f) (hg : geometricError q g) :
    geometricError q (convolution f g) := by
  obtain ⟨A,D,hA,hf⟩ := hf
  obtain ⟨B,E,hB,hg⟩ := hg
  refine ⟨A*B,D+E+1,by positivity,fun k => ?_⟩
  unfold convolution
  have h (j : ℕ) (hj : j ∈ Finset.Ico 1 k) :
      |f j * g (k-j)| ≤ (A*B)*((k:ℝ)+1)^(D+E)*q^k := by
    have hj' := Finset.mem_Ico.mp hj
    have hle : (j:ℝ) ≤ k := by exact_mod_cast hj'.2.le
    have hle' : ((k-j:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k j
    have hX : A*((j:ℝ)+1)^D*q^j ≤ A*((k:ℝ)+1)^D*q^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1)
        (by linarith : (j:ℝ)+1 ≤ (k:ℝ)+1) D) hA.le) (pow_nonneg hq.le j)
    have hY : B*(((k-j:ℕ):ℝ)+1)^E*q^(k-j) ≤ B*((k:ℝ)+1)^E*q^(k-j) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ ((k-j:ℕ):ℝ)+1)
        (by linarith : ((k-j:ℕ):ℝ)+1 ≤ (k:ℝ)+1) E) hB.le) (pow_nonneg hq.le (k-j))
    rw [abs_mul]
    calc
      _ ≤ (A*((k:ℝ)+1)^D*q^j)*(B*((k:ℝ)+1)^E*q^(k-j)) :=
        mul_le_mul ((hf j).trans hX) ((hg (k-j)).trans hY) (abs_nonneg _) (by positivity)
      _ = (A*B)*(((k:ℝ)+1)^D*((k:ℝ)+1)^E)*(q^j*q^(k-j)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, show j+(k-j)=k by omega]
  calc
    _ ≤ ∑ j ∈ Finset.Ico 1 k, |f j * g (k-j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ico 1 k, (A*B)*((k:ℝ)+1)^(D+E)*q^k := Finset.sum_le_sum h
    _ = ((k-1:ℕ):ℝ)*((A*B)*((k:ℝ)+1)^(D+E)*q^k) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hK : ((k-1:ℕ):ℝ) ≤ (k:ℝ)+1 := by
        have hn : ((k-1:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k 1
        linarith
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_right hK
        (by positivity : 0 ≤ A*B*((k:ℝ)+1)^(D+E)*q^k)
      convert this using 1
      ring

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.polynomialConvolutionIco (P Q : ℝ[X]) :
    ∃ R : ℝ[X], ∀ n : ℕ, 0 < n →
      R.eval (n:ℝ) = convolution (fun k => P.eval (k:ℝ)) (fun k => Q.eval (k:ℝ)) n := by
  obtain ⟨R,hR⟩ := polynomialConvolutionRange P Q
  refine ⟨R - C (P.eval 0)*Q - C (Q.eval 0)*P, fun n hn => ?_⟩
  have hset : Finset.range (n+1) = insert 0 (insert n (Finset.Ico 1 n)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : 0 ∉ insert n (Finset.Ico 1 n) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnn : n ∉ Finset.Ico 1 n := by simp
  simp only [eval_sub, eval_mul, eval_C, hR, convolution]
  rw [hset, Finset.sum_insert h0, Finset.sum_insert hnn]
  simp only [Nat.cast_zero, sub_zero, sub_self]
  have hconv :
      (∑ j ∈ Finset.Ico 1 n, P.eval (j:ℝ) * Q.eval ((n:ℝ)-j)) =
        ∑ j ∈ Finset.Ico 1 n, P.eval (j:ℝ) * Q.eval ((n-j:ℕ):ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (Finset.mem_Ico.mp hj).2.le]
  rw [hconv]
  ring

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020PolynomialReadback.scaledError (b : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else f k/b^k - P.eval (k:ℝ)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.normalizedGeometric {d : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hb : 0 < (d:ℝ)-1) (h : ramanujanOrder d α f) :
    ∃ P : ℝ[X], geometricError (α/((d:ℝ)-1)) (scaledError ((d:ℝ)-1) P f) := by
  obtain ⟨hα,P,C,hC,hf⟩ := h
  obtain ⟨D : ℕ,hD⟩ := exists_nat_ge C
  let b := (d:ℝ)-1
  refine ⟨P,C,D,hC,fun k => ?_⟩
  by_cases hk : k=0
  · simp [scaledError, hk, hC.le]
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hbpow : 0 < b^k := pow_pos hb _
    have hDiv : f k/b^k - P.eval (k:ℝ) = (f k-b^k*P.eval (k:ℝ))/b^k := by
      field_simp
    have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
    have hpow : (k:ℝ)^C ≤ ((k:ℝ)+1)^D := by
      calc
        _ ≤ (k:ℝ)^(D:ℝ) := Real.rpow_le_rpow_of_exponent_le hK hD
        _ = (k:ℝ)^D := Real.rpow_natCast _ _
        _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) _
    change |scaledError b P f k| ≤ C*((k:ℝ)+1)^D*(α/b)^k
    rw [scaledError, ite_eq_right hk, hDiv, abs_div, abs_of_pos hbpow, div_pow]
    calc
      _ ≤ (C*(k:ℝ)^C*α^k)/b^k := div_le_div_of_nonneg_right (hf _ hk') hbpow.le
      _ ≤ (C*((k:ℝ)+1)^D*α^k)/b^k :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (pow_nonneg hα.le _))
          hbpow.le
      _ = _ := by rw [mul_div_assoc]

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020PolynomialReadback.proveTheorem72 : theorem72 := by
  intro d α f g hαb hf hg
  let b := (d:ℝ)-1
  let q := α/b
  have hb : 0 < b := lt_trans hf.1 hαb
  have hq : 0 < q := div_pos hf.1 hb
  have hq1 : q < 1 := (div_lt_one hb).2 hαb
  obtain ⟨P,hP⟩ := normalizedGeometric hb hf
  obtain ⟨Q,hQ⟩ := normalizedGeometric hb hg
  let e₁ := scaledError b P f
  let e₂ := scaledError b Q g
  let p₁ (k : ℕ) := P.eval (k:ℝ)
  let p₂ (k : ℕ) := Q.eval (k:ℝ)
  obtain ⟨R,hR⟩ := polynomialConvolutionIco P Q
  obtain ⟨S,hS⟩ := polynomialCrossTerm hq hq1 P e₂ hQ (by simp [e₂, scaledError])
  obtain ⟨T,hT⟩ := polynomialCrossTerm hq hq1 Q e₁ hP (by simp [e₁, scaledError])
  obtain ⟨C,D,hC,hError⟩ := geometricError_add hq (geometricError_add hq hS hT)
    (convolutionGeometric hq hP hQ)
  let K := C*(2:ℝ)^D+D+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨hf.1,R+S+T,K,hK,fun k hk => ?_⟩
  have hScale : convolution f g k = b^k *
      convolution (fun j => p₁ j+e₁ j) (fun j => p₂ j+e₂ j) k := by
    unfold convolution
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hJ : 0 < j := by omega
    have hKJ : 0 < k-j := by omega
    have hF : f j = b^j*(p₁ j+e₁ j) := by
      simp only [p₁, e₁, scaledError, ite_eq_right hJ.ne']
      field_simp
      ring
    have hG : g (k-j) = b^(k-j)*(p₂ (k-j)+e₂ (k-j)) := by
      simp only [p₂, e₂, scaledError, ite_eq_right hKJ.ne']
      field_simp
      ring
    calc
      f j * g (k-j) = (b^j*b^(k-j))*((p₁ j+e₁ j)*(p₂ (k-j)+e₂ (k-j))) := by rw [hF,hG]; ring
      _ = _ := by rw [← pow_add, show j+(k-j)=k by omega]
  have hExpand :
      convolution (fun j => p₁ j+e₁ j) (fun j => p₂ j+e₂ j) k =
        convolution p₁ p₂ k + (convolution p₁ e₂ k + convolution p₂ e₁ k) +
          convolution e₁ e₂ k := by
    rw [convolutionComm p₂ e₁]
    unfold convolution
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [hScale,hExpand,← hR k hk]
  change |b^k * (R.eval (k:ℝ) + (convolution p₁ e₂ k + convolution p₂ e₁ k) +
      convolution e₁ e₂ k) - b^k*(R+S+T).eval (k:ℝ)| ≤ K*(k:ℝ)^K*α^k
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le _)]
  simp only [eval_add]
  have he : R.eval (k:ℝ) + (convolution p₁ e₂ k + convolution p₂ e₁ k) +
      convolution e₁ e₂ k - (R.eval (k:ℝ) + S.eval (k:ℝ) + T.eval (k:ℝ)) =
      ((convolution p₁ e₂ k - S.eval (k:ℝ)) +
        (convolution p₂ e₁ k - T.eval (k:ℝ))) + convolution e₁ e₂ k := by ring
  rw [he]
  have hK' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hMon : C*((k:ℝ)+1)^D ≤ K*(k:ℝ)^K := by
    have hKD : (D:ℝ) ≤ K := by
      dsimp [K]
      have hpos : 0 ≤ C*(2:ℝ)^D := by positivity
      linarith
    have hKC : C*(2:ℝ)^D ≤ K := by
      dsimp [K]
      linarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)]
    calc
      _ ≤ C*(2*(k:ℝ))^D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
      _ = (C*(2:ℝ)^D)*(k:ℝ)^D := by rw [mul_pow]; ring
      _ ≤ K*(k:ℝ)^K := by
        rw [← Real.rpow_natCast (k:ℝ) D]
        exact mul_le_mul hKC (Real.rpow_le_rpow_of_exponent_le hK' hKD) (by positivity) hK.le
  calc
    _ ≤ b^k*(C*((k:ℝ)+1)^D*q^k) := mul_le_mul_of_nonneg_left (hError k) (pow_nonneg hb.le _)
    _ = C*((k:ℝ)+1)^D*α^k := by
      have heq : b^k*q^k = α^k := by
        rw [← mul_pow]
        congr 1
        dsimp [q]
        field_simp
      rw [mul_comm (b^k), mul_assoc, mul_comm (q^k), heq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hMon (pow_nonneg hf.1.le _)






open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.Letter.reverse {s : ℕ} (x : Letter s) : Letter s := (x.1, !x.2)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.irreducible {s k : ℕ} (w : Word s k) : Prop :=
  ∀ i j, j.val = i.val + 1 → w j ≠ (w i).reverse

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.closedSTSL {s n k : ℕ} (x : WalkPair s n k) : Prop :=
  irreducible x.1 ∧ x.2 0 = x.2 (Fin.last k) ∧ Function.Injective (fun i : Fin k => x.2 i.castSucc)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.printedSimpleLoop {s n k : ℕ} (x : WalkPair s n k) : Prop :=
  irreducible x.1 ∧
  (∀ i j, i.val = 0 → j.val+1 = k → x.1 i ≠ (x.1 j).reverse) ∧
  ∃ period reps : ℕ, 0 < period ∧ 0 < reps ∧ period ∣ reps ∧ period * reps = k ∧
    (∀ i j, i.val < period → j.val < period → x.2 i = x.2 j → i = j) ∧
    (∀ i j, i.val % period = j.val % period → x.2 i = x.2 j) ∧
    (∀ i j, i.val % period = j.val % period → x.1 i = x.1 j)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020WalkReadback.loopSum {s n k : ℕ} (C : WalkPair s n k → Prop) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter C, walkProbability x.1 x.2

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.printedEquation22 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k →
    loopSum (printedSimpleLoop (s := s) (n := n) (k := k)) =
      ∑ l ∈ k.divisors, loopSum (closedSTSL (s := s) (n := n) (k := l))

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.repeatOne {s n : ℕ} (x : WalkPair s n 1) : WalkPair s n 2 :=
  (fun _ => x.1 0, fun _ => x.2 0)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.takeOne {s n : ℕ} (x : WalkPair s n 2) : WalkPair s n 1 :=
  (fun _ => x.1 0, fun _ => x.2 0)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.reverseLetter_ne {s : ℕ} (l : Letter s) : l ≠ l.reverse := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [Letter.reverse]

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.repeatedLegal {s n : ℕ} (x : WalkPair s n 1) :
    printedSimpleLoop (repeatOne x) := by
  refine ⟨fun _ _ _ => reverseLetter_ne _, fun _ _ _ _ => reverseLetter_ne _,
    1, 2, by decide, by decide, by decide, by decide, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro i j hi hj _
  exact Fin.ext (by omega)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.takeRepeated {s n : ℕ} (x : WalkPair s n 1) (h : closedSTSL x) :
    takeOne (repeatOne x) = x := by
  apply Prod.ext
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i
    · rfl
    · exact h.2.1

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.oneLoop_legal {s n : ℕ} (y : WalkPair s n 2) : closedSTSL (takeOne y) := by
  exact ⟨fun i j h => by omega, rfl,
    fun _ _ _ => Subsingleton.elim _ _⟩

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.repeatTaken {s n : ℕ} (y : WalkPair s n 2) (hy : printedSimpleLoop y) :
    repeatOne (takeOne y) = y := by
  obtain ⟨_, _, r, s, hr, hs, hDiv, hMul, _, ht, hw⟩ := hy
  have hr2 : r ≤ 2 := Nat.le_of_dvd (by decide) ⟨s,hMul.symm⟩
  have hr' : r = 1 := by
    by_contra h
    have he : r = 2 := by omega
    subst r
    have he : s = 1 := by omega
    subst s
    exact (by decide : ¬ 2 ∣ (1:ℕ)) hDiv
  subst r
  apply Prod.ext
  · funext i
    exact hw 0 i (Nat.mod_one _).symm
  · funext i
    exact ht 0 i (Nat.mod_one _).symm

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.repeat_one_probability {s n : ℕ} (x : WalkPair s n 1) (h : closedSTSL x) :
    walkProbability (repeatOne x).1 (repeatOne x).2 = walkProbability x.1 x.2 := by
  classical
  have ht (j : Fin 2) : x.2 j = x.2 0 := by
    fin_cases j
    · rfl
    · exact h.2.1.symm
  have hw (j : Fin 1) : x.1 j = x.1 0 := by fin_cases j; rfl
  have hs (j : Fin s) : satisfying (repeatOne x).1 (repeatOne x).2 j = satisfying x.1 x.2 j := by
    ext p
    simp only [satisfying, Finset.mem_filter, Finset.mem_univ, true_and, stepPositions]
    constructor
    · intro H i hi
      have h0 := H 0 (by simpa only [repeatOne, hw i] using hi)
      simpa [repeatOne, source, target, ht] using h0
    · intro H i hi
      have h0 := H 0 hi
      simpa [repeatOne, source, target, ht] using h0
  simp only [walkProbability, hs]

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.sumPrintedLoopsTwo {s n : ℕ} :
    loopSum (printedSimpleLoop (s := s) (n := n) (k := 2)) =
      loopSum (closedSTSL (s := s) (n := n) (k := 1)) := by
  classical
  symm
  unfold loopSum
  refine Finset.sum_bij (fun x _ => repeatOne x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, repeatedLegal x⟩
  · intro x hx y hy heq
    have he := congrArg takeOne heq
    rwa [takeRepeated x (Finset.mem_filter.mp hx).2, takeRepeated y (Finset.mem_filter.mp hy).2] at he
  · intro y hy
    exact ⟨takeOne y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, oneLoop_legal y⟩,
      repeatTaken y (Finset.mem_filter.mp hy).2⟩
  · intro x hx
    exact (repeat_one_probability x (Finset.mem_filter.mp hx).2).symm

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020WalkReadback.twoCycle : WalkPair 2 2 2 := (fun _ => (0,false), ![0,1,0])

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.twoCycleSTSL : closedSTSL twoCycle := by
  refine ⟨fun _ _ _ => reverseLetter_ne _, rfl, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> (first | rfl | contradiction)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.twoCyclePos : 0 < walkProbability twoCycle.1 twoCycle.2 := by
  classical
  unfold walkProbability
  refine Finset.prod_pos fun j _ => ?_
  have h : (satisfying twoCycle.1 twoCycle.2 j).Nonempty := by
    refine ⟨Equiv.swap 0 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i _
    fin_cases i <;> simp [source, target, twoCycle]
  exact div_pos (by exact_mod_cast h.card_pos) (by norm_num)

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.stslTwoPositive : 0 < loopSum (closedSTSL (s := 2) (n := 2) (k := 2)) := by
  classical
  unfold loopSum
  refine Finset.sum_pos' (fun x _ => walkProbability_nonnegative x.1 x.2)
    ⟨twoCycle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, twoCycleSTSL⟩, twoCyclePos⟩

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020WalkReadback.refutePrintedEquation22 : ¬ printedEquation22 := by
  intro h
  have hh := h 2 2 2 (by decide) (by decide) (by decide)
  rw [sumPrintedLoopsTwo] at hh
  have hd : (2 : ℕ).divisors = {1,2} := by decide
  rw [hd, Finset.sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at hh
  linarith [stslTwoPositive]







open Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.outgoing {V E : Type} [Fintype E] (G : PairedGraph V E) (v : V) : Finset E :=
  by classical exact Finset.univ.filter fun e => G.source e = v

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.regular {V E : Type} [Fintype E] (G : PairedGraph V E) (d : ℕ) : Prop :=
  ∀ v, (outgoing G v).card = d

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.adjacency {V E : Type} [Fintype E] (G : PairedGraph V E) : Matrix V V ℝ :=
  open Classical in fun v w => ((outgoing G v).filter fun e => G.target e = w).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.adjacencyHermitian {V E : Type} [Fintype E] (G : PairedGraph V E) :
    (adjacency G).IsHermitian := by
  classical
  ext v w
  change adjacency G w v = adjacency G v w
  simp only [adjacency]
  congr 1
  let emb : E ↪ E := ⟨G.opposite, G.opposite_involutive.injective⟩
  have hm : ((outgoing G w).filter fun e => G.target e = v).map emb =
      (outgoing G v).filter fun e => G.target e = w := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, outgoing, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,⟨ha,hta⟩,rfl⟩
      exact ⟨hta, (congrArg G.source (G.opposite_involutive a)).trans ha⟩
    · rintro ⟨he,hte⟩
      exact ⟨G.opposite e,⟨hte,(congrArg G.source (G.opposite_involutive e)).trans he⟩,
        G.opposite_involutive e⟩
  rw [← hm, Finset.card_map]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.sortedSpectrum {n : ℕ} {E : Type} [Fintype E]
    (G : PairedGraph (Fin n) E) (i : Fin n) : ℝ :=
  (adjacencyHermitian G).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.isNonbacktrackingEigenvalue {V E : Type} [Fintype E]
    (G : PairedGraph V E) (μ : ℂ) : Prop :=
  ∃ w : E → ℂ, w ≠ 0 ∧ G.nonbacktracking *ᵥ w = μ • w

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.rowSuccessors {V E : Type} [Fintype E] (G : PairedGraph V E)
    (d : ℕ) (h : regular G d) (e : E) :
    (open Classical in (Finset.univ.filter fun a =>
      G.target e = G.source a ∧ G.opposite e ≠ a)).card = d-1 := by
  classical
  have hm : G.opposite e ∈ outgoing G (G.target e) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have he : (Finset.univ.filter fun a => G.target e = G.source a ∧ G.opposite e ≠ a) =
      (outgoing G (G.target e)).erase (G.opposite e) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, outgoing]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨Ne.symm h₂,h₁.symm⟩, fun ⟨h₁,h₂⟩ => ⟨h₂.symm,Ne.symm h₁⟩⟩
  rw [he, Finset.card_erase_of_mem hm, h]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.regularNonbacktrackingEigenvalue {V E : Type} [Fintype E] [Nonempty E]
    (G : PairedGraph V E) {d : ℕ} (h : regular G d) (hd : 0 < d) :
    isNonbacktrackingEigenvalue G ((d : ℂ)-1) := by
  classical
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h0
    obtain ⟨e⟩ := ‹Nonempty E›
    exact one_ne_zero (congrFun h0 e)
  · funext e
    simp only [Pi.smul_apply,smul_eq_mul,mul_one]
    change (∑ j, G.nonbacktracking e j * 1) = (d : ℂ)-1
    simp only [mul_one, PairedGraph.nonbacktracking]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, rowSuccessors G d h,
      Nat.cast_sub hd]
    simp

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.regularNonbacktrackingBound {V E : Type} [Fintype E] [Nonempty E]
    (G : PairedGraph V E) {d : ℕ} (h : regular G d) (hd : 0 < d) {μ : ℂ}
    (hμ : isNonbacktrackingEigenvalue G μ) : ‖μ‖ ≤ (d : ℝ)-1 := by
  classical
  obtain ⟨w,hw,hμ⟩ := hμ
  obtain ⟨e,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset E) (fun j => ‖w j‖) Finset.univ_nonempty
  have hpos : 0 < ‖w e‖ := by
    by_contra! hh
    apply hw
    funext j
    exact norm_le_zero_iff.mp ((he j (Finset.mem_univ _)).trans hh)
  have hB : ‖μ‖ * ‖w e‖ ≤ ((d : ℝ)-1)*‖w e‖ := by
    calc
      ‖μ‖ * ‖w e‖ = ‖(G.nonbacktracking *ᵥ w) e‖ := by
        rw [hμ, Pi.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ∑ j, if G.target e = G.source j ∧ G.opposite e ≠ j then ‖w e‖ else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        by_cases hj : G.target e = G.source j ∧ G.opposite e ≠ j
        · simpa [PairedGraph.nonbacktracking,hj] using he j (Finset.mem_univ _)
        · simp [PairedGraph.nonbacktracking,hj]
      _ = ((d : ℝ)-1)*‖w e‖ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, rowSuccessors G d h,
          Nat.cast_sub hd]
        simp
  exact le_of_mul_le_mul_right hB hpos

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem105 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 2 < d → 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), 0 < n → regular G d →
      (∀ i : Fin n, 0 < i.val → |sortedSpectrum G i| ≤ (d : ℝ)-ε) →
      isNonbacktrackingEigenvalue G ((d : ℂ)-1) ∧
      (∀ μ, isNonbacktrackingEigenvalue G μ → ‖μ‖ ≤ (d : ℝ)-η)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.proveTheorem105 : theorem105 := by
  intro d ε hd hε
  refine ⟨1,zero_lt_one,?_⟩
  intro n m G hn hG _
  have hD : 0 < d := by omega
  have hne : Nonempty (Fin m) := by
    have hnz := hG ⟨0,hn⟩
    have hpos : 0 < (outgoing G ⟨0,hn⟩).card := by rwa [hnz]
    obtain ⟨e,_⟩ := Finset.card_pos.mp hpos
    exact ⟨e⟩
  exact ⟨regularNonbacktrackingEigenvalue G hG hD,
    fun _ hμ => regularNonbacktrackingBound G hG hD hμ⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.halfLoops {V E : Type} [Fintype E] (G : PairedGraph V E) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => G.opposite e = e).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.noWholeLoops {V E : Type} (G : PairedGraph V E) : Prop :=
  ∀ e, G.source e = G.target e → G.opposite e = e

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.irreducibleTrace {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (EdgeWalk V E k)).filter fun X =>
    X.isWalk G ∧ X.isIrreducible G ∧ X.isClosed).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.strongTrace {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (EdgeWalk V E k)).filter fun X =>
    X.isWalk G ∧ X.isIrreducible G ∧ X.isClosed ∧
      ∀ i j : Fin k, i.val = 0 → j.val+1 = k → k = 1 ∨ X.2 i ≠ G.opposite (X.2 j)).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.discriminantRoot (d : ℕ) (x : ℝ) : ℂ :=
  let x := x^2-4*((d : ℝ)-1)
  if 0 ≤ x then (Real.sqrt x : ℂ) else (Real.sqrt (-x) : ℂ)*Complex.I

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.tildeQ (d k : ℕ) (x : ℝ) : ℂ :=
  (((x : ℂ)+discriminantRoot d x)/2)^k + (((x : ℂ)-discriminantRoot d x)/2)^k +
    (1+(-1 : ℂ)^k)*((d : ℂ)-2)/2

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.hatQ (d k : ℕ) (x : ℝ) : ℂ := by
  classical
  exact tildeQ d k x - if Odd k ∧ 3 ≤ k then (x : ℂ) else 0

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem103 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d → ∀ k : ℕ, 0 < k →
    (halfLoops G = 0 → (strongTrace G k : ℂ) = ∑ i : Fin n, tildeQ d k (sortedSpectrum G i)) ∧
    (noWholeLoops G → (strongTrace G k : ℂ) = ∑ i : Fin n, hatQ d k (sortedSpectrum G i))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.lemma104 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d →
    (∀ k : ℕ, 2 ≤ k → (irreducibleTrace G k : ℝ) = (strongTrace G k : ℝ) +
      ((d : ℝ)-2) * (∑ i ∈ Finset.Icc 1 ((k-1)/2),
        ((d : ℝ)-1)^(i-1)*(strongTrace G (k-2*i) : ℝ)) +
      (if Even k then 0 else ((d : ℝ)-1)^((k-3)/2)*(halfLoops G : ℝ))) ∧
    (∀ k : ℕ, 4 ≤ k ∨ (k = 3 ∧ halfLoops G = 0) →
      (irreducibleTrace G k : ℝ)-((d : ℝ)-1)*(irreducibleTrace G (k-2) : ℝ) =
        (strongTrace G k : ℝ)-(strongTrace G (k-2) : ℝ))






open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
abbrev Friedman0405020LateReadback.Tangle (s : ℕ) := Σ v : ℕ, Σ e : ℕ, TaggedGraph s (Fin v) (Fin e)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
structure Friedman0405020LateReadback.LabelInclusion {s : ℕ} {V E W F : Type}
    (G : TaggedGraph s V E) (H : TaggedGraph s W F) where
  vertices : V ↪ W
  arcs : E ↪ F
  source_comm : ∀ e, vertices (G.source e) = H.source (arcs e)
  opposite_comm : ∀ e, arcs (G.opposite e) = H.opposite (arcs e)
  label_comm : ∀ e, G.tag e = H.tag (arcs e)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.inclusionCount {s : ℕ} {V E W F : Type}
    (G : TaggedGraph s V E) (H : TaggedGraph s W F) : ℕ := Nat.card (LabelInclusion G H)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.labelIso {s : ℕ} (G H : Tangle s) : Prop :=
  ∃ f : LabelInclusion G.2.2 H.2.2, Function.Surjective f.vertices ∧ Function.Surjective f.arcs

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.permittedSubgraph {s : ℕ} (G : Tangle s) : Prop :=
  ∃ (n : ℕ) (p : Fin s → Equiv.Perm (Fin n)), 0 < n ∧ G.2.2.includes (taggedPermutationGraph p)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.tangleOrder {s : ℕ} (G : Tangle s) : ℤ := G.2.2.toPairedGraph.order

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.minSupercritical {s : ℕ} (r : ℤ) (G : Tangle s) : Prop :=
  G.2.2.isPermutationTangle ∧ tangleOrder G ≤ r ∧ G.2.2.toPairedGraph.supercritical (2*s) ∧
    ¬ ∃ H : Tangle s, H.2.2.isPermutationTangle ∧ tangleOrder H ≤ r ∧
      H.2.2.toPairedGraph.supercritical (2*s) ∧
      (∃ f : LabelInclusion H.2.2 G.2.2,
        ¬ Function.Surjective f.vertices ∨ ¬ Function.Surjective f.arcs)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.hasFiniteRepresentatives {s : ℕ} (P : Tangle s → Prop) : Prop :=
  ∃ R : Finset (Tangle s), (∀ G ∈ R, P G) ∧ ∀ G, P G → ∃ H ∈ R, labelIso G H

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.lemma92 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ r : ℤ, hasFiniteRepresentatives (minSupercritical (s := s) r)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.prunedTangle {s : ℕ} (G : Tangle s) : Prop :=
  ∀ v, (outgoing G.2.2.toPairedGraph v).card ≠ 1

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.validTheta {s : ℕ} (Θ : TangleSet s) : Prop :=
  hasFiniteRepresentatives (fun G : Tangle s => G.2.2 ∈ Θ G.1 G.2.1) ∧
  ∀ G : Tangle s, G.2.2 ∈ Θ G.1 G.2.1 →
    0 < G.1 ∧ 1 ≤ tangleOrder G ∧ permittedSubgraph G ∧ prunedTangle G

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.hasTheta {s : ℕ} {V E : Type} (Θ : TangleSet s) (G : TaggedGraph s V E) : Prop :=
  ∃ H : Tangle s, H.2.2 ∈ Θ H.1 H.2.1 ∧ H.2.2.includes G

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.expectedByTangles (present : Bool) (s n k S : ℕ)
    (Θ Θ' : TangleSet s) : ℝ :=
  open Classical in
  (∑ p : Fin s → Equiv.Perm (Fin n), if (hasTheta Θ (taggedPermutationGraph p) ↔ present = true)
    then (selectiveTrace (k := k) (taggedPermutationGraph p) S Θ' : ℝ) else 0) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.selectedExpansion (present : Bool) : Prop :=
  ∀ (s r : ℕ) (Θ Θ' : TangleSet s), 2 ≤ s → 0 < r → validTheta Θ →
    allIncludedBelow Θ' r → ∃ S₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ rBound : ℕ,
      ∀ S : ℕ, 0 < S → S₀ ≤ S → ∃ f : Fin r → ℕ → ℝ,
        (∀ i, Friedman0405020PolynomialReadback.ramanujanOrder (2*s)
          (Real.sqrt ((2*s : ℕ)-1)) (f i)) ∧
        ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 → ∃ error : ℝ,
          expectedByTangles present s n k S Θ Θ' =
            (∑ i : Fin r, f i k / (n : ℝ)^i.val) + error/(n : ℝ)^r ∧
          |error| ≤ C*(k : ℝ)^rBound*((2*s : ℕ)-1)^k

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem93 : Prop := selectedExpansion true
open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.corollary94 : Prop := selectedExpansion false

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.derivedTangle {s : ℕ} (Θ : TangleSet s) (G : Tangle s) : Prop :=
  permittedSubgraph G ∧
    ∃ n : ℕ, 0 < n ∧ ∃ (H : Fin n → Tangle s)
      (f : ∀ i, LabelInclusion (H i).2.2 G.2.2),
      (∀ i, (H i).2.2 ∈ Θ (H i).1 (H i).2.1) ∧
      (∀ v, ∃ i j, (f i).vertices j = v) ∧
      (∀ e, ∃ i j, (f i).arcs j = e)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.derivedRepresentatives {s : ℕ} (Θ : TangleSet s) (R : Set (Tangle s)) : Prop :=
  (∀ G ∈ R, derivedTangle Θ G) ∧
  ∀ G, derivedTangle Θ G → ∃! H, H ∈ R ∧ labelIso G H

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.mobiusEquation {s : ℕ} (R : Set (Tangle s)) (μ : Tangle s → ℝ) : Prop :=
  open Classical in ∀ H ∈ R, (∑' G : Tangle s,
    if G ∈ R then (inclusionCount G.2.2 H.2.2 : ℝ)*μ G else 0) = 1

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.proposition95 : Prop :=
  ∀ (s : ℕ) (Θ : TangleSet s) (R : Set (Tangle s)), 2 ≤ s → validTheta Θ →
    derivedRepresentatives Θ R → ∃ μ : Tangle s → ℝ, mobiusEquation R μ

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.walkSupportOrder {s n k : ℕ} {E : Type} [Fintype E]
    (G : TaggedGraph s (Fin n) E) (X : EdgeWalk (Fin n) E k) : ℤ :=
  open Classical in
  ((Finset.univ : Finset (Quotient G.toPairedGraph.edgePairSetoid)).filter fun a =>
    ∃ j : Fin k, Quotient.mk _ (X.2 j) = a).card -
    ((Finset.univ : Finset (Fin n)).filter fun v => ∃ j, X.1 j = v).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.truncatedWalkTangleSum (s n k S r : ℕ) (Θ' : TangleSet s)
    (R : Set (Tangle s)) (μ : Tangle s → ℝ) (truncate : Bool) : ℝ :=
  open Classical in
  (∑ p : Fin s → Equiv.Perm (Fin n),
    let G := taggedPermutationGraph p
    let walkCount : ℝ := ((Finset.univ : Finset (EdgeWalk _ _ k)).filter fun X =>
      X.isWalk G.toPairedGraph ∧ X.isClosed ∧ X.isIrreducible G.toPairedGraph ∧ X.selective G S Θ' ∧
      (truncate = true → walkSupportOrder G X < (r : ℤ))).card
    walkCount * (∑' H : Tangle s,
      if H ∈ R ∧ (truncate = true → tangleOrder H < (r : ℤ))
        then (inclusionCount H.2.2 G : ℝ)*μ H else 0)) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.lemma96 : Prop :=
  ∀ (s : ℕ) (Θ Θ' : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ),
    2 ≤ s → validTheta Θ → derivedRepresentatives Θ R → mobiusEquation R μ →
    ∀ r : ℕ, 0 < r → Set.Finite {H ∈ R | tangleOrder H < (r : ℤ)} ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n k S : ℕ, 0 < n → 0 < k → k ≤ n/2 →
        |truncatedWalkTangleSum s n k S r Θ' R μ false -
         truncatedWalkTangleSum s n k S r Θ' R μ true| ≤
          C*((2*s : ℕ)-1)^k/(n : ℝ)^r*(k : ℝ)^(2*r)






open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.uniformOf {X : Type} [Fintype X] (A B : X → Prop) : ℝ := by
  classical
  let available := (Finset.univ : Finset X).filter A
  exact ((available.filter B).card : ℝ)/available.card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
structure Friedman0405020LateReadback.SpectralEvent where
  admits : ∀ n : ℕ, (Fin (n+2) → ℝ) → Prop

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.permutationEvent (s n : ℕ) (cyclic : Bool) (event : SpectralEvent) : ℝ :=
  uniformOf (fun p : Fin s → Equiv.Perm (Fin (n+2)) => cyclic = true → ∀ j, isFullCycle (p j))
    (fun p => event.admits n (sortedSpectrum (permutationGraph p)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.matchingEvent (d n : ℕ) (near : Bool) (event : SpectralEvent) : ℝ :=
  uniformOf (fun p : Fin d → Equiv.Perm (Fin (n+2)) =>
    (∀ j, Function.Involutive (p j)) ∧
    if near then (∀ j, ∃! v, p j v = v) else (∀ j v, p j v ≠ v))
    (fun p => ∃ h : ∀ j, Function.Involutive (p j), event.admits n (sortedSpectrum (matchingGraph p h)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.modelDomain (model : Model) (n : ℕ) : Prop :=
  match model with
  | .permutations | .cyclicPermutations => True
  | .matchings => Even (n+2)
  | .nearMatchings => Odd (n+2)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.modelEvent (model : Model) (d n : ℕ) (P : SpectralEvent) : ℝ :=
  match model with
  | .permutations => permutationEvent (d/2) n false P
  | .cyclicPermutations => permutationEvent (d/2) n true P
  | .matchings => matchingEvent d n false P
  | .nearMatchings => matchingEvent d n true P

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.boundAll (x : ℝ) : SpectralEvent := ⟨fun _ eig => ∀ i, 0 < i.val → |eig i| ≤ x⟩
open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.boundSecond (x : ℝ) : SpectralEvent := ⟨fun _ eig => x < eig 1⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.rootEdge (d : ℕ) : ℝ := 2*Real.sqrt ((d : ℝ)-1)
open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.permutationExponent (d : ℕ) : ℝ := (Real.sqrt ((d : ℝ)-1)+1)/2
open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def Friedman0405020LateReadback.matchingExponent (d : ℕ) : ℝ := Real.sqrt ((d : ℝ)-1)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.mainBounds (model : Model) (d : ℕ) (ε : ℝ) (τ s : ℤ) : Prop :=
  IsLeast (supercriticalOrders model d) τ ∧
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n+2 → modelDomain model n →
      (1-C/(n+2 : ℝ)^τ ≤ modelEvent model d n (boundAll (rootEdge d+ε))) ∧
      (C'/(n+2 : ℝ)^s ≤ modelEvent model d n (boundSecond (rootEdge d)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.printedTheorem11 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .permutations d ε (⌈permutationExponent d⌉-1) ⌊permutationExponent d⌋

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.printedTheorem12 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .cyclicPermutations d ε (⌈matchingExponent d⌉-1)
      (if d=4 then 2 else ⌊matchingExponent d⌋)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.printedTheorem13 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .matchings d ε (⌈matchingExponent d⌉-1) ⌊matchingExponent d⌋ ∧
    mainBounds .nearMatchings d ε (⌈permutationExponent d⌉-1) ⌊permutationExponent d⌋

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.sumAdjacencyRow {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (d : ℕ) (h : regular G d) (v : V) :
    ∑ w, adjacency G v w = (d : ℝ) := by
  classical
  simp only [adjacency, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one,h v]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.regularAdjacencyBound {n : ℕ} {E : Type} [Fintype E] (G : PairedGraph (Fin n) E)
    {d : ℕ} (h : regular G d) (i : Fin n) : |sortedSpectrum G i| ≤ (d : ℝ) := by
  classical
  let j : Fin n := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n)
    (by simp) (Fin.cast (Fintype.card_fin n).symm i)
  let v := ⇑((adjacencyHermitian G).eigenvectorBasis j)
  have hEig : adjacency G *ᵥ v = sortedSpectrum G i • v := by
    simpa [j,v,sortedSpectrum,Matrix.IsHermitian.eigenvalues] using
      (adjacencyHermitian G).mulVec_eigenvectorBasis j
  have hv : v ≠ 0 := by
    intro hzero
    have hh := (adjacencyHermitian G).eigenvectorBasis.orthonormal.norm_eq_one j
    have he : (adjacencyHermitian G).eigenvectorBasis j = 0 := by
      ext w
      exact congrFun hzero w
    simp [he] at hh
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun z => |v z|) Finset.univ_nonempty
  have hwpos : 0 < |v w| := by
    by_contra! hh
    apply hv
    funext x
    exact abs_nonpos_iff.mp ((hw x (Finset.mem_univ _)).trans hh)
  have hmax : |sortedSpectrum G i| * |v w| ≤ (d : ℝ)*|v w| := by
    calc
      |sortedSpectrum G i| * |v w| = |(adjacency G *ᵥ v) w| := by
        rw [hEig,Pi.smul_apply,smul_eq_mul,abs_mul]
      _ ≤ ∑ z, |adjacency G w z * v z| := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, adjacency G w z * |v w| := by
        apply Finset.sum_le_sum
        intro z _
        have hz : 0 ≤ adjacency G w z := Nat.cast_nonneg _
        rw [abs_mul,abs_of_nonneg hz]
        exact mul_le_mul_of_nonneg_left (hw z (Finset.mem_univ _)) hz
      _ = _ := by rw [← Finset.sum_mul, sumAdjacencyRow G d h]
  exact le_of_mul_le_mul_right hmax hwpos

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.permutationsRegular {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) :
    regular (permutationGraph p) (2*s) := by
  classical
  intro v
  let E := ((Fin s × Fin n) × Bool)
  let fromArc (a : Fin s × Bool) : E :=
    ((a.1,if a.2 then (p a.1).symm v else v),a.2)
  let arcs := {a : E // a ∈ outgoing (permutationGraph p) v}
  let e : (Fin s × Bool) ≃ arcs := {
    toFun := fun a => ⟨fromArc a,by
      simp only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases a with ⟨x,b⟩
      cases b <;> simp [fromArc,permutationGraph]⟩
    invFun := fun a => (a.val.1.1,a.val.2)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨⟨j,x⟩,b⟩,h⟩
      have hs : (permutationGraph p).source ((j,x),b) = v := by
        simpa only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and] using h
      apply Subtype.ext
      change fromArc (j,b) = ((j,x),b)
      apply Prod.ext
      · change (j,if b then (p j).symm v else v) = (j,x)
        have hx : (if b then (p j).symm v else v) = x := by
          cases b
          · exact hs.symm
          · exact ((p j).symm_apply_eq.mpr hs.symm)
        exact congrArg (fun y => (j,y)) hx
      · rfl
  }
  simpa [arcs,Nat.mul_comm] using (Fintype.card_congr e).symm

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.noDegreeTwoPermutationTail (cyclic : Bool) (n : ℕ) :
    permutationEvent 1 n cyclic (boundSecond (rootEdge 2)) = 0 := by
  classical
  unfold permutationEvent uniformOf
  have he : ∀ p : Fin 1 → Equiv.Perm (Fin (n+2)),
      ¬ (boundSecond (rootEdge 2)).admits n (sortedSpectrum (permutationGraph p)) := by
    intro p h
    have hb := regularAdjacencyBound (permutationGraph p) (permutationsRegular p) 1
    have he := (le_abs_self (sortedSpectrum (permutationGraph p) 1)).trans hb
    change rootEdge 2 < sortedSpectrum (permutationGraph p) 1 at h
    norm_num [rootEdge] at h he
    exact (not_lt_of_ge he) h
  simp [he]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.refutePrintedTheorem11 : ¬ printedTheorem11 := by
  intro h
  obtain ⟨_,C,C',_,hC',N,hN⟩ := h 2 1 (by decide) (by decide) (by norm_num)
  have hh := (hN N (by omega) trivial).2
  change _ ≤ permutationEvent 1 N false _ at hh
  rw [noDegreeTwoPermutationTail] at hh
  exact (not_le_of_gt (by positivity)) hh

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.refutePrintedTheorem12 : ¬ printedTheorem12 := by
  intro h
  obtain ⟨_,C,C',_,hC',N,hN⟩ := h 2 1 (by decide) (by decide) (by norm_num)
  have hh := (hN N (by omega) trivial).2
  change _ ≤ permutationEvent 1 N true _ at hh
  rw [noDegreeTwoPermutationTail] at hh
  exact (not_le_of_gt (by positivity)) hh

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.matchingsRegular {d n : ℕ} (p : Fin d → Equiv.Perm (Fin n))
    (hp : ∀ j, Function.Involutive (p j)) : regular (matchingGraph p hp) d := by
  classical
  intro v
  let equivalence : Fin d ≃ (↑(outgoing (matchingGraph p hp) v) : Type) := {
    toFun := fun j => ⟨(j,v),by simp only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and]; rfl⟩
    invFun := fun a => a.val.1
    left_inv := fun _ => rfl
    right_inv := fun a => by
      apply Subtype.ext
      have hs : a.val.2 = v := by
        change (matchingGraph p hp).source a.val = v
        simpa only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and] using a.property
      exact Prod.ext (by rfl) hs.symm
  }
  simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr equivalence).symm

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.noDegreeTwoMatchingTail (near : Bool) (n : ℕ) :
    matchingEvent 2 n near (boundSecond (rootEdge 2)) = 0 := by
  classical
  unfold matchingEvent
  have he : ∀ p : Fin 2 → Equiv.Perm (Fin (n+2)), ¬ ∃ h : ∀ j, Function.Involutive (p j),
      (boundSecond (rootEdge 2)).admits n (sortedSpectrum (matchingGraph p h)) := by
    rintro p ⟨hp,h⟩
    have hb := regularAdjacencyBound (matchingGraph p hp) (matchingsRegular p hp) 1
    have he := (le_abs_self (sortedSpectrum (matchingGraph p hp) 1)).trans hb
    change rootEdge 2 < sortedSpectrum (matchingGraph p hp) 1 at h
    norm_num [rootEdge] at h he
    exact (not_lt_of_ge he) h
  have emptyEvent {X : Type} [Fintype X] (A B : X → Prop) (hB : ∀ x, ¬ B x) : uniformOf A B = 0 := by
    unfold uniformOf
    have hz (F : Finset X) : F.filter B = ∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun h => hB x h.2
    simp only [hz,Finset.card_empty,Nat.cast_zero,zero_div]
  exact emptyEvent _ _ he

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
theorem Friedman0405020LateReadback.refutePrintedTheorem13 : ¬ printedTheorem13 := by
  intro h
  obtain ⟨_,C,C',_,hC',N,hN⟩ := (h 2 1 (by decide) (by decide) (by norm_num)).1
  have ha : Even (2*N+2) := ⟨N+1,by omega⟩
  have hh := (hN (2*N) (by omega) ha).2
  change _ ≤ matchingEvent 2 (2*N) false _ at hh
  rw [noDegreeTwoMatchingTail] at hh
  exact (not_le_of_gt (by positivity)) hh

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.lowerFixedPointProbability (d m : ℕ) (R : SpectralEvent) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 →
    (n+2 : ℝ)^(1-(m : ℤ)) - (1/2)*(n+2 : ℝ)^(2-2*(m : ℤ)) ≤ modelEvent .permutations d n R

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem210 : Prop :=
  ∀ s m : ℕ, 2 ≤ s → 1 ≤ m → m ≤ s →
    lowerFixedPointProbability (2*s) m ⟨fun _ eig => (2*m : ℝ) ≤ eig 1⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem211 : Prop :=
  ∀ s m : ℕ, 2 ≤ s → 1 ≤ m → m ≤ s → 2*(m : ℝ)-1 > Real.sqrt ((2*s : ℕ)-1) →
    lowerFixedPointProbability (2*s) m (boundSecond (rootEdge (2*s)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.lowerSpectralAsymptotic (model : Model) (d : ℕ) (s : ℤ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 → modelDomain model n →
    c/(n+2 : ℝ)^s-C/(n+2 : ℝ)^(s+1) ≤ modelEvent model d n (boundSecond (rootEdge d))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
def Friedman0405020LateReadback.theorem413 : Prop :=
  (∀ s : ℕ, 2 ≤ s → lowerSpectralAsymptotic .cyclicPermutations (2*s)
    (if s=2 then 2 else ⌊matchingExponent (2*s)⌋) (1/2)) ∧
  (∀ d : ℕ, 3 ≤ d → lowerSpectralAsymptotic .matchings d ⌊matchingExponent d⌋ (1/2)) ∧
  (∀ d : ℕ, 3 ≤ d → lowerSpectralAsymptotic .nearMatchings d ⌊permutationExponent d⌋ 1)






open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.irreducibleWalkMatrix {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (k : ℕ) : Matrix V V ℝ := by
  classical
  exact fun u v => (((Finset.univ : Finset (EdgeWalk V E k)).filter fun X =>
    X.isWalk G ∧ X.isIrreducible G ∧ X.1 0 = u ∧ X.1 (Fin.last k) = v).card : ℝ)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.lemma23 : Prop :=
  ∀ s n : ℕ, 2 ≤ s → ∀ (p : Fin s → Equiv.Perm (Fin n)) (k : ℕ), 0 < k →
    let G := permutationGraph p
    let q := Friedman0405020ChebyshevReadback.q23 (2*s : ℝ) k
    (irreducibleWalkMatrix G k = aeval (adjacency G) q) ∧
    ((irreducibleTrace G k : ℝ) = Matrix.trace (irreducibleWalkMatrix G k)) ∧
    ((irreducibleTrace G k : ℝ) = ∑ i : Fin n, q.eval (sortedSpectrum G i)) ∧
    (∀ θ : ℝ, Real.sin θ ≠ 0 → q.eval (2*Real.sqrt ((2*s : ℝ)-1)*Real.cos θ) =
      (Real.sqrt ((2*s : ℝ)-1))^k *
        (2/((2*s : ℝ)-1)*Real.cos ((k : ℝ)*θ) +
          ((2*s : ℝ)-2)/((2*s : ℝ)-1)*Real.sin (((k : ℝ)+1)*θ)/Real.sin θ))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.numberOfReductions (s k : ℕ) (target : List (Letter s)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Word s k)).filter fun x => FreeGroup.reduce (List.ofFn x) = target).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.equation3 : Prop :=
  ∀ (s n : ℕ) (hs : 2 ≤ s) (p : Fin s → Equiv.Perm (Fin n)) (k : ℕ),
    let G := permutationGraph p
    ((adjacency G)^k =
      ∑ i ∈ (Finset.range (k+1)).filter (fun i => Even (k-i)),
        (numberOfReductions s k (List.replicate i (⟨0,by omega⟩,false)) : ℝ) •
          irreducibleWalkMatrix G i) ∧
    (∀ i : ℕ, ∀ w : Word s i, Friedman0405020WalkReadback.irreducible w →
      numberOfReductions s k (List.ofFn w) = numberOfReductions s k (List.replicate i (⟨0,by omega⟩,false)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.lemma24 : Prop :=
  ∀ s k i : ℕ, 2 ≤ s → Even k → Even i → ∀ w : Word s i, Friedman0405020WalkReadback.irreducible w →
    let R : ℝ := (2*Real.sqrt ((2*s : ℝ)-1))^k
    (0 < i → (numberOfReductions s k (List.ofFn w) : ℝ) ≤
      R*((2*s : ℝ)-1)^(-(i : ℝ)/2)*Real.sqrt (((2*s : ℝ)-1)/(2*s))) ∧
    (i = 0 → (numberOfReductions s k (List.ofFn w) : ℝ) ≤ R)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.initialNaming {n k : ℕ} (t : Itinerary n k) : Prop :=
  ∀ i : Fin (k+1), ∀ v : Fin n, v.val < (t i).val → ∃ j : Fin (k+1), j ≤ i ∧ t j = v

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.walkFeasible {s n k : ℕ} (w : Word s k) (t : Itinerary n k) : Prop :=
  ∃ p : Fin s → Equiv.Perm (Fin n),
    ∀ i : Fin k, p (w i).1 (source w t i) = target w t i

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.isSSIIC {s : ℕ} (W : Collection s) : Prop :=
  feasibleCollection W ∧ symmetricCollection W ∧ invariantCollection W ∧
    ∀ n k x, x ∈ W n k → Friedman0405020WalkReadback.irreducible x.1 ∧ x.2 0 = x.2 (Fin.last k)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.walkCollectionCoefficient {s : ℕ} (W : Collection s) (i k : ℕ) : ℝ := by
  classical
  exact ∑ x ∈ (Finset.univ : Finset (WalkPair s (k+1) k)).filter
    (fun x => x ∈ W (k+1) k ∧ initialNaming x.2 ∧ 0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ (i : ℤ)),
      coefficient x.1 x.2 (((i : ℤ)-order x.1 x.2).toNat)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.irreducibleClosedCollection {s : ℕ} : Collection s :=
  fun _n _k => {x | walkFeasible x.1 x.2 ∧ Friedman0405020WalkReadback.irreducible x.1 ∧ x.2 0 = x.2 (Fin.last _)}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.gCoefficient (s i k : ℕ) : ℝ :=
  walkCollectionCoefficient (irreducibleClosedCollection (s := s)) i k

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.dTreelike (d : ℕ) (f : ℕ → ℝ) : Prop := ramanujanOrder d (Real.sqrt ((d : ℝ)-1)) f

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.dTreePrincipal (d : ℕ) (f : ℕ → ℝ) (Q : ℝ[X]) : Prop :=
  Friedman0405020PolynomialReadback.ramanujanPrincipalWitness d (Real.sqrt ((d : ℝ)-1)) f Q

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.lemma26 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |loopSum (fun x => x ∈ irreducibleClosedCollection (s := s) n k) -
      ∑ i : Fin r, gCoefficient s i.val k/(n : ℝ)^i.val| ≤
      C*((2*s : ℝ)-1)^(k-1)*(k : ℝ)^(4*r+2)/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.theorem27 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → r ≤ 2*s → (∀ i : ℕ, i ≤ r → dTreelike (2*s) (gCoefficient s i)) →
    dTreePrincipal (2*s) (gCoefficient s 0) (Polynomial.C ((2*s : ℝ)/((2*s : ℝ)-1))) ∧
    (∀ i : ℕ, 0 < i → i ≤ r → dTreePrincipal (2*s) (gCoefficient s i) 0)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.spectralMoment (s n k : ℕ) : ℝ :=
  (∑ p : Fin s → Equiv.Perm (Fin n), ∑ i : Fin n,
    if 0 < i.val then (sortedSpectrum (permutationGraph p) i)^k else 0) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.theorem28 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → r ≤ 2*s → (∀ i : ℕ, i ≤ r → dTreelike (2*s) (gCoefficient s i)) →
    ∃ C : ℝ, ∀ n k : ℕ, 0 < n → 0 < k →
      (k : ℝ) ≤ (r+1 : ℝ)*Real.log n/Real.log ((2*s : ℝ)/rootEdge (2*s)) →
      spectralMoment s n k ≤ (rootEdge (2*s) * ((2*s : ℝ)/rootEdge (2*s))^(1/(r+1 : ℝ)) *
        (1+C*Real.log (Real.log n)/Real.log n))^k

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.theorem212 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 2 ≤ s →
    ¬ ∀ i : ℕ, (i : ℝ) ≤ C*Real.sqrt (2*s : ℝ)*Real.log (2*s : ℝ) →
      dTreelike (2*s) (gCoefficient s i)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.equation16 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k → ∀ (w : Word s k) (t : Itinerary n k),
    walkFeasible w t → walkProbability w t = ∏ j : Fin s,
      ((n-prescribed w t j).factorial : ℝ)/(n.factorial : ℝ)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
abbrev Friedman0405020LateReadback.ExpansionVariable (s : ℕ) := Option (Fin s)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.evaluateExpansion {s n k : ℕ} (P : MvPolynomial (ExpansionVariable s) ℝ)
    (w : Word s k) (t : Itinerary n k) : ℝ :=
  MvPolynomial.eval (fun x => match x with | none => visited t | some j => prescribed w t j) P

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.equation17 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ P : ℕ → MvPolynomial (ExpansionVariable s) ℝ,
    (∀ i, (P i).totalDegree ≤ 2*i) ∧
    ∀ k : ℕ, 0 < k → ∀ (w : Word s k) (t : Itinerary (k+1) k), walkFeasible w t →
      (∀ i : ℕ, evaluateExpansion (P i) w t = coefficient w t i) ∧
      ∃ N : ℕ, ∀ n : ℕ, ∀ hn : k+1 ≤ n, N ≤ n →
        HasSum (fun i : ℕ => evaluateExpansion (P i) w t/(n : ℝ)^i)
          (symmetrized w (Fin.castLE hn ∘ t)*(n : ℝ)^(order w t))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.countSmallClass {s k : ℕ} (w : Word s k) (r : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Itinerary (k+1) k)).filter fun t =>
    initialNaming t ∧ walkFeasible w t ∧ order w t ≤ (r : ℤ)-1).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.classPolynomialBound (k r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r+1), k.choose j*k^j

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.lemma58 : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s k : ℕ, 0 < s → 0 < k →
    ∀ w : Word s k, Friedman0405020WalkReadback.irreducible w →
      countSmallClass w r ≤ classPolynomialBound k r ∧
        (classPolynomialBound k r : ℝ) ≤ C*(k : ℝ)^(2*r)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
theorem Friedman0405020LateReadback.classPolynomialBoundEstimate (k r : ℕ) (hk : 0 < k) :
    classPolynomialBound k r ≤ (r+1)*k^(2*r) := by
  unfold classPolynomialBound
  calc
    _ ≤ ∑ j ∈ Finset.range (r+1), k^(2*r) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        k.choose j*k^j ≤ k^j*k^j := Nat.mul_le_mul_right _ (Nat.choose_le_pow k j)
        _ = k^(2*j) := by rw [←pow_add,two_mul]
        _ ≤ k^(2*r) := Nat.pow_le_pow_right hk (Nat.mul_le_mul_left 2 hjr)
    _ = _ := by simp [Finset.sum_const]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.theorem59 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ W : Collection s, isSSIIC W →
    ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 →
      |loopSum (fun x => x ∈ W n k) - (∑ i : Fin r, walkCollectionCoefficient W i.val k/(n : ℝ)^i.val)| ≤
        C*(k : ℝ)^(4*r)*((2*s : ℝ)-1)^k/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.letterWeightSum {s : ℕ} (P : MvPolynomial (ExpansionVariable s) ℝ)
    (a b : Letter s) (k : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ (Finset.univ : Finset (Word s k)).filter (fun w =>
    Friedman0405020WalkReadback.irreducible w ∧ (∀ i, i.val=0 → w i=a) ∧ (∀ i, i.val+1=k → w i=b)),
    MvPolynomial.eval (fun x => match x with | none => (k : ℝ) | some j => (stepPositions w j).card) P

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.lemma510 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ (P : MvPolynomial (ExpansionVariable s) ℝ) (a b : Letter s),
    ∃ Q₁ Q₂ Q₃ : ℝ[X], Q₁.natDegree ≤ P.totalDegree ∧ Q₂.natDegree ≤ P.totalDegree ∧
      Q₃.natDegree ≤ P.totalDegree ∧ ∀ k : ℕ, 0 < k →
        letterWeightSum P a b k = ((2*s : ℝ)-1)^k*Q₁.eval (k : ℝ)+
          (-1 : ℝ)^k*Q₂.eval (k : ℝ)+Q₃.eval (k : ℝ)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.stslCollection {s : ℕ} : Collection s := fun _ k => {x |
  walkFeasible x.1 x.2 ∧ closedSTSL x ∧
    ∀ i j, i.val = 0 → j.val+1 = k → x.1 i ≠ (x.1 j).reverse}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.slCollection {s : ℕ} : Collection s := fun _ _ => {x | walkFeasible x.1 x.2 ∧ printedSimpleLoop x}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.corollary511 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ i : ℕ, dTreelike (2*s) (walkCollectionCoefficient (s := s) stslCollection i)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.theorem512 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ i : ℕ, ∃ Q : ℝ[X],
    dTreePrincipal (2*s) (walkCollectionCoefficient (s := s) slCollection i) Q ∧
    dTreePrincipal (2*s) (walkCollectionCoefficient (s := s) stslCollection i) Q

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.Form.tagged {s nv ne : ℕ} (F : Form s nv ne) : TaggedGraph s (Fin nv) (Fin ne × Bool) where
  source := F.orientedStart
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨i,b⟩ => by cases b <;> rfl
  tag := F.orientedLetter
  tag_opposite := by
    rintro ⟨i,b⟩
    cases h : F.label i with
    | mk j c => cases b <;> cases c <;> simp [Form.orientedLetter,inverseSig,h]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.formExpected {s nv ne : ℕ} (F : Form s nv ne) (n : ℕ) : ℝ :=
  (∑ p : Fin s → Equiv.Perm (Fin n), (inclusionCount (Form.tagged F) (taggedPermutationGraph p) : ℝ)) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def Friedman0405020LateReadback.formMultiplicity {s nv ne : ℕ} (F : Form s nv ne) (j : Fin s) : ℕ :=
  (Finset.univ.filter fun e => (F.label e).1 = j).card

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.equation23 : Prop :=
  ∀ s nv ne n : ℕ, 0 < s → nv ≤ n → ∀ F : Form s nv ne, F.isForm →
    formExpected F n = (n.descFactorial nv : ℝ)*
      ∏ j, ((n-formMultiplicity F j).factorial : ℝ)/(n.factorial : ℝ)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
def Friedman0405020LateReadback.equation24 : Prop := by
  classical
  exact ∀ s : ℕ, 0 < s → ∀ W : Collection s, feasibleCollection W → symmetricCollection W →
    invariantCollection W → ∀ n k : ℕ, 0 < n → 0 < k →
      loopSum (fun x => x ∈ W n k) = ∑' F : Σ nv : ℕ, Σ ne : ℕ, Form s nv ne,
        if F.2.2.isForm then (F.2.2.classCount W k : ℝ)*formExpected F.2.2 n else 0






open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.DirectedVLG (V E : Type) where
  origin : E → V
  destination : E → V
  length : E → ℕ
  positive : ∀ e, 0 < length e

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.DirectedVLG.isWalk {V E : Type} (G : DirectedVLG V E) : V → List E → V → Prop
  | u, [], v => u = v
  | u, e::rest, v => u = G.origin e ∧ G.isWalk (G.destination e) rest v

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.DirectedVLG.stronglyConnected {V E : Type} (G : DirectedVLG V E) : Prop :=
  ∀ u v, ∃ es, G.isWalk u es v

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.walkCount {V E : Type} (G : DirectedVLG V E) (u v : V) (k : ℕ) : ℝ≥0∞ :=
  ∑' _ : {es : List E // G.isWalk u es v ∧ (es.map G.length).sum = k}, (1 : ℝ≥0∞)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.perron {V E : Type} (G : DirectedVLG V E) : ℝ≥0∞ :=
  ⨆ v : V, ⨆ k : ℕ+, (G.walkCount v v k)^(1/(k.val : ℝ))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.entryZ {V E : Type} (G : DirectedVLG V E) (u v : V) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e : {e : E // G.origin e = u ∧ G.destination e = v}, z^(G.length e.val)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.entryM {V E : Type} (G : DirectedVLG V E) (u v : V) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, G.walkCount u v k * z^k

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.radiusM {V E : Type} (G : DirectedVLG V E) (u v : V) : ℝ≥0∞ :=
  sSup {z : ℝ≥0∞ | z ≠ ⊤ ∧ G.entryM u v z ≠ ⊤}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.DirectedVLG.zConverges {V E : Type} (G : DirectedVLG V E) (z : ℝ≥0∞) : Prop :=
  ∀ u v, G.entryZ u v z ≠ ⊤

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.DirectedVLG.matrixZ {V E : Type} (G : DirectedVLG V E) (z : ℝ≥0∞) : Matrix V V ℝ :=
  fun u v => (G.entryZ u v z).toReal

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.spectralRadius {V : Type} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  sSup (insert 0 {u | ∃ μ : ℂ, ∃ f : V → ℂ, f ≠ 0 ∧
    (fun i j => Complex.ofReal (A i j) : Matrix V V ℂ) *ᵥ f = μ • f ∧ u = ‖μ‖})

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.allZRational {V E : Type} (G : DirectedVLG V E) : Prop :=
  ∀ u v, ∃ P Q : ℝ[X], Q ≠ 0 ∧
    ∀ z : ℝ≥0∞, z ≠ ⊤ → G.entryZ u v z ≠ ⊤ → Q.eval z.toReal ≠ 0 →
      (G.entryZ u v z).toReal = P.eval z.toReal / Q.eval z.toReal

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.RealizedEdge {V E : Type} (G : DirectedVLG V E) (U : Set V) :=
  {e : U × U × List E // e.2.2 ≠ [] ∧ G.isWalk e.1.val e.2.2 e.2.1.val ∧
    ∀ a ∈ e.2.2.tail, G.origin a ∉ U}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.realizeVLG {V E : Type} (G : DirectedVLG V E) (U : Set V) : DirectedVLG U (RealizedEdge G U) where
  origin e := e.val.1
  destination e := e.val.2.1
  length e := (e.val.2.2.map G.length).sum
  positive e := by
    have hn := e.property.1
    cases he : e.val.2.2 with
    | nil => exact (hn he).elim
    | cons a es => simp only [List.map_cons,List.sum_cons]; exact Nat.add_pos_left (G.positive a) _

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem35 : Prop :=
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E), G.stronglyConnected →
    (∀ u v, G.perron⁻¹ = G.radiusM u v) ∧
    (∀ [Fintype V] [DecidableEq V],
      G.perron⁻¹ = sSup {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧ spectralRadius (G.matrixZ z) < 1} ∧
      G.perron⁻¹ = sSup {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧
        ∀ y : ℝ≥0∞, 0 < y → y < z → 0 < (1-G.matrixZ y).det} ∧
      (allZRational G → IsLeast {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧
        (1-G.matrixZ z).det = 0} G.perron⁻¹))) ∧
  (∀ (V E : Type) [Finite V] [Finite E] (G : DirectedVLG V E), allZRational G ∧
    ∀ U : Set V, allZRational (realizeVLG G U))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.isolatedVLG : DirectedVLG (Fin 1) (Fin 0) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => Nat.one_pos⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.isolatedZEntry (u v : Fin 1) (z : ℝ≥0∞) : isolatedVLG.entryZ u v z = 0 := by
  have : IsEmpty {e : Fin 0 // isolatedVLG.origin e = u ∧ isolatedVLG.destination e = v} :=
    ⟨fun e => Fin.elim0 e.val⟩
  simp [DirectedVLG.entryZ]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedTheorem35 : ¬ theorem35 := by
  intro h
  have connected : isolatedVLG.stronglyConnected := by
    intro u v
    fin_cases u
    fin_cases v
    exact ⟨[],rfl⟩
  have hRational : allZRational isolatedVLG := by
    intro u v
    refine ⟨0,1,one_ne_zero,fun z _ _ _ => ?_⟩
    rw [isolatedZEntry]
    simp
  have hAll := h.1 (Fin 1) (Fin 0) isolatedVLG connected
  have hRoots := hAll.2.2.2 hRational
  let z := isolatedVLG.perron⁻¹
  have hZero : (1-isolatedVLG.matrixZ z).det = 0 := hRoots.1.2.2.2
  have hZ : isolatedVLG.matrixZ z = 0 := by
    ext u v
    change (isolatedVLG.entryZ u v z).toReal = 0
    simp [isolatedZEntry]
  simp [hZ] at hZero

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.edgeRestriction {V E : Type} (G : DirectedVLG V E) (P : Set E) : DirectedVLG V P where
  origin e := G.origin e.val
  destination e := G.destination e.val
  length e := G.length e.val
  positive e := G.positive e.val

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem36 : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] (G : DirectedVLG V E) (len : ℕ → E → ℕ)
    (P : Set E) (hp : ∀ i e, 0 < len i e),
    (∀ e ∈ P, ∀ i, len i e = G.length e) →
    (∀ e ∉ P, Tendsto (fun i => len i e) atTop atTop) →
    Tendsto (fun i => DirectedVLG.perron {G with length := len i,positive := hp i}) atTop
      (𝓝 (edgeRestriction G P).perron)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.graphAsVLG {V E : Type} (G : PairedGraph V E) : DirectedVLG V E :=
  ⟨G.source,G.target,fun _ => 1,fun _ => Nat.one_pos⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedWalkProduct : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E), G.stronglyConnected →
    ∀ v : V, ∀ k₁ k₂ : ℕ, G.walkCount v v (k₁+k₂) ≤ G.walkCount v v k₁ * G.walkCount v v k₂

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.twoWayUnitEdge : DirectedVLG Bool Bool := ⟨id, Bool.not,fun _ => 1,fun _ => Nat.one_pos⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedWalkProduct : ¬ printedWalkProduct := by
  intro h
  have hConn : twoWayUnitEdge.stronglyConnected := by
    intro u v
    cases u <;> cases v
    · exact ⟨[],rfl⟩
    · exact ⟨[false],rfl,rfl⟩
    · exact ⟨[true],rfl,rfl⟩
    · exact ⟨[],rfl⟩
  have he := h Bool Bool twoWayUnitEdge hConn false 1 1
  have hn : IsEmpty {es : List Bool // twoWayUnitEdge.isWalk false es false ∧
      (es.map twoWayUnitEdge.length).sum = 1} := by
    refine ⟨fun ⟨es,hwalk,hlen⟩ => ?_⟩
    have hs : (es.map fun _ => (1 : ℕ)).sum = es.length := by simp
    have hl : es.length = 1 := hs.symm.trans hlen
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    cases a <;> simp [twoWayUnitEdge,DirectedVLG.isWalk] at hwalk
  have hone : twoWayUnitEdge.walkCount false false 1 = 0 := by
    simp [DirectedVLG.walkCount]
  have htwo : 1 ≤ twoWayUnitEdge.walkCount false false 2 :=
    le_tsum (fun _ : {es : List Bool // twoWayUnitEdge.isWalk false es false ∧
      (es.map twoWayUnitEdge.length).sum = 2} => (1 : ℝ≥0∞)) ⟨[false,true],⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
  rw [hone,mul_zero] at he
  exact one_ne_zero (le_antisymm (htwo.trans he) zero_le)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.GraphL2 (V : Type) := lp (fun _ : V => ℝ) (2 : ℝ≥0∞)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.adjacencyOperator {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) : Prop :=
  ∀ f v, (A f) v = ∑' e : {e : E // G.source e = v}, f (G.target e.val)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.boundedDegree {V E : Type} (G : PairedGraph V E) : Prop :=
  ∃ d : ℕ, ∀ v, Finite {e : E // G.source e = v} ∧ Nat.card {e : E // G.source e = v} ≤ d

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem310 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V), G.connected → boundedDegree G → adjacencyOperator G A →
    ∀ v, (∀ k : ℕ, 0 < k → (graphAsVLG G).walkCount v v k ≤ ENNReal.ofReal (‖A‖^k)) ∧
      Tendsto (fun r : ℕ => ((graphAsVLG G).walkCount v v (2*r))^(1/(2*(r : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal ‖A‖))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem311 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V), G.connected → boundedDegree G → adjacencyOperator G A →
    ∀ ε : ℝ, 0 < ε → ∃ f : GraphL2 V, f ≠ 0 ∧
      (Function.support (fun i => f i)).Finite ∧
      ((graphAsVLG G).perron.toReal-ε)*‖f‖ ≤ ‖A f‖

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.nonbacktrackingStep {V E : Type} (G : PairedGraph V E) (a b : E) : Prop :=
  G.target a = G.source b ∧ G.opposite a ≠ b

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.reduced {V E : Type} (G : PairedGraph V E) (es : List E) : Prop :=
  es.IsChain (nonbacktrackingStep G)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.cycleWalk {V E : Type} (G : PairedGraph V E) (v : V) (es : List E) : Prop :=
  es ≠ [] ∧ (graphAsVLG G).isWalk v es v ∧ reduced G es ∧ (es.map G.source).Nodup

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.coversCycle {V E : Type} (G : PairedGraph V E) : Prop :=
  ∃ v es, cycleWalk G v es ∧ (∀ u, u ∈ es.map G.source) ∧
    ∀ e, e ∈ es ∨ G.opposite e ∈ es

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.awayFromArc {V E : Type} (G : PairedGraph V E) (e : E) :=
  edgeRestriction (graphAsVLG G) {a | a ≠ e ∧ a ≠ G.opposite e}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.oneLoopy {V E : Type} (G : PairedGraph V E) : Prop :=
  G.connected ∧ ∀ (e : E) (v : V), ∃ (u : V) (p w : List {a // a ≠ e ∧ a ≠ G.opposite e}),
    (awayFromArc G e).isWalk v p u ∧ w ≠ [] ∧ (awayFromArc G e).isWalk u w u ∧
      reduced G (w.map Subtype.val)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.stronglyNonbacktracking {V E : Type} (G : PairedGraph V E) : Prop :=
  ∀ a b, Relation.ReflTransGen (nonbacktrackingStep G) a b

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.degreeAtLeastTwo {V E : Type} (G : PairedGraph V E) : Prop :=
  ∀ v, ∃ a b : E, a ≠ b ∧ G.source a = v ∧ G.source b = v

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedTheorem39 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E), G.connected →
    (oneLoopy G ↔ stronglyNonbacktracking G) ∧
    (oneLoopy G ↔ ¬ coversCycle G ∧ degreeAtLeastTwo G) ∧
    (∀ d : ℕ, 3 ≤ d → (∀ v, Finite {e : E // G.source e = v} ∧ Nat.card {e : E // G.source e = v} = d) →
      stronglyNonbacktracking G)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.isolatedVertex39 : PairedGraph (Fin 1) (Fin 0) where
  source _ := 0
  opposite e := e
  opposite_involutive _ := rfl

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedTheorem39 : ¬ printedTheorem39 := by
  intro h
  have hc : isolatedVertex39.connected := by
    refine ⟨0,fun v => ?_⟩
    fin_cases v
    exact Relation.ReflTransGen.refl
  have hloopy : oneLoopy isolatedVertex39 := ⟨hc,fun e => Fin.elim0 e⟩
  obtain ⟨a,_,_,_,_⟩ := ((h (Fin 1) (Fin 0) isolatedVertex39 hc).2.1.mp hloopy).2 0
  exact Fin.elim0 a






open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.subdivisionSteps {V E : Type} (G : DirectedVLG V E) (S : Set E) (e : E) : ℕ :=
  open Classical in if e ∈ S then G.length e else 1

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.SubdivisionVertices {V E : Type} (G : DirectedVLG V E) (S : Set E) :=
  V ⊕ (Σ e : E, Fin (subdivisionSteps G S e-1))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.SubdivisionArcs {V E : Type} (G : DirectedVLG V E) (S : Set E) :=
  Σ e : E, Fin (subdivisionSteps G S e)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.subdivideDirected {V E : Type} (G : DirectedVLG V E) (S : Set E) :
    DirectedVLG (SubdivisionVertices G S) (SubdivisionArcs G S) := by
  classical
  refine ⟨fun a => if h : a.2.val = 0 then Sum.inl (G.origin a.1)
          else Sum.inr ⟨a.1,⟨a.2.val-1,?_⟩⟩,
    fun a => if h : a.2.val+1 < subdivisionSteps G S a.1 then Sum.inr ⟨a.1,⟨a.2.val,?_⟩⟩
          else Sum.inl (G.destination a.1),
    fun a => if a.1 ∈ S then 1 else G.length a.1,?_⟩
  · have hlt := a.2.isLt
    omega
  · omega
  · intro a
    split
    · exact Nat.one_pos
    · exact G.positive a.1

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.directedOperationsInvariant : Prop :=
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (S : Set E),
    (∀ u v k, (subdivideDirected G S).walkCount (Sum.inl u) (Sum.inl v) k = G.walkCount u v k) ∧
      (subdivideDirected G S).perron = G.perron) ∧
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (U : Set V),
    G.stronglyConnected → U.Nonempty →
      (∀ (u v : U) k, (realizeVLG G U).walkCount u v k = G.walkCount u.val v.val k) ∧
      (realizeVLG G U).perron = G.perron)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.undirectedRegular {V E : Type} (G : PairedGraph V E) (d : ℕ) : Prop :=
  ∀ v, Finite {e : E // G.source e = v} ∧ Nat.card {e : E // G.source e = v} = d

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.undirectedAcyclic {V E : Type} (G : PairedGraph V E) : Prop :=
  ∀ v es, ¬ cycleWalk G v es

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.sublemma25 : Prop :=
  ∀ (d : ℕ) (V E : Type) [Countable V] [Countable E]
    (G : PairedGraph V E) (A : GraphL2 V →L[ℝ] GraphL2 V), 2 ≤ d → G.connected →
    undirectedAcyclic G → undirectedRegular G d → adjacencyOperator G A →
      ‖A‖ ≤ 2*Real.sqrt ((d : ℝ)-1)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.excludesSubgraphEdges {E W F : Type} {H : PairedGraph W F}
    (f : E ↪ F) : PairedGraph W {e : F // e ∉ Set.range f ∧ H.opposite e ∉ Set.range f} where
  source e := H.source e.val
  opposite e := ⟨H.opposite e.val, ⟨e.property.2,by
    rw [H.opposite_involutive e.val]
    exact e.property.1⟩⟩
  opposite_involutive e := Subtype.ext (H.opposite_involutive e.val)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.isTreeCompletion {V E W F : Type} (d : ℕ) (G : PairedGraph V E) (H : PairedGraph W F) : Prop :=
  H.connected ∧ undirectedRegular H d ∧
    ∃ (fv : V ↪ W) (fe : E ↪ F), (∀ e, fv (G.source e) = H.source (fe e)) ∧
      (∀ e, fe (G.opposite e) = H.opposite (fe e)) ∧
      undirectedAcyclic (excludesSubgraphEdges (H := H) fe)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.treeContinuation {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (d : ℝ) (G : PairedGraph V E) : ℝ :=
  let Z (z : ℝ) := z • adjacency G + Matrix.diagonal (fun v =>
    (d-(outgoing G v).card)/(d-1)*((1-Real.sqrt (1-4*(d-1)*z^2))/2))
  (sSup {z | 0 ≤ z ∧ z ≤ (2*Real.sqrt (d-1))⁻¹ ∧ spectralRadius (Z z) < 1})⁻¹

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.remarkableEquivalences (d irred tree : ℝ) : Prop :=
  (tree = 2*Real.sqrt (d-1) ↔ irred ≤ Real.sqrt (d-1)) ∧
  (tree > 2*Real.sqrt (d-1) ↔ irred > Real.sqrt (d-1))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem313 : Prop := by
  classical
  exact (∀ (d v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 3 ≤ d → G.connected →
    (∀ x, (outgoing G x).card ≤ d) →
      ∀ (V E : Type) [Countable V] [Countable E] (H : PairedGraph V E),
        isTreeCompletion d G H → remarkableEquivalences d G.irredRadius (graphAsVLG H).perron.toReal) ∧
    (∀ (d : ℝ) (v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 2 < d → G.connected →
      (∀ x, ((outgoing G x).card : ℝ) ≤ d) →
        remarkableEquivalences d G.irredRadius (treeContinuation d G))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedTheorem42 : Prop :=
  ∀ (d v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 3 ≤ d → G.connected →
    (∀ x, (outgoing G x).card ≤ d) →
    ∀ (V E : Type) [Countable V] [Countable E] (completion : PairedGraph V E)
      (A : GraphL2 V →L[ℝ] GraphL2 V), isTreeCompletion d G completion → adjacencyOperator completion A →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n+2 → ∀ H : PairedGraph (Fin (n+2)) (Fin m),
        G.includes H → ‖A‖-ε ≤ sortedSpectrum H 1

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.PairedVLG (V E : Type) extends PairedGraph V E where
  length : E → ℕ
  positive : ∀ e, 0 < length e
  pairedLength : ∀ e, length (opposite e) = length e

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.PairedVLG.directed {V E : Type} (G : PairedVLG V E) : DirectedVLG V E :=
  ⟨G.source,G.toPairedGraph.target,G.length,G.positive⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.Turn {V E : Type} (G : PairedVLG V E) :=
  {a : E × E // nonbacktrackingStep G.toPairedGraph a.1 a.2}

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.PairedVLG.nonbacktrackingGraph {V E : Type} (G : PairedVLG V E) : DirectedVLG E (Turn G) :=
  ⟨fun a => a.val.1,fun a => a.val.2,fun a => G.length a.val.2,fun a => G.positive a.val.2⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.PairedVLG.irreduciblePerron {V E : Type} (G : PairedVLG V E) : ℝ≥0∞ :=
  G.nonbacktrackingGraph.perron

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.isSubdivision {V E W F : Type} (G : PairedVLG V E) (H : PairedVLG W F) (S : Set E) : Prop :=
  (∀ e ∈ S, G.opposite e ∈ S ∧ G.opposite e ≠ e) ∧
    ∃ (embed : V ↪ W) (path : E → List F),
    (∀ e, path e ≠ [] ∧ H.directed.isWalk (embed (G.source e)) (path e)
      (embed (G.toPairedGraph.target e)) ∧ reduced H.toPairedGraph (path e) ∧
      path (G.opposite e) = ((path e).map H.opposite).reverse ∧
      ((path e).map H.length).sum = G.length e) ∧
    (∀ e ∈ S, (path e).length = G.length e ∧ ∀ a ∈ path e, H.length a = 1) ∧
    (∀ e ∉ S, (path e).length = 1) ∧
    (∀ a : F, ∃! p : Σ e : E, Fin (path e).length, (path p.1).get p.2 = a) ∧
    (∀ e, ∀ a ∈ (path e).tail, H.source a ∉ Set.range embed ∧
      Finite {b : F // H.source b = H.source a} ∧ Nat.card {b : F // H.source b = H.source a} = 2) ∧
    (∀ w, w ∈ Set.range embed ∨ ∃ e a, a ∈ (path e).tail ∧ H.source a = w)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.proposition37 : Prop :=
  ∀ (V E W F : Type) [Countable V] [Countable E] [Countable W] [Countable F]
    (G : PairedVLG V E) (H : PairedVLG W F),
    (∀ S : Set E, isSubdivision G H S → G.irreduciblePerron = H.irreduciblePerron) ∧
    (∀ S : Set F, isSubdivision H G S → G.irreduciblePerron = H.irreduciblePerron)





open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkAppendVLG {V E : Type} (G : DirectedVLG V E) (u v : V) (p q : List E) :
    G.isWalk u (p ++ q) v ↔ ∃ w, G.isWalk u p w ∧ G.isWalk w q v := by
  induction p generalizing u with
  | nil =>
    constructor
    · exact fun h => ⟨u,rfl,h⟩
    · rintro ⟨w,rfl,h⟩
      exact h
  | cons a p ih =>
    change (u = G.origin a ∧ G.isWalk (G.destination a) (p++q) v) ↔
      ∃ w, (u = G.origin a ∧ G.isWalk (G.destination a) p w) ∧ G.isWalk w q v
    constructor
    · rintro ⟨hu,hw⟩
      obtain ⟨w,hp,hq⟩ := (ih (G.destination a)).mp hw
      exact ⟨w,⟨hu,hp⟩,hq⟩
    · rintro ⟨w,⟨hu,hp⟩,hq⟩
      exact ⟨hu,(ih (G.destination a)).mpr ⟨w,hp,hq⟩⟩

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkEndUniqueVLG {V E : Type} (G : DirectedVLG V E)
    (u v w : V) (p : List E) (hv : G.isWalk u p v) (hw : G.isWalk u p w) : v = w := by
  induction p generalizing u with
  | nil => exact hv.symm.trans hw
  | cons a p ih => exact ih (G.destination a) hv.2 hw.2

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.realizedFirstReturn {V E : Type} (G : DirectedVLG V E) (U : Set V)
    (u : V) (v : U) (p : List E) (h : G.isWalk u p v.val) (hn : p ≠ []) :
    ∃ (w : U) (a b : List E), p = a ++ b ∧ a ≠ [] ∧ G.isWalk u a w.val ∧
      (∀ e ∈ a.tail, G.origin e ∉ U) ∧ G.isWalk w.val b v.val := by
  induction p generalizing u with
  | nil => exact (hn rfl).elim
  | cons e p ih =>
    have ho : u = G.origin e := h.1
    have ht : G.isWalk (G.destination e) p v.val := h.2
    by_cases he : G.destination e ∈ U
    · exact ⟨⟨G.destination e,he⟩,[e],p,rfl,by simp,⟨ho,rfl⟩,by simp,ht⟩
    · have hp : p ≠ [] := by
        intro hp
        subst p
        exact he (ht.symm ▸ v.property)
      obtain ⟨w,a,b,hp',ha,hA,hU,hB⟩ := ih (G.destination e) ht hp
      refine ⟨w,e::a,b,congrArg (e::·) hp',by simp,⟨ho,hA⟩,?_,hB⟩
      intro c hc
      cases a with
      | nil => exact (ha rfl).elim
      | cons a a' =>
        rcases List.mem_cons.mp hc with rfl | hc'
        · simpa only [← hA.1] using he
        · exact hU c hc'

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.flattenRealizedWalk {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (p : List (RealizedEdge G U)) : List E := p.flatMap fun e => e.val.2.2

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.flattenRealizedLength {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (p : List (RealizedEdge G U)) :
    ((flattenRealizedWalk p).map G.length).sum = (p.map (realizeVLG G U).length).sum := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change ((e.val.2.2 ++ flattenRealizedWalk p).map G.length).sum =
      (e.val.2.2.map G.length).sum + (p.map (realizeVLG G U).length).sum
    rw [List.map_append,List.sum_append,ih]

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.flattenRealizedValid {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (u v : U) (p : List (RealizedEdge G U)) (hp : (realizeVLG G U).isWalk u p v) :
    G.isWalk u.val (flattenRealizedWalk p) v.val := by
  induction p generalizing u with
  | nil => exact congrArg Subtype.val hp
  | cons e p ih =>
    have ht : G.isWalk e.val.1.val e.val.2.2 e.val.2.1.val := e.property.2.1
    have hs : u = e.val.1 := hp.1
    exact (walkAppendVLG G u.val v.val _ _).mpr
      ⟨e.val.2.1.val, hs ▸ ht, ih e.val.2.1 hp.2⟩

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.existsRealizedFlatten {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (u v : U) (p : List E) (hp : G.isWalk u.val p v.val) :
    ∃ q : List (RealizedEdge G U), (realizeVLG G U).isWalk u q v ∧ flattenRealizedWalk q = p := by
  by_cases nz : p = []
  · subst p
    exact ⟨[],Subtype.ext hp,rfl⟩
  · obtain ⟨w,a,b,hp',ha,hwalk,havoid,hrest⟩ := realizedFirstReturn G U u.val v p hp nz
    obtain ⟨q,hq,hq'⟩ := existsRealizedFlatten w v b hrest
    let e : RealizedEdge G U := ⟨(u,w,a),ha,hwalk,havoid⟩
    refine ⟨e::q,⟨rfl,hq⟩,?_⟩
    change a ++ flattenRealizedWalk q = p
    rw [hq']
    exact hp'.symm
termination_by p.length
decreasing_by
  rw [hp',List.length_append]
  have hapos := List.length_pos_iff.mpr ha
  omega

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.segmentNoProperPrefix {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (e f : RealizedEdge G U) (hsource : e.val.1 = f.val.1)
    (hprefix : e.val.2.2 <+: f.val.2.2) : e.val.2.2 = f.val.2.2 := by
  obtain ⟨rest, hrest⟩ := hprefix
  cases rest with
  | nil => simpa using hrest
  | cons c rest =>
    have hw : G.isWalk e.val.1.val (e.val.2.2 ++ (c::rest)) f.val.2.1.val := by
      rw [hrest,hsource]
      exact f.property.2.1
    obtain ⟨w, hLeft, hRight⟩ := (walkAppendVLG G _ _ _ _).mp hw
    have hEnd : e.val.2.1.val = w :=
      walkEndUniqueVLG G _ _ _ _ e.property.2.1 hLeft
    have hOrigin : G.origin c = e.val.2.1.val := hRight.1.symm.trans hEnd.symm
    have hMem : c ∈ f.val.2.2.tail := by
      rw [← hrest]
      cases hp : e.val.2.2 with
      | nil => exact (e.property.1 hp).elim
      | cons x p => simp
    exact (f.property.2.2 c hMem (hOrigin.symm ▸ e.val.2.1.property)).elim

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.comparableSegments {E : Type} (p q restP restQ : List E)
    (h : p ++ restP = q ++ restQ) : p <+: q ∨ q <+: p := by
  by_cases hle : p.length ≤ q.length
  · left
    have ht := congrArg (List.take p.length) h
    have hp : p = q.take p.length := by
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,
        List.take_append_of_le_length hle] at ht
      exact ht
    exact List.prefix_iff_eq_take.mpr hp
  · right
    have hle' : q.length ≤ p.length := Nat.le_of_not_ge hle
    have ht := congrArg (List.take q.length) h.symm
    have hq : q = p.take q.length := by
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,
        List.take_append_of_le_length hle'] at ht
      exact ht
    exact List.prefix_iff_eq_take.mpr hq

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.flattenRealizedInjective {V E : Type} {G : DirectedVLG V E} {U : Set V}
    (u v : U) (p q : List (RealizedEdge G U)) (hp : (realizeVLG G U).isWalk u p v)
    (hq : (realizeVLG G U).isWalk u q v)
    (h : flattenRealizedWalk p = flattenRealizedWalk q) : p = q := by
  induction p generalizing u q with
  | nil =>
    cases q with
    | nil => rfl
    | cons f q =>
      have he : f.val.2.2 = [] := (List.append_eq_nil_iff.mp h.symm).1
      exact (f.property.1 he).elim
  | cons e p ih =>
    cases q with
    | nil =>
      have he : e.val.2.2 = [] := (List.append_eq_nil_iff.mp h).1
      exact (e.property.1 he).elim
    | cons f q =>
      have hs : e.val.1 = f.val.1 := hp.1.symm.trans hq.1
      have heq : e.val.2.2 = f.val.2.2 := by
        rcases comparableSegments _ _ _ _ h with hh | hh
        · exact segmentNoProperPrefix e f hs hh
        · exact (segmentNoProperPrefix f e hs.symm hh).symm
      have hdst : e.val.2.1 = f.val.2.1 := by
        apply Subtype.ext
        have he := e.property.2.1
        rw [heq,hs] at he
        exact walkEndUniqueVLG G _ _ _ _ he f.property.2.1
      have hef : e = f := Subtype.ext (Prod.ext hs (Prod.ext hdst heq))
      subst f
      exact congrArg (e::·) (ih e.val.2.1 q hp.2 hq.2 (List.append_cancel_left h))

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.realizationPreservesWalkCountVLG {V E : Type} (G : DirectedVLG V E) (U : Set V)
    (u v : U) (k : ℕ) : (realizeVLG G U).walkCount u v k = G.walkCount u.val v.val k := by
  let expand : {p : List (RealizedEdge G U) // (realizeVLG G U).isWalk u p v ∧
      ((p.map (realizeVLG G U).length).sum = k)} →
        {p : List E // G.isWalk u.val p v.val ∧ ((p.map G.length).sum = k)} :=
    fun p => ⟨flattenRealizedWalk p.val,flattenRealizedValid u v p.val p.property.1,
      (flattenRealizedLength p.val).trans p.property.2⟩
  have hinj : Function.Injective expand := fun p q h =>
    Subtype.ext (flattenRealizedInjective u v p.val q.val p.property.1 q.property.1
      (congrArg Subtype.val h))
  have hsurj : Function.Surjective expand := by
    intro p
    obtain ⟨q,hq,he⟩ := existsRealizedFlatten u v p.val p.property.1
    have hl := flattenRealizedLength q
    rw [he,p.property.2] at hl
    exact ⟨⟨q,hq,hl.symm⟩,Subtype.ext he⟩
  let equiv := Equiv.ofBijective expand ⟨hinj,hsurj⟩
  exact equiv.tsum_eq (fun _ => (1:ℝ≥0∞))






open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkCountRotate37 {V E : Type} (G : DirectedVLG V E)
    (v u : V) (p : List E) (hp : G.isWalk v p u) (k : ℕ)
    (hf : ∀ q, G.isWalk v q v → (q.map G.length).sum = k → p <+: q) :
    G.walkCount v v k ≤ G.walkCount u u k := by
  let source := {q : List E // G.isWalk v q v ∧ (q.map G.length).sum = k}
  let target := {q : List E // G.isWalk u q u ∧ (q.map G.length).sum = k}
  have hSplit (r : source) : r.val = p ++ r.val.drop p.length := by
    obtain ⟨q,hq⟩ := hf r.val r.property.1 r.property.2
    rw [← hq,List.drop_left]
  have hRest (r : source) : G.isWalk u (r.val.drop p.length) v := by
    have h := r.property.1
    rw [hSplit r] at h
    obtain ⟨u',h₁,h₂⟩ := (walkAppendVLG G v v p (r.val.drop p.length)).mp h
    exact (walkEndUniqueVLG G v u u' p hp h₁).symm ▸ h₂
  have hLength (r : source) : ((r.val.drop p.length ++ p).map G.length).sum = k := by
    have h := congrArg (fun q : List E => (q.map G.length).sum) (hSplit r)
    rw [r.property.2,List.map_append,List.sum_append] at h
    rw [List.map_append,List.sum_append,add_comm,← h]
  let rotate (r : source) : target :=
    ⟨r.val.drop p.length ++ p,(walkAppendVLG G u u _ _).2 ⟨v,hRest r,hp⟩,hLength r⟩
  have hInj : Function.Injective rotate := by
    intro a b h
    have hh : a.val.drop p.length ++ p = b.val.drop p.length ++ p := congrArg Subtype.val h
    apply Subtype.ext
    exact (hSplit a).trans ((congrArg (p ++ ·) (List.append_cancel_right hh)).trans (hSplit b).symm)
  exact tsum_comp_le_tsum_of_injective hInj (fun _ => (1:ℝ≥0∞))

open Friedman0405020LateReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.realizationPerronFromPrefixes37 {V E : Type} (G : DirectedVLG V E) (U : Set V)
    (hU : ∀ v : V, ∃ (u : U) (p : List E), G.isWalk v p u.val ∧
      ∀ q, G.isWalk v q v → q ≠ [] → p <+: q) :
    (realizeVLG G U).perron = G.perron := by
  apply le_antisymm
  · unfold DirectedVLG.perron
    refine iSup_le (fun v => iSup_le (fun k => ?_))
    rw [realizationPreservesWalkCountVLG G U]
    exact (le_iSup (fun k : ℕ+ => (G.walkCount v.val v.val k)^(1/(k.val:ℝ))) k).trans
      (le_iSup (fun u : V => ⨆ k : ℕ+, (G.walkCount u u k)^(1/(k.val:ℝ))) v.val)
  · unfold DirectedVLG.perron
    refine iSup_le (fun v => iSup_le (fun k => ?_))
    obtain ⟨u,p,hp,hq⟩ := hU v
    have hCount : G.walkCount v v k ≤ G.walkCount u.val u.val k := by
      apply walkCountRotate37 G v u.val p hp
      intro q hq₁ hq₂
      apply hq q hq₁
      intro h
      subst q
      simp only [List.map_nil,List.sum_nil] at hq₂
      exact (Nat.ne_of_gt k.pos) hq₂.symm
    rw [← realizationPreservesWalkCountVLG G U u u] at hCount
    refine (ENNReal.rpow_le_rpow hCount (by positivity : 0 ≤ 1/(k.val:ℝ))).trans ?_
    exact (le_iSup (fun k : ℕ+ => ((realizeVLG G U).walkCount u u k)^(1/(k.val:ℝ))) k).trans
      (le_iSup (fun u : U => ⨆ k : ℕ+, ((realizeVLG G U).walkCount u u k)^(1/(k.val:ℝ))) u)







open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.PathPos37 {E F : Type} (path : E → List F) :=
  Σ e : E, Fin (path e).length

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.pathArc37 {E F : Type} (path : E → List F) (p : PathPos37 path) : F :=
  (path p.1).get p.2

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.pathStart37 {V F : Type} (H : DirectedVLG V F) {p : List F} {u v : V}
    (h : H.isWalk u p v) (hp : 0 < p.length) : H.origin (p.get ⟨0,hp⟩) = u := by
  cases p with
  | nil => simp at hp
  | cons a p => exact h.1.symm

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.pathEnd37 {V F : Type} (H : DirectedVLG V F) {p : List F} {u v : V}
    (h : H.isWalk u p v) (hp : 0 < p.length) : H.destination (p.get ⟨p.length-1,by omega⟩) = v := by
  induction p generalizing u with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil => exact h.2
    | cons b p =>
      exact ih h.2 (by simp)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.pathTailMem37 {F : Type} {p : List F} (j : Fin p.length) (hj : j.val ≠ 0) :
    p.get j ∈ p.tail := by
  cases p with
  | nil => exact Fin.elim0 j
  | cons a p =>
    let i : Fin p.length := ⟨j.val-1,by have := j.isLt; simp at this; omega⟩
    have h : j = i.succ := Fin.ext (by dsimp [i]; omega)
    rw [h]
    exact List.get_mem p i

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.cardTwoForces37 {A : Type} [Finite A] (hA : Nat.card A = 2)
    {a b x : A} (h : a ≠ b) : x = a ∨ x = b := by
  classical
  let _ := Fintype.ofFinite A
  by_contra! hh
  let e : Fin 3 → A := ![a,b,x]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;> tauto
  have hb := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hA] at hb
  omega

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.invPathLast37 {V E W F : Type} (G : PairedVLG V E) (H : PairedVLG W F)
    (path : E → List F) (h : ∀ e, path (G.opposite e) = ((path e).map H.opposite).reverse)
    (hn : ∀ e, 0 < (path e).length) (e : E) :
    H.opposite (pathArc37 path ⟨e,⟨(path e).length-1,by have := hn e; omega⟩⟩) =
      pathArc37 path ⟨G.opposite e,⟨0,hn (G.opposite e)⟩⟩ := by
  have hh := congrArg (fun p : List F => p[0]?) (h e)
  have hl : 0 < ((path e).map H.opposite).reverse.length := by simpa using hn e
  rw [List.getElem?_eq_getElem (hn (G.opposite e)), List.getElem?_eq_getElem hl,
    List.getElem_reverse,List.getElem_map] at hh
  simp only [List.length_map,Nat.sub_zero] at hh
  simpa [pathArc37,List.get_eq_getElem] using hh.symm

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.SubdivisionLayout37 {V E W F : Type} (G : PairedVLG V E) (H : PairedVLG W F) where
  path : E → List F
  nonemptyPath : ∀ e, 0 < (path e).length
  lengthPath : ∀ e, ((path e).map H.length).sum = G.length e
  arcBijective : Function.Bijective (pathArc37 path)
  internalTurn : ∀ (e : E) (i : ℕ) (hi : i+1 < (path e).length) (a : F),
    nonbacktrackingStep H.toPairedGraph (pathArc37 path ⟨e,⟨i,by omega⟩⟩) a ↔
      a = pathArc37 path ⟨e,⟨i+1,hi⟩⟩
  boundaryTurn : ∀ (e : E) (a : F),
    nonbacktrackingStep H.toPairedGraph
        (pathArc37 path ⟨e,⟨(path e).length-1,by have := nonemptyPath e; omega⟩⟩) a ↔
      ∃ f : E, nonbacktrackingStep G.toPairedGraph e f ∧
        a = pathArc37 path ⟨f,⟨0,nonemptyPath f⟩⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.layoutFromSubdivision37 {V E W F : Type} (G : PairedVLG V E) (H : PairedVLG W F)
    (S : Set E) (h : isSubdivision G H S) : Nonempty (SubdivisionLayout37 G H) := by
  classical
  obtain ⟨_,embed,path,hPath,_,_,hOnce,hInterior,_⟩ := h
  have hn (e : E) : 0 < (path e).length := List.length_pos_iff.mpr (hPath e).1
  have hBij : Function.Bijective (pathArc37 path) :=
    ⟨fun p q hpq => (hOnce (pathArc37 path p)).unique rfl hpq.symm,
      fun a => (hOnce a).exists⟩
  have hinternal (e : E) (j : Fin (path e).length) (hj : j.val ≠ 0) :
      H.source (pathArc37 path ⟨e,j⟩) ∉ Set.range embed ∧
      Finite {b : F // H.source b = H.source (pathArc37 path ⟨e,j⟩)} ∧
      Nat.card {b : F // H.source b = H.source (pathArc37 path ⟨e,j⟩)} = 2 :=
    hInterior e _ (pathTailMem37 j hj)
  have hFirst (e : E) : H.source (pathArc37 path ⟨e,⟨0,hn e⟩⟩) = embed (G.source e) :=
    pathStart37 H.directed (hPath e).2.1 (hn e)
  have hLast (e : E) : H.toPairedGraph.target
      (pathArc37 path ⟨e,⟨(path e).length-1,by have := hn e; omega⟩⟩) = embed (G.toPairedGraph.target e) :=
    pathEnd37 H.directed (hPath e).2.1 (hn e)
  refine ⟨⟨path,hn,fun e => (hPath e).2.2.2.2,hBij,?_,?_⟩⟩
  · intro e i hi a
    let p := pathArc37 path ⟨e,⟨i,by omega⟩⟩
    let q := pathArc37 path ⟨e,⟨i+1,hi⟩⟩
    have hchain := (hPath e).2.2.1
    unfold reduced at hchain
    rw [List.isChain_iff_getElem] at hchain
    have hturn : nonbacktrackingStep H.toPairedGraph p q := hchain i hi
    constructor
    · intro hpa
      obtain ⟨_,hf,hcard⟩ := hinternal e ⟨i+1,hi⟩ (Nat.succ_ne_zero i)
      let _ := hf
      let x : {b : F // H.source b = H.source q} := ⟨a,hpa.1.symm.trans hturn.1⟩
      let a₁ : {b : F // H.source b = H.source q} := ⟨H.opposite p,hturn.1⟩
      let a₂ : {b : F // H.source b = H.source q} := ⟨q,rfl⟩
      have hne : a₁ ≠ a₂ := fun hh => hturn.2 (congrArg Subtype.val hh)
      rcases cardTwoForces37 hcard hne (x := x) with hh | hh
      · exact (hpa.2 (congrArg Subtype.val hh).symm).elim
      · exact congrArg Subtype.val hh
    · intro h
      subst a
      exact hturn
  · intro e a
    have hRev := invPathLast37 G H path (fun e => (hPath e).2.2.2.1) hn e
    constructor
    · intro hturn
      obtain ⟨⟨f,j⟩,ha⟩ := hBij.2 a
      have hj : j.val = 0 := by
        by_contra hj
        have hOut := (hinternal f j hj).1
        exact hOut ⟨G.toPairedGraph.target e, (hLast e).symm.trans (hturn.1.trans (congrArg H.source ha).symm)⟩
      have hja : j = (⟨0,hn f⟩ : Fin (path f).length) := Fin.ext hj
      subst j
      refine ⟨f,⟨embed.injective ((hLast e).symm.trans
        (hturn.1.trans ((congrArg H.source ha).symm.trans (hFirst f)))),?_⟩,ha.symm⟩
      intro hInv
      apply hturn.2
      rw [hRev,← ha,hInv]
    · rintro ⟨f,hf,rfl⟩
      refine ⟨(hLast e).trans ((congrArg embed hf.1).trans (hFirst f).symm),?_⟩
      intro he
      rw [hRev] at he
      exact hf.2 (congrArg Sigma.fst (hBij.1 he))









open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.atArc (e : E) (i : ℕ) (hi : i < (L.path e).length) : F :=
  pathArc37 L.path ⟨e,⟨i,hi⟩⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.lastArc (e : E) : F :=
  L.atArc e ((L.path e).length-1) (by have := L.nonemptyPath e; omega)

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.boundary : Set F := Set.range L.lastArc

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.arcInjective {e f : E} {i j : ℕ} {hi : i < (L.path e).length}
    {hj : j < (L.path f).length} (h : L.atArc e i hi = L.atArc f j hj) : e = f ∧ i = j := by
  have hA := L.arcBijective.1 h
  have hE := congrArg Sigma.fst hA
  have hI := congrArg (fun p : PathPos37 L.path => p.2.val) hA
  exact ⟨hE,hI⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.internalNotBoundary (e : E) (i : ℕ) (hi : i+1 < (L.path e).length) :
    L.atArc e i (by omega) ∉ L.boundary := by
  rintro ⟨f,h⟩
  obtain ⟨hef,hh⟩ := L.arcInjective h
  subst f
  omega

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.innerTurn (e : E) (i : ℕ) (hi : i+1 < (L.path e).length) : Turn H :=
  ⟨(L.atArc e i (by omega),L.atArc e (i+1) hi),(L.internalTurn e i hi _).2 rfl⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.travel (e : E) (i d : ℕ) (h : i+d < (L.path e).length) : List (Turn H) :=
  match d with
  | 0 => []
  | d+1 => L.innerTurn e i (by omega) :: travel e (i+1) d (by omega)
termination_by d

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.travelValid (e : E) (i d : ℕ) (h : i+d < (L.path e).length) :
    H.nonbacktrackingGraph.isWalk (L.atArc e i (by omega)) (L.travel e i d h) (L.atArc e (i+d) h) := by
  induction d generalizing i with
  | zero => simp [travel,DirectedVLG.isWalk]
  | succ d ih =>
    rw [travel]
    change L.atArc e i (by omega) = L.atArc e i (by omega) ∧
      H.nonbacktrackingGraph.isWalk (L.atArc e (i+1) (by omega))
        (L.travel e (i+1) d (by omega)) (L.atArc e (i+(d+1)) h)
    exact ⟨rfl,by simpa only [show i+1+d = i+(d+1) by omega] using ih (i+1) (by omega)⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.travelWeight (e : E) (i d : ℕ) (h : i+d < (L.path e).length) :
    ((L.travel e i d h).map H.nonbacktrackingGraph.length).sum =
      ((List.ofFn (fun j : Fin d => H.length (L.atArc e (i+1+j.val) (by have := j.isLt; omega))))).sum := by
  induction d generalizing i with
  | zero => simp [travel]
  | succ d ih =>
    rw [travel,List.ofFn_succ]
    change H.length (L.atArc e (i+1) (by omega)) +
      ((L.travel e (i+1) d (by omega)).map H.nonbacktrackingGraph.length).sum = _
    rw [ih]
    simp only [List.sum_cons,Fin.val_zero,add_zero]
    congr 2
    apply congrArg (fun f : Fin d → ℕ => List.ofFn f)
    funext j
    have hj : i+1+1+j.val = i+1+j.succ.val := by simp; omega
    simp only [hj]

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.travelInternal (e : E) (i d : ℕ) (h : i+d < (L.path e).length) :
    ∀ a ∈ L.travel e i d h, H.nonbacktrackingGraph.origin a ∉ L.boundary := by
  induction d generalizing i with
  | zero => simp [travel]
  | succ d ih =>
    intro a ha
    rw [travel,List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact L.internalNotBoundary e i (by omega)
    · exact ih (i+1) (by omega) _ ha

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.firstTurnUnique (e : E) (i : ℕ) (hi : i+1 < (L.path e).length) (c : Turn H)
    (hc : H.nonbacktrackingGraph.origin c = L.atArc e i (by omega)) :
    c = L.innerTurn e i hi := by
  have hturn := c.property
  change c.val.1 = L.atArc e i (by omega) at hc
  change nonbacktrackingStep H.toPairedGraph c.val.1 c.val.2 at hturn
  rw [hc] at hturn
  exact Subtype.ext (Prod.ext hc ((L.internalTurn e i hi _).1 hturn))

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.travelPrefix (e : E) (i d : ℕ) (h : i+d < (L.path e).length)
    (v : F) (q : List (Turn H)) (hq : H.nonbacktrackingGraph.isWalk (L.atArc e i (by omega)) q v)
    (hStop : ∀ j (hj : i ≤ j ∧ j < i+d), v ≠ L.atArc e j (by omega)) :
    L.travel e i d h <+: q := by
  induction d generalizing i q with
  | zero => rw [travel]; exact List.nil_prefix
  | succ d ih =>
    cases q with
    | nil => exact (hStop i (by omega) hq.symm).elim
    | cons c q =>
      rw [travel]
      have hC := L.firstTurnUnique e i (by omega) c hq.1.symm
      subst c
      have h := ih (i+1) (by omega) q hq.2 (fun j hj => hStop j (by omega))
      obtain ⟨w,hw⟩ := h
      exact ⟨w,congrArg (L.innerTurn e i (by omega) :: ·) hw⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.prefixForClosed (v : F) : ∃ (u : L.boundary) (p : List (Turn H)),
    H.nonbacktrackingGraph.isWalk v p u.val ∧
      ∀ q, H.nonbacktrackingGraph.isWalk v q v → q ≠ [] → p <+: q := by
  obtain ⟨⟨e,⟨i,hi⟩⟩,rfl⟩ := L.arcBijective.2 v
  let j := (L.path e).length-1
  let d := j-i
  have hd : i+d = j := by dsimp [d,j]; omega
  let u : L.boundary := ⟨L.lastArc e,⟨e,rfl⟩⟩
  refine ⟨u,L.travel e i d (by omega),?_,?_⟩
  · have hd' : i+d = (L.path e).length-1 := hd
    simpa only [u,lastArc,hd',atArc] using L.travelValid e i d (by omega)
  · intro q hq hn
    by_cases hd0 : d = 0
    · simp [hd0,travel]
    · obtain ⟨d',hd'⟩ : ∃ d', d = d'+1 := ⟨d-1,by omega⟩
      have hdpos : i+1 < (L.path e).length := by omega
      have hsplit : L.travel e i d (by omega) =
          L.innerTurn e i hdpos :: L.travel e (i+1) d' (by omega) := by simp [hd',travel]
      rw [hsplit]
      cases q with
      | nil => exact (hn rfl).elim
      | cons c q =>
        have hc := L.firstTurnUnique e i hdpos c hq.1.symm
        subst c
        have hPrefix := L.travelPrefix e (i+1) d' (by omega) _ q hq.2
          (fun j hj hEq => by have h := (L.arcInjective hEq).2; omega)
        obtain ⟨w,hw⟩ := hPrefix
        exact ⟨w,congrArg (L.innerTurn e i hdpos :: ·) hw⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.perronAtRetainedBoundary37 :
    (realizeVLG H.nonbacktrackingGraph L.boundary).perron = H.irreduciblePerron :=
  realizationPerronFromPrefixes37 H.nonbacktrackingGraph L.boundary L.prefixForClosed








open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkIso37 {V E W F : Type} (G : DirectedVLG V E) (H : DirectedVLG W F)
    (a : V ≃ W) (b : E ≃ F)
    (ho : ∀ e, H.origin (b e) = a (G.origin e)) (hd : ∀ e, H.destination (b e) = a (G.destination e))
    (u v : V) (p : List E) : H.isWalk (a u) (p.map b) (a v) ↔ G.isWalk u p v := by
  induction p generalizing u with
  | nil => exact a.injective.eq_iff
  | cons c p ih =>
    simp only [List.map_cons,DirectedVLG.isWalk,ho,hd,a.injective.eq_iff,ih]

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.perronIso37 {V E W F : Type} (G : DirectedVLG V E) (H : DirectedVLG W F)
    (a : V ≃ W) (b : E ≃ F) (ho : ∀ e, H.origin (b e) = a (G.origin e))
    (hd : ∀ e, H.destination (b e) = a (G.destination e)) (hl : ∀ e, H.length (b e) = G.length e) :
    H.perron = G.perron := by
  have hL (p : List E) : ((p.map b).map H.length).sum = (p.map G.length).sum := by
    rw [List.map_map]
    simp only [Function.comp_def,hl]
  have hcount (u v : V) (k : ℕ) : H.walkCount (a u) (a v) k = G.walkCount u v k := by
    let e : {p : List E // G.isWalk u p v ∧ (p.map G.length).sum = k} ≃
        {p : List F // H.isWalk (a u) p (a v) ∧ (p.map H.length).sum = k} :=
      { toFun := fun p => ⟨p.val.map b,(walkIso37 G H a b ho hd u v _).2 p.property.1,
          (hL p.val).trans p.property.2⟩
        invFun := fun p => by
          let q := p.val.map b.symm
          have hq : q.map b = p.val := by simp [q,List.map_map,Function.comp_def]
          exact ⟨q,(walkIso37 G H a b ho hd u v q).1 (hq.symm ▸ p.property.1),
            (hL q).symm.trans ((congrArg (fun l => (l.map H.length).sum) hq).trans p.property.2)⟩
        left_inv := fun p => Subtype.ext (by simp [List.map_map,Function.comp_def])
        right_inv := fun p => Subtype.ext (by simp [List.map_map,Function.comp_def]) }
    exact (e.tsum_eq (fun _ => (1:ℝ≥0∞))).symm
  unfold DirectedVLG.perron
  apply le_antisymm
  · refine iSup_le (fun v => iSup_le (fun k => ?_))
    obtain ⟨v,rfl⟩ := a.surjective v
    rw [hcount]
    exact (le_iSup (fun k : ℕ+ => (G.walkCount v v k)^(1/(k.val:ℝ))) k).trans
      (le_iSup (fun u : V => ⨆ k : ℕ+, (G.walkCount u u k)^(1/(k.val:ℝ))) v)
  · refine iSup_le (fun v => iSup_le (fun k => ?_))
    rw [← hcount]
    exact (le_iSup (fun k : ℕ+ => (H.walkCount (a v) (a v) k)^(1/(k.val:ℝ))) k).trans
      (le_iSup (fun u : W => ⨆ k : ℕ+, (H.walkCount u u k)^(1/(k.val:ℝ))) (a v))



open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
noncomputable def Friedman0405020LateReadback.SubdivisionLayout37.endpoint : E ≃ L.boundary :=
  Equiv.ofInjective L.lastArc (fun _ _ h => (L.arcInjective h).1)

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.outbound (e f : E) (h : nonbacktrackingStep G.toPairedGraph e f) : Turn H :=
  ⟨(L.lastArc e,L.atArc f 0 (L.nonemptyPath f)),(L.boundaryTurn e _).2 ⟨f,h,rfl⟩⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
def Friedman0405020LateReadback.SubdivisionLayout37.fullTravel (t : Turn G) : List (Turn H) :=
  L.outbound t.val.1 t.val.2 t.property ::
    L.travel t.val.2 0 ((L.path t.val.2).length-1) (by have := L.nonemptyPath t.val.2; omega)

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.fullTravelValid (t : Turn G) :
    H.nonbacktrackingGraph.isWalk (L.endpoint t.val.1).val (L.fullTravel t) (L.endpoint t.val.2).val := by
  refine ⟨rfl,?_⟩
  change H.nonbacktrackingGraph.isWalk (L.atArc t.val.2 0 (L.nonemptyPath t.val.2))
    (L.travel t.val.2 0 ((L.path t.val.2).length-1) (by have := L.nonemptyPath t.val.2; omega))
    (L.lastArc t.val.2)
  simpa only [lastArc,zero_add] using L.travelValid t.val.2 0 ((L.path t.val.2).length-1)
    (by have := L.nonemptyPath t.val.2; omega)

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.fullTravelWeight (t : Turn G) :
    ((L.fullTravel t).map H.nonbacktrackingGraph.length).sum = G.nonbacktrackingGraph.length t := by
  let f := t.val.2
  let d := (L.path f).length-1
  have hd : d+1 = (L.path f).length := by have := L.nonemptyPath f; omega
  change H.length (L.atArc f 0 (L.nonemptyPath f)) +
    ((L.travel f 0 d (by omega)).map H.nonbacktrackingGraph.length).sum = G.length f
  rw [L.travelWeight,← L.lengthPath]
  let v := fun i : Fin (d+1) => H.length (L.atArc f i.val (by have := i.isLt; omega))
  have hList : List.ofFn v = (L.path f).map H.length := by
    apply List.ext_getElem
    · simp [hd]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn,List.getElem_map,v,atArc,pathArc37,List.get_eq_getElem]
  have h := congrArg List.sum hList
  rw [List.ofFn_succ,List.sum_cons] at h
  have hTail : (List.ofFn (fun j : Fin d => H.length (L.atArc f (0+1+j.val) (by have := j.isLt; omega)))) =
      List.ofFn (fun j : Fin d => v j.succ) := by
    apply congrArg (fun f : Fin d → ℕ => List.ofFn f)
    funext j
    have hIdx : 0+1+j.val = j.succ.val := by simp; omega
    simp only [v,hIdx]
  rw [hTail]
  exact h

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
noncomputable def Friedman0405020LateReadback.SubdivisionLayout37.liftTurn (t : Turn G) : RealizedEdge H.nonbacktrackingGraph L.boundary :=
  ⟨(L.endpoint t.val.1,L.endpoint t.val.2,L.fullTravel t),by simp [fullTravel],
    L.fullTravelValid t,by
      intro a ha
      change a ∈ L.travel t.val.2 0 ((L.path t.val.2).length-1) _ at ha
      exact L.travelInternal _ _ _ _ a ha⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.liftTurnInjective : Function.Injective L.liftTurn := by
  intro a b h
  have h₀ := congrArg (fun t : RealizedEdge H.nonbacktrackingGraph L.boundary => t.val.1) h
  have h₁ := congrArg (fun t : RealizedEdge H.nonbacktrackingGraph L.boundary => t.val.2.1) h
  exact Subtype.ext (Prod.ext (L.endpoint.injective h₀) (L.endpoint.injective h₁))

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.liftTurnSurjective : Function.Surjective L.liftTurn := by
  intro a
  obtain ⟨⟨u,v,p⟩,hn,hw,hp⟩ := a
  obtain ⟨e,rfl⟩ := L.endpoint.surjective u
  cases p with
  | nil => exact (hn rfl).elim
  | cons c p =>
    have hc : c.val.1 = L.lastArc e := hw.1.symm
    have hturn := c.property
    change nonbacktrackingStep H.toPairedGraph c.val.1 c.val.2 at hturn
    rw [hc] at hturn
    obtain ⟨f,hf,hF⟩ := (L.boundaryTurn e c.val.2).1 hturn
    have hc' : c = L.outbound e f hf := Subtype.ext (Prod.ext hc hF)
    subst c
    let d := (L.path f).length-1
    let δ := L.travel f 0 d (by have := L.nonemptyPath f; omega)
    have hPrefix : δ <+: p := by
      apply L.travelPrefix f 0 d _ v.val p hw.2
      intro j hj hv
      apply L.internalNotBoundary f j (by dsimp [d] at hj; omega)
      exact hv ▸ v.property
    obtain ⟨q,hq⟩ := hPrefix
    have hPath : H.nonbacktrackingGraph.isWalk (L.atArc f 0 (L.nonemptyPath f)) (δ++q) v.val := by
      rw [hq]
      exact hw.2
    obtain ⟨w,hδ,hqWalk⟩ := (walkAppendVLG H.nonbacktrackingGraph _ _ _ _).1 hPath
    have hδ' : H.nonbacktrackingGraph.isWalk (L.atArc f 0 (L.nonemptyPath f)) δ (L.lastArc f) := by
      simpa only [δ,d,lastArc,zero_add] using L.travelValid f 0 d (by have := L.nonemptyPath f; omega)
    have hEnd : w = L.lastArc f := walkEndUniqueVLG H.nonbacktrackingGraph _ _ _ _ hδ hδ'
    subst w
    cases q with
    | nil =>
      have hv : (L.endpoint f) = v := Subtype.ext hqWalk
      refine ⟨⟨(e,f),hf⟩,Subtype.ext (Prod.ext rfl (Prod.ext hv ?_))⟩
      change L.outbound e f hf :: δ = L.outbound e f hf :: p
      rw [← hq,List.append_nil]
    | cons x q =>
      have hx : x ∈ p := by rw [← hq]; simp
      have hxO : H.nonbacktrackingGraph.origin x = L.lastArc f := hqWalk.1.symm
      exact (hp x hx ⟨f,hxO.symm⟩).elim

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
noncomputable def Friedman0405020LateReadback.SubdivisionLayout37.boundaryTurnEquiv37 :
    Turn G ≃ RealizedEdge H.nonbacktrackingGraph L.boundary :=
  Equiv.ofBijective L.liftTurn ⟨L.liftTurnInjective,L.liftTurnSurjective⟩

open Friedman0405020LateReadback Friedman0405020LateReadback.SubdivisionLayout37 Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
variable {V E W F : Type} {G : PairedVLG V E} {H : PairedVLG W F} in
variable (L : SubdivisionLayout37 G H) in
theorem Friedman0405020LateReadback.SubdivisionLayout37.compareBoundary37 :
    (realizeVLG H.nonbacktrackingGraph L.boundary).perron = G.irreduciblePerron :=
  perronIso37 G.nonbacktrackingGraph (realizeVLG H.nonbacktrackingGraph L.boundary)
    L.endpoint L.boundaryTurnEquiv37 (fun _ => rfl) (fun _ => rfl) L.fullTravelWeight


open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveProposition37 : proposition37 := by
  intro V E W F _ _ _ _ G H
  have h {V E W F : Type} (G : PairedVLG V E) (H : PairedVLG W F) (S : Set E)
      (hs : isSubdivision G H S) : G.irreduciblePerron = H.irreduciblePerron := by
    obtain ⟨L⟩ := layoutFromSubdivision37 G H S hs
    exact L.compareBoundary37.symm.trans L.perronAtRetainedBoundary37
  exact ⟨h G H, fun S hs => (h H G S hs).symm⟩






open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.fixedLoop (size : ℕ+) : DirectedVLG Unit Unit :=
  ⟨id, id, fun _ => size, fun _ => size.pos⟩

open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.fixedLoopPerronLower (size : ℕ+) : 1 ≤ (fixedLoop size).perron := by
  let G := fixedLoop size
  have hw : 1 ≤ G.walkCount () () size :=
    le_tsum (fun _ : {es : List Unit //
      G.isWalk () es () ∧ (es.map G.length).sum = size} => 1)
      ⟨[()], ⟨⟨rfl, rfl⟩, by simp [G, fixedLoop]⟩⟩
  have hp : 1 ≤ (G.walkCount () () size) ^ (1/(size.val : ℝ)) := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow hw (show 0 ≤ 1/(size.val : ℝ) by positivity)
  exact hp.trans ((le_iSup (fun k : ℕ+ => (G.walkCount () () k) ^ (1/(k.val : ℝ))) size).trans
    (le_iSup (fun u : Unit => ⨆ k : ℕ+, (G.walkCount u u k) ^ (1/(k.val : ℝ))) ()))

open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.emptyEdgePerron {V E : Type} (G : DirectedVLG V E) :
    (edgeRestriction G ∅).perron = 0 := by
  classical
  let H := edgeRestriction G (∅ : Set E)
  have hzero (u : V) (k : ℕ+) : H.walkCount u u k = 0 := by
    have : IsEmpty {es : List (∅ : Set E) //
        H.isWalk u es u ∧ (es.map H.length).sum = (k : ℕ)} := by
      refine ⟨fun ⟨es, h⟩ => ?_⟩
      cases es with
      | nil =>
        have hk : 0 = (k : ℕ) := h.2
        exact k.pos.ne' hk.symm
      | cons a _ => exact a.property
    simp [DirectedVLG.walkCount]
  unfold DirectedVLG.perron
  change (⨆ u : V, ⨆ k : ℕ+, (H.walkCount u u k)^(1/(k.val : ℝ))) = 0
  simp only [hzero]
  simp

open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedTheorem36 : ¬ theorem36 := by
  intro h
  let g : DirectedVLG Unit Unit := fixedLoop 1
  have ht : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => Nat.le_succ i) tendsto_id
  have hlim := h Unit Unit g (fun i _ => i+1) ∅ (fun _ _ => Nat.succ_pos _)
    (fun e he => False.elim he) (fun _ _ => ht)
  rw [emptyEdgePerron] at hlim
  have hs : (0 : ℝ≥0∞) ∈ Ici 1 := isClosed_Ici.mem_of_tendsto hlim
    (Eventually.of_forall fun i => fixedLoopPerronLower ⟨i+1, Nat.succ_pos _⟩)
  exact (not_le_of_gt (show (0 : ℝ≥0∞) < 1 by simp)) hs


open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedDirectedOperationsInvariant : Prop :=
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (S : Set E),
    (∀ u v k, (subdivideDirected G S).walkCount (Sum.inl u) (Sum.inl v) k = G.walkCount u v k) ∧
      (subdivideDirected G S).perron = G.perron) ∧
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (U : Set V),
    G.stronglyConnected →
      (∀ (u v : U) k, (realizeVLG G U).walkCount u v k = G.walkCount u.val v.val k) ∧
      (realizeVLG G U).perron = G.perron)

open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedDirectedOperationsInvariant : ¬ printedDirectedOperationsInvariant := by
  intro h
  let G := fixedLoop 1
  have hConnected : G.stronglyConnected := fun _ _ => ⟨[], Subsingleton.elim _ _⟩
  have hEmpty : (realizeVLG G (∅ : Set Unit)).perron = 0 := by
    unfold DirectedVLG.perron
    simp
  have hEq := (h.2 Unit Unit G ∅ hConnected).2
  rw [hEmpty] at hEq
  have hle := fixedLoopPerronLower 1
  change 1 ≤ G.perron at hle
  rw [← hEq] at hle
  exact (not_le_of_gt (show (0 : ℝ≥0∞) < 1 by simp)) hle







open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.UnitWalk {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :=
  {es : List E // (graphAsVLG G).isWalk u es v ∧ ((es.map (graphAsVLG G).length).sum = k)}

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.unitLength {V E : Type} (G : PairedGraph V E) (es : List E) :
    (es.map (graphAsVLG G).length).sum = es.length := by
  simp [graphAsVLG]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.unitWalkCons {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :
    UnitWalk G u v (k+1) ≃ Σ a : {e : E // G.source e = u}, UnitWalk G (G.target a.val) v k where
  toFun w := by
    obtain ⟨es, hwalk, hlen⟩ := w
    cases es with
    | nil => simp at hlen
    | cons a es =>
      rw [unitLength] at hlen
      refine ⟨⟨a,hwalk.1.symm⟩, es,hwalk.2,?_⟩
      rw [unitLength]
      exact Nat.add_right_cancel hlen
  invFun w := by
    obtain ⟨a,w⟩ := w
    refine ⟨a.val :: w.val, ⟨a.property.symm, w.property.1⟩, ?_⟩
    have h := w.property.2
    rw [unitLength] at h ⊢
    exact congrArg Nat.succ h
  left_inv w := by
    rcases w with ⟨es, hw, hl⟩
    cases es with
    | nil => simp at hl
    | cons a es => rfl
  right_inv w := by
    rcases w with ⟨⟨a,ha⟩,es,hw,hl⟩
    rfl

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkCountSucc {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :
    (graphAsVLG G).walkCount u v (k+1) =
      ∑' e : {e : E // G.source e = u}, (graphAsVLG G).walkCount (G.target e.val) v k := by
  unfold DirectedVLG.walkCount
  exact ((unitWalkCons G u v k).tsum_eq (fun _ => (1 : ℝ≥0∞))).trans
    (tsum_sigma' (fun _ => (1 : ℝ≥0∞)))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.walkCountZero {V E : Type} [DecidableEq V] (G : PairedGraph V E) (u v : V) :
    (graphAsVLG G).walkCount u v 0 = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst v
    let e : UnitWalk G u u 0 := ⟨[], rfl, rfl⟩
    have : Unique (UnitWalk G u u 0) :=
      ⟨⟨e⟩, fun w => Subtype.ext (List.length_eq_zero_iff.mp
        ((unitLength G w.val).symm.trans w.property.2))⟩
    simp [DirectedVLG.walkCount]
  · have : IsEmpty (UnitWalk G u v 0) := by
      refine ⟨fun w => huv ?_⟩
      have hw : w.val = [] := List.length_eq_zero_iff.mp ((unitLength G w.val).symm.trans w.property.2)
      simpa only [hw, DirectedVLG.isWalk] using w.property.1
    simp [DirectedVLG.walkCount, huv]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencyPowerEntry {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (hA : adjacencyOperator G A) (hFinite : boundedDegree G)
    (u v : V) (k : ℕ) :
    0 ≤ ((A ^ k) (lp.single 2 v (1 : ℝ))) u ∧
      ENNReal.ofReal (((A ^ k) (lp.single 2 v (1 : ℝ))) u) = (graphAsVLG G).walkCount u v k := by
  classical
  obtain ⟨_,hd⟩ := hFinite
  induction k generalizing u with
  | zero =>
    rw [pow_zero, walkCountZero]
    change 0 ≤ lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ) u ∧
      ENNReal.ofReal (lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ) u) = if u = v then 1 else 0
    by_cases huv : u = v <;> simp [lp.single_apply, huv]
  | succ k ih =>
    let _ : Finite {e : E // G.source e = u} := (hd u).1
    let _ := Fintype.ofFinite {e : E // G.source e = u}
    have hp : (A ^ (k+1)) (lp.single 2 v (1 : ℝ)) = A ((A ^ k) (lp.single 2 v (1 : ℝ))) := by
      rw [pow_succ']
      rfl
    rw [hp, hA, walkCountSucc]
    simp only [tsum_fintype]
    have hnn (a : {e : E // G.source e = u}) :
        0 ≤ ((A ^ k) (lp.single 2 v (1 : ℝ))) (G.target a.val) := (ih _).1
    exact ⟨Finset.sum_nonneg (fun a _ => hnn a), by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => hnn a)]
      exact Finset.sum_congr rfl (fun a _ => (ih (G.target a.val)).2)⟩

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.powerSingleNorm {V : Type} [DecidableEq V]
    (A : GraphL2 V →L[ℝ] GraphL2 V) (v : V) (k : ℕ) :
    ‖(A ^ k) (lp.single 2 v (1 : ℝ))‖ ≤ ‖A‖ ^ k := by
  have hsingle : ‖lp.single (E := fun _ : V => ℝ) (2 : ℝ≥0∞) v (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hsingle.le
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (A.le_opNorm ((A^k) (lp.single 2 v (1 : ℝ)))).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.printedTheorem310UpperBound {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (hA : adjacencyOperator G A) (hd : boundedDegree G)
    (v : V) (k : ℕ) :
    (graphAsVLG G).walkCount v v k ≤ ENNReal.ofReal (‖A‖ ^ k) := by
  classical
  obtain ⟨hn, hc⟩ := adjacencyPowerEntry G A hA hd v v k
  rw [← hc]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ‖((A^k) (lp.single 2 v (1 : ℝ))) v‖ := (Real.norm_of_nonneg hn).symm
    _ ≤ ‖(A^k) (lp.single 2 v (1 : ℝ))‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ _ := powerSingleNorm A v k

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.perron_le_adjacencyNorm {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (hA : adjacencyOperator G A) (hd : boundedDegree G) :
    (graphAsVLG G).perron ≤ ENNReal.ofReal ‖A‖ := by
  refine iSup_le fun v => iSup_le fun k => ?_
  have h : (graphAsVLG G).walkCount v v k ≤ (ENNReal.ofReal ‖A‖) ^ (k : ℕ) := by
    rw [← ENNReal.ofReal_pow (norm_nonneg A)]
    exact printedTheorem310UpperBound G A hA hd v k
  refine (ENNReal.rpow_le_rpow h (show 0 ≤ 1/(k.val : ℝ) by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (k.val : ℝ) * (1/(k.val : ℝ)) = 1 by
      have hk : (k.val : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
      field_simp, ENNReal.rpow_one]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.hasFinitelySupportedNearNorm {V : Type} [Nonempty V]
    (A : GraphL2 V →L[ℝ] GraphL2 V) {ε : ℝ} (he : 0 < ε) :
    ∃ f : GraphL2 V, f ≠ 0 ∧ (Function.support (fun i => f i)).Finite ∧
      (‖A‖-ε)*‖f‖ ≤ ‖A f‖ := by
  classical
  let C := ‖A‖-ε
  by_contra! h
  have hfin (f : GraphL2 V) (hf : (Function.support (fun i => f i)).Finite) :
      ‖A f‖ ≤ C*‖f‖ := by
    by_cases hz : f = 0
    · simp [hz]
    · exact (h f hz hf).le
  have hC : 0 ≤ C := by
    let i := Classical.choice (inferInstance : Nonempty V)
    let g : GraphL2 V := lp.single 2 i (1 : ℝ)
    have hsub : Function.support (fun j => g j) ⊆ {i} := by
      intro j hj
      by_contra hji
      exact hj (lp.single_apply_ne _ _ _ (by simpa using hji))
    have hn : ‖g‖ = 1 := by dsimp [g]; rw [lp.norm_single (by norm_num), norm_one]
    have hh := hfin g ((Set.finite_singleton i).subset hsub)
    rw [hn,mul_one] at hh
    exact (norm_nonneg _).trans hh
  have hall (f : GraphL2 V) : ‖A f‖ ≤ C*‖f‖ := by
    let fS (s : Finset V) : GraphL2 V := ∑ i ∈ s, lp.single 2 i (f i)
    have hT : Tendsto fS atTop (𝓝 f) := lp.hasSum_single (by norm_num) f
    have hs (s : Finset V) : (Function.support (fun i => fS s i)).Finite := by
      apply s.finite_toSet.subset
      intro j hj
      by_contra hjs
      exact hj (by
        simp only [fS, lp.coeFn_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        apply lp.single_apply_ne
        intro hji
        exact hjs (hji ▸ hi))
    exact le_of_tendsto_of_tendsto ((A.continuous.tendsto f).comp hT).norm
      (hT.norm.const_mul C) (Eventually.of_forall fun s => hfin (fS s) (hs s))
  have hle := A.opNorm_le_bound hC hall
  dsimp [C] at hle
  linarith

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveTheorem311 : theorem311 := by
  intro V E _ _ G A hconn hd hA ε he
  obtain ⟨v,_⟩ := hconn
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨f,hf,hfin,hnear⟩ := hasFinitelySupportedNearNorm A he
  have hle := perron_le_adjacencyNorm G A hA hd
  have hreal : (graphAsVLG G).perron.toReal ≤ ‖A‖ := by
    have hfinite : ENNReal.ofReal ‖A‖ ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (norm_nonneg A)] using ENNReal.toReal_mono hfinite hle
  exact ⟨f,hf,hfin,(mul_le_mul_of_nonneg_right (sub_le_sub_right hreal ε) (norm_nonneg _)).trans hnear⟩







open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.deltaVLG {V : Type} [DecidableEq V] (i : V) : GraphL2 V :=
  lp.single 2 i 1

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.innerDeltaVLG {V : Type} [DecidableEq V] (i : V) (f : GraphL2 V) :
    ⟪deltaVLG i,f⟫ = f i := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · simp [deltaVLG]
  · intro j hj
    simp [deltaVLG, hj]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencyDeltaSymm {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (i j : V) :
    (A (deltaVLG i)) j = (A (deltaVLG j)) i := by
  classical
  let e : {a : E // G.source a = j ∧ G.target a = i} ≃ {a : E // G.source a = i ∧ G.target a = j} :=
    { toFun := fun a => ⟨G.opposite a.val, a.property.2, by
        change G.source (G.opposite (G.opposite a.val)) = j
        rw [G.opposite_involutive]
        exact a.property.1⟩
      invFun := fun a => ⟨G.opposite a.val, a.property.2, by
        change G.source (G.opposite (G.opposite a.val)) = i
        rw [G.opposite_involutive]
        exact a.property.1⟩
      left_inv := fun a => Subtype.ext (G.opposite_involutive a.val)
      right_inv := fun a => Subtype.ext (G.opposite_involutive a.val) }
  rw [ha, ha]
  simp only [deltaVLG, lp.single_apply, Pi.single_apply]
  have reduction (v w : V) : (∑' a : {a : E // G.source a = v},
      if G.target a.val = w then (1 : ℝ) else 0) =
      ∑' _ : {a : E // G.source a = v ∧ G.target a = w}, (1 : ℝ) := by
    let equiv : {a : {a : E // G.source a = v} // G.target a.val = w} ≃
        {a : E // G.source a = v ∧ G.target a = w} :=
      { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
        invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑' a : {a : E // G.source a = v},
          Set.indicator {a : {a : E // G.source a = v} | G.target a.val = w} (fun _ => (1:ℝ)) a := by
        apply tsum_congr
        intro a
        by_cases h : G.target a.val = w <;> simp [h]
      _ = ∑' _ : {a : {a : E // G.source a = v} // G.target a.val = w}, (1:ℝ) := by
        exact (tsum_subtype {a : {a : E // G.source a = v} | G.target a.val = w}
          (fun _ => (1:ℝ))).symm
      _ = _ := equiv.tsum_eq (fun _ => (1:ℝ))
  rw [reduction, reduction]
  exact e.tsum_eq (fun _ => (1 : ℝ))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencySelfAdjoint {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) :
    IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  ext i
  change A.adjoint (deltaVLG j) i = A (deltaVLG j) i
  calc
    _ = ⟪deltaVLG i, A.adjoint (deltaVLG j)⟫ := (innerDeltaVLG i _).symm
    _ = ⟪A (deltaVLG i), deltaVLG j⟫ := A.adjoint_inner_right _ _
    _ = (A (deltaVLG i)) j := by rw [real_inner_comm, innerDeltaVLG]
    _ = _ := adjacencyDeltaSymm G A ha i j

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.selfAdjointPowerNormGrowth {V : Type} (A : GraphL2 V →L[ℝ] GraphL2 V)
    (hA : IsSelfAdjoint A) (f : GraphL2 V) (hf : f ≠ 0) (c : ℝ) (hcn : 0 < c)
    (hc : c * ‖f‖ ≤ ‖A f‖) (k : ℕ) : c^k * ‖f‖ ≤ ‖(A^k) f‖ := by
  let a : ℕ → ℝ := fun k => ‖(A^k) f‖
  have h₀ : a 0 = ‖f‖ := by simp [a]
  have h₁ : a 1 = ‖A f‖ := by simp [a]
  have hstep (n : ℕ) : a (n+1)^2 ≤ a n * a (n+2) := by
    let g := (A^n) f
    have he : ⟪g, A (A g)⟫ = ‖A g‖^2 := by
      have ha := A.adjoint_inner_right g (A g)
      rw [hA.adjoint_eq, real_inner_self_eq_norm_sq] at ha
      exact ha
    have hi := norm_inner_le_norm (𝕜 := ℝ) g (A (A g))
    have h1 : (A^(n+1)) f = A g := by rw [pow_succ']; rfl
    have h2 : (A^(n+2)) f = A (A g) := by rw [pow_succ', pow_succ']; rfl
    simpa only [a, h1, h2, he, Real.norm_of_nonneg (sq_nonneg (‖A g‖))] using hi
  have hr (n : ℕ) : 0 < a n ∧ c*a n ≤ a (n+1) := by
    induction n with
    | zero =>
      rw [h₀,h₁]
      exact ⟨norm_pos_iff.mpr hf,hc⟩
    | succ n ih =>
      have hpos : 0 < a (n+1) := (mul_pos hcn ih.1).trans_le ih.2
      refine ⟨hpos, (le_of_mul_le_mul_left ?_ ih.1)⟩
      calc
        a n * (c * a (n+1)) = (c * a n) * a (n+1) := by ring
        _ ≤ a (n+1)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right ih.2 hpos.le
        _ ≤ a n * a (n+2) := hstep n
  change c^k * ‖f‖ ≤ a k
  induction k with
  | zero => rw [pow_zero, one_mul, h₀]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hcn.le).trans (hr k).2

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencyMonotoneVLG {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    {f g : GraphL2 V} (hle : ∀ i, f i ≤ g i) (i : V) : (A f) i ≤ (A g) i := by
  obtain ⟨_, hFinite⟩ := hd
  let _ : Finite {e : E // G.source e = i} := (hFinite i).1
  let _ := Fintype.ofFinite {e : E // G.source e = i}
  rw [ha, ha]
  simp only [tsum_fintype]
  exact Finset.sum_le_sum (fun _ _ => hle _)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencyPowerMonotoneVLG {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    {f g : GraphL2 V} (hle : ∀ i, f i ≤ g i) (k : ℕ) (i : V) :
    ((A^k) f) i ≤ ((A^k) g) i := by
  induction k generalizing i with
  | zero => simpa using hle i
  | succ k ih =>
    rw [pow_succ']
    exact adjacencyMonotoneVLG G A ha hd ih i

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.connectivityPowerVLG {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    (v w : V) (hc : Relation.ReflTransGen G.adjacent v w) :
    ∃ n : ℕ, 1 ≤ ((A^n) (deltaVLG v)) w := by
  induction hc with
  | refl =>
    exact ⟨0, by simp [deltaVLG]⟩
  | @tail before after _ hstep ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨e, heS, heT⟩ := hstep
    let g := (A^n) (deltaVLG v)
    have hPos (i : V) : 0 ≤ g i := (adjacencyPowerEntry G A ha hd i v n).1
    obtain ⟨_,hFin⟩ := hd
    let _ : Finite {a : E // G.source a = after} := (hFin after).1
    let _ := Fintype.ofFinite {a : E // G.source a = after}
    let a : {a : E // G.source a = after} := ⟨G.opposite e,heT⟩
    have ht : G.target a.val = G.source e := by
      change G.source (G.opposite (G.opposite e)) = G.source e
      rw [G.opposite_involutive]
    refine ⟨n+1, ?_⟩
    rw [pow_succ']
    change 1 ≤ (A g) after
    rw [ha, tsum_fintype]
    have he' := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => hPos (G.target b.val))
      (Finset.mem_univ a)
    rw [ht, heS] at he'
    exact hn.trans he'

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.relativeVertexGrowthVLG {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    (hc : G.connected) (v w : V) :
    ∃ d : ℕ, ∀ k, ‖(A^k) (deltaVLG w)‖ ≤ ‖A‖^d * ‖(A^k) (deltaVLG v)‖ := by
  have hsym (a b : V) : G.adjacent a b → G.adjacent b a := fun ⟨e,hs,ht⟩ => by
    refine ⟨G.opposite e,ht,?_⟩
    change G.source (G.opposite (G.opposite e)) = a
    rw [G.opposite_involutive]
    exact hs
  obtain ⟨root, hroot⟩ := hc
  have hw : Relation.ReflTransGen G.adjacent v w := by
    have hRev : Relation.ReflTransGen G.adjacent v root := by
      induction hroot v with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih => exact (Relation.ReflTransGen.single (hsym _ _ he)).trans ih
    exact hRev.trans (hroot w)
  obtain ⟨d,hdv⟩ := connectivityPowerVLG G A ha hd v w hw
  have hco (i : V) : (deltaVLG w) i ≤ ((A^d) (deltaVLG v)) i := by
    by_cases hi : i = w
    · subst i
      simpa [deltaVLG] using hdv
    · simpa [deltaVLG, hi] using (adjacencyPowerEntry G A ha hd i v d).1
  refine ⟨d,fun k => ?_⟩
  have hm (i : V) : ‖((A^k) (deltaVLG w)) i‖ ≤ ‖((A^k) ((A^d) (deltaVLG v))) i‖ := by
    have hh := adjacencyPowerMonotoneVLG G A ha hd hco k i
    have hn : 0 ≤ ((A^k) (deltaVLG w)) i := (adjacencyPowerEntry G A ha hd i w k).1
    have hn' : 0 ≤ ((A^k) ((A^d) (deltaVLG v))) i := hn.trans hh
    simpa only [Real.norm_of_nonneg hn,Real.norm_of_nonneg hn'] using hh
  have hNorm := lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) hm
  have hEq : (A^k) ((A^d) (deltaVLG v)) = (A^d) ((A^k) (deltaVLG v)) := by
    change ((A^k) * (A^d)) (deltaVLG v) = ((A^d) * (A^k)) (deltaVLG v)
    rw [← pow_add, ← pow_add, Nat.add_comm k d]
  rw [hEq] at hNorm
  refine hNorm.trans (((A^d).le_opNorm _).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h0 : d = 0
  · subst d
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' A (Nat.pos_of_ne_zero h0)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.finiteSupportPowerBoundVLG {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    (hc : G.connected) (v : V) (f : GraphL2 V) (hfin : (Function.support (fun i => f i)).Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖(A^k) f‖ ≤ C * ‖(A^k) (deltaVLG v)‖ := by
  classical
  choose ell hell using fun w => relativeVertexGrowthVLG G A ha hd hc v w
  let s := hfin.toFinset
  have hf : (∑ i ∈ s, f i • deltaVLG i) = f := by
    ext j
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      deltaVLG, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hj : j ∈ s
    · simp [hj]
    · have hfj : f j = 0 := by
        by_contra hf'
        exact hj (hfin.mem_toFinset.mpr hf')
      simp [hj,hfj]
  let C := ∑ i ∈ s, ‖f i‖ * ‖A‖ ^ ell i
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  refine ⟨C, hC, fun k => ?_⟩
  calc
    ‖(A^k) f‖ = ‖∑ i ∈ s, f i • (A^k) (deltaVLG i)‖ := by
      conv_lhs => rw [← hf]
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (A^k).map_smul _ _)
    _ ≤ ∑ i ∈ s, ‖f i • (A^k) (deltaVLG i)‖ := norm_sum_le _ _
    _ ≤ C * ‖(A^k) (deltaVLG v)‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hell i k) (norm_nonneg _)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.powerDeltaEvenCountVLG {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    (v : V) (k : ℕ) :
    ((graphAsVLG G).walkCount v v (2*k)) ^ (1/(2*(k:ℝ))) =
      (ENNReal.ofReal ‖(A^k) (deltaVLG v)‖) ^ (1/(k:ℝ)) := by
  have hsa := (adjacencySelfAdjoint G A ha).pow k
  have hInner : ((A^(2*k)) (deltaVLG v)) v = ‖(A^k) (deltaVLG v)‖^2 := by
    have hi := (A^k).adjoint_inner_right (deltaVLG v) ((A^k) (deltaVLG v))
    rw [hsa.adjoint_eq, real_inner_self_eq_norm_sq] at hi
    rw [two_mul,pow_add, ← innerDeltaVLG v]
    exact hi
  have hCount : (graphAsVLG G).walkCount v v (2*k) =
      ENNReal.ofReal (((A^(2*k)) (deltaVLG v)) v) := (adjacencyPowerEntry G A ha hd v v (2*k)).2.symm
  rw [hCount, hInner,
    ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  by_cases hk : (k:ℝ) = 0
  · simp [hk]
  · field_simp
    norm_num

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.powerDeltaRootLimitVLG {V E : Type} [DecidableEq V] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (ha : adjacencyOperator G A) (hd : boundedDegree G)
    (hc : G.connected) (v : V) :
    Tendsto (fun k : ℕ => (ENNReal.ofReal ‖(A^k) (deltaVLG v)‖) ^ (1/(k:ℝ)))
      atTop (𝓝 (ENNReal.ofReal ‖A‖)) := by
  have hroot (x : ℝ≥0∞) (k : ℕ) (hk : 0 < k) : (x ^ k) ^ (1/(k:ℝ)) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [show (k:ℝ) * (1/(k:ℝ)) = 1 by field_simp, ENNReal.rpow_one]
  have hUpper : ∀ᶠ k : ℕ in atTop,
      (ENNReal.ofReal ‖(A^k) (deltaVLG v)‖) ^ (1/(k:ℝ)) ≤ ENNReal.ofReal ‖A‖ := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have hp := ENNReal.ofReal_le_ofReal (powerSingleNorm A v k)
    rw [ENNReal.ofReal_pow (norm_nonneg A)] at hp
    exact (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq (hroot _ k hk)
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => hUpper.mono (fun _ hk => hk.trans_lt hx)⟩
  have hfinit : x ≠ ⊤ := ne_top_of_lt hx
  have hxr : x.toReal < ‖A‖ := by
    have hh := (ENNReal.toReal_lt_toReal hfinit ENNReal.ofReal_ne_top).2 hx
    simpa only [ENNReal.toReal_ofReal (norm_nonneg A)] using hh
  obtain ⟨a,hxa,haA⟩ := exists_between hxr
  obtain ⟨c,hac,hcA⟩ := exists_between haA
  have ha0 : 0 < a := ENNReal.toReal_nonneg.trans_lt hxa
  have hc0 : 0 < c := ha0.trans hac
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨f,hf,hfin,hNear⟩ := hasFinitelySupportedNearNorm A (sub_pos.mpr hcA)
  have hNear' : c*‖f‖ ≤ ‖A f‖ := by convert hNear using 1; ring
  obtain ⟨C,hC,hBound⟩ := finiteSupportPowerBoundVLG G A ha hd hc v f hfin
  have hCpos : 0 < C := by
    by_contra hC'
    have hC0 : C = 0 := le_antisymm (le_of_not_gt hC') hC
    have hh := hBound 0
    simp [hC0, hf] at hh
  have hsmall : Tendsto (fun n : ℕ => C*(a/c)^n) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ha0.le hc0.le) ((div_lt_one hc0).mpr hac)).const_mul C
  have hFpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hsmall' := (tendsto_order.mp hsmall).2 ‖f‖ hFpos
  filter_upwards [eventually_gt_atTop (0:ℕ), hsmall'] with k hk hh
  have hmult := mul_le_mul_of_nonneg_right hh.le (pow_nonneg hc0.le k)
  rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hc0.ne'] at hmult
  have hlow : a^k ≤ ‖(A^k) (deltaVLG v)‖ := by
    apply le_of_mul_le_mul_left _ hCpos
    calc
      C*a^k ≤ ‖f‖*c^k := hmult
      _ = c^k*‖f‖ := mul_comm _ _
      _ ≤ ‖(A^k) f‖ := selfAdjointPowerNormGrowth A (adjacencySelfAdjoint G A ha) f hf c hc0 hNear' k
      _ ≤ _ := hBound k
  have hEN := ENNReal.ofReal_le_ofReal hlow
  rw [ENNReal.ofReal_pow ha0.le] at hEN
  have hPower := ENNReal.rpow_le_rpow hEN (show 0 ≤ 1/(k:ℝ) by positivity)
  rw [hroot _ k hk] at hPower
  have hxa' : x < ENNReal.ofReal a := by
    apply (ENNReal.toReal_lt_toReal hfinit ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal ha0.le] using hxa
  exact hxa'.trans_le hPower

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveTheorem310 : theorem310 := by
  intro V E _ _ G A hc hd ha v
  classical
  refine ⟨fun k _ => printedTheorem310UpperBound G A ha hd v k, ?_⟩
  simpa only [powerDeltaEvenCountVLG G A ha hd v] using powerDeltaRootLimitVLG G A ha hd hc v

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.perronEqualsAdjacencyNorm310 {V E : Type} [Countable V] [Countable E]
    (G : PairedGraph V E) (A : GraphL2 V →L[ℝ] GraphL2 V) (hc : G.connected)
    (hd : boundedDegree G) (ha : adjacencyOperator G A) :
    (graphAsVLG G).perron = ENNReal.ofReal ‖A‖ := by
  apply le_antisymm (perron_le_adjacencyNorm G A ha hd)
  obtain ⟨v,hv⟩ := hc
  have hlim := (proveTheorem310 V E G A ⟨v,hv⟩ hd ha v).2
  apply isClosed_Iic.mem_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have hpos : 0 < 2*k := Nat.mul_pos (by decide) hk
  have hroot := le_iSup
    (fun j : ℕ+ => ((graphAsVLG G).walkCount v v j)^(1/(j.val : ℝ))) ⟨2*k,hpos⟩
  have hLe := hroot.trans (le_iSup
    (fun w : V => ⨆ j : ℕ+, ((graphAsVLG G).walkCount w w j)^(1/(j.val : ℝ))) v)
  simpa [Nat.cast_mul, DirectedVLG.perron] using hLe







open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.PruningState (v e : ℕ) := Finset (Fin v) × Finset (Fin e)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.pruneOutgoing {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p : PruningState v e) (x : Fin v) :=
  p.2.filter (fun a => G.source a = x)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.isPruningStep {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p q : PruningState v e) : Prop :=
  ∃ x ∈ p.1, ∃ a : Fin e, pruneOutgoing G p x = {a} ∧
    q = (p.1.erase x,(p.2.erase a).erase (G.opposite a))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.noLeaves {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p : PruningState v e) : Prop :=
  ∀ x ∈ p.1, (pruneOutgoing G p x).card ≠ 1

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.fullyPruned {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p : PruningState v e) : Prop :=
  Relation.ReflTransGen (isPruningStep G) (Finset.univ,Finset.univ) p ∧ noLeaves G p

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.edgesInCycles {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p : PruningState v e) : Prop :=
  ∀ a ∈ p.2, ∃ (x : Fin v) (es : List (Fin e)),
    x ∈ p.1 ∧ es ≠ [] ∧ (graphAsVLG G).isWalk x es x ∧ reduced G es ∧
    (∀ edge ∈ es, edge ∈ p.2) ∧ (a ∈ es ∨ G.opposite a ∈ es) ∧
    ∀ b c, 2 ≤ es.length → es.head? = some b → es.getLast? = some c → G.opposite c ≠ b

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.validPruningState {v e : ℕ} (G : PairedGraph (Fin v) (Fin e)) (p : PruningState v e) : Prop :=
  ∀ a ∈ p.2, G.source a ∈ p.1 ∧ G.opposite a ∈ p.2

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedProposition45 : Prop :=
  ∀ (v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), (∃! p : PruningState v e, fullyPruned G p) ∧
    (∀ p : PruningState v e, validPruningState G p → noLeaves G p ↔ edgesInCycles G p)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.pruningSingleEdge : PairedGraph (Fin 2) (Fin 2) where
  source := id
  opposite e := e+1
  opposite_involutive := by intro e; fin_cases e <;> decide

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.pruneOnePoint (v : Fin 2) : PruningState 2 2 := ({v},∅)

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.pruneLeft : fullyPruned pruningSingleEdge (pruneOnePoint 0) := by
  refine ⟨Relation.ReflTransGen.single ?_,?_⟩
  · refine ⟨1,Finset.mem_univ _,1,?_,?_⟩ <;> decide
  · intro v _
    simp [pruneOutgoing,pruneOnePoint]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.pruneRight : fullyPruned pruningSingleEdge (pruneOnePoint 1) := by
  refine ⟨Relation.ReflTransGen.single ?_,?_⟩
  · refine ⟨0,Finset.mem_univ _,0,?_,?_⟩ <;> decide
  · intro v _
    simp [pruneOutgoing,pruneOnePoint]

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refuteSubgraphReading45 : ¬ printedProposition45 := by
  intro h
  obtain ⟨P,_,hu⟩ := (h 2 2 pruningSingleEdge).1
  have he := (hu (pruneOnePoint 0) pruneLeft).trans (hu (pruneOnePoint 1) pruneRight).symm
  exact (by decide : pruneOnePoint 0 ≠ pruneOnePoint 1) he

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.prunedGraph {s v e : ℕ} (G : TaggedGraph s (Fin v) (Fin e)) (p : PruningState v e)
    (hp : validPruningState G.toPairedGraph p) : TaggedGraph s (↑p.1 : Type) (↑p.2 : Type) where
  source a := ⟨G.source a.val,(hp a.val a.property).1⟩
  opposite a := ⟨G.opposite a.val,(hp a.val a.property).2⟩
  opposite_involutive a := Subtype.ext (G.opposite_involutive a.val)
  tag a := G.tag a.val
  tag_opposite a := G.tag_opposite a.val

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.expectedTangleCount {s v e : ℕ} (G : TaggedGraph s (Fin v) (Fin e)) (n : ℕ) : ℝ :=
  (∑ p : Fin s → Equiv.Perm (Fin n), (inclusionCount G (taggedPermutationGraph p) : ℝ)) /
    Fintype.card (Fin s → Equiv.Perm (Fin n))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.probabilityContains {s v e : ℕ} (G : TaggedGraph s (Fin v) (Fin e)) (n : ℕ) : ℝ :=
  uniformOf (fun _ : Fin s → Equiv.Perm (Fin n) => True) (fun p => G.includes (taggedPermutationGraph p))

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.tangleCountBound (mean prob : ℕ → ℝ) (r : ℤ) (c : ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    |mean n - 1/(n : ℝ)^r| ≤ C/(n : ℝ)^(r+1) ∧
    1/(c*(n : ℝ)^r)-1/(2*(c : ℝ)^2*(n : ℝ)^(2*r))-D/(n : ℝ)^(r+1) ≤ prob n

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem47 : Prop :=
  ∀ (s v e : ℕ) (G : TaggedGraph s (Fin v) (Fin e)), 0 < s → G.isPermutationTangle →
    0 ≤ G.toPairedGraph.order → ∀ (P : PruningState v e) (hp : validPruningState G.toPairedGraph P),
      fullyPruned G.toPairedGraph P → let H := prunedGraph G P hp
      tangleCountBound (expectedTangleCount G) (probabilityContains G) G.toPairedGraph.order (inclusionCount H H)






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.ObservedGraph (n : ℕ) where
  multiplicity : Matrix (Fin n) (Fin n) ℕ
  halfLoopsAt : Fin n → ℕ

local instance observedMeasurable (n : ℕ) : MeasurableSpace (Friedman0405020LateReadback.ObservedGraph n) := ⊤

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.observeGraph {n : ℕ} {E : Type} [Fintype E]
    (G : PairedGraph (Fin n) E) : ObservedGraph n := by
  classical
  exact ⟨fun v w => ((outgoing G v).filter fun e => G.target e = w).card,
    fun v => ((outgoing G v).filter fun e => G.opposite e = e).card⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.observedDRegular {n : ℕ} (G : ObservedGraph n) (d : ℕ) : Prop :=
  (∀ u v, G.multiplicity u v = G.multiplicity v u) ∧
  (∀ v, ∑ w, G.multiplicity v w = d) ∧
  (∀ v, G.halfLoopsAt v ≤ G.multiplicity v v ∧ Even (G.multiplicity v v-G.halfLoopsAt v))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.referenceProbability (model : Model) (d n : ℕ) (A : Set (ObservedGraph (n+2))) : ℝ :=
  match model with
  | .permutations => uniformOf (fun _ : Fin (d/2) → Equiv.Perm (Fin (n+2)) => True)
      (fun p => observeGraph (permutationGraph p) ∈ A)
  | .cyclicPermutations => uniformOf (fun p : Fin (d/2) → Equiv.Perm (Fin (n+2)) => ∀ j, isFullCycle (p j))
      (fun p => observeGraph (permutationGraph p) ∈ A)
  | .matchings => uniformOf (fun p : Fin d → Equiv.Perm (Fin (n+2)) =>
      (∀ j, Function.Involutive (p j)) ∧ (∀ j v, p j v ≠ v))
      (fun p => ∃ h, observeGraph (matchingGraph p h) ∈ A)
  | .nearMatchings => uniformOf (fun p : Fin d → Equiv.Perm (Fin (n+2)) =>
      (∀ j, Function.Involutive (p j)) ∧ (∀ j, ∃! v, p j v = v))
      (fun p => ∃ h, observeGraph (matchingGraph p h) ∈ A)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.observedAdjacency {n : ℕ} (G : ObservedGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => G.multiplicity i j

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.badSpectrum {n : ℕ} (G : ObservedGraph (n+2)) (bound : ℝ) : Prop :=
  ∃ h : (observedAdjacency G).IsHermitian, ∃ i : Fin (Fintype.card (Fin (n+2))),
    0 < i.val ∧ bound < |h.eigenvalues₀ i|

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.eventuallyOn (D : Set ℕ) : Filter ℕ := atTop ⊓ Filter.principal D

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.corollary14 : Prop :=
  ∀ (d : ℕ) (ε : ℝ) (model : Model) (D : Set ℕ) (L : ∀ n : ℕ, Measure (ObservedGraph (n+2))),
    2 ≤ d → 0 < ε → (∀ n, n ∈ D → modelDomain model n) →
    (model = .permutations ∨ model = .cyclicPermutations → Even d) →
    (∀ n : ℕ, n ∈ D → IsProbabilityMeasure (L n) ∧ L n {G | observedDRegular G d} = 1) →
    (∀ A : ∀ n : ℕ, Set (ObservedGraph (n+2)),
      Tendsto (fun n => referenceProbability model d n (A n)) (eventuallyOn D) (𝓝 0) →
      Tendsto (fun n => (L n (A n)).toReal) (eventuallyOn D) (𝓝 0)) →
    Tendsto (fun n => (L n {G | badSpectrum G (rootEdge d+ε)}).toReal) (eventuallyOn D) (𝓝 0)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.GeneralTaggedGraph (L V E : Type) extends PairedGraph V E where
  label : E → L

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.respectsOpposite {L V E : Type} (op : L → L) (G : GeneralTaggedGraph L V E) : Prop :=
  ∀ e, G.label (G.opposite e) = op (G.label e)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
structure Friedman0405020LateReadback.GeneralInclusion {L V E W F : Type}
    (G : GeneralTaggedGraph L V E) (H : GeneralTaggedGraph L W F) where
  vertices : V ↪ W
  arcs : E ↪ F
  source_comm : ∀ e, vertices (G.source e) = H.source (arcs e)
  opposite_comm : ∀ e, arcs (G.opposite e) = H.opposite (arcs e)
  label_comm : ∀ e, G.label e = H.label (arcs e)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.LabeledSample (L : Type) (n : ℕ) := Σ m : ℕ, GeneralTaggedGraph L (Fin n) (Fin m)

local instance sampleMeasurable (L : Type) (n : ℕ) : MeasurableSpace (Friedman0405020LateReadback.LabeledSample L n) := ⊤

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.relabelSample {L : Type} {n : ℕ} (π : Equiv.Perm (Fin n)) (H : LabeledSample L n) : LabeledSample L n :=
  ⟨H.1,{H.2 with source := π ∘ H.2.source}⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.generalExpectedCount {L : Type} {v e n : ℕ}
    (T : GeneralTaggedGraph L (Fin v) (Fin e)) (μ : Measure (LabeledSample L n)) : ℝ :=
  ∫ H, (Nat.card (GeneralInclusion T H.2) : ℝ) ∂μ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.generalProbabilityContains {L : Type} {v e n : ℕ}
    (T : GeneralTaggedGraph L (Fin v) (Fin e)) (μ : Measure (LabeledSample L n)) : ℝ :=
  (μ {H | Nonempty (GeneralInclusion T H.2)}).toReal

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.realizableInLaw {L : Type} {v e : ℕ} (T : GeneralTaggedGraph L (Fin v) (Fin e))
    (D : Set ℕ) (μ : ∀ n : ℕ, Measure (LabeledSample L n)) : Prop :=
  T.toPairedGraph.connected ∧ ∃ n ∈ D, 0 < generalProbabilityContains T (μ n)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.generalPrunedGraph {L : Type} {v e : ℕ} (G : GeneralTaggedGraph L (Fin v) (Fin e))
    (p : PruningState v e) (hp : validPruningState G.toPairedGraph p) :
    GeneralTaggedGraph L (↑p.1 : Type) (↑p.2 : Type) where
  source a := ⟨G.source a.val,(hp a.val a.property).1⟩
  opposite a := ⟨G.opposite a.val,(hp a.val a.property).2⟩
  opposite_involutive a := Subtype.ext (G.opposite_involutive a.val)
  label a := G.label a.val

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.theorem412 : Prop :=
  ∀ (L : Type) (op : L → L) (d : ℕ) (D : Set ℕ) (μ : ∀ n : ℕ, Measure (LabeledSample L n)),
    Function.Involutive op →
    (∀ n ∈ D, IsProbabilityMeasure (μ n) ∧
      μ n {H | regular H.2.toPairedGraph d ∧ respectsOpposite op H.2} = 1) →
    (∀ n ∈ D, ∀ π : Equiv.Perm (Fin n), Measure.map (relabelSample π) (μ n) = μ n) →
    (∀ v e : ℕ, ∀ T : GeneralTaggedGraph L (Fin v) (Fin e), realizableInLaw T D μ →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ∈ D, 0 < n → N ≤ n →
        |generalExpectedCount T (μ n) - 1/(n : ℝ)^T.toPairedGraph.order| ≤
          C/(n : ℝ)^(T.toPairedGraph.order+1)) →
    ∀ v e : ℕ, ∀ T : GeneralTaggedGraph L (Fin v) (Fin e), realizableInLaw T D μ →
      0 ≤ T.toPairedGraph.order → ∀ P (hp : validPruningState T.toPairedGraph P),
        fullyPruned T.toPairedGraph P →
        let H := generalPrunedGraph T P hp
        let r := T.toPairedGraph.order
        let c : ℝ := Nat.card (GeneralInclusion H H)
        ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ∈ D, 0 < n → N ≤ n →
          (|generalExpectedCount T (μ n) - 1/(n : ℝ)^r| ≤ C/(n : ℝ)^(r+1)) ∧
          (1/(c*(n : ℝ)^r)-1/(2*c^2*(n : ℝ)^(2*r))-B/(n : ℝ)^(r+1) ≤ generalProbabilityContains T (μ n))





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.matchingWordMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i j => if i = j then 0 else 1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.matchingWordCharacteristicPolynomial (d : ℕ) (hd : 0 < d) :
    (matchingWordMatrix d).charpoly = (X-C ((d : ℝ)-1))*(X+1)^(d-1) := by
  have hM : matchingWordMatrix d = Matrix.vecMulVec (fun _ : Fin d => (1 : ℝ)) (fun _ => 1) -
      Matrix.scalar (Fin d) 1 := by
    ext i j
    by_cases h : i = j <;> simp [matchingWordMatrix,h,Matrix.vecMulVec,Matrix.scalar]
  rw [hM, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec]
  simp only [dotProduct,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,
    Polynomial.sub_comp,Polynomial.pow_comp,Polynomial.X_comp,Polynomial.smul_comp,Polynomial.C_1]
  rw [show (X+1 : ℝ[X])^d = (X+1)^(d-1)*(X+1) by
    rw [←pow_succ,Nat.sub_add_cancel hd],Polynomial.smul_eq_C_mul,Polynomial.C_sub,Polynomial.C_1]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.matchingWordSum {d : ℕ} (P : MvPolynomial (ExpansionVariable d) ℝ)
    (a b : Fin d) (k : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ (Finset.univ : Finset (Fin k → Fin d)).filter (fun w =>
    (∀ i j, j.val=i.val+1 → w i ≠ w j) ∧
    (∀ i, i.val=0 → w i=a) ∧ (∀ i, i.val+1=k → w i=b)),
    MvPolynomial.eval (fun x => match x with
      | none => (k : ℝ)
      | some j => (Finset.univ.filter (fun i => w i=j)).card) P

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.equation68 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (P : MvPolynomial (ExpansionVariable d) ℝ) (a b : Fin d),
    ∃ Q₁ Q₂ : ℝ[X], ∀ k : ℕ, 0 < k →
      matchingWordSum P a b k = ((d : ℝ)-1)^k*Q₁.eval (k : ℝ)+(-1 : ℝ)^k*Q₂.eval (k : ℝ)






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.abstractWalkRealization {s n k : ℕ} (w : Word s k) (t : Itinerary n k) :
    EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k :=
  (t,fun i => (((w i).1,source w t i),(w i).2))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.expectedSingleWitness {s n k : ℕ} (S : ℕ) (Θ Θ' : TangleSet s)
    (w : Word s k) (t : Itinerary n k) : ℝ :=
  uniformOf (fun _ : Fin s → Equiv.Perm (Fin n) => True) (fun p =>
    let G := taggedPermutationGraph p
    let X := abstractWalkRealization w t
    X.isWalk G.toPairedGraph ∧ X.isClosed ∧ X.isIrreducible G.toPairedGraph ∧
      X.selective G S Θ' ∧ hasTheta Θ G)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.equation37and38 : Prop :=
  ∀ (s n k S : ℕ) (Θ Θ' : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ),
    2 ≤ s → 0 < n → 0 < k → validTheta Θ → derivedRepresentatives Θ R → mobiusEquation R μ →
    (expectedByTangles true s n k S Θ Θ' =
      ∑ x : WalkPair s n k, expectedSingleWitness S Θ Θ' x.1 x.2) ∧
    (expectedByTangles true s n k S Θ Θ' = truncatedWalkTangleSum s n k S 0 Θ' R μ false)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.nonbacktrackingSpectrumPower {V E : Type} [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (k : ℕ) : ℂ :=
  (G.nonbacktracking.charpoly.roots.map (fun u => u^k)).sum

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.equation43 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d → ∀ k : ℕ, 0 < k →
    (strongTrace G k : ℂ) = nonbacktrackingSpectrumPower G k + (if k=1 then (halfLoops G : ℂ) else 0)





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceReindex43 {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : (reindex e e A).trace = A.trace := by
  exact e.symm.sum_comp (fun i => A i i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceUpperBlock43 {n : ℕ}
    (A : Matrix (Fin 1) (Fin 1) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin 1) (Fin n) ℂ) (k : ℕ) :
    ∃ Q : Matrix (Fin 1) (Fin n) ℂ,
      (fromBlocks A B 0 D)^k = fromBlocks (A^k) Q 0 (D^k) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [fromBlocks_one]
  | succ k ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨A^k*B+Q*D, ?_⟩
    rw [pow_succ,pow_succ,pow_succ,hQ,fromBlocks_multiply]
    simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceBlock43 {n : ℕ}
    (A : Matrix (Fin 1) (Fin 1) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin 1) (Fin n) ℂ) : (fromBlocks A B 0 D).trace = A.trace+D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.conjugatePower43 {n : ℕ} (P Pinv A : Matrix (Fin n) (Fin n) ℂ)
    (hPP : P*Pinv = 1) (hPI : Pinv*P = 1) (k : ℕ) :
    (Pinv*A*P)^k = Pinv*(A^k)*P := by
  induction k with
  | zero => simp [hPI]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      _ = Pinv * A^k * (P*Pinv) * A * P := by simp only [mul_assoc]
      _ = _ := by rw [hPP]; simp [mul_assoc]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.conjugateTrace43 {n : ℕ} (P Pinv A : Matrix (Fin n) (Fin n) ℂ)
    (hPP : P*Pinv = 1) : (Pinv*A*P).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, hPP, one_mul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.conjugateCharpoly43 {n : ℕ} (P Pinv A : Matrix (Fin n) (Fin n) ℂ)
    (hPP : P*Pinv = 1) : (Pinv*A*P).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, hPP, one_mul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
set_option maxHeartbeats 1000000 in
theorem Friedman0405020LateReadback.tracePowRootsFin43 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map (fun lam => lam^k)).sum := by
  induction n with
  | zero =>
    rw [Subsingleton.elim A (1 : Matrix (Fin 0) (Fin 0) ℂ)]
    simp [Matrix.trace]
  | succ n ih =>
    have hdeg : A.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨lam,hlam⟩ := IsAlgClosed.exists_root A.charpoly hdeg
    have hdet : (Matrix.scalar (Fin (n+1)) lam - A).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hlam
    obtain ⟨x,hx,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hEig : A *ᵥ x = lam • x := by
      have hsc : Matrix.scalar (Fin (n+1)) lam = lam • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
        ext j l
        by_cases h : j = l <;> simp [Matrix.scalar, h]
      rw [hsc, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at heq
      exact heq.symm
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    let e := Equiv.swap (0 : Fin (n+1)) i
    let A' := reindex e e A
    let x' : Fin (n+1) → ℂ := fun j => x (e.symm j)
    have hx0 : x' 0 ≠ 0 := by simpa [x',e] using hi
    have hEig' : A' *ᵥ x' = lam • x' := by
      ext j
      change (∑ w, A (e.symm j) (e.symm w) * x (e.symm w)) = lam*x (e.symm j)
      rw [e.symm.sum_comp (fun w => A (e.symm j) w * x w)]
      exact congrFun hEig (e.symm j)
    let y := (x' 0)⁻¹ • x'
    have hy0 : y 0 = 1 := by simp [y,hx0]
    have hy : A' *ᵥ y = lam • y := by
      rw [show y = (x' 0)⁻¹ • x' from rfl, Matrix.mulVec_smul, hEig', smul_comm]
    let e₀ : Fin (n+1) → ℂ := Pi.single 0 1
    let W := vecMulVec (y-e₀) e₀
    have hW : W * W = 0 := by
      rw [show W * W = vecMulVec (y-e₀) e₀ * vecMulVec (y-e₀) e₀ from rfl,
        vecMulVec_mul_vecMulVec]
      simp [e₀,hy0]
    let S : (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)ˣ :=
      ⟨1+W,1-W,by noncomm_ring [hW],by noncomm_ring [hW]⟩
    let P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := S
    let Pinv : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := S.inv
    have hPP : P * Pinv = 1 := S.val_inv
    have hPI : Pinv * P = 1 := S.inv_val
    have hS : P *ᵥ e₀ = y := by
      change (1+W) *ᵥ e₀ = y
      rw [Matrix.add_mulVec, Matrix.one_mulVec,
        show W *ᵥ e₀ = (vecMulVec (y-e₀) e₀) *ᵥ e₀ from rfl, Matrix.vecMulVec_mulVec]
      simp [e₀]
    let C := Pinv * A' * P
    have hCy : C *ᵥ e₀ = lam • e₀ := by
      change (Pinv * A' * P) *ᵥ e₀ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, hy, Matrix.mulVec_smul, ← hS,
        Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec]
    have hC (j : Fin (n+1)) : C j 0 = lam * e₀ j := by
      simpa [e₀, Matrix.mulVec_single_one, smul_eq_mul] using congrFun hCy j
    let ef : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    let C' := reindex ef.symm ef.symm C
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ => lam)
    let D : Matrix (Fin n) (Fin n) ℂ := fun a b => C (ef (Sum.inr a)) (ef (Sum.inr b))
    let B : Matrix (Fin 1) (Fin n) ℂ := fun a b => C (ef (Sum.inl a)) (ef (Sum.inr b))
    have hblk : C' = fromBlocks R B 0 D := by
      ext j l
      cases j with
      | inl j =>
        cases l with
        | inl l =>
          have hj : j = 0 := Subsingleton.elim _ _
          have hl : l = 0 := Subsingleton.elim _ _
          subst j
          subst l
          have hh : ef (Sum.inl 0) = 0 := by rfl
          simpa [C',R,e₀,hh] using hC 0
        | inr l => rfl
      | inr j =>
        cases l with
        | inl l =>
          have hl : l = 0 := Subsingleton.elim _ _
          subst l
          have hh : ef (Sum.inl 0) = 0 := by rfl
          have hne : ef (Sum.inr j) ≠ 0 := fun h => Sum.inr_ne_inl (ef.injective (h.trans hh.symm))
          simpa [C',e₀,hh,hne] using hC (ef (Sum.inr j))
        | inr l => rfl
    have htPow : (C'^k).trace = (A^k).trace := by
      have hRe (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (e : Fin (n+1) ≃ Fin (n+1)) :
          ((reindex e e A)^k).trace = (A^k).trace := by
        change (((reindexRingEquiv ℂ e) A)^k).trace = _
        rw [← map_pow]
        exact traceReindex43 e _
      have hFirst : (C'^k).trace = (C^k).trace := by
        change (((reindexRingEquiv ℂ ef.symm) C)^k).trace = _
        rw [← map_pow]
        exact traceReindex43 ef.symm _
      have hS' : (C^k).trace = (A'^k).trace := by
        change ((Pinv*A'*P)^k).trace = _
        rw [conjugatePower43 P Pinv A' hPP hPI]
        exact conjugateTrace43 P Pinv (A'^k) hPP
      exact hFirst.trans (hS'.trans (hRe A e))
    have hCP : C.charpoly = A'.charpoly := conjugateCharpoly43 P Pinv A' hPP
    have hPoly : C'.charpoly = A.charpoly :=
      (Matrix.charpoly_reindex ef.symm C).trans (hCP.trans (Matrix.charpoly_reindex e A))
    obtain ⟨Q,hQ⟩ := traceUpperBlock43 R D B k
    have hR : R.charpoly = X-Polynomial.C lam := by simp [R, Matrix.charpoly_diagonal]
    have hRT : (R^k).trace = lam^k := by simp [R, Matrix.diagonal_pow]
    have hRoots : ((X-Polynomial.C lam)*D.charpoly).roots = {lam} + D.charpoly.roots := by
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero lam) D.charpoly_monic.ne_zero),
        Polynomial.roots_X_sub_C]
    rw [← htPow, ← hPoly, hblk, hQ, traceBlock43, hRT, ih,
      Matrix.charpoly_fromBlocks_zero₂₁, hR, hRoots]
    simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.tracePowRoots43 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map (fun lam => lam^k)).sum := by
  let e := Fintype.equivFin ι
  have h := tracePowRootsFin43 (Fintype.card ι) (reindex e e A) k
  rw [Matrix.charpoly_reindex] at h
  change (((reindexRingEquiv ℂ e) A)^k).trace = _ at h
  rw [← map_pow] at h
  exact (traceReindex43 e (A^k)).symm.trans h







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.ArcTurn43 {V E : Type} (G : PairedGraph V E) (a b : E) : Prop :=
  G.target a = G.source b ∧ G.opposite a ≠ b

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.ArcRoute43 {V E : Type} (G : PairedGraph V E) (a b : E) (k : ℕ) :=
  {r : Fin (k+1) → E // r 0 = a ∧ r (Fin.last k) = b ∧
    ∀ i : Fin k, ArcTurn43 G (r i.castSucc) (r i.succ)}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.arcRouteStep43 {V E : Type} (G : PairedGraph V E) (a b : E) (k : ℕ) :
    ArcRoute43 G a b (k+1) ≃ Σ c : {c : E // ArcTurn43 G a c}, ArcRoute43 G c.val b k where
  toFun r := by
    let c := r.val (Fin.succ (0 : Fin (k+1)))
    have ht := r.property.2.2 0
    have hturn : ArcTurn43 G a c := by
      change ArcTurn43 G (r.val 0) c at ht
      rwa [r.property.1] at ht
    refine ⟨⟨c,hturn⟩, Fin.tail r.val, rfl, ?_, ?_⟩
    · exact r.property.2.1
    · intro i
      exact r.property.2.2 i.succ
  invFun r := by
    refine ⟨Fin.cons a r.2.val, rfl, ?_, ?_⟩
    · rw [Fin.cons_last]
      exact r.2.property.2.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ArcTurn43 G a (r.2.val 0)
        rw [r.2.property.1]
        exact r.1.property
      · exact r.2.property.2.2 j
  left_inv r := by
    apply Subtype.ext
    change Fin.cons a (Fin.tail r.val) = r.val
    exact (congrArg (fun x => Fin.cons x (Fin.tail r.val)) r.property.1.symm).trans
      (Fin.cons_self_tail r.val)
  right_inv r := by
    obtain ⟨⟨c,hc⟩,r,hr₀,hr₁,hrT⟩ := r
    change r 0 = c at hr₀
    subst c
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.arcRoutePower43 {V E : Type} [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (a b : E) (k : ℕ) :
    (G.nonbacktracking ^ k) a b = (open Classical in Fintype.card (ArcRoute43 G a b k) : ℂ) := by
  classical
  induction k generalizing a with
  | zero =>
    by_cases hab : a = b
    · subst b
      have hUniq : Unique (ArcRoute43 G a a 0) :=
        ⟨⟨⟨fun _ => a,rfl,rfl,Fin.elim0⟩⟩,fun r => Subtype.ext (funext fun j => by
          have hj : j = 0 := Fin.ext (by have h := j.isLt; omega)
          simpa only [hj] using r.property.1)⟩
      simp
    · have : IsEmpty (ArcRoute43 G a b 0) := ⟨fun r => by
        apply hab
        exact r.property.1.symm.trans r.property.2.1⟩
      simp [hab]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have he := Fintype.card_congr (arcRouteStep43 G a b k)
    rw [Fintype.card_sigma] at he
    rw [he, Nat.cast_sum]
    simp only [PairedGraph.nonbacktracking, ih, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun c => ArcTurn43 G a c)
      (Finset.univ.filter (fun c => G.target a = G.source c ∧ G.opposite a ≠ c))
      (fun c => by simp [ArcTurn43]) (fun c => (Fintype.card (ArcRoute43 G c b k) : ℂ))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.StrongWalk43 {V E : Type} (G : PairedGraph V E) (k : ℕ) :=
  {X : EdgeWalk V E k // X.isWalk G ∧ X.isIrreducible G ∧ X.isClosed ∧
    ∀ i j : Fin k, i.val = 0 → j.val+1 = k → k = 1 ∨ X.2 i ≠ G.opposite (X.2 j)}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.strongTraceCard43 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (k : ℕ) : strongTrace G k =
    Nat.card (StrongWalk43 G k) := by
  classical
  rw [strongTrace,Nat.card_eq_fintype_card,Fintype.card_subtype]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.closingRouteExt43 {V E : Type} {G : PairedGraph V E} {k : ℕ}
    (p q : Σ a : E, ArcRoute43 G a a k) (h : p.2.val = q.2.val) : p = q := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  have hEq : a = b := p.property.1.symm.trans ((congrFun h 0).trans q.property.1)
  subst b
  congr 1
  exact Subtype.ext h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.closingRoute43 {V E : Type} (G : PairedGraph V E) (k : ℕ) (hk : 0 < k) (hk1 : k ≠ 1) :
    StrongWalk43 G k ≃ Σ a : E, ArcRoute43 G a a k := by
  let z : Fin k := ⟨0,hk⟩
  let last : Fin k := ⟨k-1,by omega⟩
  have hZ : z.castSucc = 0 := rfl
  have hLast : last.succ = Fin.last k := by ext; simp [last]; omega
  let toRoute (w : StrongWalk43 G k) : Σ a : E, ArcRoute43 G a a k := by
    refine ⟨w.val.2 z, Fin.snoc w.val.2 (w.val.2 z), ?_, by simp, ?_⟩
    · rw [← hZ, Fin.snoc_castSucc]
    · intro j
      rw [Fin.snoc_castSucc]
      by_cases hj : j.val+1 < k
      · let j' : Fin k := ⟨j.val+1,hj⟩
        have heq : j.succ = j'.castSucc := rfl
        rw [heq,Fin.snoc_castSucc]
        exact ⟨(w.property.1 j).2.symm.trans (w.property.1 j').1,
          Ne.symm (w.property.2.1 j j' rfl)⟩
      · have heq : j.succ = Fin.last k := by ext; simp; omega
        rw [heq,Fin.snoc_last]
        refine ⟨?_,?_⟩
        · have h1 := (w.property.1 j).2
          have h2 := (w.property.1 z).1
          rw [heq] at h1
          rw [hZ] at h2
          exact h1.symm.trans (w.property.2.2.1.symm.trans h2)
        · exact Ne.symm ((w.property.2.2.2 z j rfl (by omega)).resolve_left hk1)
  let fromRoute (w : Σ a : E, ArcRoute43 G a a k) : StrongWalk43 G k := by
    let r := w.2.val
    refine ⟨(fun j => G.source (r j), Fin.init r), ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨rfl,(w.2.property.2.2 i).1.symm⟩
    · intro i j hij
      have hEq : i.succ = j.castSucc := Fin.ext hij.symm
      change r j.castSucc ≠ G.opposite (r i.castSucc)
      rw [← hEq]
      exact Ne.symm (w.2.property.2.2 i).2
    · exact congrArg G.source (w.2.property.1.trans w.2.property.2.1.symm)
    · intro i j hi hj
      have hi' : i = z := Fin.ext hi
      have hj' : j = last := Fin.ext (by dsimp [last]; omega)
      subst i
      subst j
      right
      have hLastEdge := (w.2.property.2.2 last).2
      rw [hLast, w.2.property.2.1] at hLastEdge
      change r z.castSucc ≠ G.opposite (r last.castSucc)
      change w.2.val z.castSucc ≠ G.opposite (w.2.val last.castSucc)
      rw [hZ, w.2.property.1]
      exact Ne.symm hLastEdge
  refine ⟨toRoute,fromRoute,?_,?_⟩
  · intro w
    apply Subtype.ext
    apply Prod.ext
    · funext j
      cases j using Fin.lastCases with
      | last =>
        change G.source ((Fin.snoc (α := fun _ => E) w.val.2 (w.val.2 z)) (Fin.last k)) = w.val.1 (Fin.last k)
        rw [Fin.snoc_last, ← w.property.2.2.1]
        exact (w.property.1 z).1.symm
      | cast i =>
        change G.source ((Fin.snoc (α := fun _ => E) w.val.2 (w.val.2 z)) i.castSucc) = w.val.1 i.castSucc
        rw [Fin.snoc_castSucc]
        exact (w.property.1 i).1.symm
    · funext i
      change Fin.snoc (α := fun _ => E) w.val.2 (w.val.2 z) i.castSucc = w.val.2 i
      exact Fin.snoc_castSucc _ _ _
  · intro w
    apply closingRouteExt43
    funext j
    cases j using Fin.lastCases with
    | last =>
      change (Fin.snoc (α := fun _ => E) (Fin.init w.2.val) (w.2.val z.castSucc)) (Fin.last k) =
        w.2.val (Fin.last k)
      rw [Fin.snoc_last,hZ,w.2.property.1,w.2.property.2.1]
    | cast i =>
      change Fin.snoc (α := fun _ => E) (Fin.init w.2.val) (w.2.val z.castSucc) i.castSucc =
        w.2.val i.castSucc
      exact Fin.snoc_castSucc _ _ _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.strongWalkOne43 {V E : Type} (G : PairedGraph V E) :
    StrongWalk43 G 1 ≃ {a : E // G.source a = G.target a} where
  toFun w := ⟨w.val.2 0,
    (w.property.1 0).1.symm.trans (w.property.2.2.1.trans (w.property.1 0).2)⟩
  invFun e := by
    refine ⟨(fun _ => G.source e.val, fun _ => e.val), ?_, ?_, rfl, ?_⟩
    · intro _
      exact ⟨rfl,e.property⟩
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
    · exact fun _ _ _ _ => Or.inl rfl
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · funext j
      cases j using Fin.cases with
      | zero => exact (w.property.1 0).1.symm
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact (w.property.1 0).1.symm.trans w.property.2.2.1
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  right_inv _ := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.strongTraceIsMatrixTrace43 {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (k : ℕ) (hk : 0 < k) :
    (strongTrace G k : ℂ) = (G.nonbacktracking^k).trace + (if k = 1 then (halfLoops G : ℂ) else 0) := by
  classical
  by_cases hk1 : k = 1
  · subst k
    rw [pow_one, ite_eq_left rfl, strongTraceCard43, Nat.card_congr (strongWalkOne43 G),
      Nat.card_eq_fintype_card]
    have hCast : (Fintype.card {a : E // G.source a = G.target a} : ℂ) =
        ∑ a : E, if G.source a = G.target a then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
      simp
    rw [hCast, Matrix.trace, halfLoops, Finset.card_eq_sum_ones]
    simp only [Nat.cast_sum, Finset.sum_filter, Matrix.diag_apply,
      PairedGraph.nonbacktracking, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hHalf : G.opposite a = a
    · simp [hHalf, PairedGraph.target]
    · by_cases hLoop : G.source a = G.target a
      · simp [hHalf,hLoop]
      · have hLoop' := Ne.symm hLoop
        simp [hHalf,hLoop,hLoop']
  · rw [ite_eq_right hk1, add_zero, strongTraceCard43,
      Nat.card_congr (closingRoute43 G k hk hk1), Nat.card_eq_fintype_card,
      Fintype.card_sigma, Nat.cast_sum]
    unfold Matrix.trace
    exact Finset.sum_congr rfl (fun a _ => (arcRoutePower43 G a a k).symm)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveEquation43 : equation43 := by
  intro d n m G _ k hk
  rw [strongTraceIsMatrixTrace43 G k hk, tracePowRoots43]
  rfl







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.toVertex103 {V E : Type} (G : PairedGraph V E) : Matrix E V ℂ := by
  classical
  exact fun e v => if G.target e = v then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.fromVertex103 {V E : Type} (G : PairedGraph V E) : Matrix V E ℂ := by
  classical
  exact fun v e => if G.source e = v then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.reversal103 {V E : Type} (G : PairedGraph V E) : Matrix E E ℂ := by
  classical
  exact fun a b => if G.opposite a = b then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.turnAsProduct103 {V E : Type} [Fintype V] (G : PairedGraph V E) :
    G.nonbacktracking = toVertex103 G * fromVertex103 G - reversal103 G := by
  classical
  ext a b
  simp only [PairedGraph.nonbacktracking, Matrix.sub_apply, Matrix.mul_apply, toVertex103,
    fromVertex103, reversal103, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (G.target a)]
  swap
  · intro v _ hv
    simp [Ne.symm hv]
  swap
  · simp
  simp only [ite_true]
  by_cases hp : G.opposite a = b
  · subst b
    simp [PairedGraph.target]
  · by_cases h : G.target a = G.source b
    · simp [h, hp]
    · simp [h, Ne.symm h]
      exact hp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.reversalSquare103 {V E : Type} [Fintype E] [DecidableEq E] (G : PairedGraph V E) :
    reversal103 G * reversal103 G = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, reversal103, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (G.opposite a)]
  · simp [G.opposite_involutive a, Matrix.one_apply]
  · intro e _ he
    simp [Ne.symm he]
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.vertexComposition103 {V E : Type} [Fintype E] (G : PairedGraph V E) :
    fromVertex103 G * toVertex103 G = (adjacency G).map Complex.ofReal := by
  classical
  ext v w
  simp only [Matrix.mul_apply, toVertex103, fromVertex103, ite_mul, one_mul, zero_mul,
    Matrix.map_apply, adjacency, outgoing]
  rw [← Finset.sum_filter]
  push_cast
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.reverseToVertex103 {V E : Type} [Fintype E] (G : PairedGraph V E) :
    reversal103 G * toVertex103 G = (fromVertex103 G)ᵀ := by
  classical
  ext a w
  simp [Matrix.mul_apply, reversal103, toVertex103, fromVertex103,
    ite_mul, PairedGraph.target, G.opposite_involutive a]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.vertexReverseComposition103 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : PairedGraph V E) (d : ℕ) (hd : regular G d) :
    fromVertex103 G * (reversal103 G * toVertex103 G) = (d : ℂ) • 1 := by
  classical
  rw [reverseToVertex103]
  ext v w
  simp only [Matrix.mul_apply, transpose_apply, fromVertex103, Matrix.smul_apply, smul_eq_mul]
  by_cases h : v = w
  · subst w
    have hset : Finset.univ.filter (fun e => G.source e = v) = outgoing G v := by
      ext e
      simp [outgoing]
    have hcard : (Finset.univ.filter (fun e => G.source e = v)).card = d :=
      (congrArg Finset.card hset).trans (hd v)
    simp only [Matrix.one_apply_eq, mul_one]
    calc
      _ = ∑ e : E, if G.source e = v then (1:ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        split_ifs <;> norm_num
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  · simp only [Matrix.one_apply, ite_eq_right h, mul_zero]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : G.source e = v
    · simp [he, h]
    · simp [he]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.reversalProduct103 {V E : Type} [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (z : ℂ) :
    (z • (1 : Matrix E E ℂ) + reversal103 G) * (z • (1 : Matrix E E ℂ) - reversal103 G) =
      (z^2-1) • (1 : Matrix E E ℂ) := by
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, reversalSquare103, smul_add, smul_smul,
    sub_smul, one_smul, pow_two]
  abel

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.reversalProductReverse103 {V E : Type} [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (z : ℂ) :
    (z • (1 : Matrix E E ℂ) - reversal103 G) * (z • (1 : Matrix E E ℂ) + reversal103 G) =
      (z^2-1) • (1 : Matrix E E ℂ) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, reversalSquare103, smul_sub, smul_smul,
    sub_smul, one_smul, pow_two]
  abel

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.bassDeterminant103 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedGraph V E) (d : ℕ) (hd : regular G d) (z : ℂ) (hz : z^2-1 ≠ 0) :
    (z^2-1)^(Fintype.card V) * (z • (1 : Matrix E E ℂ) - G.nonbacktracking).det =
      (z • (1 : Matrix E E ℂ) + reversal103 G).det *
        ((z^2+((d:ℂ)-1)) • (1 : Matrix V V ℂ) - z • (adjacency G).map Complex.ofReal).det := by
  let c := z^2-1
  let U : Matrix E E ℂ := z • 1 + reversal103 G
  let W : Matrix E E ℂ := c⁻¹ • (z • 1 - reversal103 G)
  let P := toVertex103 G
  let Q := fromVertex103 G
  have hUW : U*W = 1 := by
    dsimp [U,W]
    rw [Matrix.mul_smul,reversalProduct103,smul_smul,inv_mul_cancel₀ hz,one_smul]
  have hU : U * (1-(W*P)*Q) = z • (1 : Matrix E E ℂ) - G.nonbacktracking := by
    have hAssoc : U*((W*P)*Q) = ((U*W)*P)*Q := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_one, hAssoc, hUW, Matrix.one_mul, turnAsProduct103]
    unfold U P Q
    abel
  have hSyl := Matrix.det_one_sub_mul_comm (W*P) Q
  have hScale : c • (1-Q*(W*P)) =
      (z^2+((d:ℂ)-1)) • (1 : Matrix V V ℂ) - z • (adjacency G).map Complex.ofReal := by
    have hCW : c • W = z • (1 : Matrix E E ℂ) - reversal103 G := by
      dsimp [W]
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hs : c • (Q*(W*P)) = Q*((c • W)*P) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_sub, hs, hCW,
      Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      show Q * P = (adjacency G).map Complex.ofReal from vertexComposition103 G,
      show Q * (reversal103 G * P) = (d:ℂ) • (1 : Matrix V V ℂ) from vertexReverseComposition103 G d hd,
      sub_sub_eq_add_sub, ← add_smul]
    congr 2
    dsimp [c]
    ring
  rw [← hU, Matrix.det_mul, hSyl, ← hScale, Matrix.det_smul]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.deltaSquare103 (d : ℕ) (x : ℝ) :
    discriminantRoot d x ^ 2 = (x:ℂ)^2-4*((d:ℂ)-1) := by
  dsimp only [discriminantRoot]
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
    push_cast
    ring
  · have hn : 0 ≤ -(x^2-4*((d:ℝ)-1)) := by linarith
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hn, Complex.I_sq]
    push_cast
    ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.quad103 (d : ℕ) (x : ℝ) : ℂ[X] :=
  (X - C (((x:ℂ)+discriminantRoot d x)/2)) *
    (X - C (((x:ℂ)-discriminantRoot d x)/2))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.evalQuad103 (d : ℕ) (x : ℝ) (z : ℂ) :
    (quad103 d x).eval z = z^2+((d:ℂ)-1) - z*(x:ℂ) := by
  simp only [quad103, Polynomial.eval_mul, Polynomial.eval_sub, eval_X, eval_C]
  linear_combination (-1/4 : ℂ) * deltaSquare103 d x

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.sortedAdjacencyCharpoly103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) :
    ((adjacency G).map Complex.ofReal).charpoly =
      ∏ i : Fin n, (X - C (sortedSpectrum G i : ℂ)) := by
  let T : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  change ((adjacency G).map Complex.ofRealHom).charpoly = _
  rw [Matrix.charpoly_map, (adjacencyHermitian G).charpoly_eq, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  change (∏ i : Fin n, (X - C (sortedSpectrum G (T i) : ℂ))) = _
  exact Equiv.prod_comp T (fun i => X - C (sortedSpectrum G i : ℂ))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.adjacencyFactors103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (d : ℕ)
    (z : ℂ) (hz : z ≠ 0) :
    ((z^2+((d:ℂ)-1)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      z • (adjacency G).map Complex.ofReal).det = ∏ i : Fin n, (quad103 d (sortedSpectrum G i)).eval z := by
  let A := (adjacency G).map Complex.ofReal
  let t := (z^2+((d:ℂ)-1))/z
  have hzt : z*t = z^2+((d:ℂ)-1) := by dsimp [t]; field_simp
  have hScale : z • (Matrix.scalar (Fin n) t - A) =
      (z^2+((d:ℂ)-1)) • 1 - z • A := by
    rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul, hzt]
  rw [← hScale, Matrix.det_smul, ← Matrix.eval_charpoly, sortedAdjacencyCharpoly103,
      Polynomial.eval_prod, Fintype.card_fin]
  simp only [Polynomial.eval_sub, eval_X, eval_C]
  calc
    _ = ∏ i : Fin n, z*(t-(sortedSpectrum G i:ℂ)) := by rw [Finset.prod_mul_distrib]; simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [evalQuad103, mul_sub, hzt]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.flipPolynomial103 : ℂ[X] := (X-C 1)*(X-C (-1))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.bassPolynomial103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (d : ℕ)
    (hG : regular G d) :
    flipPolynomial103^n * G.nonbacktracking.charpoly =
      (-reversal103 G).charpoly * ∏ i : Fin n, quad103 d (sortedSpectrum G i) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hP : (X*flipPolynomial103 : ℂ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
  have hinf := Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hP)
  apply hinf.mono
  intro z hz
  have hmul : z*(z^2-1) ≠ 0 := by
    have hh : ¬ IsRoot (X*flipPolynomial103 : ℂ[X]) z := hz.2
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, eval_X, eval_C,
      flipPolynomial103] at hh
    convert hh using 1
    ring
  have hz0 := left_ne_zero_of_mul hmul
  have hz1 := right_ne_zero_of_mul hmul
  have h := bassDeterminant103 G d hG z hz1
  rw [Fintype.card_fin, adjacencyFactors103 G d z hz0] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod,
    Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, sub_neg_eq_add]
  have hFlip : flipPolynomial103.eval z = z^2-1 := by
    simp only [flipPolynomial103, Polynomial.eval_mul, Polynomial.eval_sub, eval_X, eval_C]
    ring
  rw [hFlip]
  exact h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.rootPowers103 (k : ℕ) (p : ℂ[X]) : ℂ :=
  (p.roots.map (fun v => v^k)).sum

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.rootPowersMul103 (k : ℕ) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    rootPowers103 k (p*q) = rootPowers103 k p + rootPowers103 k q := by
  rw [rootPowers103, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.rootPowersProd103 {ι : Type} (k : ℕ) (p : ι → ℂ[X]) (s : Finset ι)
    (hp : ∀ i ∈ s, p i ≠ 0) :
    rootPowers103 k (∏ i ∈ s, p i) = ∑ i ∈ s, rootPowers103 k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPowers103]
  | insert a s ha ih =>
    have hpa : p a ≠ 0 := hp a (Finset.mem_insert_self _ _)
    have hps (i : ι) (hi : i ∈ s) : p i ≠ 0 := hp i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootPowersMul103 k hpa
      (Finset.prod_ne_zero_iff.mpr hps), ih hps]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.rootPowersPow103 (k n : ℕ) (p : ℂ[X]) :
    rootPowers103 k (p^n) = (n:ℂ)*rootPowers103 k p := by
  rw [rootPowers103, Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.rootPowersLinear103 (k : ℕ) (v : ℂ) :
    rootPowers103 k (X-C v) = v^k := by simp [rootPowers103]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceReversal103 {V E : Type} [Fintype E]
    (G : PairedGraph V E) : (reversal103 G).trace = (halfLoops G:ℂ) := by
  classical
  rw [Matrix.trace, halfLoops, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Matrix.diag_apply, reversal103, Nat.cast_one]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.cardRegular103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (d : ℕ)
    (hG : regular G d) : m = n*d := by
  classical
  let e : Fin m ≃ (Σ v : Fin n, {a : Fin m // G.source a = v}) :=
    { toFun := fun a => ⟨G.source a, a, rfl⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨v,a,ha⟩ => by subst v; rfl }
  have hcard (v : Fin n) : Fintype.card {a : Fin m // G.source a = v} = d := by
    rw [Fintype.card_subtype, ← hG v]
    apply congrArg Finset.card
    ext a
    simp [outgoing]
  simpa [Fintype.card_sigma, hcard] using Fintype.card_congr e

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceNegReversalPower103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (k : ℕ) :
    ((-reversal103 G)^k).trace = (1+(-1:ℂ)^k)*(m:ℂ)/2 -
      (1-(-1:ℂ)^k)*(halfLoops G:ℂ)/2 := by
  have hs : (-reversal103 G)^2 = 1 := by rw [pow_two, neg_mul_neg, reversalSquare103]
  obtain ⟨l, hl | hl⟩ := Nat.even_or_odd' k
  · have he : Even k := ⟨l, by omega⟩
    rw [he.neg_one_pow, hl, pow_mul, hs, one_pow, Matrix.trace_one, Fintype.card_fin]
    ring
  · have ho : Odd k := ⟨l, hl⟩
    rw [ho.neg_one_pow, hl, pow_succ, pow_mul, hs, one_pow, one_mul, Matrix.trace_neg, traceReversal103]
    ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.traceByBass103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (d : ℕ)
    (hG : regular G d) (k : ℕ) :
    (G.nonbacktracking^k).trace = (∑ i : Fin n, tildeQ d k (sortedSpectrum G i)) -
      (1-(-1:ℂ)^k)*(halfLoops G:ℂ)/2 := by
  have hfn : flipPolynomial103 ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hquad (i : Fin n) : quad103 d (sortedSpectrum G i) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have h := congrArg (rootPowers103 k) (bassPolynomial103 G d hG)
  rw [rootPowersMul103 k (pow_ne_zero n hfn) (Matrix.charpoly_monic _).ne_zero,
    rootPowersMul103 k (Matrix.charpoly_monic _).ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hquad i)),
    rootPowersPow103, rootPowersProd103 _ _ _ (fun i _ => hquad i)] at h
  rw [flipPolynomial103, rootPowersMul103 k (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    rootPowersLinear103, rootPowersLinear103, one_pow] at h
  change (n:ℂ)*(1+(-1:ℂ)^k) + (G.nonbacktracking.charpoly.roots.map (fun z => z^k)).sum =
    ((-reversal103 G).charpoly.roots.map (fun z => z^k)).sum +
      ∑ i : Fin n, rootPowers103 k (quad103 d (sortedSpectrum G i)) at h
  have hm : (m:ℂ) = (n:ℂ)*(d:ℂ) := by exact_mod_cast cardRegular103 G d hG
  rw [← tracePowRoots43, ← tracePowRoots43, traceNegReversalPower103 G k, hm] at h
  have htilde : (∑ i : Fin n, tildeQ d k (sortedSpectrum G i)) =
      (∑ i : Fin n, rootPowers103 k (quad103 d (sortedSpectrum G i))) +
        (n:ℂ)*((1+(-1:ℂ)^k)*((d:ℂ)-2)/2) := by
    simp only [tildeQ, quad103, rootPowersMul103 k (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      rootPowersLinear103, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [htilde]
  linear_combination h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.strongViaBass103 {n m : ℕ} (G : PairedGraph (Fin n) (Fin m)) (d : ℕ)
    (hG : regular G d) (k : ℕ) (hk : 0 < k) :
    (strongTrace G k : ℂ) =
      (∑ i : Fin n, tildeQ d k (sortedSpectrum G i)) -
        (if Odd k ∧ 3 ≤ k then (halfLoops G:ℂ) else 0) := by
  rw [strongTraceIsMatrixTrace43 G k hk, traceByBass103 G d hG k]
  rcases Nat.even_or_odd k with he | ho
  · have hne : k ≠ 1 := by obtain ⟨l,hl⟩ := he; omega
    rw [ite_eq_right hne, ite_eq_right (fun h => Nat.not_odd_iff_even.mpr he h.1), he.neg_one_pow]
    ring
  · rw [ho.neg_one_pow]
    by_cases h1 : k = 1
    · subst k
      norm_num
    · have h3 : 3 ≤ k := by obtain ⟨l,hl⟩ := ho; omega
      rw [ite_eq_right h1, ite_eq_left ⟨ho,h3⟩]
      ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveTheorem103 : theorem103 := by
  intro d n m G hG k hk
  rw [strongViaBass103 G d hG k hk]
  constructor
  · intro hz
    simp [hz]
  · intro hw
    have hnil : G.nonbacktracking.trace = 0 := by
      rw [Matrix.trace]
      apply Finset.sum_eq_zero
      intro e _
      simp only [Matrix.diag_apply, PairedGraph.nonbacktracking]
      exact ite_eq_right (fun h => h.2 (hw e h.1.symm))
    have hstrong : (strongTrace G 1 : ℂ) = (halfLoops G : ℂ) := by
      rw [strongTraceIsMatrixTrace43 G 1 (by decide), pow_one, hnil]
      simp
    have hbase := strongViaBass103 G d hG 1 (by decide)
    have hno : ¬ (Odd 1 ∧ 3 ≤ (1:ℕ)) := by omega
    rw [ite_eq_right hno, sub_zero, hstrong] at hbase
    have hbaseTerm (i : Fin n) : tildeQ d 1 (sortedSpectrum G i) = (sortedSpectrum G i : ℂ) := by
      unfold tildeQ
      ring
    have hsum : (halfLoops G : ℂ) = ∑ i : Fin n, (sortedSpectrum G i : ℂ) := by
      simpa only [hbaseTerm] using hbase
    simp only [hatQ, Finset.sum_sub_distrib]
    by_cases h : Odd k ∧ 3 ≤ k
    · simp only [ite_eq_left h, hsum]
    · simp only [ite_eq_right h, Finset.sum_const_zero]







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.ClosedArcRoute104 {V E : Type} (G : PairedGraph V E) (l : ℕ) :=
  {w : Fin (l+1) → E // (∀ i : Fin l, G.target (w i.castSucc) = G.source (w i.succ) ∧
    G.opposite (w i.castSucc) ≠ w i.succ) ∧ G.target (w (Fin.last l)) = G.source (w 0)}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
abbrev Friedman0405020LateReadback.IrredWalk104 {V E : Type} (G : PairedGraph V E) (l : ℕ) :=
  {w : EdgeWalk V E (l+1) // w.isWalk G ∧ w.isIrreducible G ∧ w.isClosed}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.irredArcRoute104 {V E : Type} (G : PairedGraph V E) (l : ℕ) :
    IrredWalk104 G l ≃ ClosedArcRoute104 G l where
  toFun w := by
    refine ⟨w.val.2, ?_, ?_⟩
    · intro i
      have he : i.castSucc.succ = i.succ.castSucc := rfl
      refine ⟨(w.property.1 i.castSucc).2.symm.trans (he ▸ (w.property.1 i.succ).1), ?_⟩
      exact Ne.symm (w.property.2.1 i.castSucc i.succ rfl)
    · exact (w.property.1 (Fin.last l)).2.symm.trans
        (w.property.2.2.symm.trans (w.property.1 0).1)
  invFun r := by
    refine ⟨(Fin.snoc (G.source ∘ r.val) (G.source (r.val 0)),r.val), ?_, ?_, ?_⟩
    · intro i
      constructor
      · exact Fin.snoc_castSucc (α := fun _ => V) _ _ _
      · cases i using Fin.lastCases with
        | last =>
          exact (Fin.snoc_last (α := fun _ => V) _ _).trans r.property.2.symm
        | cast j =>
          exact (Fin.snoc_castSucc (α := fun _ => V) _ _ j.succ).trans (r.property.1 j).1.symm
    · intro i j hij
      have hi : i.val < l := by have hh := j.isLt; omega
      let ii : Fin l := ⟨i.val,hi⟩
      have h1 : i = ii.castSucc := Fin.ext rfl
      have h2 : j = ii.succ := Fin.ext hij
      rw [h1,h2]
      exact Ne.symm (r.property.1 ii).2
    · change (Fin.snoc (α := fun _ => V) (G.source ∘ r.val) (G.source (r.val 0)))
        (0 : Fin (l+1)).castSucc =
        (Fin.snoc (α := fun _ => V) (G.source ∘ r.val) (G.source (r.val 0))) (Fin.last (l+1))
      rw [Fin.snoc_castSucc,Fin.snoc_last]
      rfl
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      cases i using Fin.lastCases with
      | last =>
        change (Fin.snoc (α := fun _ => V) (G.source ∘ w.val.2) (G.source (w.val.2 0))) (Fin.last (l+1)) = _
        rw [Fin.snoc_last, ← w.property.2.2]
        exact (w.property.1 0).1.symm
      | cast j =>
        change (Fin.snoc (α := fun _ => V) (G.source ∘ w.val.2) (G.source (w.val.2 0))) j.castSucc = _
        rw [Fin.snoc_castSucc]
        exact (w.property.1 j).1.symm
    · rfl
  right_inv _ := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.hasWrap104 {V E : Type} {G : PairedGraph V E} {l : ℕ}
    (r : ClosedArcRoute104 G l) : Prop :=
  r.val 0 = G.opposite (r.val (Fin.last l))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.strongRoute104 {V E : Type} {G : PairedGraph V E} {l : ℕ}
    (r : ClosedArcRoute104 G l) : Prop := l = 0 ∨ ¬ hasWrap104 r

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.strongTraceRouteCard104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (l : ℕ) :
    strongTrace G (l+1) = (open Classical in Fintype.card {r : ClosedArcRoute104 G l // strongRoute104 r}) := by
  classical
  rw [strongTrace]
  let e := irredArcRoute104 G l
  let P (w : IrredWalk104 G l) : Prop := ∀ i j : Fin (l+1), i.val = 0 → j.val+1 = l+1 →
    l+1 = 1 ∨ w.val.2 i ≠ G.opposite (w.val.2 j)
  have hW (w : IrredWalk104 G l) : P w ↔ strongRoute104 (e w) := by
    change (∀ i j : Fin (l+1), i.val = 0 → j.val+1 = l+1 →
      l+1 = 1 ∨ w.val.2 i ≠ G.opposite (w.val.2 j)) ↔
        l = 0 ∨ w.val.2 0 ≠ G.opposite (w.val.2 (Fin.last l))
    constructor
    · intro h
      rcases h 0 (Fin.last l) rfl rfl with h | h
      · left; omega
      · exact Or.inr h
    · intro h i j hi hj
      have hi' : i = 0 := Fin.ext hi
      have hj' : j = Fin.last l := Fin.ext (by simp; omega)
      subst i
      subst j
      rcases h with h | h
      · left; omega
      · exact Or.inr h
  let W : Type := {w : EdgeWalk V E (l+1) // w.isWalk G ∧ w.isIrreducible G ∧ w.isClosed ∧
    ∀ i j : Fin (l+1), i.val = 0 → j.val+1 = l+1 → l+1 = 1 ∨ w.2 i ≠ G.opposite (w.2 j)}
  have hcard : (Fintype.card W) =
      (Finset.univ.filter fun w : EdgeWalk V E (l+1) => w.isWalk G ∧ w.isIrreducible G ∧ w.isClosed ∧
        ∀ i j : Fin (l+1), i.val = 0 → j.val+1 = l+1 → l+1 = 1 ∨ w.2 i ≠ G.opposite (w.2 j)).card := by
    unfold W
    rw [Fintype.card_subtype]
  rw [← hcard]
  exact Fintype.card_congr ((show W ≃ {w : IrredWalk104 G l // P w} from
    { toFun := fun w => ⟨⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1⟩,w.property.2.2.2⟩
      invFun := fun w => ⟨w.val.val,w.val.property.1,w.val.property.2.1,w.val.property.2.2,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.subtypeEquiv e hW))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.irredTraceRouteCard104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (l : ℕ) :
    irreducibleTrace G (l+1) = (open Classical in Fintype.card (ClosedArcRoute104 G l)) := by
  classical
  rw [← Fintype.card_congr (irredArcRoute104 G l)]
  unfold irreducibleTrace IrredWalk104
  rw [Fintype.card_subtype]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.admissibleTail104 {V E : Type} {G : PairedGraph V E} {l : ℕ}
    (r : ClosedArcRoute104 G l) (b : E) : Prop :=
  G.source b = G.source (r.val 0) ∧ b ≠ r.val 0 ∧ b ≠ G.opposite (r.val (Fin.last l))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.tailRoute104 {V E : Type} (G : PairedGraph V E) (l : ℕ) :
    {w : ClosedArcRoute104 G (l+2) // hasWrap104 w} ≃
      Σ r : ClosedArcRoute104 G l, {b : E // admissibleTail104 r b} := by
  let first (w : Fin (l+3) → E) := w 0
  let last (w : Fin (l+3) → E) := w (Fin.last (l+2))
  let mid (w : Fin (l+3) → E) := Fin.init (Fin.tail w)
  let attach (r : Fin (l+1) → E) (b : E) : Fin (l+3) → E :=
    Fin.cons (G.opposite b) (Fin.snoc r b)
  have hf (w : Fin (l+3) → E) (i : Fin (l+1)) :
      mid w i = w i.castSucc.succ := rfl
  have ha (r : Fin (l+1) → E) (b : E) (i : Fin (l+1)) :
      attach r b i.castSucc.succ = r i := by
    change (Fin.snoc (α := fun _ => E) r b) i.castSucc = r i
    exact Fin.snoc_castSucc _ _ _
  have hl (r : Fin (l+1) → E) (b : E) : last (attach r b) = b := by
    change (Fin.snoc (α := fun _ => E) r b) (Fin.last (l+1)) = b
    exact Fin.snoc_last _ _
  have hrev (b : E) : G.target (G.opposite b) = G.source b :=
    congrArg G.source (G.opposite_involutive b)
  let remove (q : {w : ClosedArcRoute104 G (l+2) // hasWrap104 w}) :
      Σ r : ClosedArcRoute104 G l, {b : E // admissibleTail104 r b} := by
    let w := q.val.val
    let b := last w
    have hw : first w = G.opposite b := q.property
    have h₀ := q.val.property.1 0
    change G.target (first w) = G.source (mid w 0) ∧ G.opposite (first w) ≠ mid w 0 at h₀
    rw [hw, hrev, G.opposite_involutive b] at h₀
    have h₁ := q.val.property.1 (Fin.last (l+1))
    change G.target (mid w (Fin.last l)) = G.source b ∧ G.opposite (mid w (Fin.last l)) ≠ b at h₁
    refine ⟨⟨mid w, ?_, h₁.1.trans h₀.1⟩, b, h₀.1, h₀.2, Ne.symm h₁.2⟩
    intro i
    exact q.val.property.1 i.castSucc.succ
  let extend (p : Σ r : ClosedArcRoute104 G l, {b : E // admissibleTail104 r b}) :
      {w : ClosedArcRoute104 G (l+2) // hasWrap104 w} := by
    let r := p.1.val
    let b := p.2.val
    have hb := p.2.property
    refine ⟨⟨attach r b, ?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        change G.target (G.opposite b) = G.source (attach r b (0 : Fin (l+1)).castSucc.succ) ∧
          G.opposite (G.opposite b) ≠ attach r b (0 : Fin (l+1)).castSucc.succ
        rw [hrev,ha,G.opposite_involutive b]
        exact ⟨hb.1,hb.2.1⟩
      | succ j =>
        cases j using Fin.lastCases with
        | last =>
          change G.target (attach r b (Fin.last l).castSucc.succ) = G.source (last (attach r b)) ∧
            G.opposite (attach r b (Fin.last l).castSucc.succ) ≠ last (attach r b)
          rw [ha,hl]
          exact ⟨p.1.property.2.trans hb.1.symm,Ne.symm hb.2.2⟩
        | cast i =>
          change G.target (attach r b i.castSucc.castSucc.succ) = G.source (attach r b i.succ.castSucc.succ) ∧
            G.opposite (attach r b i.castSucc.castSucc.succ) ≠ attach r b i.succ.castSucc.succ
          rw [ha,ha]
          exact p.1.property.1 i
    · change G.target (last (attach r b)) = G.source (G.opposite b)
      rw [hl]
      rfl
    · change G.opposite b = G.opposite (last (attach r b))
      rw [hl]
  refine ⟨remove,extend,?_,?_⟩
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    change attach (mid w.val.val) (last w.val.val) = w.val.val
    unfold attach mid last
    have hl' : (Fin.tail w.val.val) (Fin.last (l+1)) = w.val.val (Fin.last (l+2)) := rfl
    rw [← hl', Fin.snoc_init_self]
    exact (congrArg (fun p => Fin.cons p (Fin.tail w.val.val)) w.property.symm).trans
      (Fin.cons_self_tail w.val.val)
  · rintro ⟨r,b⟩
    have hmid : mid (attach r.val b.val) = r.val := by
      funext i
      rw [hf,ha]
    have hR : (remove (extend ⟨r,b⟩)).1 = r := Subtype.ext hmid
    apply Sigma.ext hR
    apply (Subtype.heq_iff_coe_eq (fun b => by rw [hR])).2
    exact hl _ _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.tailChoicesCard104 {V E : Type} [Fintype E] {G : PairedGraph V E}
    {l d : ℕ} (hG : regular G d) (r : ClosedArcRoute104 G l) :
    (open Classical in (Fintype.card {b : E // admissibleTail104 r b} : ℝ)) =
      (d:ℝ)-1-(open Classical in if hasWrap104 r then 0 else 1) := by
  classical
  let a := r.val 0
  let b := G.opposite (r.val (Fin.last l))
  let s := outgoing G (G.source a)
  have ha : a ∈ s := by simp [s,outgoing]
  have hb : b ∈ s := by
    simpa [s,outgoing,b,PairedGraph.target] using r.property.2
  have hs : s.card = d := hG (G.source a)
  have hF : Finset.univ.filter (fun b : E => admissibleTail104 r b) = (s.erase a).erase b := by
    ext x
    simp [s,outgoing,admissibleTail104,a,b,and_comm,and_left_comm,and_assoc]
  rw [Fintype.card_subtype,hF]
  change (↑((s.erase a).erase b).card:ℝ) = d-1-(if a = b then 0 else 1)
  by_cases he : a = b
  · rw [← he,Finset.erase_idem,Finset.cast_card_erase_of_mem ha,hs,ite_eq_left rfl,sub_zero]
  · have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm he,hb⟩
    rw [Finset.cast_card_erase_of_mem hb',Finset.cast_card_erase_of_mem ha,hs,ite_eq_right he]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.strongAndWrapCount104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (l : ℕ) (hl : l ≠ 0) :
    irreducibleTrace G (l+1) =
      strongTrace G (l+1) + (open Classical in Fintype.card {w : ClosedArcRoute104 G l // hasWrap104 w}) := by
  classical
  rw [irredTraceRouteCard104,strongTraceRouteCard104]
  let e : {r : ClosedArcRoute104 G l // strongRoute104 r} ≃
      {r : ClosedArcRoute104 G l // ¬ hasWrap104 r} := Equiv.subtypeEquiv (Equiv.refl (ClosedArcRoute104 G l))
    (fun r => show strongRoute104 r ↔ ¬ hasWrap104 r from or_iff_right hl)
  rw [Fintype.card_congr e, ← Fintype.card_sum]
  exact (Fintype.card_congr ((Equiv.sumCompl (hasWrap104 (G := G) (l := l))).symm.trans
    (Equiv.sumComm _ _)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.halfLoopWrapCount104 {V E : Type} [Fintype E]
    (G : PairedGraph V E) :
    (open Classical in Fintype.card {w : ClosedArcRoute104 G 0 // hasWrap104 w}) = halfLoops G := by
  classical
  let e : {w : ClosedArcRoute104 G 0 // hasWrap104 w} ≃ {a : E // G.opposite a = a} :=
    { toFun := fun w => ⟨w.val.val 0,w.property.symm⟩
      invFun := fun a => ⟨⟨fun _ => a.val, Fin.elim0, congrArg G.source a.property⟩,a.property.symm⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (funext fun i => by
        have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
        rw [hi]))
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype, halfLoops]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.noWrapCard104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (l : ℕ) :
    (open Classical in (Fintype.card {w : ClosedArcRoute104 G l // ¬ hasWrap104 w} : ℝ)) =
      (strongTrace G (l+1):ℝ) - (if l = 0 then (halfLoops G:ℝ) else 0) := by
  classical
  by_cases hl : l = 0
  · subst l
    rw [ite_eq_left rfl]
    have hS : strongTrace G 1 = irreducibleTrace G 1 := by
      rw [strongTraceRouteCard104 G 0, irredTraceRouteCard104 G 0]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (p := strongRoute104) (fun _ => Or.inl rfl))
    have hcount := Fintype.card_congr (Equiv.sumCompl (hasWrap104 (G := G) (l := 0)))
    rw [Fintype.card_sum, halfLoopWrapCount104, ← irredTraceRouteCard104, ← hS] at hcount
    have hc : (halfLoops G:ℝ) +
        (Fintype.card {w : ClosedArcRoute104 G 0 // ¬ hasWrap104 w}:ℝ) =
        strongTrace G 1 := by exact_mod_cast hcount
    linarith
  · rw [ite_eq_right hl,sub_zero,strongTraceRouteCard104]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (ClosedArcRoute104 G l))
      (fun r => show ¬ hasWrap104 r ↔ strongRoute104 r from (or_iff_right hl).symm))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.tailRecurrence104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (d l : ℕ) (hG : regular G d) :
    (irreducibleTrace G (l+3):ℝ) = (strongTrace G (l+3):ℝ) +
      ((d:ℝ)-1)*irreducibleTrace G (l+1) - strongTrace G (l+1) +
      (if l = 0 then (halfLoops G:ℝ) else 0) := by
  classical
  rw [strongAndWrapCount104 G (l+2) (by omega), Nat.cast_add,
    Fintype.card_congr (tailRoute104 G l), Fintype.card_sigma, Nat.cast_sum]
  simp_rw [tailChoicesCard104 hG]
  have hIndicator :
      (∑ r : ClosedArcRoute104 G l, (if hasWrap104 r then (0:ℝ) else 1)) =
        (Fintype.card {w : ClosedArcRoute104 G l // ¬ hasWrap104 w} : ℝ) := by
    rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : hasWrap104 r <;> simp [h]
  rw [Finset.sum_sub_distrib,hIndicator, noWrapCard104, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← irredTraceRouteCard104]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.irredTraceOne104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) : irreducibleTrace G 1 = strongTrace G 1 := by
  classical
  rw [strongTraceRouteCard104 G 0, irredTraceRouteCard104 G 0]
  exact (Fintype.card_congr (Equiv.subtypeUnivEquiv (p := strongRoute104) (fun _ => Or.inl rfl))).symm

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.irredTraceTwo104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) : irreducibleTrace G 2 = strongTrace G 2 := by
  classical
  rw [strongTraceRouteCard104 G 1, irredTraceRouteCard104 G 1]
  refine (Fintype.card_congr (Equiv.subtypeUnivEquiv (p := strongRoute104)
    (fun r : ClosedArcRoute104 G 1 => ?_))).symm
  right
  intro h
  exact (r.property.1 0).2 ((congrArg G.opposite h).trans (G.opposite_involutive _))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.tailSeries104 (a : ℝ) (S : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ((k-1)/2), a^j * S (k-2*(j+1))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.printedTailSeries104 (a : ℝ) (S : ℕ → ℝ) (k : ℕ) :
    tailSeries104 a S k = ∑ i ∈ Finset.Icc 1 ((k-1)/2), a^(i-1)*S (k-2*i) := by
  unfold tailSeries104
  apply Finset.sum_bij (fun j _ => j+1)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨i-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    rw [Nat.add_sub_cancel]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.tailSeriesStep104 (a : ℝ) (S : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    tailSeries104 a S (k+2) = S k + a*tailSeries104 a S k := by
  unfold tailSeries104
  rw [show (k+2-1)/2 = (k-1)/2+1 by omega, Finset.sum_range_succ']
  have hsum :
      (∑ j ∈ Finset.range ((k-1)/2), a^(j+1)*S (k+2-2*(j+1+1))) =
        a*∑ j ∈ Finset.range ((k-1)/2), a^j * S (k-2*(j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show k+2-2*(j+1+1) = k-2*(j+1) by omega,pow_succ']
    ring
  rw [hsum]
  simp [add_comm]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.tailBonus104 (a h : ℝ) (k : ℕ) : ℝ :=
  open Classical in if Odd k ∧ 3 ≤ k then a^((k-3)/2)*h else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.tailBonusStep104 (a h : ℝ) (k : ℕ) (hk : 0 < k) :
    tailBonus104 a h (k+2) = a*tailBonus104 a h k + (if k = 1 then h else 0) := by
  classical
  by_cases h1 : k = 1
  · subst k
    have ho : Odd 3 := ⟨1,rfl⟩
    simp [tailBonus104, ho]
  · unfold tailBonus104
    rw [ite_eq_right h1]
    rcases Nat.even_or_odd k with he | ho
    · have he' : Even (k+2) := by obtain ⟨q,hq⟩ := he; exact ⟨q+1,by omega⟩
      rw [ite_eq_right (fun hh => Nat.not_odd_iff_even.mpr he' hh.1),
        ite_eq_right (fun hh => Nat.not_odd_iff_even.mpr he hh.1),mul_zero,add_zero]
    · have ho' : Odd (k+2) := by obtain ⟨q,hq⟩ := ho; exact ⟨q+1,by omega⟩
      have h3 : 3 ≤ k := by obtain ⟨q,hq⟩ := ho; omega
      rw [ite_eq_left ⟨ho',by omega⟩,ite_eq_left ⟨ho,h3⟩,
        show (k+2-3)/2 = (k-3)/2+1 by omega,pow_succ']
      ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.countTailSeries104 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (d : ℕ) (hG : regular G d) (k : ℕ) (hk : 0 < k) :
    (irreducibleTrace G k : ℝ) = strongTrace G k +
      ((d:ℝ)-2)*tailSeries104 ((d:ℝ)-1) (fun k => strongTrace G k) k +
      tailBonus104 ((d:ℝ)-1) (halfLoops G) k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h1 : k = 1
    · subst k
      simp [irredTraceOne104,tailSeries104,tailBonus104]
    · by_cases h2 : k = 2
      · subst k
        simp [irredTraceTwo104,tailSeries104,tailBonus104]
      · obtain ⟨l,rfl⟩ : ∃ l, k = l+3 := ⟨k-3, by omega⟩
        have h : l+3 = (l+1)+2 := by omega
        have hl : 0 < l+1 := by omega
        have hrec := tailRecurrence104 G d l hG
        have hind := ih (l+1) (by omega) hl
        rw [h, tailSeriesStep104 _ _ _ hl, tailBonusStep104 _ _ _ hl]
        rw [← h, hrec, hind]
        have htest :
            (if l = 0 then (halfLoops G:ℝ) else 0) = (if l+1 = 1 then (halfLoops G:ℝ) else 0) :=
          if_congr (by omega) rfl rfl
        rw [htest]
        ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveLemma104 : lemma104 := by
  classical
  intro d n m G hG
  constructor
  · intro k hk
    rw [countTailSeries104 G d hG k (by omega), printedTailSeries104]
    congr 1
    unfold tailBonus104
    rcases Nat.even_or_odd k with he | ho
    · rw [ite_eq_left he, ite_eq_right (fun h => Nat.not_odd_iff_even.mpr he h.1)]
    · have h3 : 3 ≤ k := by obtain ⟨l,hl⟩ := ho; omega
      rw [ite_eq_right (fun he => Nat.not_odd_iff_even.mpr he ho), ite_eq_left ⟨ho,h3⟩]
  · intro k hk
    obtain ⟨l,rfl⟩ : ∃ l, k = l+3 := ⟨k-3, by omega⟩
    rw [show l+3-2 = l+1 by omega, tailRecurrence104 G d l hG]
    have hbonus : (if l = 0 then (halfLoops G:ℝ) else 0) = 0 := by
      by_cases hl : l = 0
      · subst l
        rw [ite_eq_left rfl]
        rcases hk with hk | hk
        · omega
        · exact_mod_cast hk.2
      · rw [ite_eq_right hl]
    rw [hbonus]
    ring






open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020TangleReadback.degreeFourExample : PairedGraph (Fin 3) (Fin 4 × Bool) where
  source e := if e.2 then 1 else if e.1.val < 2 then 0 else 2
  opposite e := (e.1,!e.2)
  opposite_involutive := fun ⟨i,b⟩ => by cases b <;> rfl

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020TangleReadback.degreeFourWeight (e : Fin 4 × Bool) : ℝ :=
  if e.2 then 1 else Real.sqrt 3

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020TangleReadback.degreeFourRadius : degreeFourExample.irredRadius = Real.sqrt 3 := by
  refine PairedGraph.irredRadius_of_positive_vector _ _ (Real.sqrt_nonneg _) degreeFourWeight ?_ ?_
  · rintro ⟨i,b⟩
    cases b
    · exact Real.sqrt_pos.2 (by norm_num)
    · exact zero_lt_one
  · rintro ⟨i,b⟩
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;> cases b <;>
      norm_num [PairedGraph.rowWeighted,degreeFourWeight,PairedGraph.target,degreeFourExample,
        Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,hsq]

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020TangleReadback.degreeFourCycle : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020TangleReadback.degreeFourFullCycle : isFullCycle degreeFourCycle := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020TangleReadback.degreeFourArcCode (e : Fin 4 × Bool) : (Fin 2 × Fin 3) × Bool :=
  if h : e.1.val < 2 then ((⟨e.1.val,h⟩,0),e.2)
  else ((⟨e.1.val-2,by omega⟩,1),!e.2)

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020TangleReadback.degreeFourArcCode_injective : Function.Injective degreeFourArcCode := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h₁ := congrArg (fun f : (Fin 2 × Fin 3) × Bool => f.1.1.val) h
  have h₂ := congrArg (fun f : (Fin 2 × Fin 3) × Bool => f.1.2.val) h
  have h₃ := congrArg (fun f : (Fin 2 × Fin 3) × Bool => f.2) h
  simp only [degreeFourArcCode] at h₁ h₂ h₃
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp [hi,hj] at h₁ h₂ h₃
  · exact Prod.ext (Fin.ext h₁) h₃
  · have hsub : i.val-2 = j.val-2 := h₁
    have hs : i.val = j.val := by omega
    exact Prod.ext (Fin.ext hs) h₃

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020TangleReadback.degreeFourExampleRealizable : realizable .cyclicPermutations 4 degreeFourExample := by
  refine ⟨3,fun _ => degreeFourCycle,by decide,fun _ => degreeFourFullCycle,
    Function.Embedding.refl (Fin 3),⟨degreeFourArcCode,degreeFourArcCode_injective⟩,?_,?_⟩
  · rintro ⟨i,a⟩
    fin_cases i <;> cases a <;> decide
  · rintro ⟨i,a⟩
    fin_cases i <;> cases a <;> decide

open Friedman0405020TangleReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020TangleReadback.proveDegreeFourExample :
    realizable .cyclicPermutations 4 degreeFourExample ∧
    degreeFourExample.irredRadius = Real.sqrt 3 := ⟨degreeFourExampleRealizable,degreeFourRadius⟩





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.equation64 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1/2 →
    -C*(γ*α)*Real.log (γ*α) ≤ -α*Real.log α

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.proveEquation64 : equation64 := by
  intro C hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun x : ℝ => -x*Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).neg
    simpa only [Real.rpow_one,neg_zero,neg_mul, mul_comm] using h
  have hγsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1/(2*C) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  have hProdsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), -x*Real.log x < Real.log 2/(2*C) :=
    ht.eventually (gt_mem_nhds (by positivity))
  have hγPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨γ,hγ,hγB,hγP⟩ := (hγPos.and (hγsmall.and hProdsmall)).exists
  refine ⟨γ,hγ,fun α hα hαB => ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hαP
  · simp
  · have hLog : Real.log α ≤ -Real.log 2 := by
      have hh := Real.log_le_log hαP hαB
      simpa only [one_div, Real.log_inv] using hh
    have hαTerm : α*Real.log 2 ≤ -α*Real.log α := by nlinarith
    have hMulB := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hγB
    have hMulP := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hγP
    have h1 : C*γ*(-α*Real.log α) ≤ (1/2)*(-α*Real.log α) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith [mul_nonneg hα hlog2.le])
    have h2 : C*(-γ*Real.log γ)*α ≤ (1/2)*(α*Real.log 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hMulP.le hα]
    rw [Real.log_mul hγ.ne' hαP.ne']
    nlinarith






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.cycleFormExpected {s v e : ℕ} (F : Form s v e) (n : ℕ) : ℝ := by
  classical
  let Ω := (Finset.univ : Finset (Fin s → Equiv.Perm (Fin n))).filter fun p => ∀ j, isFullCycle (p j)
  exact (∑ p ∈ Ω, (inclusionCount (Form.tagged F) (taggedPermutationGraph p) : ℝ))/Ω.card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.equation69 : Prop :=
  ∀ s n v e : ℕ, 2 ≤ s → 0 < n → v ≤ n → ∀ F : Form s v e, F.isForm →
    (∀ j, formMultiplicity F j < n) →
    (∃ p : Fin s → Equiv.Perm (Fin n), (∀ j, isFullCycle (p j)) ∧ (Form.tagged F).includes (taggedPermutationGraph p)) →
    cycleFormExpected F n = (n.descFactorial v : ℝ) *
      ∏ j, ((n-formMultiplicity F j-1).factorial : ℝ)/((n-1).factorial : ℝ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.matchTaggedGraph {d n : ℕ} (p : Fin d → Equiv.Perm (Fin n))
    (h : ∀ j, Function.Involutive (p j)) : GeneralTaggedGraph (Fin d ⊕ Fin d) (Fin n) (Fin d × Fin n) where
  toPairedGraph := matchingGraph p h
  label e := if p e.1 e.2 = e.2 then Sum.inr e.1 else Sum.inl e.1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.matchingFormExpected {d v e : ℕ}
    (F : GeneralTaggedGraph (Fin d ⊕ Fin d) (Fin v) (Fin e)) (near : Bool) (n : ℕ) : ℝ := by
  classical
  let Ω := (Finset.univ : Finset (Fin d → Equiv.Perm (Fin n))).filter fun p =>
    (∀ j, Function.Involutive (p j)) ∧
      if near then (∀ j, ∃! x, p j x = x) else (∀ j x, p j x ≠ x)
  exact (∑ p ∈ Ω, if h : ∀ j, Function.Involutive (p j) then
    (Nat.card (GeneralInclusion F (matchTaggedGraph p h)) : ℝ) else 0) / Ω.card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def Friedman0405020LateReadback.generalFormMultiplicity {L : Type} {v e : ℕ}
    (F : GeneralTaggedGraph L (Fin v) (Fin e)) (label : L) : ℕ :=
  open Classical in (Finset.univ.filter fun a => F.label a = label).card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14CyclicExpansion : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∃ r' : ℕ, ∀ s : ℕ, 2 ≤ s →
    ∀ q : ℤ, ∃ P : Fin r → MvPolynomial (Fin s) ℝ,
      (∀ i : Fin r, (i.val : ℤ) < q → P i=0) ∧
      ∀ n k v e : ℕ, 0 < n → 0 < k → v ≤ n → e ≤ k → (k : ℝ) ≤ (n : ℝ)/c₁ →
        ∀ F : Form s v e, F.isForm → (Form.tagged F).toPairedGraph.order = q →
        0 < cycleFormExpected F n →
        |cycleFormExpected F n - (∑ i : Fin r, (MvPolynomial.eval (fun j => (formMultiplicity F j : ℝ))
          (P i))/(n : ℝ)^i.val)| ≤ C*(k : ℝ)^r'/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14MatchingExpansion (near : Bool) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∃ r' : ℕ, ∀ d : ℕ, 3 ≤ d →
    ∀ q : ℤ, ∃ P : Fin r → MvPolynomial (Fin d ⊕ Fin d) ℝ,
      (∀ i : Fin r, (i.val : ℤ) < q → P i=0) ∧
      ∀ n k v e : ℕ, 0 < n → 0 < k → v ≤ n → (k : ℝ) ≤ (n : ℝ)/c₁ →
        (if near then Odd n else Even n) →
        ∀ F : GeneralTaggedGraph (Fin d ⊕ Fin d) (Fin v) (Fin e), F.toPairedGraph.order = q →
        Nat.card (Quotient F.toPairedGraph.edgePairSetoid) ≤ k →
        0 < matchingFormExpected F near n →
        |matchingFormExpected F near n - (∑ i : Fin r,
          (MvPolynomial.eval (fun j => (generalFormMultiplicity F j : ℝ)) (P i))/(n : ℝ)^i.val)|
          ≤ C*(k : ℝ)^r'/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14PerfectMatchingExpansion : Prop := section14MatchingExpansion false
open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14NearMatchingExpansion : Prop := section14MatchingExpansion true

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14CyclicWordSum : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ (P : MvPolynomial (ExpansionVariable s) ℝ) (a b : Letter s),
    ∃ Q : ℝ[X], ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      |letterWeightSum P a b k - ((2*s : ℝ)-1)^k*Q.eval (k : ℝ)| ≤ C*(k : ℝ)^C

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.section14MatchingWordSum : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (P : MvPolynomial (ExpansionVariable d) ℝ) (a b : Fin d),
    ∃ Q : ℝ[X], ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      |matchingWordSum P a b k - ((d : ℝ)-1)^k*Q.eval (k : ℝ)| ≤ C*(k : ℝ)^C

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedNearSymbolSet (d : ℕ) : Set (Fin d ⊕ Fin d) :=
  Set.range (Sum.inl : Fin d → Fin d ⊕ Fin d) ∩ Set.range (Sum.inr : Fin d → Fin d ⊕ Fin d)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.printedNearSymbolSet_empty (d : ℕ) : printedNearSymbolSet d = ∅ := by
  ext a
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
    cases hy
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refuteLiteralNearLabelSupply (d : ℕ) (hd : 0 < d) :
    ¬ Nonempty (Fin d → (↑(printedNearSymbolSet d) : Type)) := by
  rintro ⟨labels⟩
  obtain ⟨z,h⟩ := labels ⟨0,hd⟩
  exact (Set.eq_empty_iff_forall_notMem.mp (printedNearSymbolSet_empty d) z) h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
def Friedman0405020LateReadback.printedCyclicProofEstimate : Prop :=
  ∀ n k r : ℕ, 0 < k → k ≤ n → 0 < r →
    Real.exp ((r : ℝ)*k/((n : ℝ)-k))*(k : ℝ)^(2*r) ≤ Real.exp (r : ℝ)*(k : ℝ)^(2*r)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
theorem Friedman0405020LateReadback.refutePrintedCyclicProofEstimate : ¬ printedCyclicProofEstimate := by
  intro h
  have h' := h 3 2 1 (by decide) (by decide) (by decide)
  norm_num at h'





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.printedSublemma112 : Prop :=
  ∀ (s : ℕ) (g : ℝ[X]) (a b : ℤ),
    (g = 0 ∨ g.natDegree < s) → a ≤ b →
    (∀ j : ℤ, a ≤ j → j ≤ b → |g.eval (j : ℝ)| ≤ 1) →
    ∀ i : ℤ, (a : ℝ)-((b : ℝ)-a)/((s : ℝ)-1) ≤ (i : ℝ) → i ≤ a →
      |g.eval (i : ℝ)| ≤ (2 : ℝ)^s-1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sublemma112_one (g : ℝ[X]) (a : ℤ) (h : g.natDegree < 1)
    (ha : |g.eval (a : ℝ)| ≤ 1) (i : ℤ) : |g.eval (i : ℝ)| ≤ 1 := by
  have hh : g.natDegree = 0 := by omega
  have hC := Polynomial.degree_le_zero_iff.mp (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hh)
  rw [hC, Polynomial.eval_C] at ha ⊢
  exact ha

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.provePrintedSublemma112 : printedSublemma112 := by
  intro s g a b hd hab h i hil hiu
  rcases hd with rfl | hd
  · simp only [eval_zero, abs_zero, sub_nonneg]
    exact one_le_pow₀ (by norm_num) (n:=s)
  by_cases hs : s ≤ 1
  · have he : s = 1 := by omega
    subst s
    convert sublemma112_one g a hd (h a le_rfl hab) i using 1
    norm_num
  · have hs₂ : 1 < s := by omega
    let δ : ℤ := a-i
    let g' := g.comp (C (i : ℝ) + C (δ : ℝ)*X)
    let u (j : ℕ) := ((-1 : ℤ)^(s-j) * s.choose j) • g'.eval (j : ℝ)
    have hδ : 0 ≤ δ := sub_nonneg.mpr hiu
    have hsR : 0 < (s : ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hs₂)
    have hprod : ((δ : ℤ) : ℝ)*((s : ℝ)-1) ≤ (b : ℝ)-a := by
      push_cast [δ]
      exact (le_div_iff₀ hsR).mp (by linarith)
    have hdegAff : (C (i : ℝ) + C (δ : ℝ)*X).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le (by simp)
      exact (natDegree_mul_le.trans (by simp)).trans le_rfl
    have hdeg : g'.natDegree < s := by
      apply lt_of_le_of_lt natDegree_comp_le
      exact (Nat.mul_le_mul_left _ hdegAff).trans_lt (by simpa using hd)
    have hu : ∑ j ∈ Finset.range (s+1), u j = 0 := by
      have hfin := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (0 : ℝ)
      rw [fwdDiff_iter_eq_sum_shift] at hfin
      simpa [u] using hfin
    have h0 : u 0 + (∑ j ∈ (Finset.range (s+1)).erase 0, u j) = 0 := by
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega))]
      exact hu
    have hg0 : |u 0| = |g.eval (i : ℝ)| := by
      simp [u,g',zsmul_eq_mul,abs_mul]
    have hU (j : ℕ) (hj : j ∈ (Finset.range (s+1)).erase 0) : |u j| ≤ (s.choose j : ℝ) := by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ s := by omega
      let v : ℤ := i + (j : ℤ)*δ
      have haj : a ≤ v := by
        have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj1
        have hp := mul_le_mul_of_nonneg_right hjZ hδ
        change a ≤ i + (j : ℤ)*δ
        linarith
      have hbj : v ≤ b := by
        have hjR : (j : ℝ) ≤ s := by exact_mod_cast hj2
        have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
        have hp := mul_le_mul_of_nonneg_right hjR hδR
        have hq : (i : ℝ) + (j : ℝ)*δ ≤ b := by
          have he : (δ : ℝ) = (a : ℝ)-i := by simp [δ]
          nlinarith
        exact_mod_cast hq
      have hv : g'.eval (j : ℝ) = g.eval (v : ℝ) := by simp [g',v,mul_comm]
      simp only [u,hv,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
        Int.cast_natCast,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg (s.choose j) : (0 : ℝ) ≤ s.choose j)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h v haj hbj)
    have hsum : ∑ j ∈ (Finset.range (s+1)).erase 0, (s.choose j : ℝ) = (2 : ℝ)^s-1 := by
      have hall : (∑ j ∈ Finset.range (s+1), (s.choose j : ℝ)) = (2 : ℝ)^s := by
        exact_mod_cast Nat.sum_range_choose s
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (show 0 < s+1 by omega)),
        Nat.choose_zero_right,Nat.cast_one] at hall
      linarith
    calc
      |g.eval (i : ℝ)| = |u 0| := hg0.symm
      _ = |∑ j ∈ (Finset.range (s+1)).erase 0, u j| := by
        rw [show u 0 = -(∑ j ∈ (Finset.range (s+1)).erase 0, u j) by linarith, abs_neg]
      _ ≤ ∑ j ∈ (Finset.range (s+1)).erase 0, |u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range (s+1)).erase 0, (s.choose j : ℝ) := Finset.sum_le_sum hU
      _ = _ := hsum






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.loopOpposite (e : Fin 4) : Fin 4 := if e.val % 2 = 0 then e+1 else e-1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.loopOppositeInvolution : Function.Involutive loopOpposite := by
  intro e
  fin_cases e <;> decide

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.fourRegularTangle : PairedGraph (Fin 1) (Fin 4) :=
  ⟨fun _ => 0,loopOpposite,loopOppositeInvolution⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.fourRegularHost (n : ℕ) : PairedGraph (Fin (n+2)) (Fin 4) :=
  ⟨fun _ => 0,loopOpposite,loopOppositeInvolution⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fourRegularTangleConnected : fourRegularTangle.connected := by
  refine ⟨0,fun v => ?_⟩
  fin_cases v
  exact Relation.ReflTransGen.refl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.singletonDegrees (v : Fin 1) : Nat.card {e : Fin 4 // fourRegularTangle.source e = v} = 4 := by
  have allOut (e : Fin 4) : fourRegularTangle.source e = v := Subsingleton.elim _ _
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv allOut)).trans (Nat.card_fin 4)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fourRegularTangleCompletion : isTreeCompletion 4 fourRegularTangle fourRegularTangle := by
  refine ⟨fourRegularTangleConnected,fun v => ⟨inferInstance,singletonDegrees v⟩,
    Function.Embedding.refl _,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl,?_⟩
  intro v es h
  cases es with
  | nil => exact h.1 rfl
  | cons a tail => exact a.property.1 ⟨a.val,rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.singletonAdjacency : GraphL2 (Fin 1) →L[ℝ] GraphL2 (Fin 1) :=
  (4 : ℝ) • ContinuousLinearMap.id ℝ (GraphL2 (Fin 1))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.singletonAdjacencyCorrect : adjacencyOperator fourRegularTangle singletonAdjacency := by
  classical
  intro f v
  fin_cases v
  change 4 * f 0 = ∑' _ : {e : Fin 4 // fourRegularTangle.source e = 0}, f 0
  rw [tsum_fintype,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    singletonDegrees 0]
  norm_num

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
set_option maxHeartbeats 1200000 in
theorem Friedman0405020LateReadback.singletonAdjacencyNormLower : 4 ≤ ‖singletonAdjacency‖ := by
  let f : GraphL2 (Fin 1) := lp.single 2 0 (1 : ℝ)
  have hf : ‖f‖ = 1 := by
    have hN := lp.norm_single (E := fun _ : Fin 1 => ℝ) (p := (2 : ℝ≥0∞))
      (by norm_num) (0 : Fin 1) (1 : ℝ)
    simpa only [f,norm_one] using hN
  have h := singletonAdjacency.le_opNorm f
  have hA : singletonAdjacency f = (4 : ℝ) • f := by rfl
  rw [hA,norm_smul,hf,mul_one,mul_one,Real.norm_eq_abs,abs_of_pos (by norm_num)] at h
  exact h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.hostAdjacencyAtZero (n : ℕ) : adjacency (fourRegularHost n) =
    Matrix.diagonal (fun i : Fin (n+2) => if i=0 then (4 : ℝ) else 0) := by
  classical
  ext v w
  by_cases hv : v=0
  · subst v
    by_cases hw : w=0
    · subst w
      simp [adjacency,outgoing,fourRegularHost,PairedGraph.target]
    · simp [adjacency,outgoing,fourRegularHost,PairedGraph.target,Ne.symm hw]
  · simp [adjacency,outgoing,fourRegularHost,PairedGraph.target,Matrix.diagonal_apply,hv,Ne.symm hv]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.hostSecondNonpositive (n : ℕ) : sortedSpectrum (fourRegularHost n) 1 ≤ 0 := by
  classical
  let G := fourRegularHost n
  let A := adjacency G
  let hA := adjacencyHermitian G
  let fidx (i : Fin (n+2)) := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin (n+2))))
    (β := Fin (n+2)) (by simp) (Fin.cast (Fintype.card_fin (n+2)).symm i)
  let B := hA.eigenvectorBasis
  have hFirst : sortedSpectrum G 1 ≤ sortedSpectrum G 0 := by
    apply hA.eigenvalues₀_antitone
    exact (by decide : (0 : ℕ) ≤ 1)
  by_contra! hSecond
  have hpos0 : 0 < sortedSpectrum G 0 := hSecond.trans_le hFirst
  have hv (i : Fin (n+2)) : A *ᵥ ⇑(B (fidx i)) = sortedSpectrum G i • ⇑(B (fidx i)) := by
    simpa [A,B,hA,fidx,sortedSpectrum,Matrix.IsHermitian.eigenvalues] using
      (adjacencyHermitian G).mulVec_eigenvectorBasis (fidx i)
  have hNonzero (i : Fin (n+2)) (hPos : 0 < sortedSpectrum G i) (j : Fin (n+2)) (hj : j ≠ 0) :
      B (fidx i) j = 0 := by
    have hr := congrFun (hv i) j
    change ((adjacency (fourRegularHost n)) *ᵥ ⇑(B (fidx i))) j = _ at hr
    simp only [hostAdjacencyAtZero,Matrix.mulVec_diagonal,ite_eq_right hj,zero_mul,Pi.smul_apply,
      smul_eq_mul] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left hPos.ne'
  have hv0 : B (fidx 0) 0 ≠ 0 := by
    intro hz
    have he : B (fidx 0) = 0 := by
      ext j
      by_cases hj : j = 0
      · simpa [hj] using hz
      · exact hNonzero 0 hpos0 j hj
    have hh := B.orthonormal.norm_eq_one (fidx 0)
    simp [he] at hh
  have he : (B (fidx 0) 0) • B (fidx 1) = (B (fidx 1) 0) • B (fidx 0) := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp only [PiLp.smul_apply,smul_eq_mul]
      ring
    · simp only [PiLp.smul_apply,smul_eq_mul,hNonzero 0 hpos0 j hj,hNonzero 1 hSecond j hj,mul_zero]
  have hRepr := congrArg (fun w => B.repr w (fidx 1)) he
  have hidx : fidx 0 ≠ fidx 1 := by
    intro h
    have hFin := (Fintype.equivOfCardEq _).injective h
    have hh := congrArg Fin.val (Fin.cast_injective _ hFin)
    simp at hh
  have hvZero : B (fidx 0) 0 = 0 := by
    simpa [OrthonormalBasis.repr_self,hidx] using hRepr
  exact hv0 hvZero

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.refuteLiteralTheorem42 : ¬ printedTheorem42 := by
  intro h
  obtain ⟨N,hN⟩ := h 4 1 4 fourRegularTangle (by decide) fourRegularTangleConnected
    (by intro x; have hx : x = 0 := Subsingleton.elim _ _; subst x; simp [outgoing,fourRegularTangle])
    (Fin 1) (Fin 4) fourRegularTangle singletonAdjacency
    fourRegularTangleCompletion singletonAdjacencyCorrect 1 zero_lt_one
  have hin : fourRegularTangle.includes (fourRegularHost N) :=
    ⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl⟩
  have hB := hN N 4 (by omega) (fourRegularHost N) hin
  linarith [hostSecondNonpositive N,singletonAdjacencyNormLower]






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.neighbors {n : ℕ} {E : Type} (G : PairedGraph (Fin n) E)
    (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ A, G.adjacent u v

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.spreader {n : ℕ} {E : Type} (G : PairedGraph (Fin n) E) (γ : ℝ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ n/2 → (1+γ)*(A.card : ℝ) ≤ (neighbors G A).card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.spreaderEigenBound {n : ℕ} {E : Type} [Fintype E]
    (G : PairedGraph (Fin n) E) (d : ℕ) (γ : ℝ) : Prop :=
  ∀ i : Fin n, 0 < i.val → (sortedSpectrum G i)^2 ≤ (d : ℝ)^2-γ^2/(4+2*γ^2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.printedTheorem122 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)) (γ : ℝ),
    regular G d → spreader G γ → spreaderEigenBound G d γ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.theorem122Positive : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)) (γ : ℝ),
    0 < γ → regular G d → spreader G γ → spreaderEigenBound G d γ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.loopOnly : PairedGraph (Fin 2) (Fin 8) where
  source e := if e.val < 4 then 0 else 1
  opposite e := if e.val % 2 = 0 then e+1 else e-1
  opposite_involutive := by intro e; fin_cases e <;> decide

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sameLoopTarget (e : Fin 8) : loopOnly.target e = loopOnly.source e := by
  fin_cases e <;> decide

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.loopOutZero : outgoing loopOnly 0 = {0,1,2,3} := by
  classical
  ext e
  fin_cases e <;> norm_num [outgoing,loopOnly,Finset.mem_insert,Finset.mem_singleton]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.loopOutOne : outgoing loopOnly 1 = {4,5,6,7} := by
  classical
  ext e
  fin_cases e <;> norm_num [outgoing,loopOnly,Finset.mem_insert,Finset.mem_singleton]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.loopOnlyDegree : regular loopOnly 4 := by
  intro v
  fin_cases v
  · change (outgoing loopOnly 0).card = 4
    rw [loopOutZero]
    decide
  · change (outgoing loopOnly 1).card = 4
    rw [loopOutOne]
    decide

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.loopOnlyAdjacency : adjacency loopOnly = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 4 := by
  classical
  ext v w
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  unfold adjacency
  by_cases h : v = w
  · subst w
    have he : @Finset.filter _ (fun e => loopOnly.target e = v) (Classical.decPred _) (outgoing loopOnly v) =
        outgoing loopOnly v := by
      ext e
      simp only [Finset.mem_filter,sameLoopTarget]
      refine ⟨And.left,fun he => ⟨he,?_⟩⟩
      simpa only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and] using he
    simp [he, loopOnlyDegree v]
  · have he : @Finset.filter _ (fun e => loopOnly.target e = w) (Classical.decPred _) (outgoing loopOnly v) = ∅ := by
      ext e
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false,sameLoopTarget]
      rintro ⟨he,htarget⟩
      have hs : loopOnly.source e = v := by
        simpa only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and] using he
      exact h (hs.symm.trans htarget)
    simp [he,h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.refuteLiteralTheorem122 : ¬ printedTheorem122 := by
  intro h
  have hg : spreader loopOnly (-1) := by
    intro A _
    simp
  have hx := h 4 2 8 loopOnly (-1) loopOnlyDegree hg 1 (by decide)
  let j := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin 2))) (β := Fin 2)
    (by simp) (Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2))
  have hm : sortedSpectrum loopOnly 1 ∈ spectrum ℝ (adjacency loopOnly) := by
    simpa [sortedSpectrum, j, Matrix.IsHermitian.eigenvalues] using
      (adjacencyHermitian loopOnly).eigenvalues_mem_spectrum_real j
  rw [loopOnlyAdjacency, spectrum.scalar_eq] at hm
  have hs : sortedSpectrum loopOnly 1 = (4 : ℝ) := Set.mem_singleton_iff.mp hm
  rw [hs] at hx
  norm_num at hx

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.permutationSpreaderFailure (cyclic : Bool) (s n : ℕ) (γ : ℝ) : ℝ := by
  classical
  let Ω := (Finset.univ : Finset (Fin s → Equiv.Perm (Fin n))).filter fun p =>
    cyclic = true → ∀ j, isFullCycle (p j)
  exact ((Ω.filter fun p => ¬ spreader (permutationGraph p) γ).card : ℝ)/Ω.card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.matchingSpreaderFailure (near : Bool) (d n : ℕ) (γ : ℝ) : ℝ := by
  classical
  let Ω := (Finset.univ : Finset (Fin d → Equiv.Perm (Fin n))).filter fun p =>
    (∀ j, Function.Involutive (p j)) ∧
    if near then (∀ j, ∃! a, p j a = a) else (∀ j a, p j a ≠ a)
  exact ((Ω.filter fun p => ∃ h : ∀ j, Function.Involutive (p j),
    ¬ spreader (matchingGraph p h) γ).card : ℝ)/Ω.card

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.theorem123 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ s : ℕ, 2 ≤ s →
    ∀ τ : ℤ, IsLeast (supercriticalOrders .permutations (2*s)) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      permutationSpreaderFailure false s n γ ≤ C*(n : ℝ)^(-τ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.theorem124 : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∀ s : ℕ, 2 ≤ s →
    ∀ τ : ℤ, IsLeast (supercriticalOrders .cyclicPermutations (2*s)) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      permutationSpreaderFailure true s n γ ≤ C*(n : ℝ)^(-τ)) ∧
  (∀ (ε : ℝ), 0 < ε → ∀ d : ℕ, 3 ≤ d → ∀ near : Bool,
    ∀ τ : ℤ, IsLeast (supercriticalOrders (if near then .nearMatchings else .matchings) d) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      (if near then Odd n else Even n) → matchingSpreaderFailure near d n γ ≤ C*(n : ℝ)^(-τ))






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.triangularCoefficients {A : Type} (rank : A → ℕ) (C : A → A → ℝ) : A → ℝ := by
  classical
  exact (measure rank).wf.fix (fun a prev => (1-(∑' b, if h : rank b < rank a then
    C b a * prev b h else 0))/C a a)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.weightedMobiusExistence {A : Type} (rank : A → ℕ) (C : A → A → ℝ)
    (hdiag : ∀ a, C a a ≠ 0) (htri : ∀ a b, C b a ≠ 0 → b = a ∨ rank b < rank a)
    (hfin : ∀ a, (Function.support (fun b => C b a)).Finite) :
    ∃ f : A → ℝ, ∀ a, (∑' b, C b a * f b) = 1 := by
  classical
  let f := triangularCoefficients rank C
  refine ⟨f,fun a => ?_⟩
  let g (b : A) : ℝ := if rank b < rank a then C b a * f b else 0
  let q (b : A) : ℝ := if b = a then C a a * f a else 0
  have hRec : f a = (1-(∑' b, g b))/C a a := by
    unfold f triangularCoefficients
    rw [WellFounded.fix_eq]
    simp only [g,f,triangularCoefficients,dite_eq_ite]
  have he (b : A) : C b a * f b = g b+q b := by
    by_cases hb : b = a
    · subst b
      simp [g,q]
    · by_cases hr : rank b < rank a
      · simp [g,q,hb,hr]
      · have hc : C b a = 0 := by
          by_contra hn
          exact (htri a b hn).elim hb hr
        simp [g,q,hb,hr,hc]
  have hg : Summable g := summable_of_hasFiniteSupport ((hfin a).subset (by
    intro b hb
    change g b ≠ 0 at hb
    change C b a ≠ 0
    intro hz
    exact hb (by simp [g,hz])))
  have hq : Summable q := summable_of_hasFiniteSupport ((Set.finite_singleton a).subset (by
    intro b hb
    change q b ≠ 0 at hb
    change b = a
    by_contra hh
    exact hb (by simp [q,hh])))
  have hqsum : (∑' b, q b) = C a a*f a := tsum_ite_eq a (fun _ => C a a*f a)
  simp_rw [he]
  rw [hg.tsum_add hq,hqsum,hRec]
  field_simp [hdiag]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
instance Friedman0405020LateReadback.finiteLabelInclusions {s : ℕ} {V E W F : Type}
    [Finite V] [Finite E] [Finite W] [Finite F]
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} : Finite (LabelInclusion G H) := by
  apply Finite.of_injective (fun f : LabelInclusion G H => ((f.vertices : V → W),(f.arcs : E → F)))
  rintro ⟨v,e,_,_,_⟩ ⟨v',e',_,_,_⟩ h
  have hv : v = v' := Function.Embedding.ext fun x => congrFun (congrArg Prod.fst h) x
  have he : e = e' := Function.Embedding.ext fun x => congrFun (congrArg Prod.snd h) x
  subst v'
  subst e'
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
instance Friedman0405020LateReadback.finiteTaggedGraph (s v e : ℕ) : Finite (TaggedGraph s (Fin v) (Fin e)) := by
  apply Finite.of_injective (fun G : TaggedGraph s (Fin v) (Fin e) => (G.source,G.opposite,G.tag))
  rintro ⟨⟨vs,ve,_⟩,vl,_⟩ ⟨⟨ws,we,_⟩,wl,_⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun u => u.2.1) h
  have h₃ := congrArg (fun u => u.2.2) h
  simp only at h₁ h₂ h₃
  subst ws
  subst we
  subst wl
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.finiteBoundedTangles (s v e : ℕ) :
    Set.Finite {G : Tangle s | G.1 ≤ v ∧ G.2.1 ≤ e} := by
  let A := {G : Tangle s // G.1 ≤ v ∧ G.2.1 ≤ e}
  let encode (G : A) : Σ u : Fin (v+1), Σ f : Fin (e+1),
      TaggedGraph s (Fin u.val) (Fin f.val) :=
    ⟨⟨G.val.1,Nat.lt_succ_of_le G.property.1⟩,
      ⟨⟨G.val.2.1,Nat.lt_succ_of_le G.property.2⟩,G.val.2.2⟩⟩
  have hencode : Function.Injective encode := by
    rintro ⟨⟨v₁,e₁,G⟩,h₁⟩ ⟨⟨v₂,e₂,H⟩,h₂⟩ hh
    have hv : v₁ = v₂ := congrArg (fun s => s.1.val) hh
    have he : e₁ = e₂ := congrArg (fun s => s.2.1.val) hh
    subst v₂
    subst e₂
    have HG : G = H := by simpa [encode] using hh
    subst H
    rfl
  have : Finite A := Finite.of_injective encode hencode
  exact Set.toFinite _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.inclusionSelf {s : ℕ} (G : Tangle s) : LabelInclusion G.2.2 G.2.2 :=
  ⟨Function.Embedding.refl _,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countPos {s : ℕ} (G : Tangle s) : 0 < inclusionCount G.2.2 G.2.2 :=
  Nat.card_pos_iff.2 ⟨⟨inclusionSelf G⟩,inferInstance⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.inclusionSizes {s : ℕ} {G H : Tangle s} (f : LabelInclusion G.2.2 H.2.2) :
    G.1 ≤ H.1 ∧ G.2.1 ≤ H.2.1 := by
  constructor
  · simpa using Fintype.card_le_of_injective _ f.vertices.injective
  · simpa using Fintype.card_le_of_injective _ f.arcs.injective

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sameSizeIso {s : ℕ} {G H : Tangle s} (f : LabelInclusion G.2.2 H.2.2)
    (hv : G.1 = H.1) (he : G.2.1 = H.2.1) : labelIso G H := by
  refine ⟨f,?_,?_⟩
  · by_contra hh
    have hlt := Fintype.card_lt_of_injective_not_surjective _ f.vertices.injective hh
    simp [hv] at hlt
  · by_contra hh
    have hlt := Fintype.card_lt_of_injective_not_surjective _ f.arcs.injective hh
    simp [he] at hlt

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveProposition95 : proposition95 := by
  classical
  intro s Θ R _ _ hR
  let rank (G : Tangle s) := G.1+G.2.1
  let C (G H : Tangle s) : ℝ := if H ∈ R then
    if G ∈ R then (inclusionCount G.2.2 H.2.2 : ℝ) else 0
    else if G = H then 1 else 0
  have hc (H : Tangle s) : C H H ≠ 0 := by
    by_cases hh : H ∈ R
    · simp only [C,ite_eq_left hh,ne_eq,Nat.cast_eq_zero]
      exact (countPos H).ne'
    · simp [C,hh]
  have hTri (H G : Tangle s) (hn : C G H ≠ 0) : G = H ∨ rank G < rank H := by
    by_cases hH : H ∈ R
    · have hG : G ∈ R := by by_contra h; simp [C,hH,h] at hn
      have hc' : 0 < inclusionCount G.2.2 H.2.2 := by
        simp only [C,ite_eq_left hH,ite_eq_left hG,ne_eq,Nat.cast_eq_zero] at hn
        exact Nat.pos_of_ne_zero hn
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp hc').1
      obtain ⟨hv,he⟩ := inclusionSizes i
      by_cases hr : rank G < rank H
      · exact Or.inr hr
      · have hSame := sameSizeIso i (by dsimp [rank] at hr; omega) (by dsimp [rank] at hr; omega)
        obtain ⟨T,hT,hUniq⟩ := hR.2 G (hR.1 G hG)
        have hId : labelIso G G := ⟨inclusionSelf G,fun v => ⟨v,rfl⟩,fun e => ⟨e,rfl⟩⟩
        exact Or.inl ((hUniq G ⟨hG,hId⟩).trans (hUniq H ⟨hH,hSame⟩).symm)
    · left
      by_contra h
      simp [C,hH,h] at hn
  have hf (H : Tangle s) : (Function.support (fun G => C G H)).Finite := by
    by_cases hH : H ∈ R
    · apply (finiteBoundedTangles s H.1 H.2.1).subset
      intro G hg
      change C G H ≠ 0 at hg
      have hG : G ∈ R := by by_contra h; simp [C,hH,h] at hg
      simp only [C,ite_eq_left hH,ite_eq_left hG,ne_eq,Nat.cast_eq_zero] at hg
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hg)).1
      exact inclusionSizes i
    · apply (Set.finite_singleton H).subset
      intro G hg
      change C G H ≠ 0 at hg
      by_contra hn
      simp [C,hH,show G ≠ H from hn] at hg
  obtain ⟨μ,hμ⟩ := weightedMobiusExistence rank C hc hTri hf
  refine ⟨μ,fun H hH => ?_⟩
  convert hμ H using 1
  apply tsum_congr
  intro G
  by_cases hG : G ∈ R <;> simp [C,hH,hG]




open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.entropyIncrement (a b h : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    Real.negMulLog (b+h) - Real.negMulLog b ≤ Real.negMulLog (a+h) - Real.negMulLog a := by
  by_cases hzero : b+h-a = 0
  · have he : b = a := by linarith
    rw [he]
  · have hden : 0 < b+h-a := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    let t := h/(b+h-a)
    have ht : 0 ≤ t := div_nonneg hh hden.le
    have htb : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hL : 0 ≤ b+h := by linarith
    have hA : a ∈ Set.Ici (0 : ℝ) := ha
    have hB : b+h ∈ Set.Ici (0 : ℝ) := hL
    have hc := Real.concaveOn_negMulLog.2 hA hB (sub_nonneg.mpr htb) ht (show 1-t+t=1 by ring)
    have hd := Real.concaveOn_negMulLog.2 hA hB ht (sub_nonneg.mpr htb) (show t+(1-t)=1 by ring)
    have he : (1-t)*a+t*(b+h) = a+h := by
      dsimp [t]
      field_simp
      ring
    have hf : t*a+(1-t)*(b+h) = b := by
      dsimp [t]
      field_simp
      ring
    simp only [smul_eq_mul,he] at hc
    simp only [smul_eq_mul,hf] at hd
    linarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.globalEntropyModulus : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    |Real.negMulLog x-Real.negMulLog y| ≤
      max (Real.negMulLog |x-y|) (Real.negMulLog (1-|x-y|))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveGlobalEntropyModulus : globalEntropyModulus := by
  intro x y hx hy
  suffices helper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      |Real.negMulLog x-Real.negMulLog y| ≤
        max (Real.negMulLog |x-y|) (Real.negMulLog (1-|x-y|)) by
    by_cases h : x ≤ y
    · exact helper x y hx.1 h hy.2
    · rw [abs_sub_comm (Real.negMulLog x),abs_sub_comm x]
      exact helper y x hy.1 (le_of_not_ge h) hx.2
  intro a b ha hab hb
  let δ := b-a
  have hd : 0 ≤ δ := sub_nonneg.mpr hab
  have hδ : a+δ = b := by dsimp [δ]; ring
  have hneg : |a-b| = δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    dsimp [δ]
    ring
  have hu := entropyIncrement 0 a δ le_rfl ha hd
  have hl := entropyIncrement a (1-δ) δ ha (by dsimp [δ]; linarith) hd
  rw [zero_add,hδ,Real.negMulLog_zero] at hu
  rw [sub_add_cancel,hδ,Real.negMulLog_one] at hl
  rw [hneg,abs_le]
  constructor
  · have hm := le_max_left (Real.negMulLog δ) (Real.negMulLog (1-δ))
    linarith
  · have hm := le_max_right (Real.negMulLog δ) (Real.negMulLog (1-δ))
    linarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.equation62 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → |x-y| ≤ ε →
    |Real.negMulLog x-Real.negMulLog y| ≤ Real.negMulLog |x-y|

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation62 : equation62 := by
  refine ⟨Real.exp (-1),Real.exp_pos _,fun x y hx hy hxy => ?_⟩
  let δ := |x-y|
  have hG := proveGlobalEntropyModulus x y hx hy
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδε : δ ≤ Real.exp (-1) := hxy
  have hδ1 : δ ≤ 1 := hδε.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hLower : δ ≤ Real.negMulLog δ := by
    rcases eq_or_lt_of_le hδ0 with he | hpos
    · rw [← he,Real.negMulLog_zero]
    · have hh : Real.log δ ≤ -1 :=
        (Real.log_le_log hpos hδε).trans_eq (Real.log_exp (-1))
      rw [Real.negMulLog_eq_neg]
      nlinarith
  have hTop := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hδ1)
  have hBound : Real.negMulLog (1-δ) ≤ Real.negMulLog δ := by linarith
  exact hG.trans (max_le le_rfl hBound)





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.selectiveWitness37 {s n k : ℕ}
    (p : Fin s → Equiv.Perm (Fin n)) (S : ℕ) (Θ : TangleSet s)
    (X : EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k) : Prop :=
  let G := taggedPermutationGraph p
  X.isWalk G.toPairedGraph ∧ X.isClosed ∧ X.isIrreducible G.toPairedGraph ∧ X.selective G S Θ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.wordItinerary37 {s n k : ℕ}
    (X : EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k) : WalkPair s n k :=
  (fun i => ((X.2 i).1.1, (X.2 i).2), X.1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.readRealization37 {s n k : ℕ} (x : WalkPair s n k) :
    wordItinerary37 (abstractWalkRealization x.1 x.2) = x := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reconstructRealization37 {s n k : ℕ}
    (p : Fin s → Equiv.Perm (Fin n)) (S : ℕ) (Θ : TangleSet s)
    (X : EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k)
    (h : selectiveWitness37 p S Θ X) :
    abstractWalkRealization (wordItinerary37 X).1 (wordItinerary37 X).2 = X := by
  refine Prod.ext rfl ?_
  funext i
  have hWalk := h.1 i
  have hLoc : Friedman0405020WalkReadback.source (wordItinerary37 X).1
      (wordItinerary37 X).2 i = (X.2 i).1.2 := by
    cases hb : (X.2 i).2
    · simpa [Friedman0405020WalkReadback.source, taggedPermutationGraph,
        permutationGraph, wordItinerary37, hb] using hWalk.1
    · simpa [Friedman0405020WalkReadback.source, taggedPermutationGraph,
        permutationGraph, PairedGraph.target, wordItinerary37, hb] using hWalk.2
  exact Prod.ext (Prod.ext rfl hLoc) rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.selectiveCount37 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (S : ℕ) (Θ : TangleSet s) :
    selectiveTrace (k := k) (taggedPermutationGraph p) S Θ =
      (by classical exact ((Finset.univ : Finset (WalkPair s n k)).filter (fun x =>
        selectiveWitness37 p S Θ (abstractWalkRealization x.1 x.2))).card) := by
  classical
  have hTrace : selectiveTrace (k := k) (taggedPermutationGraph p) S Θ =
      ((Finset.univ : Finset (EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k)).filter
        (selectiveWitness37 p S Θ)).card := by
    unfold selectiveTrace
    congr 1
    ext X
    simp only [selectiveWitness37, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hTrace, ← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun X => ⟨wordItinerary37 X.val,
        (reconstructRealization37 p S Θ X.val X.property).symm ▸ X.property⟩
      invFun := fun x => ⟨abstractWalkRealization x.val.1 x.val.2, x.property⟩
      left_inv := fun X => Subtype.ext (reconstructRealization37 p S Θ X.val X.property)
      right_inv := fun x => Subtype.ext (readRealization37 x.val) }

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.indicatorCard37 {ι : Type} [Fintype ι] (P : ι → Prop) :
    (by classical exact (∑ x : ι, if P x then (1 : ℝ) else 0)) =
      (by classical exact (((Finset.univ : Finset ι).filter P).card : ℝ)) := by
  classical
  rw [← Finset.sum_filter]
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.printedEquation37 : Prop :=
  ∀ (s n k S : ℕ) (Θ Θ' : TangleSet s),
    expectedByTangles true s n k S Θ Θ' =
      ∑ x : WalkPair s n k, expectedSingleWitness S Θ Θ' x.1 x.2

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation37 : printedEquation37 := by
  classical
  intro s n k S Θ Θ'
  have hWitness (x : WalkPair s n k) :
      expectedSingleWitness S Θ Θ' x.1 x.2 =
        (∑ p : Fin s → Equiv.Perm (Fin n),
          if selectiveWitness37 p S Θ' (abstractWalkRealization x.1 x.2) ∧
            hasTheta Θ (taggedPermutationGraph p) then (1 : ℝ) else 0) /
          Fintype.card (Fin s → Equiv.Perm (Fin n)) := by
    let P (p : Fin s → Equiv.Perm (Fin n)) :=
      selectiveWitness37 p S Θ' (abstractWalkRealization x.1 x.2) ∧
        hasTheta Θ (taggedPermutationGraph p)
    have he : expectedSingleWitness S Θ Θ' x.1 x.2 =
        (((Finset.univ.filter P).card : ℝ) / Fintype.card (Fin s → Equiv.Perm (Fin n))) := by
      unfold expectedSingleWitness uniformOf
      simp only [Finset.filter_true, Finset.card_univ, P, selectiveWitness37, and_assoc]
    rw [he]
    change ((Finset.univ.filter P).card : ℝ) / Fintype.card (Fin s → Equiv.Perm (Fin n)) =
      (∑ p, if P p then (1 : ℝ) else 0) / Fintype.card (Fin s → Equiv.Perm (Fin n))
    congr 1
    have hEq := (indicatorCard37 P).symm
    convert hEq using 1 <;> congr
    funext p
    by_cases hp : P p
    · simp only [ite_eq_left hp]
    · simp only [ite_eq_right hp]
  simp_rw [hWitness]
  unfold expectedByTangles
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [selectiveCount37 (k := k) p S Θ', ← indicatorCard37]
  by_cases hΘ : hasTheta Θ (taggedPermutationGraph p)
  · simp only [hΘ, ite_true, and_true]
  · simp [hΘ]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.LabelInclusion.compose38 {s : ℕ} {V E U D W F : Type}
    {G : TaggedGraph s V E} {H : TaggedGraph s U D} {K : TaggedGraph s W F}
    (f : LabelInclusion G H) (g : LabelInclusion H K) : LabelInclusion G K :=
  ⟨f.vertices.trans g.vertices, f.arcs.trans g.arcs,
    fun a => (congrArg g.vertices (f.source_comm a)).trans (g.source_comm _),
    fun a => (congrArg g.arcs (f.opposite_comm a)).trans (g.opposite_comm _),
    fun a => (f.label_comm a).trans (g.label_comm _)⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.inclusionExt38 {s : ℕ} {V E W F : Type}
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} {f g : LabelInclusion G H}
    (hv : ∀ v, f.vertices v = g.vertices v) (he : ∀ e, f.arcs e = g.arcs e) : f = g := by
  cases f
  cases g
  simp only [LabelInclusion.mk.injEq]
  exact ⟨Function.Embedding.ext hv, Function.Embedding.ext he⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.inclusionExists38 {s : ℕ} {V E W F : Type}
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} :
    G.includes H ↔ Nonempty (LabelInclusion G H) := by
  constructor
  · rintro ⟨v, e, _, he⟩
    exact ⟨⟨v, e, fun a => (he a).2.1, fun a => (he a).2.2.1, fun a => (he a).2.2.2⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.vertices, f.arcs, fun _ => Set.mem_univ _, fun a =>
      ⟨Set.mem_univ _, f.source_comm a, f.opposite_comm a, f.label_comm a⟩⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.tangleImages38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    (G : TaggedGraph s V E) :=
  Σ H : {H : Tangle s // H.2.2 ∈ Θ H.1 H.2.1}, LabelInclusion H.val.2.2 G

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.unionVertices38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    (G : TaggedGraph s V E) : Set V :=
  {v | ∃ f : tangleImages38 Θ G, v ∈ Set.range f.2.vertices}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.unionArcs38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    (G : TaggedGraph s V E) : Set E :=
  {a | ∃ f : tangleImages38 Θ G, a ∈ Set.range f.2.arcs}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable instance Friedman0405020LateReadback.unionVerticesFintype38 {s : ℕ} {V E : Type} [Fintype V]
    (Θ : TangleSet s) (G : TaggedGraph s V E) : Fintype (unionVertices38 Θ G) :=
  Fintype.ofFinite _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable instance Friedman0405020LateReadback.unionArcsFintype38 {s : ℕ} {V E : Type} [Fintype E]
    (Θ : TangleSet s) (G : TaggedGraph s V E) : Fintype (unionArcs38 Θ G) :=
  Fintype.ofFinite _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.unionGraph38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    (G : TaggedGraph s V E) : TaggedGraph s (unionVertices38 Θ G) (unionArcs38 Θ G) where
  source a := ⟨G.source a.val, by
    rcases a.property with ⟨f, b, hb⟩
    exact ⟨f, f.1.val.2.2.source b, (f.2.source_comm b).trans (congrArg G.source hb)⟩⟩
  opposite a := ⟨G.opposite a.val, by
    rcases a.property with ⟨f, b, hb⟩
    exact ⟨f, f.1.val.2.2.opposite b, (f.2.opposite_comm b).trans (congrArg G.opposite hb)⟩⟩
  opposite_involutive a := Subtype.ext (G.opposite_involutive a.val)
  tag a := G.tag a.val
  tag_opposite a := G.tag_opposite a.val

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.fromUnionGraph38 {s : ℕ} {V E : Type} (Θ : TangleSet s) (G : TaggedGraph s V E) :
    LabelInclusion (unionGraph38 Θ G) G :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩, ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.restrictInclusion38 {s : ℕ} {V E W F : Type} (Θ : TangleSet s)
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} (f : LabelInclusion H G)
    (hv : ∀ v, f.vertices v ∈ unionVertices38 Θ G) (he : ∀ a, f.arcs a ∈ unionArcs38 Θ G) :
    LabelInclusion H (unionGraph38 Θ G) :=
  ⟨⟨fun v => ⟨f.vertices v, hv v⟩, fun _ _ h => f.vertices.injective (congrArg Subtype.val h)⟩,
    ⟨fun a => ⟨f.arcs a, he a⟩, fun _ _ h => f.arcs.injective (congrArg Subtype.val h)⟩,
    fun a => Subtype.ext (f.source_comm a), fun a => Subtype.ext (f.opposite_comm a),
    f.label_comm⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.graphFinReindex38 {s : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : TaggedGraph s V E) : Tangle s :=
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  ⟨Fintype.card V, Fintype.card E,
    { source := fun a => v (G.source (e.symm a))
      opposite := fun a => e (G.opposite (e.symm a))
      opposite_involutive := fun a => by
        change e (G.opposite (e.symm (e (G.opposite (e.symm a))))) = a
        rw [e.symm_apply_apply, G.opposite_involutive (e.symm a), e.apply_symm_apply]
      tag := fun a => G.tag (e.symm a)
      tag_opposite := fun a => by simp [G.tag_opposite] }⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.labelReindex38 {s : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : TaggedGraph s V E) : LabelInclusion G (graphFinReindex38 G).2.2 :=
  ⟨(Fintype.equivFin V).toEmbedding, (Fintype.equivFin E).toEmbedding,
    fun a => by
      change Fintype.equivFin V (G.source a) =
        Fintype.equivFin V (G.source ((Fintype.equivFin E).symm (Fintype.equivFin E a)))
      rw [Equiv.symm_apply_apply],
    fun a => by
      change Fintype.equivFin E (G.opposite a) =
        Fintype.equivFin E (G.opposite ((Fintype.equivFin E).symm (Fintype.equivFin E a)))
      rw [Equiv.symm_apply_apply],
    fun a => by
      change G.tag a = G.tag ((Fintype.equivFin E).symm (Fintype.equivFin E a))
      rw [Equiv.symm_apply_apply]⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.invertLabelInclusion38 {s : ℕ} {V E W F : Type}
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} (f : LabelInclusion G H)
    (hv : Function.Surjective f.vertices) (he : Function.Surjective f.arcs) : LabelInclusion H G := by
  let v := Equiv.ofBijective f.vertices ⟨f.vertices.injective, hv⟩
  let e := Equiv.ofBijective f.arcs ⟨f.arcs.injective, he⟩
  have hv' (t : V) : v t = f.vertices t := rfl
  have he' (a : E) : e a = f.arcs a := rfl
  refine ⟨v.symm.toEmbedding, e.symm.toEmbedding, ?_, ?_, ?_⟩
  · intro a
    apply v.injective
    change v (v.symm (H.source a)) = v (G.source (e.symm a))
    rw [v.apply_symm_apply, hv', f.source_comm, ← he', e.apply_symm_apply]
  · intro a
    apply e.injective
    change e (e.symm (H.opposite a)) = e (G.opposite (e.symm a))
    rw [e.apply_symm_apply, he', f.opposite_comm, ← he', e.apply_symm_apply]
  · intro a
    change H.tag a = G.tag (e.symm a)
    rw [f.label_comm, ← he', e.apply_symm_apply]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.invertLabelEquations38 {s : ℕ} {V E W F : Type}
    {G : TaggedGraph s V E} {H : TaggedGraph s W F} (f : LabelInclusion G H)
    (hv : Function.Surjective f.vertices) (he : Function.Surjective f.arcs) :
    Function.LeftInverse (invertLabelInclusion38 f hv he).vertices f.vertices ∧
      Function.LeftInverse (invertLabelInclusion38 f hv he).arcs f.arcs ∧
      Function.RightInverse (invertLabelInclusion38 f hv he).vertices f.vertices ∧
      Function.RightInverse (invertLabelInclusion38 f hv he).arcs f.arcs :=
  ⟨(Equiv.ofBijective f.vertices ⟨f.vertices.injective, hv⟩).symm_apply_apply,
    (Equiv.ofBijective f.arcs ⟨f.arcs.injective, he⟩).symm_apply_apply,
    (Equiv.ofBijective f.vertices ⟨f.vertices.injective, hv⟩).apply_symm_apply,
    (Equiv.ofBijective f.arcs ⟨f.arcs.injective, he⟩).apply_symm_apply⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countInvariant38 {s : ℕ} {V E W F U D : Type}
    (I : TaggedGraph s U D) {G : TaggedGraph s V E} {H : TaggedGraph s W F}
    (f : LabelInclusion G H) (hv : Function.Surjective f.vertices) (he : Function.Surjective f.arcs) :
    inclusionCount I G = inclusionCount I H := by
  let b := invertLabelInclusion38 f hv he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := invertLabelEquations38 f hv he
  exact Nat.card_congr
    { toFun := fun i => i.compose38 f
      invFun := fun i => i.compose38 b
      left_inv := fun i => inclusionExt38 (fun v => h₁ (i.vertices v)) (fun a => h₂ (i.arcs a))
      right_inv := fun i => inclusionExt38 (fun v => h₃ (i.vertices v)) (fun a => h₄ (i.arcs a)) }

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.derivedRespectsImage38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    {G : TaggedGraph s V E} {H : Tangle s} (hH : derivedTangle Θ H) (f : LabelInclusion H.2.2 G) :
    (∀ v, f.vertices v ∈ unionVertices38 Θ G) ∧
      (∀ a, f.arcs a ∈ unionArcs38 Θ G) := by
  obtain ⟨_, n, _, J, incl, hΘ, hv, he⟩ := hH
  constructor
  · intro v
    obtain ⟨i, j, rfl⟩ := hv v
    exact ⟨⟨⟨J i, hΘ i⟩, (incl i).compose38 f⟩, j, rfl⟩
  · intro a
    obtain ⟨i, j, rfl⟩ := he a
    exact ⟨⟨⟨J i, hΘ i⟩, (incl i).compose38 f⟩, j, rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countUnion38 {s : ℕ} {V E : Type} (Θ : TangleSet s)
    {G : TaggedGraph s V E} {H : Tangle s} (hH : derivedTangle Θ H) :
    inclusionCount H.2.2 G = inclusionCount H.2.2 (unionGraph38 Θ G) := by
  refine Nat.card_congr
    { toFun := fun f => restrictInclusion38 Θ f (derivedRespectsImage38 Θ hH f).1
        (derivedRespectsImage38 Θ hH f).2
      invFun := fun f => f.compose38 (fromUnionGraph38 Θ G)
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    exact inclusionExt38 (fun _ => rfl) (fun _ => rfl)
  · intro f
    exact inclusionExt38 (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.unionTangleDerived38 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (hn : 0 < n) (Θ : TangleSet s) (hΘ : hasTheta Θ (taggedPermutationGraph p)) :
    derivedTangle Θ (graphFinReindex38 (unionGraph38 Θ (taggedPermutationGraph p))) := by
  classical
  let G := taggedPermutationGraph p
  let U := unionGraph38 Θ G
  let Q := graphFinReindex38 U
  let i := labelReindex38 U
  have hv : Function.Surjective i.vertices := (Fintype.equivFin _).surjective
  have he : Function.Surjective i.arcs := (Fintype.equivFin _).surjective
  have hPerm : permittedSubgraph Q :=
    ⟨n, p, hn, inclusionExists38.mpr ⟨(invertLabelInclusion38 i hv he).compose38 (fromUnionGraph38 Θ G)⟩⟩
  obtain ⟨J, hJ, hf⟩ := hΘ
  let init : tangleImages38 Θ G := ⟨⟨J, hJ⟩, Classical.choice (inclusionExists38.mp hf)⟩
  choose getV hGetV using (fun v : unionVertices38 Θ G => v.property)
  choose getE hGetE using (fun a : unionArcs38 Θ G => a.property)
  let W := Option (unionVertices38 Θ G ⊕ unionArcs38 Θ G)
  let w : W → tangleImages38 Θ G := fun t => t.elim init (Sum.elim getV getE)
  let r := (Fintype.equivFin W).symm
  let f₀ (z : W) : LabelInclusion (w z).1.val.2.2 Q.2.2 :=
    let v := w z
    (restrictInclusion38 Θ v.2 (fun x => ⟨v, x, rfl⟩) (fun x => ⟨v, x, rfl⟩)).compose38 i
  let H (j : Fin (Fintype.card W)) : Tangle s := (w (r j)).1.val
  let f (j : Fin (Fintype.card W)) : LabelInclusion (H j).2.2 Q.2.2 := f₀ (r j)
  refine ⟨hPerm, Fintype.card W, Fintype.card_pos_iff.mpr ⟨none⟩, H, f,
    fun j => (w (r j)).1.property, ?_, ?_⟩
  · intro t
    obtain ⟨v, rfl⟩ := hv t
    let j := r.symm (some (Sum.inl v))
    refine ⟨j, ?_⟩
    change ∃ k, (f₀ (r j)).vertices k = i.vertices v
    rw [show r j = some (Sum.inl v) from r.apply_symm_apply _]
    obtain ⟨a, ha⟩ := hGetV v
    refine ⟨a, ?_⟩
    apply congrArg i.vertices
    exact Subtype.ext ha
  · intro t
    obtain ⟨a, rfl⟩ := he t
    let j := r.symm (some (Sum.inr a))
    refine ⟨j, ?_⟩
    change ∃ k, (f₀ (r j)).arcs k = i.arcs a
    rw [show r j = some (Sum.inr a) from r.apply_symm_apply _]
    obtain ⟨q, hq⟩ := hGetE a
    refine ⟨q, ?_⟩
    apply congrArg i.arcs
    exact Subtype.ext hq

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.mobiusIndicator38 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (hn : 0 < n)
    (Θ : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ)
    (hR : derivedRepresentatives Θ R) (hμ : mobiusEquation R μ) :
    (by classical exact (∑' H : Tangle s, if H ∈ R then
      (inclusionCount H.2.2 (taggedPermutationGraph p) : ℝ) * μ H else 0)) =
      (by classical exact (if hasTheta Θ (taggedPermutationGraph p) then (1 : ℝ) else 0)) := by
  classical
  let G := taggedPermutationGraph p
  by_cases hΘ : hasTheta Θ G
  · rw [ite_eq_left hΘ]
    let Q := graphFinReindex38 (unionGraph38 Θ G)
    obtain ⟨K, ⟨hKR, hIso⟩, _⟩ := hR.2 Q (unionTangleDerived38 p hn Θ hΘ)
    obtain ⟨j, hjv, hja⟩ := hIso
    have hCounts (H : Tangle s) (hHR : H ∈ R) :
        inclusionCount H.2.2 G = inclusionCount H.2.2 K.2.2 := by
      rw [countUnion38 Θ (hR.1 H hHR)]
      let U := unionGraph38 Θ G
      exact (countInvariant38 H.2.2 (labelReindex38 U)
        (Fintype.equivFin _).surjective (Fintype.equivFin _).surjective).trans
          (countInvariant38 H.2.2 j hjv hja)
    rw [← hμ K hKR]
    apply tsum_congr
    intro H
    by_cases hHR : H ∈ R
    · simp only [ite_eq_left hHR, ← show G = taggedPermutationGraph p from rfl, hCounts H hHR]
    · simp [hHR]
  · rw [ite_eq_right hΘ]
    have hNo (H : Tangle s) (hHR : H ∈ R) :
        inclusionCount H.2.2 G = 0 := by
      by_contra hn
      obtain ⟨f⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1
      obtain ⟨_, r, hr, J, j, hJ, _, _⟩ := hR.1 H hHR
      let x : Fin r := ⟨0, hr⟩
      exact hΘ ⟨J x, hJ x, inclusionExists38.mpr ⟨(j x).compose38 f⟩⟩
    calc
      _ = ∑' _ : Tangle s, (0 : ℝ) := by
        apply tsum_congr
        intro H
        by_cases hHR : H ∈ R
        · simp only [ite_eq_left hHR, ← show G = taggedPermutationGraph p from rfl,
            hNo H hHR, Nat.cast_zero, zero_mul]
        · simp [hHR]
      _ = 0 := tsum_zero

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation37and38 : equation37and38 := by
  classical
  intro s n k S Θ Θ' R μ _ hn _ _ hR hμ
  refine ⟨proveEquation37 s n k S Θ Θ', ?_⟩
  unfold expectedByTangles truncatedWalkTangleSum
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  simp only [Bool.false_eq_true, false_implies, and_true, iff_true]
  have hCounts :
      ((Finset.univ : Finset (EdgeWalk (Fin n) ((Fin s × Fin n) × Bool) k)).filter
        (fun X => X.isWalk (taggedPermutationGraph p).toPairedGraph ∧
          X.isClosed ∧ X.isIrreducible (taggedPermutationGraph p).toPairedGraph ∧
          X.selective (taggedPermutationGraph p) S Θ')).card =
        selectiveTrace (k := k) (taggedPermutationGraph p) S Θ' := by
    unfold selectiveTrace
    congr 1
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hCounts, mobiusIndicator38 p hn Θ R μ hR hμ]
  by_cases hΘ : hasTheta Θ (taggedPermutationGraph p) <;> simp [hΘ]






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.printedEquation38 : Prop :=
  ∀ (s n k S : ℕ) (Θ Θ' : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ),
    2 ≤ s → 0 < n → 0 < k → validTheta Θ → derivedRepresentatives Θ R → mobiusEquation R μ →
    (∑ x : WalkPair s n k, expectedSingleWitness S Θ Θ' x.1 x.2) =
      truncatedWalkTangleSum s n k S 0 Θ' R μ false

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation38 : printedEquation38 := by
  intro s n k S Θ Θ' R μ hs hn hk hΘ hR hμ
  obtain ⟨hEq37, hFromMean⟩ := proveEquation37and38 s n k S Θ Θ' R μ hs hn hk hΘ hR hμ
  exact hEq37.symm.trans hFromMean






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
def Friedman0405020LateReadback.firstCycle (k : ℕ) : Itinerary (k+1) k := fun i => if i.val < k then i else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
def Friedman0405020LateReadback.prefixEquiv (k : ℕ) : Fin k ≃ {a : Fin (k+1) // a.val < k} where
  toFun i := ⟨i.castSucc,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
noncomputable def Friedman0405020LateReadback.prefixCycle (k : ℕ) : Equiv.Perm (Fin (k+1)) :=
  open Classical in Equiv.Perm.ofSubtype (p := fun a : Fin (k+1) => a.val < k)
    ((prefixEquiv k).symm.trans ((finRotate k).trans (prefixEquiv k)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.firstCycleSucc (k : ℕ) (i : Fin k) :
    prefixCycle k (firstCycle k i.castSucc) = firstCycle k i.succ := by
  classical
  rw [show firstCycle k i.castSucc = i.castSucc by simp [firstCycle,i.isLt]]
  let f : Equiv.Perm {a : Fin (k+1) // a.val < k} :=
    (prefixEquiv k).symm.trans ((finRotate k).trans (prefixEquiv k))
  have hEq : prefixCycle k i.castSucc = (prefixEquiv k (finRotate k i)).val := by
    calc
      _ = Equiv.Perm.ofSubtype f (prefixEquiv k i).val := rfl
      _ = (f (prefixEquiv k i)).val := Equiv.Perm.ofSubtype_apply_coe f (prefixEquiv k i)
      _ = _ := by simp [f]
  rw [hEq]
  apply Fin.ext
  change (finRotate k i).val = (firstCycle k i.succ).val
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by have := i.isLt; omega)
  rw [coe_finRotate]
  by_cases hil : i = Fin.last m
  · subst i
    simp [firstCycle]
  · have hi : i.val+1 < m+1 := by have := Fin.val_lt_last hil; omega
    simp [hil,firstCycle,hi]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
def Friedman0405020LateReadback.positiveWord (k : ℕ) (w : Fin k → Fin 2) : Word 2 k := fun i => (w i,false)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.firstCycleNaming (k : ℕ) : initialNaming (firstCycle k) := by
  intro i v hv
  by_cases hi : i.val < k
  · have hvi : v.val < i.val := by simpa [firstCycle,hi] using hv
    have hyv := hvi.trans hi
    refine ⟨v,?_,by simp [firstCycle,hyv]⟩
    exact hvi.le
  · simp [firstCycle,hi] at hv

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.firstCycleForced (k : ℕ) (w : Fin k → Fin 2) :
    forced (positiveWord k w) (firstCycle k) = k := by
  have hInjective : Function.Injective (source (positiveWord k w) (firstCycle k)) := by
    intro a b h
    apply Fin.ext
    simpa [source,positiveWord,firstCycle,a.isLt,b.isLt] using congrArg Fin.val h
  unfold forced
  change (∑ j : Fin 2, ((stepPositions (positiveWord k w) j).image
    (source (positiveWord k w) (firstCycle k))).card) = k
  simp_rw [Finset.card_image_of_injective _ hInjective,stepPositions,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [positiveWord]
  have introSum (j : Fin 2) : (∑ x : Fin 2, if j=x then (1 : ℕ) else 0) = 1 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ]
  calc
    _ = ∑ _ : Fin k, (1 : ℕ) := Finset.sum_congr rfl (fun y _ => introSum (w y))
    _ = _ := by simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.firstCycleVisited (k : ℕ) (hk : 0 < k) : visited (firstCycle k) = k := by
  have h : (Finset.univ.image (firstCycle k)) = Finset.univ.map (Fin.castSuccEmb (n := k)) := by
    ext a
    constructor
    · intro hA
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
      by_cases hi : i.val < k
      · exact Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,by simp [firstCycle,hi]⟩
      · exact Finset.mem_map.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,by simp [firstCycle,hi]⟩
    · intro hA
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hA
      exact Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,by simp [firstCycle,i.isLt]⟩
  rw [visited,h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.positiveWordsInCollection (k : ℕ) (hk : 0 < k) (w : Fin k → Fin 2) :
    (positiveWord k w, firstCycle k) ∈ stslCollection (s := 2) (k+1) k := by
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · exact ⟨fun _ => prefixCycle k,fun i => firstCycleSucc k i⟩
  · intro i j _ h
    have hh := congrArg Prod.snd h
    simp [positiveWord,Letter.reverse] at hh
  · simp [firstCycle,hk]
  · intro i j h
    apply Fin.ext
    simpa [firstCycle,i.isLt,j.isLt] using congrArg Fin.val h
  · intro i j _ _ h
    have hh := congrArg Prod.snd h
    simp [positiveWord,Letter.reverse] at hh

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
noncomputable def Friedman0405020LateReadback.zeroClasses {s : ℕ} (W : Collection s) (k : ℕ) :
    Finset (WalkPair s (k+1) k) := by
  classical
  exact Finset.univ.filter (fun x => x ∈ W (k+1) k ∧ initialNaming x.2 ∧
    0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ 0)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.zeroCoefficientCard {s : ℕ} (W : Collection s) (k : ℕ) :
    walkCollectionCoefficient W 0 k = ((zeroClasses W k).card : ℝ) := by
  classical
  unfold walkCollectionCoefficient
  change (∑ x ∈ zeroClasses W k, coefficient x.1 x.2 ((0-order x.1 x.2).toNat)) = _
  calc
    _ = ∑ _x ∈ zeroClasses W k, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have ht := (Finset.mem_filter.mp hx).2
      have horder : order x.1 x.2 = 0 := le_antisymm ht.2.2.2 ht.2.2.1
      simpa [horder] using coefficient_zero x.1 x.2
    _ = _ := by simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.simpleLoopSinglyPrimeLower (k : ℕ) (hk : 0 < k) :
    (2 : ℝ)^k ≤ walkCollectionCoefficient (s := 2) stslCollection 0 k := by
  classical
  let mk (w : Fin k → Fin 2) : WalkPair 2 (k+1) k := (positiveWord k w,firstCycle k)
  have hInj : Function.Injective mk := by
    intro w u h
    funext j
    exact congrArg (fun x : WalkPair 2 (k+1) k => (x.1 j).1) h
  have hsub : Finset.univ.image mk ⊆ zeroClasses stslCollection k := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    have ho : order (positiveWord k w) (firstCycle k) = 0 := by
      rw [order,firstCycleForced,firstCycleVisited k hk,sub_self]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,positiveWordsInCollection k hk w,
      firstCycleNaming k,ho.ge,ho.le⟩
  have hC := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin] at hC
  rw [zeroCoefficientCard]
  exact_mod_cast hC

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.primeSimpleLoopConstant {k : ℕ} (hP : k.Prime) (x : WalkPair 2 (k+1) k)
    (hx : x ∈ slCollection (k+1) k) (hname : initialNaming x.2) :
    (∀ i, x.1 i = x.1 ⟨0,hP.pos⟩) ∧ (∀ i, x.2 i = 0) := by
  obtain ⟨_,_,_,r,s,hr,hs,hdiv,hprod,_,hmodT,hmodW⟩ := hx
  have hrD : r ∣ k := ⟨s,hprod.symm⟩
  rcases (Nat.dvd_prime hP).mp hrD with hR | hR
  · subst r
    have hConst : ∀ i, x.2 i = x.2 0 := fun i => hmodT i 0 ((Nat.mod_one _).trans (Nat.mod_one _).symm)
    have hZero : x.2 0 = 0 := by
      by_contra hz
      have hh : 0 < (x.2 0).val := Nat.pos_of_ne_zero fun hval => hz (Fin.ext hval)
      obtain ⟨j,_,hj⟩ := hname 0 0 hh
      exact hz ((hConst j).symm.trans hj)
    exact ⟨fun i => hmodW i _ ((Nat.mod_one _).trans (Nat.mod_one _).symm),fun i => (hConst i).trans hZero⟩
  · subst r
    have hS : s = 1 := Nat.eq_of_mul_eq_mul_left hP.pos (hprod.trans (Nat.mul_one k).symm)
    have h := Nat.le_of_dvd hs hdiv
    have hk := hP.two_le
    omega

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.simpleLoopPrimeUpper {k : ℕ} (hP : k.Prime) :
    walkCollectionCoefficient (s := 2) slCollection 0 k ≤ 4 := by
  classical
  let A := zeroClasses (slCollection (s := 2)) k
  let enc (x : (↑A : Type)) := x.val.1 ⟨0,hP.pos⟩
  have hConst (x : (↑A : Type)) :
      (∀ i, x.val.1 i = enc x) ∧ (∀ i, x.val.2 i = 0) := by
    have hx := (Finset.mem_filter.mp x.property).2
    exact primeSimpleLoopConstant hP x.val hx.1 hx.2.1
  have hEnc : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (funext fun i => ((hConst x).1 i).trans (h.trans ((hConst y).1 i).symm))
      (funext fun i => ((hConst x).2 i).trans ((hConst y).2 i).symm)
  have hc := Fintype.card_le_of_injective _ hEnc
  have hn : A.card ≤ 4 := by simpa [Fintype.card_prod,Fintype.card_bool] using hc
  rw [zeroCoefficientCard]
  exact_mod_cast hn

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.powerTimesGeometry (q C : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ => C*(k : ℝ)^C*q^k) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (-Real.log q)
    (neg_pos.mpr (Real.log_neg hq hq1))).comp tendsto_natCast_atTop_atTop
  have he (k : ℕ) : Real.exp (-(-Real.log q) * k) = q^k := by
    rw [neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log hq]
  simpa only [Function.comp_apply,he,mul_assoc,mul_zero] using hh.const_mul C

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
open Friedman0405020PolynomialReadback (ramanujanPrincipalWitness) in
theorem Friedman0405020LateReadback.refutePrintedTheorem512 : ¬ theorem512 := by
  intro h
  obtain ⟨Q,⟨C,hC,hC'⟩,⟨D,hD,hD'⟩⟩ := h 2 (by decide) 0
  let q := Real.sqrt 3 / 2
  have hq : 0 < q := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hq1 : q < 1 := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg 3
    dsimp [q]
    nlinarith
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul 4).add
      ((powerTimesGeometry q C hq hq1).add (powerTimesGeometry q D hq hq1))
  have hlim₀ : Tendsto (fun k : ℕ =>
      4*(1/2 : ℝ)^k + (C*(k : ℝ)^C*q^k+D*(k : ℝ)^D*q^k)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using hlim
  have small : ∀ᶠ k : ℕ in atTop,
      4*(1/2 : ℝ)^k + (C*(k : ℝ)^C*q^k+D*(k : ℝ)^D*q^k) < 1 :=
    hlim₀.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.mp small
  obtain ⟨k,hk,hP⟩ := Nat.exists_infinite_primes N
  let F := walkCollectionCoefficient (s := 2) stslCollection 0 k
  let G := walkCollectionCoefficient (s := 2) slCollection 0 k
  let term := (3 : ℝ)^k*Q.eval (k : ℝ)
  have hCk : |G-term| ≤ C*(k : ℝ)^C*(Real.sqrt 3)^k := by
    have hc := hC' k hP.pos
    norm_num at hc
    exact hc
  have hDk : |F-term| ≤ D*(k : ℝ)^D*(Real.sqrt 3)^k := by
    have hd := hD' k hP.pos
    norm_num at hd
    exact hd
  have hdif : F-G ≤ C*(k : ℝ)^C*(Real.sqrt 3)^k+D*(k : ℝ)^D*(Real.sqrt 3)^k := by
    have ht : |F-G| ≤ |F-term|+|G-term| := by
      rw [abs_sub_comm G term]
      exact abs_sub_le _ _ _
    have hb := (le_abs_self (F-G)).trans (ht.trans (add_le_add hDk hCk))
    linarith
  have hfinal : (2 : ℝ)^k ≤ 4 + (C*(k : ℝ)^C*(Real.sqrt 3)^k+D*(k : ℝ)^D*(Real.sqrt 3)^k) :=
    by linarith [simpleLoopSinglyPrimeLower k hP.pos,simpleLoopPrimeUpper hP]
  have hn : (1 : ℝ) ≤ 4*(1/2 : ℝ)^k + (C*(k : ℝ)^C*q^k+D*(k : ℝ)^D*q^k) := by
    have hp2 : 0 < (2 : ℝ)^k := by positivity
    have hf := div_le_div_of_nonneg_right hfinal hp2.le
    rw [div_self hp2.ne',add_div,add_div,show 4/(2 : ℝ)^k = 4*(1/2 : ℝ)^k by
      rw [div_pow,one_pow,mul_one_div],mul_div_assoc,mul_div_assoc,←div_pow] at hf
    exact hf
  exact (not_le_of_gt (hN k hk)) hn





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
structure Friedman0405020LateReadback.SidesteppingLaw (D : ℕ) where
  Ω : ℕ → Type
  measurable : ∀ n, MeasurableSpace (Ω n)
  probability : ∀ n, @Measure (Ω n) (measurable n)
  mass : ∀ n, @IsProbabilityMeasure (Ω n) (measurable n) (probability n)
  theta : ∀ n, Fin (D*n) → Ω n → ℂ
  measurableTheta : ∀ n i, @Measurable (Ω n) ℂ (measurable n) _ (theta n i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.sidesteppingMoment {D : ℕ} (L : SidesteppingLaw D) (n k : ℕ)
    (far : Bool) : ℂ := by
  letI := L.measurable n
  classical
  exact ∫ ω, ∑ i : Fin (D*n),
    if far = true ∧ ¬ (Real.log (n : ℝ))^(-2 : ℤ) < ‖L.theta n i ω‖
      then 0 else (1-L.theta n i ω)^k ∂(L.probability n)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.satisfiesSidesteppingBounds {D : ℕ} (L : SidesteppingLaw D) (d : ℕ) : Prop := by
  refine ∀ n, 0 < n → ∀ i : Fin (D*n), ?_
  letI := L.measurable n
  exact ∀ᵐ ω ∂(L.probability n), ‖1-L.theta n i ω‖ ≤ 1 ∧
    (‖1-L.theta n i ω‖ > (Real.sqrt ((d : ℝ)-1))⁻¹ → (1-L.theta n i ω).im = 0)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.sidesteppingInput {D r : ℕ} (L : SidesteppingLaw D) (d : ℕ) (rBound : ℤ)
    (c : ℝ) (p : Fin (r+1) → ℝ[X]) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    ‖sidesteppingMoment L n k false - (∑ j : Fin r,
      Complex.ofReal ((p j.castSucc).eval (k : ℝ))/(n : ℂ)^j.val)‖ ≤ C *
        ((k : ℝ)^rBound/(n : ℝ)^r + (k : ℝ)^c*((d : ℝ)-1)^(-(k : ℝ)/2))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.lemma111 : Prop :=
  ∀ (r : ℕ) (rBound : ℤ) (d degreeBound : ℕ), 2 < d →
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ (p : Fin (r+1) → ℝ[X]) (D : ℕ) (c : ℝ) (L : SidesteppingLaw D),
        (∀ j, (p j).natDegree ≤ degreeBound) → satisfiesSidesteppingBounds L d →
        sidesteppingInput L d rBound c p → ∃ n₀ : ℕ, ∀ n k : ℕ,
          0 < n → n₀ ≤ n → 0 < k → (k : ℝ) ≤ (n : ℝ)^γ →
          ‖sidesteppingMoment L n k true‖ ≤ K *
            ((D : ℝ)*(n : ℝ)^(1-(r : ℝ)/3) + (k : ℝ)^c*((d : ℝ)-1)^(-(k : ℝ)/2))




open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.equation61 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (n m : ℕ) (μ : ℝ),
    N ≤ n → 0 ≤ μ → μ ≤ 1 → μ*(n : ℝ) = (m : ℝ) →
    |Real.log (m.factorial : ℝ)/(n : ℝ) -
      (μ*Real.log ((n : ℝ)/Real.exp 1)+μ*Real.log μ)| ≤ C*Real.log n/(n : ℝ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation61 : equation61 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+1/Real.log 2,by positivity,2,?_⟩
  intro n m μ hn hμ hμ1 hm
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  by_cases hm0 : m = 0
  · subst m
    have hμ0 : μ = 0 := by exact (mul_eq_zero.mp (by simpa using hm)).resolve_right hn0.ne'
    simp only [hμ0,Nat.factorial_zero,Nat.cast_one,Real.log_one,zero_div,zero_mul,add_zero,
      sub_zero,abs_zero]
    positivity
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmP : (0 : ℝ) < m := by linarith
    have hμπ : 0 < μ := by
      exact (mul_pos_iff_of_pos_right hn0).mp (by rwa [hm])
    have hm_le : (m : ℝ) ≤ n := by nlinarith
    have hUpper := Real.sum_log_le (x := (m : ℝ)) hm1
    have hLower := Real.le_sum_log_nat (N := m)
    simp only [Nat.floor_natCast,Real.sum_log_eq_log_factorial] at hUpper hLower
    have he : μ*Real.log ((n : ℝ)/Real.exp 1)+μ*Real.log μ =
        ((m : ℝ)*Real.log m-(m : ℝ))/(n : ℝ) := by
      rw [Real.log_div hn0.ne' (Real.exp_pos _).ne',Real.log_exp,
        ← hm, Real.log_mul hμπ.ne' hn0.ne']
      field_simp
      ring
    have h1 : 1 ≤ Real.log (n : ℝ)/Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
    have h2 : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hmP hm_le
    have hBound : Real.log (m : ℝ)+1 ≤ (1+1/Real.log 2)*Real.log (n : ℝ) := by
      rw [add_mul, one_mul, mul_comm (1/Real.log 2), mul_one_div]
      linarith
    rw [he, ← sub_div, abs_div,abs_of_pos hn0]
    apply div_le_div_of_nonneg_right _ hn0.le
    rw [abs_of_nonneg (by linarith)]
    linarith





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.deterministicSidestepping11 (M : ℕ) : SidesteppingLaw 1 where
  Ω := fun _ => Unit
  measurable := fun _ => ⊤
  probability := fun _ => @Measure.dirac Unit ⊤ ()
  mass := fun _ => Measure.dirac.isProbabilityMeasure
  theta := fun _ i _ => if i.val < M then (1/2 : ℂ) else 1
  measurableTheta := fun _ _ => measurable_const

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.selectedIndexCard11 (n M : ℕ) :
    Fintype.card {i : Fin (1*n) // i.val < M} = min n M := by
  classical
  calc
    _ = Fintype.card (Fin (min n M)) := Fintype.card_congr
      { toFun := fun i => ⟨i.val.val, lt_min (by simpa using i.val.isLt) i.property⟩
        invFun := fun j => ⟨⟨j.val, by simpa using j.isLt.trans_le (min_le_left n M)⟩,
          j.isLt.trans_le (min_le_right n M)⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun j => Fin.ext rfl }
    _ = _ := Fintype.card_fin _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.powerDecay11 (k : ℕ) :
    (4 : ℝ) ^ (-(k : ℝ)/2) = (1/2 : ℝ)^k := by
  rw [show -(k : ℝ)/2 = (-(1/2) : ℝ)*(k:ℝ) by ring,
    Real.rpow_mul_natCast (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp only [one_div, inv_pow]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.deterministicMoment11 (M n k : ℕ) (hK : 0 < k) (far : Bool)
    (hFar : far = true → (Real.log (n : ℝ))^(-2 : ℤ) < (1/2 : ℝ)) :
    sidesteppingMoment (deterministicSidestepping11 M) n k far =
      ((min n M : ℕ) : ℂ) * (1/2 : ℂ)^k := by
  classical
  let : MeasurableSpace Unit := ⊤
  let f := ∑ i : Fin (1*n),
    if far = true ∧ ¬ (Real.log (n : ℝ))^(-2 : ℤ) <
        ‖if i.val < M then (1/2 : ℂ) else 1‖ then 0
      else (1-(if i.val < M then (1/2 : ℂ) else 1))^k
  change (∫ _ : Unit, f ∂Measure.dirac ()) = _
  rw [integral_const]
  simp only [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ ()),
    ENNReal.toReal_one, one_smul, f]
  have hsum (i : Fin (1*n)) :
      (if far = true ∧ ¬ (Real.log (n : ℝ))^(-2 : ℤ) <
          ‖if i.val < M then (1/2 : ℂ) else 1‖ then 0
        else (1-(if i.val < M then (1/2 : ℂ) else 1))^k) =
      if i.val < M then (1/2 : ℂ)^k else 0 := by
    by_cases hi : i.val < M
    · have hNorm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
      have hNot : ¬ (far = true ∧ ¬ (Real.log (n : ℝ))^(-2 : ℤ) < (1/2 : ℝ)) :=
        fun he => he.2 (hFar he.1)
      simp only [ite_eq_left hi, hNorm, ite_eq_right hNot]
      congr 1
      norm_num
    · simp only [ite_eq_right hi, sub_self, zero_pow (Nat.ne_of_gt hK), ite_self]
  simp_rw [hsum, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, selectedIndexCard11]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.deterministicBounds11 (M : ℕ) :
    satisfiesSidesteppingBounds (deterministicSidestepping11 M) 5 := by
  intro n _ i
  apply Filter.Eventually.of_forall
  intro ω
  change ‖1 - (if i.val < M then (1/2 : ℂ) else 1)‖ ≤ 1 ∧
    (‖1 - (if i.val < M then (1/2 : ℂ) else 1)‖ >
      (Real.sqrt ((5:ℝ)-1))⁻¹ → (1 - (if i.val < M then (1/2 : ℂ) else 1)).im = 0)
  by_cases h : i.val < M
  · have he : (1 : ℂ) - 1/2 = 1/2 := by norm_num
    rw [ite_eq_left h, he]
    norm_num [norm_div]
  · simp [h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.deterministicInput11 (M : ℕ) :
    sidesteppingInput (r := 6) (deterministicSidestepping11 M) 5 0 0 (fun _ => 0) := by
  refine ⟨(M : ℝ)+1, by positivity, ?_⟩
  intro n k _ hk
  rw [deterministicMoment11 M n k hk false (by simp)]
  norm_num only [Nat.cast_ofNat, powerDecay11]
  simp only [Polynomial.eval_zero, Complex.ofReal_zero, zero_div, Finset.sum_const_zero,
    sub_zero, zpow_zero, Real.rpow_zero, one_mul]
  have hM : ((min n M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right n M
  have hn : ‖((min n M : ℕ) : ℂ)‖ = ((min n M : ℕ) : ℝ) := by exact Complex.norm_natCast _
  have hHalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
  rw [norm_mul, norm_pow, hn, hHalf]
  calc
    _ ≤ ((M : ℝ)+1)*(1/2)^k :=
      mul_le_mul_of_nonneg_right (hM.trans (by linarith : (M:ℝ) ≤ M+1)) (by positivity)
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.refutePrintedLemma111UniformConstant : ¬ lemma111 := by
  classical
  intro h
  obtain ⟨γ, K, hγ, hK, hAll⟩ := h 6 0 5 0 (by decide)
  obtain ⟨M, hM⟩ := exists_nat_gt (3*K)
  obtain ⟨n₀, hN⟩ := hAll (fun _ => 0) 1 0 (deterministicSidestepping11 M)
    (by simp) (deterministicBounds11 M) (deterministicInput11 M)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.exp 2) (max (M : ℝ) (n₀ : ℝ)))
  have hMle : M ≤ n := by exact_mod_cast (lt_of_le_of_lt
    ((le_max_left (M:ℝ) (n₀:ℝ)).trans (le_max_right _ _)) hn).le
  have hn₀ : n₀ ≤ n := by exact_mod_cast (lt_of_le_of_lt
    ((le_max_right (M:ℝ) (n₀:ℝ)).trans (le_max_right _ _)) hn).le
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity : 0 < 3*K) hM
  have hPos : 0 < n := lt_of_lt_of_le (by exact_mod_cast hMpos) hMle
  have hPosR : (0 : ℝ) < n := by exact_mod_cast hPos
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hPos)
  have hLog : 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hPosR).mpr ((le_max_left _ _).trans_lt hn)
  have hFar : (Real.log (n : ℝ)) ^ (-2 : ℤ) < (1/2 : ℝ) := by
    have hp : (Real.log (n : ℝ)) ^ (-(2 : ℤ)) = ((Real.log (n : ℝ)) ^ (2 : ℤ))⁻¹ :=
      zpow_neg (Real.log (n : ℝ)) (2 : ℤ)
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, hp, zpow_ofNat, inv_eq_one_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (Real.log n)^2)]
    nlinarith
  have hResult := hN n 1 hPos hn₀ (by decide)
    (by simpa using Real.one_le_rpow hOne hγ.le)
  rw [deterministicMoment11 M n 1 Nat.one_pos true (fun _ => hFar),
    show min n M = M from min_eq_right hMle] at hResult
  norm_num only [Nat.cast_ofNat, powerDecay11] at hResult
  have hNM : ‖(M : ℂ) * (1/2)‖ = (M : ℝ)/2 := by
    rw [norm_mul, Complex.norm_natCast, norm_div]
    norm_num
    ring
  rw [Real.rpow_neg_one, hNM] at hResult
  have hnInv := inv_le_one_of_one_le₀ hOne
  nlinarith only [hResult, hM, mul_nonneg hK.le (sub_nonneg.mpr hnInv)]






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.fixingSetPermEquiv {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) :
    {q : Equiv.Perm A // ∀ x ∈ S, q x = x} ≃ Equiv.Perm (↑Sᶜ : Type) := by
  classical
  have invariant (q : {q : Equiv.Perm A // ∀ x ∈ S, q x = x}) (x : A) :
      q.val x ∈ Sᶜ ↔ x ∈ Sᶜ := by
    simp only [Finset.mem_compl]
    constructor
    · intro hq hx
      exact hq (by rwa [q.property x hx])
    · intro hx hq
      have hfix := q.property (q.val x) hq
      have he := q.val.injective hfix
      exact hx (he ▸ hq)
  refine ⟨fun q => q.val.subtypePerm (invariant q),
    fun p => ⟨p.ofSubtype,fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem p (by simpa using hx)⟩,
    ?_,?_⟩
  · intro q
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_subtypePerm _ (fun x h => Finset.mem_compl.mpr (fun hx => h (q.property x hx)))
  · intro p
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_apply_of_mem p x.property

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.agreementEquiv {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset A) (p₀ : Equiv.Perm A) :
    {q : Equiv.Perm A // ∀ x ∈ S, q x = p₀ x} ≃ {q : Equiv.Perm A // ∀ x ∈ S, q x = x} := by
  refine ⟨fun q => ⟨q.val.trans p₀.symm,fun x hx => by
      simp [q.property x hx]⟩,
    fun q => ⟨q.val.trans p₀,fun x hx => by simp [q.property x hx]⟩,?_,?_⟩
  · intro q
    apply Subtype.ext
    ext x
    simp
  · intro q
    apply Subtype.ext
    ext x
    simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countPermutationsAgree {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset A) (p₀ : Equiv.Perm A) :
    (Finset.univ.filter (fun q : Equiv.Perm A => ∀ x ∈ S, q x = p₀ x)).card =
      (Fintype.card A-S.card).factorial := by
  classical
  rw [← Fintype.card_coe]
  have e : (↑(Finset.univ.filter (fun q : Equiv.Perm A => ∀ x ∈ S, q x = p₀ x)) : Type) ≃
      {q : Equiv.Perm A // ∀ x ∈ S, q x = p₀ x} :=
    Equiv.subtypeEquivRight (fun q => by simp)
  rw [Fintype.card_congr (e.trans ((agreementEquiv S p₀).trans (fixingSetPermEquiv S))),
    Fintype.card_perm, Fintype.card_coe, Finset.card_compl]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation16 : equation16 := by
  classical
  intro s n k _ _ _ w t h
  obtain ⟨p,hp⟩ := h
  unfold walkProbability
  apply Finset.prod_congr rfl
  intro j _
  let S := (stepPositions w j).image (source w t)
  have hs : satisfying w t j = (Finset.univ.filter fun q : Equiv.Perm (Fin n) =>
      ∀ x ∈ S, q x = p j x) := by
    ext q
    simp only [satisfying,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hq x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have hji : (w i).1 = j := (Finset.mem_filter.mp hi).2
      have hi' := hp i
      rw [hji] at hi'
      exact (hq i hi).trans hi'.symm
    · intro hq i hi
      have hji : (w i).1 = j := (Finset.mem_filter.mp hi).2
      have hi' := hp i
      rw [hji] at hi'
      exact (hq (source w t i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)).trans hi'
  have hc : (satisfying w t j).card = (n-S.card).factorial := by
    refine (congrArg Finset.card hs).trans ?_
    have hCount := countPermutationsAgree S (p j)
    rw [Fintype.card_fin] at hCount
    convert hCount using 1
    apply congrArg Finset.card
    ext q
    simp
  rw [hc]
  rfl






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020WalkReadback.Form.forward {s v e : ℕ} (F : Form s v e) (i : Fin e) : Fin e × Bool :=
  (i, (F.label i).2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020WalkReadback.Form.backward {s v e : ℕ} (F : Form s v e) (i : Fin e) : Fin e × Bool :=
  (i, !(F.label i).2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020WalkReadback.Form.input {s v e : ℕ} (F : Form s v e) (i : Fin e) : Fin v :=
  F.orientedStart (F.forward i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020WalkReadback.Form.output {s v e : ℕ} (F : Form s v e) (i : Fin e) : Fin v :=
  F.orientedStart (F.backward i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formTagForward {s v e : ℕ} (F : Form s v e) (i : Fin e) :
    (Form.tagged F).tag (F.forward i) = ((F.label i).1, false) := by
  cases h : F.label i with
  | mk j b => cases b <;> simp [Form.tagged,Form.forward,Form.orientedLetter,h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formTagBackward {s v e : ℕ} (F : Form s v e) (i : Fin e) :
    (Form.tagged F).tag (F.backward i) = ((F.label i).1, true) := by
  cases h : F.label i with
  | mk j b => cases b <;> simp [Form.tagged,Form.backward,Form.orientedLetter,h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formOppForward {s v e : ℕ} (F : Form s v e) (i : Fin e) :
    (Form.tagged F).opposite (F.forward i) = F.backward i := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formOppBackward {s v e : ℕ} (F : Form s v e) (i : Fin e) :
    (Form.tagged F).opposite (F.backward i) = F.forward i := by
  simp [Form.tagged, Form.backward, Form.forward]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formAllDirections {s v e : ℕ} (F : Form s v e) (a : Fin e × Bool) :
    a = F.forward a.1 ∨ a = F.backward a.1 := by
  rcases a with ⟨i,b⟩
  cases b <;> cases h : (F.label i).2 <;> simp [Form.forward,Form.backward,h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.formPermConstraint {s v e n : ℕ} (F : Form s v e)
    (p : Fin s → Equiv.Perm (Fin n)) (ι : Fin v ↪ Fin n) : Prop :=
  ∀ i, p (F.label i).1 (ι (F.input i)) = ι (F.output i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.canonicalFormArc {s v e n : ℕ} (F : Form s v e)
    (ι : Fin v ↪ Fin n) (a : Fin e × Bool) : (Fin s × Fin n) × Bool :=
  (((F.label a.1).1, ι (F.input a.1)), (Form.tagged F).tag a |>.2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.canonicalFormArc_injective {s v e n : ℕ} (F : Form s v e)
    (ι : Fin v ↪ Fin n) (hF : F.isForm) : Function.Injective (canonicalFormArc F ι) := by
  intro a b h
  have hPos : F.forward a.1 = F.forward b.1 := by
    apply hF.1
    change (F.input a.1, (Form.tagged F).tag (F.forward a.1)) =
      (F.input b.1, (Form.tagged F).tag (F.forward b.1))
    rw [formTagForward,formTagForward]
    exact Prod.ext (ι.injective (congrArg (fun z => z.1.2) h))
      (Prod.ext (congrArg (fun z => z.1.1) h) rfl)
  have hProjection := congrArg (fun z : Fin e × Bool => z.1) hPos
  have hIdx : a.1 = b.1 := hProjection
  have hDir := congrArg Prod.snd h
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at hIdx
  subst j
  cases a <;> cases b <;> cases hj : F.label i with
  | mk x c => cases c <;> simp_all [canonicalFormArc,Form.tagged,Form.orientedLetter]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.canonicalForward {s v e n : ℕ} (F : Form s v e) (ι : Fin v ↪ Fin n) (i : Fin e) :
    canonicalFormArc F ι (F.forward i) = (((F.label i).1, ι (F.input i)),false) := by
  unfold canonicalFormArc
  rw [formTagForward]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.canonicalBackward {s v e n : ℕ} (F : Form s v e) (ι : Fin v ↪ Fin n) (i : Fin e) :
    canonicalFormArc F ι (F.backward i) = (((F.label i).1, ι (F.input i)),true) := by
  unfold canonicalFormArc
  rw [formTagBackward]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formBothDirections {s v e : ℕ} (F : Form s v e) {P : Fin e × Bool → Prop}
    (h₁ : ∀ i, P (F.forward i)) (h₂ : ∀ i, P (F.backward i)) : ∀ a, P a := by
  intro a
  rcases formAllDirections F a with h | h
  · exact h ▸ h₁ a.1
  · exact h ▸ h₂ a.1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.formInclusionOfConstraint {s v e n : ℕ} (F : Form s v e)
    (hF : F.isForm) (p : Fin s → Equiv.Perm (Fin n)) (ι : Fin v ↪ Fin n)
    (hp : formPermConstraint F p ι) : LabelInclusion (Form.tagged F) (taggedPermutationGraph p) where
  vertices := ι
  arcs := ⟨canonicalFormArc F ι, canonicalFormArc_injective F ι hF⟩
  source_comm := by
    refine formBothDirections F (P := fun a => ι ((Form.tagged F).source a) =
      (taggedPermutationGraph p).source (canonicalFormArc F ι a)) ?_ ?_
    · intro i
      change ι (F.input i) = (taggedPermutationGraph p).source (canonicalFormArc F ι (F.forward i))
      rw [canonicalForward]
      rfl
    · intro i
      change ι (F.output i) = (taggedPermutationGraph p).source (canonicalFormArc F ι (F.backward i))
      rw [canonicalBackward]
      exact (hp i).symm
  opposite_comm := by
    refine formBothDirections F (P := fun a => canonicalFormArc F ι ((Form.tagged F).opposite a) =
      (taggedPermutationGraph p).opposite (canonicalFormArc F ι a)) ?_ ?_
    · intro i
      rw [formOppForward,canonicalBackward,canonicalForward]
      rfl
    · intro i
      rw [formOppBackward,canonicalBackward,canonicalForward]
      rfl
  label_comm a := by
    change (Form.tagged F).tag a = ((F.label a.1).1, ((Form.tagged F).tag a).2)
    exact Prod.ext (by rfl) rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.arcImageOfInclusion {s v e n : ℕ} (F : Form s v e)
    (p : Fin s → Equiv.Perm (Fin n))
    (I : LabelInclusion (Form.tagged F) (taggedPermutationGraph p)) (i : Fin e) :
    I.arcs (F.forward i) = (((F.label i).1, I.vertices (F.input i)), false) := by
  have htag := I.label_comm (F.forward i)
  rw [formTagForward] at htag
  change ((F.label i).1,false) =
    ((I.arcs (F.forward i)).1.1,(I.arcs (F.forward i)).2) at htag
  have hs := I.source_comm (F.forward i)
  change I.vertices (F.input i) =
    (if (I.arcs (F.forward i)).2 then
      p (I.arcs (F.forward i)).1.1 (I.arcs (F.forward i)).1.2
     else (I.arcs (F.forward i)).1.2) at hs
  have hb : (I.arcs (F.forward i)).2 = false := (congrArg Prod.snd htag).symm
  rw [hb] at hs
  exact Prod.ext (Prod.ext (congrArg Prod.fst htag).symm hs.symm) hb

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formConstraintOfInclusion {s v e n : ℕ} (F : Form s v e)
    (p : Fin s → Equiv.Perm (Fin n))
    (I : LabelInclusion (Form.tagged F) (taggedPermutationGraph p)) :
    formPermConstraint F p I.vertices := by
  intro i
  have ho := I.opposite_comm (F.forward i)
  rw [formOppForward, arcImageOfInclusion F p I i] at ho
  have hs := I.source_comm (F.backward i)
  rw [ho] at hs
  exact hs.symm

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.formInclusionEquiv {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (p : Fin s → Equiv.Perm (Fin n)) :
    LabelInclusion (Form.tagged F) (taggedPermutationGraph p) ≃
      {ι : Fin v ↪ Fin n // formPermConstraint F p ι} where
  toFun I := ⟨I.vertices, formConstraintOfInclusion F p I⟩
  invFun I := formInclusionOfConstraint F hF p I.val I.property
  right_inv I := Subtype.ext rfl
  left_inv I := by
    change formInclusionOfConstraint F hF p I.vertices (formConstraintOfInclusion F p I) = I
    have hare : (formInclusionOfConstraint F hF p I.vertices
        (formConstraintOfInclusion F p I)).arcs = I.arcs := by
      apply Function.Embedding.ext
      refine formBothDirections F
        (P := fun a => canonicalFormArc F I.vertices a = I.arcs a) ?_ ?_
      · intro i
        rw [canonicalForward,arcImageOfInclusion]
      · intro i
        have hc := I.opposite_comm (F.forward i)
        rw [formOppForward,arcImageOfInclusion] at hc
        rw [hc,canonicalBackward]
        rfl
    generalize hGenerated : formInclusionOfConstraint F hF p I.vertices
      (formConstraintOfInclusion F p I) = J at *
    have hv : J.vertices = I.vertices := by rw [←hGenerated]; rfl
    cases J
    cases I
    cases hv
    cases hare
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formInput_injective {s v e : ℕ} (F : Form s v e) (hF : F.isForm) (j : Fin s) :
    Function.Injective (fun i : {i : Fin e // (F.label i).1 = j} => F.input i) := by
  intro a b h
  apply Subtype.ext
  have hf : F.forward a = F.forward b := by
    apply hF.1
    change (F.input a,(Form.tagged F).tag (F.forward a)) =
      (F.input b,(Form.tagged F).tag (F.forward b))
    change F.input a = F.input b at h
    rw [formTagForward,formTagForward,a.property,b.property,h]
  exact congrArg Prod.fst hf

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formOutput_injective {s v e : ℕ} (F : Form s v e) (hF : F.isForm) (j : Fin s) :
    Function.Injective (fun i : {i : Fin e // (F.label i).1 = j} => F.output i) := by
  intro a b h
  apply Subtype.ext
  have hf : F.backward a = F.backward b := by
    apply hF.1
    change (F.output a,(Form.tagged F).tag (F.backward a)) =
      (F.output b,(Form.tagged F).tag (F.backward b))
    change F.output a = F.output b at h
    rw [formTagBackward,formTagBackward,a.property,b.property,h]
  exact congrArg Prod.fst hf

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.formMonoConstraint {s v e n : ℕ} (F : Form s v e) (ι : Fin v ↪ Fin n)
    (j : Fin s) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : {i : Fin e // (F.label i).1 = j}, p (ι (F.input i)) = ι (F.output i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardFormMonoConstraint {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (ι : Fin v ↪ Fin n) (j : Fin s) :
    Nat.card {p : Equiv.Perm (Fin n) // formMonoConstraint F ι j p} =
      (n-formMultiplicity F j).factorial := by
  classical
  let u := fun i : {i : Fin e // (F.label i).1 = j} => ι (F.input i)
  let w := fun i : {i : Fin e // (F.label i).1 = j} => ι (F.output i)
  have hu : Function.Injective u := ι.injective.comp (formInput_injective F hF j)
  have hw : Function.Injective w := ι.injective.comp (formOutput_injective F hF j)
  obtain ⟨p₀,hp₀⟩ := Equiv.Perm.exists_extending_pair u w hu hw
  let S := Finset.univ.image u
  have hs : S.card = formMultiplicity F j := by
    rw [Finset.card_image_of_injective _ hu,Finset.card_univ]
    exact Fintype.subtype_card _ (fun x => by simp)
  let e₀ : {p : Equiv.Perm (Fin n) // formMonoConstraint F ι j p} ≃
      (↑(Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ x ∈ S, p x = p₀ x)) : Type) :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [Finset.mem_filter, Finset.mem_univ,true_and]
      constructor
      · intro hp x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hp i).trans (hp₀ i).symm
      · intro hp i
        exact (hp (u i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).trans (hp₀ i))
  rw [Nat.card_congr e₀,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hCount := countPermutationsAgree S p₀
  rw [Fintype.card_fin,hs] at hCount
  convert hCount using 1
  apply congrArg Finset.card
  ext p
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.formConstraint_iff_mono {s v e n : ℕ} (F : Form s v e)
    (p : Fin s → Equiv.Perm (Fin n)) (ι : Fin v ↪ Fin n) :
    formPermConstraint F p ι ↔ ∀ j, formMonoConstraint F ι j (p j) := by
  constructor
  · intro h j i
    exact (congrArg (fun j => p j (ι (F.input i))) i.property).symm.trans (h i)
  · intro h i
    exact h (F.label i).1 ⟨i,rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardFormSystem {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (ι : Fin v ↪ Fin n) :
    Nat.card {p : Fin s → Equiv.Perm (Fin n) // formPermConstraint F p ι} =
      ∏ j, (n-formMultiplicity F j).factorial := by
  classical
  let e₀ : {p : Fin s → Equiv.Perm (Fin n) // formPermConstraint F p ι} ≃
      (∀ j, {q : Equiv.Perm (Fin n) // formMonoConstraint F ι j q}) :=
    (Equiv.subtypeEquivRight (fun p => formConstraint_iff_mono F p ι)).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e₀,Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _ => by rw [←Nat.card_eq_fintype_card,cardFormMonoConstraint F hF])

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.formInclusionsSwap {s v e n : ℕ} (F : Form s v e) (hF : F.isForm) :
    (Σ p : Fin s → Equiv.Perm (Fin n), LabelInclusion (Form.tagged F) (taggedPermutationGraph p)) ≃
    (Σ ι : Fin v ↪ Fin n, {p : Fin s → Equiv.Perm (Fin n) // formPermConstraint F p ι}) := by
  refine (Equiv.sigmaCongrRight (fun p => formInclusionEquiv F hF p)).trans ?_
  exact ⟨fun ⟨p,ι,h⟩ => ⟨ι,p,h⟩, fun ⟨ι,p,h⟩ => ⟨p,ι,h⟩,
    fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation23 : equation23 := by
  classical
  intro s v e n _ _ F hF
  let A := fun p : Fin s → Equiv.Perm (Fin n) => LabelInclusion (Form.tagged F) (taggedPermutationGraph p)
  let B := fun ι : Fin v ↪ Fin n => {p : Fin s → Equiv.Perm (Fin n) // formPermConstraint F p ι}
  let (p : Fin s → Equiv.Perm (Fin n)) : Fintype (A p) :=
    Fintype.ofEquiv _ (formInclusionEquiv F hF p).symm
  have hCount := Fintype.card_congr (formInclusionsSwap (n := n) F hF)
  change Fintype.card (Σ p, A p) = Fintype.card (Σ ι, B ι) at hCount
  rw [Fintype.card_sigma,Fintype.card_sigma] at hCount
  have hA (p : Fin s → Equiv.Perm (Fin n)) :
      inclusionCount (Form.tagged F) (taggedPermutationGraph p) = Fintype.card (A p) :=
    Nat.card_eq_fintype_card
  have hB (ι : Fin v ↪ Fin n) :
      Fintype.card (B ι) = ∏ j, (n-formMultiplicity F j).factorial := by
    rw [←Nat.card_eq_fintype_card]
    exact cardFormSystem F hF ι
  simp only [hB,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin] at hCount
  simp only [formExpected,hA,←Nat.cast_sum,hCount,Nat.cast_mul,Nat.cast_prod,Fintype.card_pi]
  rw [Finset.prod_div_distrib,Fintype.card_perm,Fintype.card_fin]
  push_cast
  ring







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.NBWalk23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :=
  {X : EdgeWalk V E k // X.isWalk G ∧ X.isIrreducible G ∧ X.1 0 = u ∧ X.1 (Fin.last k) = v}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.NBRoute23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :=
  {r : Fin (k+1) → E // G.source (r 0) = u ∧ G.target (r (Fin.last k)) = v ∧
    ∀ j : Fin k, ArcTurn43 G (r j.castSucc) (r j.succ)}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.nbWalkEquivRoute23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :
    NBWalk23 G u v (k+1) ≃ NBRoute23 G u v k := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    refine ⟨w.val.2, (w.property.1 0).1.symm.trans w.property.2.2.1,
      (w.property.1 (Fin.last k)).2.symm.trans w.property.2.2.2,?_⟩
    intro j
    have h1 := (w.property.1 j.castSucc).2
    have h2 := (w.property.1 j.succ).1
    exact ⟨h1.symm.trans h2,Ne.symm (w.property.2.1 j.castSucc j.succ rfl)⟩
  · intro w
    let verts : Fin (k+2) → V := Fin.snoc (fun i => G.source (w.val i)) (G.target (w.val (Fin.last k)))
    refine ⟨(verts,w.val),?_,?_,?_,?_⟩
    · intro i
      change verts i.castSucc = G.source (w.val i) ∧ verts i.succ = G.target (w.val i)
      refine ⟨by simp [verts],?_⟩
      cases i using Fin.lastCases with
      | last => simp [verts]
      | cast j =>
        have hEq : j.castSucc.succ = j.succ.castSucc := rfl
        change verts j.castSucc.succ = G.target (w.val j.castSucc)
        rw [hEq]
        unfold verts
        rw [Fin.snoc_castSucc]
        exact (w.property.2.2 j).1.symm
    · intro i j hij
      let a : Fin k := ⟨i.val,by omega⟩
      have hai : a.castSucc = i := rfl
      have haj : a.succ = j := Fin.ext hij.symm
      exact Ne.symm (hai ▸ haj ▸ (w.property.2.2 a).2)
    · change verts ((0 : Fin (k+1)).castSucc) = u
      simpa [verts] using w.property.1
    · change verts (Fin.last (k+1)) = v
      simpa [verts] using w.property.2.1
  · intro w
    apply Subtype.ext
    apply Prod.ext
    · funext j
      cases j using Fin.lastCases with
      | last =>
        change Fin.snoc (α := fun _ => V) (fun i => G.source (w.val.2 i))
          (G.target (w.val.2 (Fin.last k))) (Fin.last (k+1)) = w.val.1 (Fin.last (k+1))
        rw [Fin.snoc_last]
        exact (w.property.1 (Fin.last k)).2.symm
      | cast j =>
        change Fin.snoc (α := fun _ => V) (fun i => G.source (w.val.2 i))
          (G.target (w.val.2 (Fin.last k))) j.castSucc = w.val.1 j.castSucc
        rw [Fin.snoc_castSucc]
        exact (w.property.1 j).1.symm
    · rfl
  · intro w
    exact Subtype.ext rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.irreducibleMatrixCard23 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (u v : V) (k : ℕ) :
    irreducibleWalkMatrix G (k+1) u v = Nat.card (NBRoute23 G u v k) := by
  classical
  rw [irreducibleWalkMatrix,Nat.card_congr (nbWalkEquivRoute23 G u v k).symm,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.irreducibleTraceDiagonal23 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) (k : ℕ) :
    (irreducibleTrace G k : ℝ) = Matrix.trace (irreducibleWalkMatrix G k) := by
  classical
  let Cyc := {X : EdgeWalk V E k // X.isWalk G ∧ X.isIrreducible G ∧ X.isClosed}
  let e : Cyc ≃ Σ u : V, NBWalk23 G u u k :=
    ⟨fun X => ⟨X.val.1 0,X.val,X.property.1,X.property.2.1,rfl,X.property.2.2.symm⟩,
      fun ⟨_,X⟩ => ⟨X.val,X.property.1,X.property.2.1,X.property.2.2.1.trans X.property.2.2.2.symm⟩,
      fun _ => Subtype.ext rfl,
      fun ⟨u,X⟩ => by
        apply Sigma.ext X.property.2.2.1
        refine (Subtype.heq_iff_coe_eq (fun Y => ?_)).mpr rfl
        change (Y.isWalk G ∧ Y.isIrreducible G ∧ Y.1 0 = X.val.1 0 ∧ Y.1 (Fin.last k) = X.val.1 0) ↔
          (Y.isWalk G ∧ Y.isIrreducible G ∧ Y.1 0 = u ∧ Y.1 (Fin.last k) = u)
        rw [X.property.2.2.1]⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_sigma,Fintype.card_subtype] at he
  change irreducibleTrace G k = _ at he
  unfold Matrix.trace
  rw [he,Nat.cast_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.card_subtype]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.routeOne23 {V E : Type} (G : PairedGraph V E) (u v : V) :
    NBRoute23 G u v 0 ≃ {a : E // G.source a = u ∧ G.target a = v} where
  toFun w := ⟨w.val 0,w.property.1,w.property.2.1⟩
  invFun a := ⟨fun _ => a.val,a.property.1,a.property.2,Fin.elim0⟩
  left_inv w := Subtype.ext (funext fun j => by
    have h : j = 0 := Fin.ext (by have hj := j.isLt; omega)
    exact congrArg w.val h.symm)
  right_inv _ := Subtype.ext rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.irreducibleMatrixOne23 {V E : Type} [Fintype V] [Fintype E]
    (G : PairedGraph V E) : irreducibleWalkMatrix G 1 = adjacency G := by
  classical
  ext u v
  rw [irreducibleMatrixCard23 G u v 0,Nat.card_congr (routeOne23 G u v),Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [adjacency,outgoing,Finset.filter_filter]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.Prepend23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :=
  Σ a : {a : E // G.source a = u}, NBRoute23 G (G.target a.val) v k

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.routePrependGood23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :
    NBRoute23 G u v (k+1) ≃ {r : Prepend23 G u v k // G.opposite r.1.val ≠ r.2.val 0} where
  toFun r := by
    let a := r.val 0
    have ht := r.property.2.2 0
    refine ⟨⟨⟨a,r.property.1⟩,Fin.tail r.val,ht.1.symm,r.property.2.1,
      fun j => r.property.2.2 j.succ⟩,ht.2⟩
  invFun r := by
    refine ⟨Fin.cons r.val.1.val r.val.2.val,r.val.1.property,?_,?_⟩
    · rw [Fin.cons_last]
      exact r.val.2.property.2.1
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨r.val.2.property.1.symm,r.property⟩
      | succ j => exact r.val.2.property.2.2 j
  left_inv _ := Subtype.ext (Fin.cons_self_tail _)
  right_inv r := by
    rcases r with ⟨⟨⟨a,ha⟩,r,hr,hv,ht⟩,hne⟩
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.adjacencyMulCard23 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairedGraph V E) (u v : V) (k : ℕ) :
    (adjacency G*irreducibleWalkMatrix G (k+1)) u v = (Nat.card (Prepend23 G u v k) : ℝ) := by
  classical
  let Grouped := Σ w : V, {a : E // G.source a = u ∧ G.target a = w} × NBRoute23 G w v k
  let e : Prepend23 G u v k ≃ Grouped := by
    refine ⟨fun ⟨a,b⟩ => ⟨G.target a.val,⟨⟨a.val,a.property,rfl⟩,b⟩⟩,?_,?_,?_⟩
    · rintro ⟨w,⟨⟨a,ha,hw⟩,b⟩⟩
      subst w
      exact ⟨⟨a,ha⟩,b⟩
    · rintro ⟨⟨a,ha⟩,b⟩
      rfl
    · rintro ⟨w,⟨⟨a,ha,hw⟩,b⟩⟩
      subst w
      rfl
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma,Matrix.mul_apply,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.card_prod,Fintype.card_subtype,Nat.cast_mul,irreducibleMatrixCard23,
    Nat.card_eq_fintype_card]
  congr 1
  unfold adjacency outgoing
  apply congrArg (fun a : ℕ => (a : ℝ))
  apply congrArg Finset.card
  ext a
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.routeBadOne23 {V E : Type} (G : PairedGraph V E) (u v : V) :
    {r : Prepend23 G u v 0 // G.opposite r.1.val = r.2.val 0} ≃
      {a : E // G.source a = u ∧ u = v} where
  toFun r := by
    refine ⟨r.val.1.val,r.val.1.property,?_⟩
    have hend := r.val.2.property.2.1
    change G.target (r.val.2.val 0) = v at hend
    rw [←r.property] at hend
    exact r.val.1.property.symm.trans ((show G.target (G.opposite r.val.1.val) =
      G.source r.val.1.val by rw [PairedGraph.target,G.opposite_involutive]).symm.trans hend)
  invFun r := by
    refine ⟨⟨⟨r.val,r.property.1⟩,fun _ => G.opposite r.val,rfl,?_,Fin.elim0⟩,rfl⟩
    exact (show G.target (G.opposite r.val) = G.source r.val by rw [PairedGraph.target,
      G.opposite_involutive]).trans (r.property.1.trans r.property.2)
  left_inv r := by
    rcases r with ⟨⟨⟨a,ha⟩,f,h₁,h₂,h₃⟩,h⟩
    apply Subtype.ext
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by have hj := i.isLt; omega)
    subst i
    exact h
  right_inv _ := Subtype.ext rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.routeBadSucc23 {V E : Type} (G : PairedGraph V E) (u v : V) (k : ℕ) :
    {r : Prepend23 G u v (k+1) // G.opposite r.1.val = r.2.val 0} ≃
      Σ w : NBRoute23 G u v k, {a : E // G.source a = u ∧ a ≠ w.val 0} where
  toFun r := by
    let a := r.val.1.val
    have ht := r.val.2.property.2.2 0
    have ht' : ArcTurn43 G (G.opposite a) ((Fin.tail r.val.2.val) 0) := by
      change ArcTurn43 G (r.val.2.val 0) ((Fin.tail r.val.2.val) 0) at ht
      rwa [←r.property] at ht
    have hb : G.target (G.opposite a) = G.source a := by rw [PairedGraph.target,G.opposite_involutive]
    refine ⟨⟨Fin.tail r.val.2.val,ht'.1.symm.trans (hb.trans r.val.1.property),
      r.val.2.property.2.1,fun j => r.val.2.property.2.2 j.succ⟩,⟨a,r.val.1.property,?_⟩⟩
    have hh := ht'.2
    rwa [G.opposite_involutive] at hh
  invFun r := by
    refine ⟨⟨⟨r.2.val,r.2.property.1⟩,Fin.cons (G.opposite r.2.val) r.1.val,rfl,?_,?_⟩,rfl⟩
    · rw [Fin.cons_last]
      exact r.1.property.2.1
    · intro j
      cases j using Fin.cases with
      | zero =>
        change G.target (G.opposite r.2.val) = G.source (r.1.val 0) ∧ G.opposite (G.opposite r.2.val) ≠ r.1.val 0
        rw [PairedGraph.target,G.opposite_involutive]
        exact ⟨r.2.property.1.trans r.1.property.1.symm,r.2.property.2⟩
      | succ j => exact r.1.property.2.2 j
  left_inv r := by
    rcases r with ⟨⟨⟨a,ha⟩,f,hs,hv,ht⟩,h⟩
    apply Subtype.ext
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    change Fin.cons (G.opposite a) (Fin.tail f) = f
    exact (congrArg (fun x => Fin.cons x (Fin.tail f)) h).trans (Fin.cons_self_tail f)
  right_inv r := by
    rcases r with ⟨⟨f,h₁,h₂,h₃⟩,a,ha,hn⟩
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.splitPrependCard23 {V E : Type} [Fintype E] (G : PairedGraph V E)
    (u v : V) (k : ℕ) :
    Nat.card (Prepend23 G u v k) = Nat.card (NBRoute23 G u v (k+1)) +
      Nat.card {r : Prepend23 G u v k // G.opposite r.1.val = r.2.val 0} := by
  classical
  rw [Nat.card_congr (routePrependGood23 G u v k)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun r : Prepend23 G u v k => G.opposite r.1.val = r.2.val 0)).symm.trans (Nat.add_comm _ _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardBadOne23 {V E : Type} [Fintype E] [DecidableEq V] (G : PairedGraph V E)
    (u v : V) (d : ℕ) (hd : regular G d) :
    Nat.card {r : Prepend23 G u v 0 // G.opposite r.1.val = r.2.val 0} =
      if u = v then d else 0 := by
  classical
  rw [Nat.card_congr (routeBadOne23 G u v),Nat.card_eq_fintype_card,Fintype.card_subtype]
  split_ifs with he
  · subst v
    have hEq : Finset.univ.filter (fun x : E => G.source x = u ∧ u = u) = outgoing G u := by
      ext x
      simp [outgoing]
    rw [hEq,hd u]
  · simp [he]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardBadSucc23 {V E : Type} [Fintype E] (G : PairedGraph V E)
    (u v : V) (d k : ℕ) (hd : regular G d) :
    Nat.card {r : Prepend23 G u v (k+1) // G.opposite r.1.val = r.2.val 0} =
      Nat.card (NBRoute23 G u v k)*(d-1) := by
  classical
  rw [Nat.card_congr (routeBadSucc23 G u v k),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hCard (r : NBRoute23 G u v k) :
      Fintype.card {a : E // G.source a = u ∧ a ≠ r.val 0} = d-1 := by
    rw [Fintype.card_subtype]
    have filt : Finset.univ.filter (fun a : E => G.source a = u ∧ a ≠ r.val 0) =
        (outgoing G u).erase (r.val 0) := by
      ext a
      simp [outgoing,and_comm]
    rw [filt,Finset.card_erase_of_mem,hd u]
    simpa [outgoing] using r.property.1
  simp [hCard,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.irreducibleMatrixTwo23 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairedGraph V E) (d : ℕ) (hd : regular G d) :
    irreducibleWalkMatrix G 2 = adjacency G^2 - (d : ℝ) • 1 := by
  ext u v
  rw [pow_two]
  nth_rw 2 [←irreducibleMatrixOne23 G]
  rw [Matrix.sub_apply,adjacencyMulCard23 G u v 0,splitPrependCard23,cardBadOne23 G u v d hd,
    irreducibleMatrixCard23 G u v 1,Nat.cast_add,Matrix.smul_apply,Matrix.one_apply]
  split_ifs <;> simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.irreducibleMatrixStep23 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairedGraph V E) (d k : ℕ) (hd : regular G d) (hd₁ : 1 ≤ d) :
    irreducibleWalkMatrix G (k+3) = adjacency G * irreducibleWalkMatrix G (k+2) -
      ((d : ℝ)-1) • irreducibleWalkMatrix G (k+1) := by
  ext u v
  rw [Matrix.sub_apply, adjacencyMulCard23 G u v (k+1),splitPrependCard23,
    cardBadSucc23 G u v d k hd,irreducibleMatrixCard23 G u v (k+2), Matrix.smul_apply,
    irreducibleMatrixCard23 G u v k,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd₁,Nat.cast_one]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.traceConj23 {V : Type} [Fintype V] [DecidableEq V]
    (U : unitaryGroup V ℝ) (M : Matrix V V ℝ) :
    Matrix.trace (Unitary.conjStarAlgAut ℝ _ U M) = Matrix.trace M := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.polyTraceSpectrum23 {n : ℕ} {E : Type} [Fintype E]
    (G : PairedGraph (Fin n) E) (q : ℝ[X]) :
    Matrix.trace (aeval (adjacency G) q) = ∑ i : Fin n, q.eval (sortedSpectrum G i) := by
  classical
  let h := adjacencyHermitian G
  let D := Matrix.diagonal h.eigenvalues
  have hD : adjacency G = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary D := h.spectral_theorem
  let e := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) h.eigenvectorUnitary).toAlgEquiv.toAlgHom
  rw [hD]
  change Matrix.trace (aeval (e D) q) = _
  rw [Polynomial.aeval_algHom_apply e D q]
  change Matrix.trace (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (aeval D q)) = _
  rw [traceConj23]
  change Matrix.trace (aeval ((Matrix.diagonalAlgHom ℝ : (Fin n → ℝ) →ₐ[ℝ] _) h.eigenvalues) q) = _
  rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_pi_apply,Matrix.diagonalAlgHom_apply,
    Matrix.trace_diagonal]
  let pos : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  let π : Fin n ≃ Fin n := pos.trans (finCongr (Fintype.card_fin n))
  apply Fintype.sum_equiv π
  intro i
  change aeval (h.eigenvalues i) q =
    q.eval (h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (π i)))
  have hi : Fin.cast (Fintype.card_fin n).symm (π i) = pos i := Fin.ext rfl
  rw [hi,Polynomial.coe_aeval_eq_eval]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.aevalMatrix23 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairedGraph V E) (d : ℕ) (hd : regular G d) (hone : 1 < d) (k : ℕ) :
    irreducibleWalkMatrix G (k+1) = aeval (adjacency G) (q23 (d : ℝ) (k+1)) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [qOne23,aeval_X,irreducibleMatrixOne23 G]
  | one =>
    rw [qTwo23 (d : ℝ) (by exact_mod_cast hone),map_sub,map_pow,aeval_X,aeval_C,
      irreducibleMatrixTwo23 G d hd,Algebra.algebraMap_eq_smul_one]
  | more k h₁ h₂ =>
    have hr : q23 (d : ℝ) (k+3) = X*q23 (d : ℝ) (k+2)-C ((d : ℝ)-1)*q23 (d : ℝ) (k+1) := rfl
    change irreducibleWalkMatrix G (k+3) = aeval (adjacency G) (q23 (d : ℝ) (k+3))
    rw [irreducibleMatrixStep23 G d k hd (le_of_lt hone),h₁,h₂,hr,map_sub,map_mul,map_mul,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveLemma23 : lemma23 := by
  classical
  intro s n hs p k hk
  let G := permutationGraph p
  have hd : 1 < 2*s := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  dsimp only
  have hMatrix := aevalMatrix23 G (2*s) (permutationsRegular p) hd j
  push_cast at hMatrix
  refine ⟨hMatrix,irreducibleTraceDiagonal23 G _,?_,?_⟩
  · rw [irreducibleTraceDiagonal23 G,hMatrix,polyTraceSpectrum23]
  · intro θ hθ
    simpa only [Friedman0405020ChebyshevReadback.trig23,Nat.succ_eq_add_one,mul_div_assoc] using
      qTrig23 (2*s : ℝ) θ (by exact_mod_cast hd) hθ (j+1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.natDegreeQ23 (d : ℝ) (k : ℕ) :
    (q23 d k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [q23]
  | one => simp [qOne23]
  | more k h₁ h₂ =>
    have hNe : q23 d (k+1) ≠ 0 := fun h => by rw [h,natDegree_zero] at h₂; omega
    have hA : (X*q23 d (k+1)).natDegree = k+2 := by rw [natDegree_X_mul hNe,h₂]
    have hB : (C (d-1)*q23 d k).natDegree ≤ k := (natDegree_C_mul_le _ _).trans_eq h₁
    rw [q23,natDegree_sub_eq_left_of_natDegree_lt (by rw [hA]; omega),hA]


open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.lemma23Full : Prop :=
  lemma23 ∧ ∀ s : ℕ, 2 ≤ s →
    let d : ℝ := 2*s
    q23 d 1 = X ∧ q23 d 2 = X^2-C d ∧
    (∀ k : ℕ, (q23 d (k+3)) = X*q23 d (k+2)-C (d-1)*q23 d (k+1)) ∧
    (∀ k : ℕ, 0 < k → (q23 d k).natDegree = k ∧
      Continuous (fun θ : ℝ => (q23 d k).eval (2*Real.sqrt (d-1)*Real.cos θ)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveLemma23Full : lemma23Full := by
  refine ⟨proveLemma23,?_⟩
  intro s hs
  have hd : 1 < (2*s : ℝ) := by
    exact_mod_cast (show 1 < 2*s by omega)
  refine ⟨qOne23 _,qTwo23 _ hd,fun k => ?_,fun k _ => ?_⟩
  · rfl
  · exact ⟨natDegreeQ23 _ k,
      (q23 (2*s : ℝ) k).continuous.comp (continuous_const.mul Real.continuous_cos)⟩







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.supportedCycle {A : Type} (S : Finset A) (p : Perm A) : Prop :=
  p.IsCycleOn (S : Set A) ∧ ∀ x ∉ S, p x = x

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.supportedCycle_iff_support {A : Type} [Fintype A] [DecidableEq A]
    {S : Finset A} {p : Perm A} (hS : 1 < S.card) :
    supportedCycle S p ↔ p.IsCycle ∧ p.support = S := by
  have hNontriv : (S : Set A).Nontrivial := Finset.one_lt_card.mp hS
  constructor
  · intro h
    have hsupp : p.support = S := by
      ext x
      rw [Equiv.Perm.mem_support]
      exact ⟨fun hm => by by_contra hw; exact hm (h.2 x hw), fun hm => h.1.apply_ne hNontriv hm⟩
    refine ⟨(isCycle_iff_exists_isCycleOn).2 ⟨S,hNontriv,h.1,?_⟩,hsupp⟩
    intro x hx
    exact hsupp ▸ Equiv.Perm.mem_support.mpr hx
  · rintro ⟨hp,hsupp⟩
    refine ⟨?_,fun x hx => Equiv.Perm.notMem_support.mp (hsupp.symm ▸ hx)⟩
    convert hp.isCycleOn using 1
    ext x
    simp [←hsupp]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.swapLeft_fixed_iff {A : Type} [DecidableEq A] (p : Perm A) (x z : A)
    (hx : p x ≠ x) (hx₂ : p (p x) ≠ x) :
    ((swap x (p x))*p) z = z ↔ p z = z ∨ z = x := by
  constructor
  · intro hz
    by_cases hz₁ : z = x
    · exact Or.inr hz₁
    by_cases hz₂ : p z = x
    · left
      have he : p x = z := by simpa [Equiv.Perm.mul_apply,hz₂] using hz
      exact False.elim (hx₂ (he ▸ hz₂))
    · left
      have hz₃ : p z ≠ p x := p.injective.ne hz₁
      simpa [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne hz₂ hz₃] using hz
  · rintro (hz | rfl)
    · have hz₁ : z ≠ x := fun h => hx (h ▸ hz)
      have h₁ : p z ≠ x := fun h => hz₁ (hz.symm.trans h)
      have h₂ : p z ≠ p x := p.injective.ne hz₁
      rw [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne h₁ h₂,hz]
    · simp [Equiv.Perm.mul_apply]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.supportedCycle_remove {A : Type} [Fintype A] [DecidableEq A]
    {S : Finset A} {p : Perm A} (hp : supportedCycle S p) (hS : 1 < S.card)
    {x : A} (hx : x ∈ S) : supportedCycle (S.erase x) (swap x (p x) * p) := by
  obtain ⟨hc,hsupp⟩ := (supportedCycle_iff_support hS).mp hp
  have hne := Equiv.Perm.mem_support.mp (hsupp.symm ▸ hx)
  by_cases hx₂ : p (p x) = x
  · have hswap := hc.eq_swap_of_apply_apply_eq_self hne hx₂
    have hpair : S = {x,p x} := by
      rw [←hsupp]
      nth_rw 1 [hswap]
      exact Equiv.Perm.support_swap hne.symm
    have herase : S.erase x = {p x} := by
      ext z
      simp [hpair]
      intro hz
      exact hz.symm ▸ hne
    rw [herase,show swap x (p x)*p = 1 by rw [←hswap]; rw [hswap,swap_mul_self]]
    exact ⟨by simp,fun _ _ => rfl⟩
  · have hcycl := hc.swap_mul hne hx₂
    have hsupp' : (swap x (p x)*p).support = S.erase x := by
      ext z
      rw [Equiv.Perm.mem_support,Finset.mem_erase,←hsupp,Equiv.Perm.mem_support]
      exact (not_congr (swapLeft_fixed_iff p x z hne hx₂)).trans (by tauto)
    refine ⟨?_,fun z hz => Equiv.Perm.notMem_support.mp (hsupp'.symm ▸ hz)⟩
    convert hcycl.isCycleOn using 1
    ext z
    simp [←hsupp']

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sameCycle_contractStep {A : Type} [DecidableEq A] (p : Perm A) (x z : A) :
    p.SameCycle z ((swap x (p x)*p) z) := by
  by_cases hx : p x = x
  · simpa [hx] using (Equiv.Perm.SameCycle.refl p z)
  by_cases hz : p z = x
  · rw [Equiv.Perm.mul_apply,hz,swap_apply_left]
    exact (Equiv.Perm.sameCycle_apply_right.2 (by rw [←hz]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)))
  by_cases hz₂ : p z = p x
  · have he := p.injective hz₂
    subst z
    rw [Equiv.Perm.mul_apply,swap_apply_right]
  · rw [Equiv.Perm.mul_apply,swap_apply_of_ne_of_ne hz hz₂]
    exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.supportedCycle_insert {A : Type} [Fintype A] [DecidableEq A]
    {S : Finset A} {q : Perm A} {x y : A} (hx : x ∈ S) (hy : y ∈ S.erase x)
    (hq : supportedCycle (S.erase x) q) :
    supportedCycle S (swap x y*q) := by
  have hyx := (Finset.mem_erase.mp hy).1
  let p := swap x y*q
  have hqx : q x = x := hq.2 x (by simp)
  have hpx : p x = y := by simp [p,Equiv.Perm.mul_apply,hqx]
  have hfold : swap x (p x)*p = q := by
    rw [hpx,show p = swap x y*q by rfl,←mul_assoc,swap_mul_self,one_mul]
  have hfixed (z : A) (hz : z ∉ S) : p z = z := by
    have hqz := hq.2 z (fun hw => hz (Finset.mem_of_mem_erase hw))
    rw [show p z = swap x y (q z) by rfl,hqz,swap_apply_of_ne_of_ne]
    · exact ne_of_mem_of_not_mem hx hz |>.symm
    · exact ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hy) hz |>.symm
  have hqpow (z : A) (i : ℕ) : p.SameCycle z ((q^i) z) := by
    induction i with
    | zero => simpa using (Equiv.Perm.SameCycle.refl (f := p) z)
    | succ i hi =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hi.trans (by simpa only [hfold] using sameCycle_contractStep p x ((q^i) z))
  have hconn (z : A) (hz : z ∈ S) : p.SameCycle x z := by
    by_cases hzx : z = x
    · subst z
      exact .refl _ _
    · obtain ⟨i,hi⟩ := hq.1.exists_pow_eq' (S.erase x).finite_toSet hy (Finset.mem_erase.mpr ⟨hzx,hz⟩)
      rw [←hi]
      exact (by rw [←hpx]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
        : p.SameCycle x y).trans (hqpow y i)
  refine ⟨⟨?_,fun z hz w hw => (hconn z hz).symm.trans (hconn w hw)⟩,hfixed⟩
  exact p.bijOn fun z => by
    constructor
    · intro hpz
      by_contra h
      rw [hfixed z h] at hpz
      exact h hpz
    · intro hz
      by_contra h
      have hh := hfixed (p z) h
      have he := p.injective hh
      exact h (he.symm ▸ hz)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.restrictSupportedCycle {A : Type} [DecidableEq A] (S : Finset A) :
    {p : Perm A // supportedCycle S p} ≃ {q : Perm (↑S : Type) // q.IsCycleOn Set.univ} := by
  classical
  refine ⟨fun p => ⟨p.val.subtypePerm (fun _ => p.property.1.apply_mem_iff),
      p.property.1.subtypePerm⟩, ?_, ?_, ?_⟩
  · intro q
    refine ⟨q.val.ofSubtype, ?_, ?_⟩
    · have h := q.property.extendDomain (Equiv.refl (↑S : Type))
      have hImage :
          ((↑) ∘ (Equiv.refl (↑S : Type))) '' (Set.univ : Set (↑S : Type)) = (S : Set A) := by
        ext x
        constructor
        · rintro ⟨y,_,rfl⟩
          exact y.property
        · intro hx
          exact ⟨⟨x,hx⟩,Set.mem_univ _,rfl⟩
      rw [hImage] at h
      exact h
    · exact fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem q.val hx
  · intro p
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_subtypePerm (fun _ => p.property.1.apply_mem_iff) (fun x hx => by
      by_contra hn
      exact hx (p.property.2 x hn))
  · intro q
    apply Subtype.ext
    ext x
    exact Equiv.Perm.ofSubtype_apply_of_mem q.val x.property

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardSupportedCycles {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : 0 < S.card) :
    Nat.card {p : Perm A // supportedCycle S p} = (S.card-1).factorial := by
  classical
  rw [Nat.card_congr (restrictSupportedCycle S)]
  by_cases h : 1 < S.card
  · have hN : 2 ≤ Fintype.card (↑S : Type) := by
      rw [Fintype.card_coe]
      omega
    let B := (↑S : Type)
    let m := Fintype.card B
    let C : Finset (Perm B) := Finset.univ.filter (fun p => p.cycleType = {m})
    have equiv : {q : Perm B // q.IsCycleOn Set.univ} ≃ (↑C : Type) := by
      refine Equiv.subtypeEquivRight ?_
      intro q
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
      have hc (p : Perm B) : supportedCycle (Finset.univ : Finset B) p ↔ p.IsCycleOn Set.univ := by
        simp [supportedCycle]
      have heq := supportedCycle_iff_support (p := q) (S := (Finset.univ : Finset B)) (by
        rw [Finset.card_univ]
        change 1 < Fintype.card (↑S : Type)
        omega)
      rw [←hc,heq]
      constructor
      · rintro ⟨hq,hs⟩
        rw [hq.cycleType,hs,Finset.card_univ]
      · intro hq
        have hcyc : q.IsCycle := by
          rw [←Equiv.Perm.card_cycleType_eq_one,hq]
          rfl
        refine ⟨hcyc,Finset.eq_univ_of_card _ ?_⟩
        simpa [hcyc.cycleType,m] using hq
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]
    have h2 : 2 ≤ m := hN
    have hh := Equiv.Perm.card_of_cycleType_singleton (α := B) h2 (le_refl m)
    rw [Nat.choose_self,mul_one] at hh
    simpa [C,m,B] using hh
  · have hc : S.card = 1 := by omega
    let : Subsingleton (↑S : Type) := Fintype.card_le_one_iff_subsingleton.mp (by simp [hc])
    let : Unique {q : Perm (↑S : Type) // q.IsCycleOn Set.univ} :=
      ⟨⟨⟨1,Equiv.Perm.isCycleOn_of_subsingleton _ _⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp [hc]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.matchingCycleChoices {A : Type} (S T : Finset A) (p₀ : Perm A) : Type :=
  {p : Perm A // supportedCycle S p ∧ ∀ x ∈ T, p x = p₀ x}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.cycleChoiceRemove {A : Type} [Fintype A] [DecidableEq A]
    (S T : Finset A) (p₀ : Perm A) (h₀ : supportedCycle S p₀) (x : A)
    (hx : x ∈ S) (hS : 1 < S.card) :
    matchingCycleChoices S (insert x T) p₀ ≃
      matchingCycleChoices (S.erase x) T (swap x (p₀ x)*p₀) := by
  have hny : p₀ x ≠ x := h₀.1.apply_ne (Finset.one_lt_card.mp hS) hx
  have hy : p₀ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hny,h₀.1.1.mapsTo hx⟩
  let σ := swap x (p₀ x)
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    have he := p.property.2 x (Finset.mem_insert_self _ _)
    refine ⟨σ*p.val, ?_,?_⟩
    · simpa only [σ,←he] using supportedCycle_remove p.property.1 hS hx
    · intro z hz
      simp only [Equiv.Perm.mul_apply,σ,p.property.2 z (Finset.mem_insert_of_mem hz)]
  · intro q
    refine ⟨σ*q.val, supportedCycle_insert hx hy q.property.1,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      rw [Equiv.Perm.mul_apply,q.property.1.2 x (by simp),swap_apply_left]
    · rw [Equiv.Perm.mul_apply,q.property.2 z hz,Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_self _ _ _
  · intro p
    apply Subtype.ext
    change σ*(σ*p.val) = p.val
    simp [σ,←mul_assoc]
  · intro q
    apply Subtype.ext
    change σ*(σ*q.val) = q.val
    simp [σ,←mul_assoc]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Equiv Equiv.Perm in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardMatchingCycleChoices {A : Type} [Fintype A] [DecidableEq A]
    (S T : Finset A) (p₀ : Perm A) (h₀ : supportedCycle S p₀) (hT : T ⊆ S) (hSize : T.card < S.card) :
    Nat.card (matchingCycleChoices S T p₀) = (S.card-T.card-1).factorial := by
  induction T using Finset.induction_on generalizing S p₀ with
  | empty =>
    simpa [matchingCycleChoices] using cardSupportedCycles S (by simpa using hSize)
  | @insert x T hxT ih =>
    have hx : x ∈ S := hT (Finset.mem_insert_self _ _)
    have hS : 1 < S.card := by rw [Finset.card_insert_of_notMem hxT] at hSize; omega
    have ht : T ⊆ S.erase x := fun z hz =>
      Finset.mem_erase.mpr ⟨fun he => hxT (he ▸ hz), hT (Finset.mem_insert_of_mem hz)⟩
    rw [Nat.card_congr (cycleChoiceRemove S T p₀ h₀ x hx hS),
      ih (S.erase x) (swap x (p₀ x)*p₀) (supportedCycle_remove h₀ hS hx) ht]
    · rw [Finset.card_erase_of_mem hx,Finset.card_insert_of_notMem hxT]
      congr 1
      omega
    · rw [Finset.card_erase_of_mem hx,Finset.card_insert_of_notMem hxT] at *
      omega




open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fullCycle_iff_supported {n : ℕ} (p : Equiv.Perm (Fin n)) :
    isFullCycle p ↔ supportedCycle Finset.univ p := by
  constructor
  · intro h
    refine ⟨⟨p.bijOn (fun _ => by simp),?_⟩,by simp⟩
    intro x _ y _
    obtain ⟨k,hk⟩ := h x y
    exact ⟨k,by simpa only [zpow_natCast] using hk⟩
  · intro h x y
    exact h.1.exists_pow_eq' (Finset.finite_toSet Finset.univ) (Finset.mem_univ x) (Finset.mem_univ y)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardFullCycle {n : ℕ} (hn : 0 < n) :
    Nat.card {p : Equiv.Perm (Fin n) // isFullCycle p} = (n-1).factorial := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fullCycle_iff_supported)]
  simpa using cardSupportedCycles (Finset.univ : Finset (Fin n)) (by simpa using hn)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardConstrainedCycle {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (ι : Fin v ↪ Fin n) (j : Fin s) (hJ : formMultiplicity F j < n)
    (p₀ : Equiv.Perm (Fin n)) (h₀ : isFullCycle p₀) (hMono : formMonoConstraint F ι j p₀) :
    Nat.card {p : Equiv.Perm (Fin n) // isFullCycle p ∧ formMonoConstraint F ι j p} =
      (n-formMultiplicity F j-1).factorial := by
  classical
  let u := fun i : {i : Fin e // (F.label i).1 = j} => ι (F.input i)
  let T := Finset.univ.image u
  have hT : T.card = formMultiplicity F j := by
    have hu : Function.Injective u := ι.injective.comp (formInput_injective F hF j)
    rw [show T = Finset.univ.image u from rfl,Finset.card_image_of_injective _ hu,Finset.card_univ]
    exact Fintype.subtype_card _ (fun x => by simp)
  let c : {p : Equiv.Perm (Fin n) // isFullCycle p ∧ formMonoConstraint F ι j p} ≃
      matchingCycleChoices Finset.univ T p₀ := by
    refine Equiv.subtypeEquivRight ?_
    intro p
    rw [fullCycle_iff_supported]
    apply and_congr_right
    intro _
    constructor
    · intro hh x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hh i).trans (hMono i).symm
    · intro hh i
      exact (hh (u i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).trans (hMono i)
  rw [Nat.card_congr c,cardMatchingCycleChoices Finset.univ T p₀
    ((fullCycle_iff_supported p₀).mp h₀) (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hT]
  simpa [hT] using hJ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fullCycleUnderConj {n : ℕ} (p a : Equiv.Perm (Fin n)) (hp : isFullCycle p) :
    isFullCycle (a*p*a⁻¹) := by
  rw [fullCycle_iff_supported]
  have hconj := ((fullCycle_iff_supported p).mp hp).1.conj (g := a)
  refine ⟨?_,by simp⟩
  simpa using hconj

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.existsCycleConstraints {s v e n : ℕ} (F : Form s v e)
    (h : ∃ p : Fin s → Equiv.Perm (Fin n), (∀ j, isFullCycle (p j)) ∧
      (Form.tagged F).includes (taggedPermutationGraph p)) (ι : Fin v ↪ Fin n) :
    ∃ q : Fin s → Equiv.Perm (Fin n), (∀ j, isFullCycle (q j)) ∧ formPermConstraint F q ι := by
  obtain ⟨p,hp,fv,fe,_,hfe⟩ := h
  let I : LabelInclusion (Form.tagged F) (taggedPermutationGraph p) :=
    ⟨fv,fe,(fun a => (hfe a).2.1),(fun a => (hfe a).2.2.1),(fun a => (hfe a).2.2.2)⟩
  have hI := formConstraintOfInclusion F p I
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_extending_pair (I.vertices : Fin v → Fin n)
    (ι : Fin v → Fin n) I.vertices.injective ι.injective
  refine ⟨fun j => a*p j*a⁻¹, fun j => fullCycleUnderConj (p j) a (hp j),?_⟩
  intro i
  change (a*p (F.label i).1*a⁻¹) (ι (F.input i)) = ι (F.output i)
  rw [←ha (F.input i),←ha (F.output i)]
  simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,hI i]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.CyclicSample (s n : ℕ) :=
  {p : Fin s → Equiv.Perm (Fin n) // ∀ j, isFullCycle (p j)}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.CyclicRestriction {s v e n : ℕ} (F : Form s v e) (ι : Fin v ↪ Fin n) :=
  {p : CyclicSample s n // formPermConstraint F p.val ι}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardCyclicSample {s n : ℕ} (hn : 0 < n) :
    Nat.card (CyclicSample s n) = ∏ _ : Fin s, (n-1).factorial := by
  classical
  rw [Nat.card_congr Equiv.subtypePiEquivPi,Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun _ _ => by rw [←Nat.card_eq_fintype_card,cardFullCycle hn])

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardCyclicRestriction {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (h : ∃ p : Fin s → Equiv.Perm (Fin n), (∀ j, isFullCycle (p j)) ∧
      (Form.tagged F).includes (taggedPermutationGraph p))
    (hJ : ∀ j, formMultiplicity F j < n) (ι : Fin v ↪ Fin n) :
    Nat.card (CyclicRestriction F ι) = ∏ j, (n-formMultiplicity F j-1).factorial := by
  classical
  obtain ⟨p₀,h₀,hm⟩ := existsCycleConstraints F h ι
  have hm₀ := (formConstraint_iff_mono F p₀ ι).mp hm
  let changePi : CyclicRestriction F ι ≃ ∀ j : Fin s,
      {q : Equiv.Perm (Fin n) // isFullCycle q ∧ formMonoConstraint F ι j q} := by
    refine ⟨
      fun a j => ⟨a.val.val j,a.val.property j,(formConstraint_iff_mono F a.val.val ι).mp a.property j⟩,
      fun a => ⟨⟨fun j => (a j).val,fun j => (a j).property.1⟩,
        (formConstraint_iff_mono F (fun j => (a j).val) ι).mpr (fun j => (a j).property.2)⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),
      fun _ => funext (fun _ => Subtype.ext rfl)⟩
  rw [Nat.card_congr changePi,Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _ => by rw [←Nat.card_eq_fintype_card,
    cardConstrainedCycle F hF ι j (hJ j) (p₀ j) (h₀ j) (hm₀ j)])

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation69 : equation69 := by
  classical
  intro s n v e _ hn _ F hF hJ hex
  let A := fun p : CyclicSample s n => LabelInclusion (Form.tagged F) (taggedPermutationGraph p.val)
  let B := fun ι : Fin v ↪ Fin n => CyclicRestriction F ι
  let fintypeA (p : CyclicSample s n) : Fintype (A p) :=
    Fintype.ofEquiv _ (formInclusionEquiv F hF p.val).symm
  let e₀ : (Σ p, A p) ≃ Σ ι, B ι :=
    by
      refine (Equiv.sigmaCongrRight (fun p : CyclicSample s n => formInclusionEquiv F hF p.val)).trans ?_
      exact ⟨fun ⟨p,ι,h⟩ => ⟨ι,p,h⟩, fun ⟨ι,p,h⟩ => ⟨p,ι,h⟩,
        fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
  have hCount := Fintype.card_congr e₀
  rw [Fintype.card_sigma,Fintype.card_sigma] at hCount
  have hB (ι : Fin v ↪ Fin n) :
      Fintype.card (B ι) = ∏ j, (n-formMultiplicity F j-1).factorial := by
    rw [←Nat.card_eq_fintype_card]
    exact cardCyclicRestriction F hF hex hJ ι
  simp only [hB,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin] at hCount
  let Ω := (Finset.univ : Finset (Fin s → Equiv.Perm (Fin n))).filter (fun p => ∀ j, isFullCycle (p j))
  let η : (↑Ω : Type) ≃ CyclicSample s n := Equiv.subtypeEquivRight (fun p => by simp [Ω])
  have hDen : Ω.card = ∏ _ : Fin s, (n-1).factorial := by
    rw [←Fintype.card_coe,Fintype.card_congr η,←Nat.card_eq_fintype_card,cardCyclicSample hn]
  have hNum : (∑ p ∈ Ω, inclusionCount (Form.tagged F) (taggedPermutationGraph p)) = ∑ p, Fintype.card (A p) := by
    rw [←Finset.sum_attach]
    apply Fintype.sum_equiv η
    intro p
    exact @Nat.card_eq_fintype_card (A (η p)) (fintypeA (η p))
  change (∑ p ∈ Ω, (inclusionCount (Form.tagged F) (taggedPermutationGraph p) : ℝ))/Ω.card = _
  rw [←Nat.cast_sum,hNum,hCount,hDen,Finset.prod_div_distrib,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
  push_cast
  ring







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.visits24 {m : ℕ} {A : Type} (f : Fin m → A) (a : A) : Finset (Fin m) :=
  open Classical in Finset.univ.filter (fun i => f i = a)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.memVisits24 {m : ℕ} {A : Type} (f : Fin m → A) (a : A) (i : Fin m) :
    i ∈ visits24 f a ↔ f i = a := by
  classical
  simp [visits24]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.first24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) : Fin m :=
  (visits24 f (f i)).min' ⟨i,(memVisits24 f (f i) i).mpr rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstValue24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    f (first24 f i) = f i :=
  (memVisits24 f (f i) (first24 f i)).mp (Finset.min'_mem _ _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstMinimal24 {m : ℕ} {A : Type} (f : Fin m → A)
    (i j : Fin m) (h : f j = f i) : first24 f i ≤ j :=
  Finset.min'_le _ _ ((memVisits24 f (f i) j).mpr h)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstEqual24 {m : ℕ} {A : Type} (f : Fin m → A) (i j : Fin m) :
    first24 f i = first24 f j ↔ f i = f j := by
  constructor
  · intro h
    rw [← firstValue24 f i, ← firstValue24 f j, h]
  · intro h
    apply le_antisymm
    · exact firstMinimal24 f i _ ((firstValue24 f j).trans h.symm)
    · exact firstMinimal24 f j _ ((firstValue24 f i).trans h)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.reps24 {m : ℕ} {A : Type} (f : Fin m → A) : Finset (Fin m) :=
  Finset.univ.image (first24 f)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.index24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) : Fin (reps24 f).card :=
  ((reps24 f).orderIsoOfFin rfl).symm ⟨first24 f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.rep24 {m : ℕ} {A : Type} (f : Fin m → A) : Fin (reps24 f).card ↪o Fin m :=
  (reps24 f).orderEmbOfFin rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.repIndex24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    rep24 f (index24 f i) = first24 f i := by
  unfold rep24 index24
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstRep24 {m : ℕ} {A : Type} (f : Fin m → A) (j : Fin (reps24 f).card) :
    first24 f (rep24 f j) = rep24 f j := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem (reps24 f) rfl j)
  change first24 f i = rep24 f j at hi
  rw [← hi]
  exact (firstEqual24 f _ _).mpr (firstValue24 f i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.indexRep24 {m : ℕ} {A : Type} (f : Fin m → A) (j : Fin (reps24 f).card) :
    index24 f (rep24 f j) = j :=
  (rep24 f).injective ((repIndex24 _ _).trans (firstRep24 _ _))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.indexEq24 {m : ℕ} {A : Type} (f : Fin m → A) (i j : Fin m) :
    index24 f i = index24 f j ↔ f i = f j := by
  rw [← (rep24 f).injective.eq_iff, repIndex24, repIndex24, firstEqual24]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.indexFirst24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    index24 f (first24 f i) = index24 f i :=
  (indexEq24 f _ _).mpr (firstValue24 f i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.naming24 {m : ℕ} {A : Type} (f : Fin m → A) : Fin (reps24 f).card ↪ A where
  toFun j := f (rep24 f j)
  inj' := by
    intro i j h
    have he := (indexEq24 f _ _).mpr h
    rwa [indexRep24,indexRep24] at he

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.namingIndex24 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    naming24 f (index24 f i) = f i := by
  change f (rep24 f (index24 f i)) = _
  rw [repIndex24,firstValue24 f i]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.writtenFirst24 {m r : ℕ} {A : Type} (f : Fin m → A) (a : Fin r ↪ A)
    (g : Fin m → Fin r) (u : Fin r → Fin m)
    (h : ∀ i, a (g i) = f i) (hu : ∀ j, g (u j) = j)
    (hMin : ∀ j i, g i = j → u j ≤ i) (hMono : StrictMono u) :
    ∃ (hr : (reps24 f).card = r), ∀ j, rep24 f (Fin.cast hr.symm j) = u j := by
  have hFirst (i : Fin m) : first24 f i = u (g i) := by
    apply le_antisymm
    · exact firstMinimal24 f i _ (by rw [← h,hu,h])
    · apply hMin
      apply a.injective
      rw [h (first24 f i),h i,firstValue24 f i]
  have hImage : Finset.univ.image u = reps24 f := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨u j,Finset.mem_univ _,by rw [hFirst,hu,hj]⟩
    · intro hi
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨g j,Finset.mem_univ _,(hFirst j).symm.trans hj⟩
  have hr : (reps24 f).card = r := by
    rw [← hImage, Finset.card_image_of_injective _ hMono.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hr,?_⟩
  have hUnique := Finset.orderEmbOfFin_unique hr (f := u) (fun j =>
    hImage ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩) hMono
  intro j
  rw [congrFun hUnique j]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).2 rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.walkConstraints24 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (x : WalkPair s n k) : Prop :=
  ∀ i, p (x.1 i).1 (source x.1 x.2 i) = target x.1 x.2 i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.edgeKey24 {s n k : ℕ} (x : WalkPair s n k) (i : Fin k) : Fin s × Fin n :=
  ((x.1 i).1, source x.1 x.2 i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.numberedForm24 {s n k : ℕ} (x : WalkPair s n k) :
    Form s (reps24 x.2).card (reps24 (edgeKey24 x)).card where
  src e := index24 x.2 (rep24 (edgeKey24 x) e).castSucc
  dst e := index24 x.2 (rep24 (edgeKey24 x) e).succ
  label e := x.1 (rep24 (edgeKey24 x) e)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.numberedWalk24 {s n k : ℕ} (x : WalkPair s n k) :
    FormWalk (reps24 x.2).card (reps24 (edgeKey24 x)).card k :=
  (index24 x.2,fun i => ⟨index24 (edgeKey24 x) i,
    (x.1 i).2 != (x.1 (first24 (edgeKey24 x) i)).2⟩)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.traceNumbered24 {s n k : ℕ} (x : WalkPair s n k) (i : Fin k) :
    ((numberedForm24 x).trace (numberedWalk24 x)).1 i = x.1 i := by
  have hs := congrArg Prod.fst (firstValue24 (edgeKey24 x) i)
  change (x.1 (first24 (edgeKey24 x) i)).1 = (x.1 i).1 at hs
  apply Prod.ext
  · simpa only [Form.trace,numberedForm24,numberedWalk24,repIndex24] using hs
  · simp only [Form.trace,numberedForm24,numberedWalk24,repIndex24]
    cases (x.1 i).2 <;> cases (x.1 (first24 (edgeKey24 x) i)).2 <;> rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberedEndpoints24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {x : WalkPair s n k} (h : walkConstraints24 p x) {i j : Fin k}
    (he : edgeKey24 x i = edgeKey24 x j) :
    source x.1 x.2 i = source x.1 x.2 j ∧ target x.1 x.2 i = target x.1 x.2 j := by
  have hs := congrArg Prod.snd he
  change source x.1 x.2 i = source x.1 x.2 j at hs
  have hg := congrArg Prod.fst he
  change (x.1 i).1 = (x.1 j).1 at hg
  refine ⟨hs,?_⟩
  rw [← h i, ← h j, hg, hs]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberedLegal24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {x : WalkPair s n k} (h : walkConstraints24 p x) :
    (numberedForm24 x).legal (numberedWalk24 x) := by
  refine ⟨?_,?_,⟨rep24 x.2,(rep24 x.2).strictMono,?_⟩,
    ⟨rep24 (edgeKey24 x),(rep24 (edgeKey24 x)).strictMono,?_⟩⟩
  · have hm : first24 x.2 0 = 0 := Fin.le_zero_iff.mp (firstMinimal24 x.2 0 0 rfl)
    have hc : 0 < (reps24 x.2).card := Nat.zero_lt_of_lt (index24 x.2 0).isLt
    have hrep : rep24 x.2 ⟨0,hc⟩ = 0 := by
      apply Fin.le_zero_iff.mp
      rw [← hm, ← repIndex24]
      exact (rep24 x.2).monotone (by exact Nat.zero_le _)
    have he := (rep24 x.2).injective ((repIndex24 x.2 0).trans (hm.trans hrep.symm))
    exact congrArg Fin.val he
  · intro i
    have he := numberedEndpoints24 h (firstValue24 (edgeKey24 x) i)
    change source x.1 x.2 (first24 (edgeKey24 x) i) = source x.1 x.2 i ∧
      target x.1 x.2 (first24 (edgeKey24 x) i) = target x.1 x.2 i at he
    simp only [numberedWalk24,numberedForm24,repIndex24]
    cases h₁ : (x.1 i).2 <;> cases h₂ : (x.1 (first24 (edgeKey24 x) i)).2 <;>
      simp [source,target,h₁,h₂] at he <;>
      simp [h₁,h₂,indexEq24,he.1.symm,he.2.symm]
  · intro v
    refine ⟨indexRep24 _ _,?_⟩
    intro i hi
    change index24 x.2 i = v at hi
    rw [← hi,repIndex24]
    exact firstMinimal24 x.2 i i rfl
  · intro e
    refine ⟨?_,?_⟩
    · simp [numberedWalk24,indexRep24,firstRep24]
    · intro i hi
      change index24 (edgeKey24 x) i = e at hi
      rw [← hi,repIndex24]
      exact firstMinimal24 _ i i rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.satisfying24 {s n k : ℕ} (x : WalkPair s n k) (j : Fin s)
    (g : Equiv.Perm (Fin n)) :
    g ∈ satisfying x.1 x.2 j ↔
      ∀ i, (x.1 i).1 = j → g (source x.1 x.2 i) = target x.1 x.2 i := by
  classical
  simp [satisfying, stepPositions]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.positiveConstraints24 {s n k : ℕ} (x : WalkPair s n k) :
    0 < walkProbability x.1 x.2 ↔ ∃ p, walkConstraints24 p x := by
  classical
  constructor
  · intro h
    have he (j : Fin s) : (satisfying x.1 x.2 j).Nonempty := by
      by_contra! hEmpty
      have hz : (satisfying x.1 x.2 j).card = 0 :=
        Finset.card_eq_zero.mpr hEmpty
      have he : walkProbability x.1 x.2 = 0 := by
        unfold walkProbability
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hz,Nat.cast_zero,zero_div]
      exact h.ne' he
    choose f hf using he
    exact ⟨f,fun i => (satisfying24 x _ _).mp (hf _) i rfl⟩
  · rintro ⟨p,hp⟩
    apply Finset.prod_pos
    intro j _
    apply div_pos _ (by positivity)
    have hne : (satisfying x.1 x.2 j).Nonempty :=
      ⟨p j,(satisfying24 x j (p j)).mpr (fun i hi => hi ▸ hp i)⟩
    exact_mod_cast hne.card_pos

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.liftWalk24 {s v n k : ℕ} (x : WalkPair s v k) (a : Fin v ↪ Fin n) :
    WalkPair s n k := (x.1, a ∘ x.2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftSource24 {s v n k : ℕ} (x : WalkPair s v k) (a : Fin v ↪ Fin n)
    (i : Fin k) : source (liftWalk24 x a).1 (liftWalk24 x a).2 i = a (source x.1 x.2 i) := by
  cases h : (x.1 i).2 <;> simp [liftWalk24, source, h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftTarget24 {s v n k : ℕ} (x : WalkPair s v k) (a : Fin v ↪ Fin n)
    (i : Fin k) : target (liftWalk24 x a).1 (liftWalk24 x a).2 i = a (target x.1 x.2 i) := by
  cases h : (x.1 i).2 <;> simp [liftWalk24, target, h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.restrictPositive24 {s v n k : ℕ} (x : WalkPair s v k) (a : Fin v ↪ Fin n)
    (p : Fin s → Equiv.Perm (Fin n)) (hp : walkConstraints24 p (liftWalk24 x a)) :
    0 < walkProbability x.1 x.2 := by
  classical
  have hp' (i : Fin k) :
      p (x.1 i).1 (a (source x.1 x.2 i)) = a (target x.1 x.2 i) := by
    have hh := hp i
    rwa [liftSource24,liftTarget24] at hh
  have hex (j : Fin s) : ∃ q : Equiv.Perm (Fin v),
      ∀ i, (x.1 i).1 = j → q (source x.1 x.2 i) = target x.1 x.2 i := by
    let U : Type := {u : Fin v // ∃ i : Fin k, (x.1 i).1 = j ∧ source x.1 x.2 i = u}
    let ii (u : U) := Classical.choose u.property
    have hi (u : U) : (x.1 (ii u)).1 = j ∧ source x.1 x.2 (ii u) = u :=
      Classical.choose_spec u.property
    let g (u : U) := target x.1 x.2 (ii u)
    have hg (u : U) : p j (a u) = a (g u) := by
      simpa only [(hi u).1,(hi u).2,g] using hp' (ii u)
    have hinj : Function.Injective g := fun u v h =>
      Subtype.ext (a.injective ((p j).injective ((hg u).trans ((congrArg a h).trans (hg v).symm))))
    obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair Subtype.val g Subtype.val_injective hinj
    refine ⟨q,fun i h => ?_⟩
    let u : U := ⟨source x.1 x.2 i,⟨i,h,rfl⟩⟩
    calc
      q (source x.1 x.2 i) = g u := hq u
      _ = target x.1 x.2 i := a.injective ((hg u).symm.trans (h ▸ hp' i))
  choose q hq using hex
  exact (positiveConstraints24 x).mpr ⟨q,fun i => hq _ i rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftNumbered24 {s n k : ℕ} (x : WalkPair s n k) :
    liftWalk24 ((numberedForm24 x).trace (numberedWalk24 x)) (naming24 x.2) = x := by
  apply Prod.ext
  · exact funext (traceNumbered24 x)
  · exact funext (namingIndex24 x.2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.selectedLift24 {s v n k : ℕ} {W : Collection s} (hS : symmetricCollection W)
    (hI : invariantCollection W) (x : WalkPair s v k) (a : Fin v ↪ Fin n)
    (hx : 0 < walkProbability x.1 x.2) :
    liftWalk24 x a ∈ W n k ↔ x ∈ W v k := by
  have hv := Fintype.card_le_of_injective a a.injective
  simp only [Fintype.card_fin] at hv
  let b : Fin v ↪ Fin n := ⟨Fin.castLE hv,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
  have h1 : (liftWalk24 x b).1 = (liftWalk24 x a).1 := rfl
  have h2 : q ∘ (liftWalk24 x b).2 = (liftWalk24 x a).2 := funext fun i => hq (x.2 i)
  have h3 : q.symm ∘ (liftWalk24 x a).2 = (liftWalk24 x b).2 :=
    funext fun i => (Equiv.symm_apply_eq q).2 (hq (x.2 i)).symm
  constructor
  · intro h
    have hh := hS _ _ _ q.symm h
    rw [h3, ← h1] at hh
    exact (hI _ _ _ hv x hx).mpr hh
  · intro h
    have hl : liftWalk24 x b ∈ W n k := (hI _ _ _ hv x hx).mp h
    have hh := hS _ _ _ q hl
    rwa [h2] at hh

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberedInjective24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {x : WalkPair s n k} (h : walkConstraints24 p x) :
    Function.Injective (fun e =>
      ((numberedForm24 x).orientedStart e,(numberedForm24 x).orientedLetter e)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ hab
  let i := rep24 (edgeKey24 x) a
  let j := rep24 (edgeKey24 x) b
  have hg : (x.1 i).1 = (x.1 j).1 :=
    congrArg (fun z => z.2.1) hab
  have hv := congrArg (fun z => z.2.2) hab
  have hs : (if u then index24 x.2 i.succ else index24 x.2 i.castSucc) =
      (if v then index24 x.2 j.succ else index24 x.2 j.castSucc) :=
    congrArg Prod.fst hab
  change (if u then !(x.1 i).2 else (x.1 i).2) =
    (if v then !(x.1 j).2 else (x.1 j).2) at hv
  have hs' : x.2 (if u then i.succ else i.castSucc) =
      x.2 (if v then j.succ else j.castSucc) := by
    cases u <;> cases v <;> exact (indexEq24 x.2 _ _).mp hs
  have hk : source x.1 x.2 i = source x.1 x.2 j := by
    have ht : target x.1 x.2 i = target x.1 x.2 j →
        source x.1 x.2 i = source x.1 x.2 j := fun ht =>
      (p (x.1 i).1).injective ((h i).trans (ht.trans (hg ▸ h j).symm))
    rcases Bool.eq_false_or_eq_true u with rfl | rfl <;>
      rcases Bool.eq_false_or_eq_true v with rfl | rfl <;>
      rcases Bool.eq_false_or_eq_true (x.1 i).2 with hi | hi <;>
      rcases Bool.eq_false_or_eq_true (x.1 j).2 with hj | hj <;>
      simp [hi,hj] at hv hs' <;>
      first | simpa [source,hi,hj] using hs' |
        exact ht (by simpa [target,hi,hj] using hs')
  have hij : edgeKey24 x i = edgeKey24 x j := Prod.ext hg hk
  have hab' := (indexEq24 (edgeKey24 x) i j).mpr hij
  change index24 (edgeKey24 x) (rep24 (edgeKey24 x) a) =
    index24 (edgeKey24 x) (rep24 (edgeKey24 x) b) at hab'
  simp only [indexRep24] at hab'
  subst b
  change (if u then !(x.1 i).2 else (x.1 i).2) =
    (if v then !(x.1 i).2 else (x.1 i).2) at hv
  refine Prod.ext rfl ?_
  cases u <;> cases v <;> cases (x.1 i).2 <;> simp_all

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberedIsForm24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {x : WalkPair s n k} (h : walkConstraints24 p x) : (numberedForm24 x).isForm :=
  ⟨numberedInjective24 h,k,numberedWalk24 x,numberedLegal24 h,
    restrictPositive24 _ (naming24 x.2) p ((liftNumbered24 x).symm ▸ h)⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.edgeStep24 {s v e k : ℕ} (F : Form s v e) (T : FormWalk v e k)
    (h : F.legal T) (i : Fin k) :
    ((F.trace T).1 i).1 = (F.label (T.2 i).1).1 ∧
      source (F.trace T).1 (F.trace T).2 i = F.input (T.2 i).1 ∧
      target (F.trace T).1 (F.trace T).2 i = F.output (T.2 i).1 := by
  refine ⟨rfl,?_⟩
  have hi := h.2.1 i
  cases h₁ : (T.2 i).2 <;> cases h₂ : (F.label (T.2 i).1).2 <;>
    simp [h₁] at hi <;>
    simp [source,target,Form.trace,Form.input,Form.output,Form.orientedStart,
      Form.forward,Form.backward,h₁,h₂,hi.1,hi.2]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftConstraints24 {s v e n k : ℕ} (F : Form s v e) (T : FormWalk v e k)
    (h : F.legal T) (J : Fin v ↪ Fin n) (p : Fin s → Equiv.Perm (Fin n)) :
    walkConstraints24 p (liftWalk24 (F.trace T) J) ↔ formPermConstraint F p J := by
  constructor
  · intro hp a
    obtain ⟨r,_,hr⟩ := h.2.2.2
    have he := congrArg Prod.fst (hr a).1
    have hi := hp (r a)
    rw [liftSource24,liftTarget24] at hi
    change p ((F.trace T).1 (r a)).1 _ = _ at hi
    have hx := edgeStep24 F T h (r a)
    rwa [hx.1,hx.2.1,hx.2.2,he] at hi
  · intro hp i
    have hi := edgeStep24 F T h i
    change p ((F.trace T).1 i).1 _ = _
    rw [liftSource24,liftTarget24,hi.1,hi.2.1,hi.2.2]
    exact hp (T.2 i).1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.traceInjective24 {s v e k : ℕ} (F : Form s v e) (hF : F.isForm) :
    Function.Injective (fun T : {T : FormWalk v e k // F.legal T} => F.trace T.val) := by
  rintro ⟨T,hT⟩ ⟨U,hU⟩ hTU
  apply Subtype.ext
  have hV := congrArg Prod.snd hTU
  have hL := congrArg Prod.fst hTU
  apply Prod.ext hV
  funext i
  apply hF.1
  have h₁ := (hT.2.1 i).1
  have h₂ := (hU.2.1 i).1
  exact Prod.ext (h₁.symm.trans ((congrFun hV i.castSucc).trans h₂))
    (congrFun hL i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback Classical in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.probabilityUniform24 {s n k : ℕ} (x : WalkPair s n k) :
    walkProbability x.1 x.2 =
      (Fintype.card {p : Fin s → Equiv.Perm (Fin n) // walkConstraints24 p x} : ℝ) /
        Fintype.card (Fin s → Equiv.Perm (Fin n)) := by
  classical
  let equiv :
      {p : Fin s → Equiv.Perm (Fin n) // walkConstraints24 p x} ≃
      (∀ j : Fin s, {p : Equiv.Perm (Fin n) // p ∈ satisfying x.1 x.2 j}) :=
    { toFun := fun p j => ⟨p.val j,(satisfying24 x _ _).mpr (fun i hi => hi ▸ p.property i)⟩
      invFun := fun p => ⟨fun j => (p j).val,fun i =>
        (satisfying24 x _ _).mp (p (x.1 i).1).property i rfl⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun p => funext fun j => Subtype.ext rfl }
  rw [Fintype.card_congr equiv,Fintype.card_pi,Fintype.card_fun]
  simp only [walkProbability,Fintype.card_perm,Fintype.card_fin,Fintype.card_coe,Nat.cast_prod,Nat.cast_pow]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.specializedKey24 {s v e n : ℕ} (F : Form s v e) (hF : F.isForm)
    (a : Fin v ↪ Fin n) : Fin e ↪ (Fin s × Fin n) where
  toFun j := ((F.label j).1,a (F.input j))
  inj' := by
    intro i j hh
    have hV := a.injective (congrArg Prod.snd hh)
    have hL := congrArg Prod.fst hh
    have hEq : (F.orientedStart (F.forward i),F.orientedLetter (F.forward i)) =
        (F.orientedStart (F.forward j),F.orientedLetter (F.forward j)) := by
      apply Prod.ext hV
      change (Form.tagged F).tag (F.forward i) = (Form.tagged F).tag (F.forward j)
      rw [formTagForward,formTagForward,hL]
    exact congrArg Prod.fst (hF.1 hEq)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.readSpecialization24 {s v e n k : ℕ} {F : Form s v e} (hF : F.isForm)
    {T : FormWalk v e k} (hT : F.legal T) (a : Fin v ↪ Fin n) :
    let x := liftWalk24 (F.trace T) a
    ∃ (hv : (reps24 x.2).card = v) (he : (reps24 (edgeKey24 x)).card = e),
      (∀ i, index24 x.2 i = Fin.cast hv.symm (T.1 i)) ∧
      (∀ j,
        let b := rep24 (edgeKey24 x) (Fin.cast he.symm j)
        T.2 b = (j,false)) ∧
      (∀ j, naming24 x.2 (Fin.cast hv.symm j) = a j) := by
  let x := liftWalk24 (F.trace T) a
  rcases hT.2.2 with ⟨⟨f,hf,hfv⟩,⟨g,hg,hge⟩⟩
  obtain ⟨hv,hV⟩ := writtenFirst24 x.2 a T.1 f (fun _ => rfl)
    (fun i => (hfv i).1) (fun j => (hfv j).2) hf
  have hKey (i : Fin k) : specializedKey24 F hF a (T.2 i).1 = edgeKey24 x i := by
    have h := edgeStep24 F T ⟨hT.1,hT.2.1,⟨f,hf,hfv⟩,⟨g,hg,hge⟩⟩ i
    apply Prod.ext
    · exact h.1.symm
    · change a (F.input (T.2 i).1) = source x.1 x.2 i
      change a (F.input (T.2 i).1) = source (liftWalk24 (F.trace T) a).1
        (liftWalk24 (F.trace T) a).2 i
      rw [liftSource24,h.2.1]
  obtain ⟨he,hE⟩ := writtenFirst24 (edgeKey24 x) (specializedKey24 F hF a)
    (fun i => (T.2 i).1) g hKey (fun j => congrArg Prod.fst (hge j).1)
    (fun j => (hge j).2) hg
  refine ⟨hv,he,?_,?_,?_⟩
  · intro i
    apply (rep24 x.2).injective
    rw [repIndex24,hV]
    apply le_antisymm
    · exact firstMinimal24 x.2 i _ (congrArg a (hfv (T.1 i)).1)
    · apply (hfv (T.1 i)).2
      exact a.injective (firstValue24 x.2 i)
  · intro j
    rw [hE]
    exact (hge j).1
  · intro j
    change a (T.1 (rep24 x.2 (Fin.cast hv.symm j))) = a j
    rw [hV,(hfv j).1]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.recodedForm24 {s v e v' e' : ℕ} (hv : v' = v) (he : e' = e)
    (F : Form s v' e') : Form s v e where
  src j := Fin.cast hv (F.src (Fin.cast he.symm j))
  dst j := Fin.cast hv (F.dst (Fin.cast he.symm j))
  label j := F.label (Fin.cast he.symm j)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.recodedFormSigma24 {s v e v' e' : ℕ} (hv : v' = v) (he : e' = e)
    (F : Form s v' e') :
    (⟨v',e',F⟩ : Σ a : ℕ, Σ b : ℕ, Form s a b) = ⟨v,e,recodedForm24 hv he F⟩ := by
  subst v' e'
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberedFormSpecialization24 {s v e n k : ℕ} {F : Form s v e}
    (hF : F.isForm) {T : FormWalk v e k} (hT : F.legal T) (a : Fin v ↪ Fin n) :
    let x := liftWalk24 (F.trace T) a
    (⟨_,_,numberedForm24 x⟩ : Σ a : ℕ, Σ b : ℕ, Form s a b) = ⟨v,e,F⟩ := by
  let x := liftWalk24 (F.trace T) a
  obtain ⟨hv,he,hV,hE,_⟩ := readSpecialization24 hF hT a
  change (⟨_,_,numberedForm24 x⟩ : Σ a : ℕ, Σ b : ℕ, Form s a b) = ⟨v,e,F⟩
  rw [recodedFormSigma24 hv he]
  congr 2
  have hs : (recodedForm24 hv he (numberedForm24 x)).src = F.src := by
    funext j
    let b := rep24 (edgeKey24 x) (Fin.cast he.symm j)
    have hp := (hT.2.1 b).1
    rw [show T.2 b = (j,false) from hE j] at hp
    change Fin.cast hv (index24 x.2 b.castSucc) = F.src j
    rw [hV,Fin.cast_cast]
    exact hp
  have ht : (recodedForm24 hv he (numberedForm24 x)).dst = F.dst := by
    funext j
    let b := rep24 (edgeKey24 x) (Fin.cast he.symm j)
    have hp := (hT.2.1 b).2
    rw [show T.2 b = (j,false) from hE j] at hp
    change Fin.cast hv (index24 x.2 b.succ) = F.dst j
    rw [hV,Fin.cast_cast]
    exact hp
  have hL : (recodedForm24 hv he (numberedForm24 x)).label = F.label := by
    funext j
    let b := rep24 (edgeKey24 x) (Fin.cast he.symm j)
    change (F.trace T).1 b = F.label j
    simp [Form.trace,show T.2 b = (j,false) from hE j]
  generalize hd : recodedForm24 hv he (numberedForm24 x) = G at hs ht hL ⊢
  cases G
  cases F
  cases hs
  cases ht
  cases hL
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.Forms24 (s : ℕ) := Σ v : ℕ, Σ e : ℕ, Form s v e

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.BoundedForms24 (s k : ℕ) :=
  {F : Forms24 s // F.1 ≤ k+1 ∧ F.2.1 ≤ k ∧ F.2.2.isForm}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.SelectedTours24 {s v e : ℕ} (F : Form s v e) (W : Collection s) (k : ℕ) :=
  {T : FormWalk v e k // F.legal T ∧ F.trace T ∈ W v k}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.Inclusions24 {s v e n : ℕ} (F : Form s v e) (p : Fin s → Equiv.Perm (Fin n)) :=
  {a : Fin v ↪ Fin n // formPermConstraint F p a}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable instance Friedman0405020LateReadback.fintypeForm24 (s v e : ℕ) : Fintype (Form s v e) :=
  Fintype.ofEquiv ((Fin e → Fin v) × (Fin e → Fin v) × (Fin e → Letter s))
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
      invFun := fun F => ⟨F.src,F.dst,F.label⟩
      left_inv := by intro x; cases x; rfl
      right_inv := by intro F; cases F; rfl }

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable instance Friedman0405020LateReadback.fintypeBoundedForms24 (s k : ℕ) :
    Fintype (BoundedForms24 s k) := by
  classical
  apply Fintype.ofInjective (β := Σ v : Fin (k+2), Σ e : Fin (k+1), Form s v.val e.val)
    (fun F => ⟨⟨F.val.1,Nat.lt_succ_of_le F.property.1⟩,
      ⟨F.val.2.1,Nat.lt_succ_of_le F.property.2.1⟩,F.val.2.2⟩)
  intro F G h
  apply Subtype.ext
  exact congrArg (fun x => (⟨x.1.val,x.2.1.val,x.2.2⟩ : Forms24 s)) h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.DecomposedTours24 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (W : Collection s) :=
  Σ F : BoundedForms24 s k, SelectedTours24 F.val.2.2 W k × Inclusions24 F.val.2.2 p

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.RealizedTours24 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (W : Collection s) := {x : WalkPair s n k // x ∈ W n k ∧ walkConstraints24 p x}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.realizeFormChoice24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)} {W : Collection s}
    (hFeas : feasibleCollection W) (hS : symmetricCollection W) (hI : invariantCollection W)
    (D : DecomposedTours24 (k:=k) p W) : RealizedTours24 (k:=k) p W := by
  rcases D with ⟨F,T,a⟩
  refine ⟨liftWalk24 (F.val.2.2.trace T.val) a.val, ?_,?_⟩
  · exact (selectedLift24 hS hI _ _ (hFeas _ _ _ T.property.2)).mpr T.property.2
  · exact (liftConstraints24 F.val.2.2 T.val T.property.1 _ _).mpr a.property

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.matchingNaming24 {s n k v : ℕ} {x y : WalkPair s n k}
    (h : x = y) (hv : (reps24 x.2).card = v) (hu : (reps24 y.2).card = v) (j : Fin v) :
    naming24 x.2 (Fin.cast hv.symm j) = naming24 y.2 (Fin.cast hu.symm j) := by
  subst y
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.realizeFormChoiceUnique24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {W : Collection s} (hFeas : feasibleCollection W)
    (hS : symmetricCollection W) (hI : invariantCollection W) :
    Function.Injective (realizeFormChoice24 (p:=p) (k:=k) hFeas hS hI) := by
  rintro ⟨F,T,a⟩ ⟨G,U,b⟩ h
  have hEq : liftWalk24 (F.val.2.2.trace T.val) a.val =
      liftWalk24 (G.val.2.2.trace U.val) b.val := congrArg Subtype.val h
  have hFG : F = G := by
    apply Subtype.ext
    have hF := numberedFormSpecialization24 F.property.2.2 T.property.1 a.val
    have hG := numberedFormSpecialization24 G.property.2.2 U.property.1 b.val
    dsimp only at hF hG
    rw [hEq] at hF
    exact hF.symm.trans hG
  subst G
  have hab : a = b := by
    apply Subtype.ext
    obtain ⟨hv,_,_,_,ha⟩ := readSpecialization24 F.property.2.2 T.property.1 a.val
    obtain ⟨hu,_,_,_,hb⟩ := readSpecialization24 F.property.2.2 U.property.1 b.val
    apply Function.Embedding.ext
    intro j
    exact (ha j).symm.trans ((matchingNaming24 hEq hv hu j).trans (hb j))
  subst b
  have hT : T.val = U.val := by
    have hh : F.val.2.2.trace T.val = F.val.2.2.trace U.val := by
      apply Prod.ext
      · exact congrArg (fun U : WalkPair s n k => U.1) hEq
      · funext i
        exact a.val.injective (congrFun (congrArg Prod.snd hEq) i)
    exact congrArg (fun V : {T : FormWalk _ _ k // F.val.2.2.legal T} => V.val)
      (traceInjective24 F.val.2.2 F.property.2.2
      (a₁:=⟨T.val,T.property.1⟩) (a₂:=⟨U.val,U.property.1⟩) hh)
  rw [show T = U from Subtype.ext hT]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.realizeFormChoiceSurj24 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)}
    {W : Collection s} (hFeas : feasibleCollection W)
    (hS : symmetricCollection W) (hI : invariantCollection W) :
    Function.Surjective (realizeFormChoice24 (p:=p) (k:=k) hFeas hS hI) := by
  rintro ⟨x,hWx,hpx⟩
  let F := numberedForm24 x
  let T := numberedWalk24 x
  let a := naming24 x.2
  have hl := numberedLegal24 hpx
  have hp : walkConstraints24 p (liftWalk24 (F.trace T) a) := (liftNumbered24 x).symm ▸ hpx
  let hF : BoundedForms24 s k :=
    ⟨⟨_,_,F⟩,by
      simpa using Finset.card_le_univ (reps24 x.2),
      by simpa using Finset.card_le_univ (reps24 (edgeKey24 x)),
      numberedIsForm24 hpx⟩
  have hA : F.trace T ∈ W (reps24 x.2).card k := by
    apply (selectedLift24 hS hI _ a (restrictPositive24 _ a p hp)).mp
    rw [liftNumbered24]
    exact hWx
  refine ⟨⟨hF,⟨T,hl,hA⟩,⟨a,(liftConstraints24 F T hl a p).mp hp⟩⟩,?_⟩
  exact Subtype.ext (liftNumbered24 x)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback Classical in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.selectedTourCard24 {s v e k : ℕ} (F : Form s v e) (hF : F.isForm)
    (W : Collection s) : Fintype.card (SelectedTours24 F W k) = F.classCount W k := by
  classical
  rw [Form.classCount,Finset.filter_image,Finset.card_image_of_injOn]
  · unfold Form.legalWalks
    rw [Finset.filter_filter, ← Fintype.card_subtype]
  · intro T hT U hU hh
    have hTl := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    have hUl := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
    exact congrArg Subtype.val (traceInjective24 F hF
      (a₁:=⟨T,hTl⟩) (a₂:=⟨U,hUl⟩) hh)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback Classical in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countRealizedByForms24 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (W : Collection s) (hFeas : feasibleCollection W) (hS : symmetricCollection W)
    (hI : invariantCollection W) :
    Fintype.card (RealizedTours24 (k:=k) p W) =
      ∑ F : BoundedForms24 s k,
        F.val.2.2.classCount W k * inclusionCount (Form.tagged F.val.2.2) (taggedPermutationGraph p) := by
  classical
  let eq := Equiv.ofBijective _ ⟨realizeFormChoiceUnique24 (p:=p) (k:=k) hFeas hS hI,
    realizeFormChoiceSurj24 (p:=p) (k:=k) hFeas hS hI⟩
  rw [← Fintype.card_congr eq, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro F _
  rw [Fintype.card_prod,selectedTourCard24 _ F.property.2.2]
  rw [inclusionCount,Nat.card_congr (formInclusionEquiv F.val.2.2 F.property.2.2 p),
    Nat.card_eq_fintype_card]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback Classical in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countRealizedToursBothWays24 {s n k : ℕ} (W : Collection s) :
    (∑ x : {x : WalkPair s n k // x ∈ W n k},
        Fintype.card {p : Fin s → Equiv.Perm (Fin n) // walkConstraints24 p x.val}) =
      ∑ p : Fin s → Equiv.Perm (Fin n), Fintype.card (RealizedTours24 (k:=k) p W) := by
  classical
  let e :
      (Σ x : {x : WalkPair s n k // x ∈ W n k},
        {p : Fin s → Equiv.Perm (Fin n) // walkConstraints24 p x.val}) ≃
      (Σ p : Fin s → Equiv.Perm (Fin n), RealizedTours24 (k:=k) p W) :=
    { toFun := fun x => ⟨x.2.val,x.1.val,x.1.property,x.2.property⟩
      invFun := fun x => ⟨⟨x.2.val,x.2.property.1⟩,x.1,x.2.property.2⟩
      left_inv := by rintro ⟨⟨x,hx⟩,⟨p,hp⟩⟩; rfl
      right_inv := by rintro ⟨p,⟨x,hx,hp⟩⟩; rfl }
  simpa only [Fintype.card_sigma] using Fintype.card_congr e

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.classCountZeroOutside24 {s v e k : ℕ} (F : Form s v e)
    (hF : F.isForm) (W : Collection s) (h : ¬ (v ≤ k+1 ∧ e ≤ k)) :
    F.classCount W k = 0 := by
  classical
  rw [← selectedTourCard24 F hF]
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun T => ?_⟩
  obtain ⟨⟨f,hf,_⟩,⟨g,hg,_⟩⟩ := T.property.1.2.2
  exact h ⟨by simpa using Fintype.card_le_of_injective f hf.injective,
    by simpa using Fintype.card_le_of_injective g hg.injective⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation24 : equation24 := by
  classical
  intro s _ W hFeas hS hI n k _ _
  let P := Fin s → Equiv.Perm (Fin n)
  let divisor := (Fintype.card P : ℝ)
  let f (F : Forms24 s) := if F.2.2.isForm then
    (F.2.2.classCount W k : ℝ) * formExpected F.2.2 n else 0
  have hSupport : Function.support f ⊆
      {F : Forms24 s | F.1 ≤ k+1 ∧ F.2.1 ≤ k ∧ F.2.2.isForm} := by
    intro F hF
    by_contra hh
    apply hF
    by_cases hv : F.2.2.isForm
    · have hz := classCountZeroOutside24 F.2.2 hv W (fun h => hh ⟨h.1,h.2,hv⟩)
      simp [f,hv,hz]
    · simp [f,hv]
  change loopSum (fun x => x ∈ W n k) = ∑' F : Forms24 s, f F
  have ht : (∑' F : BoundedForms24 s k, f F.val) = ∑' F : Forms24 s, f F :=
    tsum_subtype_eq_of_support_subset hSupport
  rw [← ht,tsum_fintype]
  calc
    _ = (∑ x : {x : WalkPair s n k // x ∈ W n k},
        (Fintype.card {p : P // walkConstraints24 p x.val} : ℝ)) / divisor := by
      rw [loopSum, ← Finset.sum_subtype_eq_sum_filter]
      simp only [probabilityUniform24,Finset.subtype_univ,Finset.sum_div,divisor,P]
    _ = (∑ p : P, (Fintype.card (RealizedTours24 (k:=k) p W) : ℝ)) / divisor := by
      exact congrArg (fun m : ℕ => (m:ℝ)/divisor) (countRealizedToursBothWays24 W)
        |> fun h => by simpa only [Nat.cast_sum,P] using h
    _ = _ := by
      simp only [countRealizedByForms24, hFeas,hS,hI,Nat.cast_sum,Nat.cast_mul]
      rw [Finset.sum_comm,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro F _
      rw [← Finset.mul_sum]
      simp only [f,ite_eq_left F.property.2.2,formExpected,divisor,P,mul_div_assoc]







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.ReductionFiber3 (s k : ℕ) (target : List (Letter s)) :=
  {w : Word s k // FreeGroup.reduce (List.ofFn w) = target}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.reverseLetter3 {s : ℕ} (a : Letter s) : Letter s := (a.1,!a.2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reverseLetterInvolutive3 {s : ℕ} :
    Function.Involutive (@reverseLetter3 s) := fun a => by simp [reverseLetter3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reduceOfCons3 {s : ℕ} (a : Letter s) (L T : List (Letter s))
    (hT : FreeGroup.IsReduced T) :
    FreeGroup.reduce (a::L) = T ↔ FreeGroup.reduce L = FreeGroup.reduce (reverseLetter3 a::T) := by
  have h₀ : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [reverseLetter3 a] := by
    rw [FreeGroup.inv_mk]
    rfl
  have he (A B : List (Letter s)) :
      FreeGroup.reduce A = FreeGroup.reduce B ↔ FreeGroup.mk A = FreeGroup.mk B :=
    by rw [←FreeGroup.toWord_mk,←FreeGroup.toWord_mk,
      FreeGroup.toWord_injective.eq_iff]
  calc
    FreeGroup.reduce (a::L) = T ↔ FreeGroup.mk (a::L) = FreeGroup.mk T := by
      rw [←he,hT.reduce_eq]
    _ ↔ FreeGroup.mk L = FreeGroup.mk (reverseLetter3 a::T) := by
      change FreeGroup.mk ([a]++L) = FreeGroup.mk T ↔
        FreeGroup.mk L = FreeGroup.mk ([reverseLetter3 a]++T)
      rw [←FreeGroup.mul_mk,←FreeGroup.mul_mk,←h₀]
      exact (eq_inv_mul_iff_mul_eq).symm
    _ ↔ FreeGroup.reduce L = FreeGroup.reduce (reverseLetter3 a::T) := (he _ _).symm

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.reductionEquivCons3 (s k : ℕ) (T : List (Letter s)) (hT : FreeGroup.IsReduced T) :
    ReductionFiber3 s (k+1) T ≃ Σ a : Letter s, ReductionFiber3 s k (FreeGroup.reduce (reverseLetter3 a::T)) where
  toFun w := by
    refine ⟨w.val 0,Fin.tail w.val,(reduceOfCons3 _ _ _ hT).mp ?_⟩
    have hw := w.property
    rw [List.ofFn_succ] at hw
    exact hw
  invFun r := by
    refine ⟨Fin.cons r.1 r.2.val,?_⟩
    rw [List.ofFn_succ]
    exact (reduceOfCons3 _ _ _ hT).mpr r.2.property
  left_inv w := Subtype.ext (Fin.cons_self_tail w.val)
  right_inv r := by rcases r with ⟨a,w,h⟩; rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardReductionFiber3 (s k : ℕ) (T : List (Letter s)) :
    numberOfReductions s k T = Nat.card (ReductionFiber3 s k T) := by
  classical
  rw [numberOfReductions,Nat.card_eq_fintype_card,Fintype.card_subtype]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reductionCountStep3 (s k : ℕ) (T : List (Letter s)) (hT : FreeGroup.IsReduced T) :
    numberOfReductions s (k+1) T =
      ∑ a : Letter s, numberOfReductions s k (FreeGroup.reduce (reverseLetter3 a::T)) := by
  classical
  rw [cardReductionFiber3,Nat.card_congr (reductionEquivCons3 s k T hT),Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun a _ => by rw [cardReductionFiber3,Nat.card_eq_fintype_card])

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.radialCount3 (s : ℕ) : ℕ → ℕ → ℕ
  | 0,i => if i=0 then 1 else 0
  | k+1,0 => (2*s)*radialCount3 s k 1
  | k+1,i+1 => radialCount3 s k i+(2*s-1)*radialCount3 s k (i+2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.shortenOrExtend3 {s : ℕ} (a b : Letter s) (T : List (Letter s))
    (hT : FreeGroup.IsReduced (b::T)) :
    FreeGroup.reduce (reverseLetter3 a::b::T) =
      if a=b then T else reverseLetter3 a::b::T := by
  rw [FreeGroup.reduce.cons,hT.reduce_eq]
  have h : (reverseLetter3 a).1 = b.1 ∧ (reverseLetter3 a).2 = !b.2 ↔ a=b := by
    simp [reverseLetter3,Prod.ext_iff]
  simp [h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reductionsRadial3 (s k : ℕ) (T : List (Letter s)) (hT : FreeGroup.IsReduced T) :
    numberOfReductions s k T = radialCount3 s k T.length := by
  classical
  induction k generalizing T with
  | zero =>
    simp only [radialCount3,cardReductionFiber3,Nat.card_eq_fintype_card]
    have hEmpty (w : Word s 0) : List.ofFn w = [] := rfl
    by_cases ht : T = []
    · subst T
      have : Unique (ReductionFiber3 s 0 ([] : List (Letter s))) :=
        ⟨⟨⟨Fin.elim0,rfl⟩⟩,fun _ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
      simp
    · have : IsEmpty (ReductionFiber3 s 0 T) := ⟨fun w => ht (by simpa [hEmpty] using w.property.symm)⟩
      have htlen : T.length ≠ 0 := fun h => ht (List.length_eq_zero_iff.mp h)
      simp [htlen]
  | succ k ih =>
    rw [reductionCountStep3 _ _ _ hT]
    simp_rw [ih _ ((FreeGroup.isReduced_iff_reduce_eq).mpr FreeGroup.reduce.idem)]
    cases T with
    | nil =>
      simp only [FreeGroup.reduce_singleton,List.length_cons,List.length_nil,zero_add,radialCount3,
        Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
      rw [Nat.mul_comm s 2]
      rfl
    | cons b T =>
      simp only [shortenOrExtend3 _ _ _ hT,apply_ite (fun x => radialCount3 s k (List.length x)),
        List.length_cons,radialCount3]
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ b),ite_eq_left rfl]
      have hErase :
        (∑ x ∈ Finset.univ.erase b, if x=b then radialCount3 s k T.length else radialCount3 s k (T.length+2)) =
          (∑ _x ∈ Finset.univ.erase b, radialCount3 s k (T.length+2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [hErase,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
        Nat.mul_comm s 2,Nat.add_comm]
      rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.ofFnReduced3 {s i : ℕ} (w : Word s i) (h : Friedman0405020WalkReadback.irreducible w) :
    FreeGroup.IsReduced (List.ofFn w) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_iff_getElem]
  intro j hj
  let a : Fin i := ⟨j,by simpa only [List.length_ofFn] using Nat.lt_of_succ_lt hj⟩
  let b : Fin i := ⟨j+1,by simpa only [List.length_ofFn] using hj⟩
  simp only [List.getElem_ofFn]
  intro hEq
  have hN := h a b rfl
  change w b ≠ ((w a).1, !(w a).2) at hN
  have hfst : (w a).1 = (w b).1 := hEq
  cases ha : (w a).2 <;> cases hb : (w b).2 <;> simp_all [a,b,Prod.ext_iff]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reductionCountIndependent3 (s k i : ℕ) (hs : 0 < s) (w : Word s i)
    (h : Friedman0405020WalkReadback.irreducible w) :
    numberOfReductions s k (List.ofFn w) =
      numberOfReductions s k (List.replicate i (⟨0,hs⟩,false)) := by
  rw [reductionsRadial3 _ _ _ (ofFnReduced3 w h),reductionsRadial3 _ _ _
    ((FreeGroup.isReduced_iff_reduce_eq).mpr (FreeGroup.reduce_replicate _ _)),
    List.length_ofFn,List.length_replicate]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.letterAction3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u : Fin n) (a : Letter s) : Fin n :=
  if a.2 then (p a.1).symm u else p a.1 u

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.wordEndpoint3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u : Fin n) (L : List (Letter s)) : Fin n :=
  L.foldl (letterAction3 p) u

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.undoLetter3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n) (a : Letter s) :
    letterAction3 p (letterAction3 p u a) (reverseLetter3 a) = u := by
  rcases a with ⟨a,b⟩
  cases b <;> simp [letterAction3,reverseLetter3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.wordEndpointReduction3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n)
    {L T : List (Letter s)} (h : FreeGroup.Red L T) :
    wordEndpoint3 p u L = wordEndpoint3 p u T := by
  induction h with
  | refl => rfl
  | tail hl ht ih =>
    refine ih.trans ?_
    cases ht
    simp only [wordEndpoint3,List.foldl_append,List.foldl_cons]
    rw [show (_, !_) = reverseLetter3 (_, _) from rfl,undoLetter3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.actualArc3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n) (a : Letter s) :
    (Fin s × Fin n) × Bool :=
  ((a.1, if a.2 then (p a.1).symm u else u),a.2)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.actualArcSource3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n) (a : Letter s) :
    (permutationGraph p).source (actualArc3 p u a) = u := by
  rcases a with ⟨j,b⟩
  cases b <;> simp [permutationGraph,actualArc3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.actualArcTarget3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n) (a : Letter s) :
    (permutationGraph p).target (actualArc3 p u a) = letterAction3 p u a := by
  rcases a with ⟨j,b⟩
  cases b <;> simp [PairedGraph.target,permutationGraph,actualArc3,letterAction3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.actualArcLabel3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n) (a : Letter s) :
    (taggedPermutationGraph p).tag (actualArc3 p u a) = a := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.actualArcIdentity3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (e : (Fin s × Fin n) × Bool) :
    actualArc3 p ((permutationGraph p).source e) ((taggedPermutationGraph p).tag e) = e := by
  rcases e with ⟨⟨j,u⟩,b⟩
  cases b <;> simp [permutationGraph,actualArc3,taggedPermutationGraph]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.validStepEquiv3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) :
    {a : Letter s // letterAction3 p u a = v} ≃
      {e : (Fin s × Fin n) × Bool //
        (permutationGraph p).source e = u ∧ (permutationGraph p).target e = v} where
  toFun a := ⟨actualArc3 p u a.val,actualArcSource3 p u a, (actualArcTarget3 p u a).trans a.property⟩
  invFun e := ⟨(taggedPermutationGraph p).tag e.val, by
    calc
      letterAction3 p u ((taggedPermutationGraph p).tag e.val) =
          letterAction3 p ((permutationGraph p).source e.val) ((taggedPermutationGraph p).tag e.val) :=
        congrArg (fun x => letterAction3 p x ((taggedPermutationGraph p).tag e.val)) e.property.1.symm
      _ = v := by rw [←actualArcTarget3,actualArcIdentity3]; exact e.property.2⟩
  left_inv a := Subtype.ext (actualArcLabel3 p u a.val)
  right_inv e := Subtype.ext (e.property.1 ▸ actualArcIdentity3 p e.val)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.adjacencyLetterCount3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) :
    adjacency (permutationGraph p) u v =
      (Nat.card {a : Letter s // letterAction3 p u a = v} : ℝ) := by
  classical
  rw [Nat.card_congr (validStepEquiv3 p u v),Nat.card_eq_fintype_card,Fintype.card_subtype,adjacency,outgoing,
    Finset.filter_filter]
  apply congrArg (fun a : ℕ => (a : ℝ))
  apply congrArg Finset.card
  ext a
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.RawFinWalk3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :=
  {w : Word s k // wordEndpoint3 p u (List.ofFn w) = v}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.rawPrefixEquiv3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :
    RawFinWalk3 p u v (k+1) ≃
      Σ x : Fin n, {a : Letter s // letterAction3 p u a = x} × RawFinWalk3 p x v k := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    refine ⟨letterAction3 p u (w.val 0),⟨⟨w.val 0,rfl⟩,Fin.tail w.val,?_⟩⟩
    have h := w.property
    rw [List.ofFn_succ] at h
    exact h
  · rintro ⟨x,⟨⟨a,ha⟩,w,hw⟩⟩
    subst x
    refine ⟨Fin.cons a w,?_⟩
    rw [List.ofFn_succ]
    exact hw
  · intro w
    exact Subtype.ext (Fin.cons_self_tail w.val)
  · rintro ⟨x,⟨⟨a,ha⟩,w,hw⟩⟩
    subst x
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.rawWalkMatrix3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :
    ((adjacency (permutationGraph p))^k) u v = (Nat.card (RawFinWalk3 p u v k) : ℝ) := by
  classical
  induction k generalizing u with
  | zero =>
    by_cases huv : u=v
    · subst v
      have : Unique (RawFinWalk3 p u u 0) :=
        ⟨⟨⟨Fin.elim0,rfl⟩⟩,fun _ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
      simp
    · have : IsEmpty (RawFinWalk3 p u v 0) := ⟨fun x => huv x.property⟩
      simp [huv]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,Nat.card_congr (rawPrefixEquiv3 p u v k),Nat.card_eq_fintype_card,
      Fintype.card_sigma,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.card_prod,Nat.cast_mul,adjacencyLetterCount3,ih,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reducedOfFnIrreducible3 {s k : ℕ} (w : Word s k)
    (h : FreeGroup.IsReduced (List.ofFn w)) : Friedman0405020WalkReadback.irreducible w := by
  unfold FreeGroup.IsReduced at h
  rw [List.isChain_iff_getElem] at h
  intro i j hij heq
  have hj : i.val+1 < (List.ofFn w).length := by rw [List.length_ofFn,←hij]; exact j.isLt
  have hPair := h i.val hj
  simp only [List.getElem_ofFn] at hPair
  have hi : (⟨i.val,by omega⟩ : Fin k) = i := rfl
  have hj' : (⟨i.val+1,by omega⟩ : Fin k) = j := Fin.ext hij.symm
  rw [hi,hj'] at hPair
  change w j = ((w i).1, !(w i).2) at heq
  rw [heq] at hPair
  exact (Bool.ne_not.mpr rfl) (hPair rfl)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.endpointPrefix3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u : Fin n) (w : Word s k) (i : Fin (k+1)) : Fin n :=
  wordEndpoint3 p u ((List.ofFn w).take i.val)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.endpointPrefixStep3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u : Fin n) (w : Word s k) (i : Fin k) :
    endpointPrefix3 p u w i.succ = letterAction3 p (endpointPrefix3 p u w i.castSucc) (w i) := by
  have h : i.val < (List.ofFn w).length := by simp
  simp only [endpointPrefix3,Fin.val_succ,Fin.val_castSucc]
  rw [List.take_succ_eq_append_getElem h]
  simp [wordEndpoint3,List.foldl_append]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.endpointPrefixLast3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u : Fin n) (w : Word s k) :
    endpointPrefix3 p u w (Fin.last k) = wordEndpoint3 p u (List.ofFn w) := by
  simp [endpointPrefix3,List.take_of_length_le]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.ReducedFinWalk3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :=
  {w : Word s k // wordEndpoint3 p u (List.ofFn w) = v ∧ Friedman0405020WalkReadback.irreducible w}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.endpointPrefixFromWalk3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n))
    (u v : Fin n) (w : NBWalk23 (permutationGraph p) u v k) (i : Fin (k+1)) :
    endpointPrefix3 p u (fun j => (taggedPermutationGraph p).tag (w.val.2 j)) i = w.val.1 i := by
  induction i using Fin.induction with
  | zero => exact w.property.2.2.1.symm
  | succ i ih =>
    rw [endpointPrefixStep3,ih,(w.property.1 i).1,←actualArcTarget3,actualArcIdentity3]
    exact (w.property.1 i).2.symm

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.reducedWalkEquiv3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :
    ReducedFinWalk3 p u v k ≃ NBWalk23 (permutationGraph p) u v k := by
  let G := permutationGraph p
  let TG := taggedPermutationGraph p
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    refine ⟨(endpointPrefix3 p u w.val,fun i => actualArc3 p (endpointPrefix3 p u w.val i.castSucc) (w.val i)),
      ?_,?_,rfl,(endpointPrefixLast3 p u w.val).trans w.property.1⟩
    · intro i
      exact ⟨(actualArcSource3 p _ _).symm,
        (endpointPrefixStep3 p u w.val i).trans (actualArcTarget3 p _ _).symm⟩
    · intro i j hij heq
      have hh := congrArg TG.tag heq
      have hRev := TG.tag_opposite (actualArc3 p (endpointPrefix3 p u w.val i.castSucc) (w.val i))
      have hh' := hh.trans hRev
      change (taggedPermutationGraph p).tag (actualArc3 p (endpointPrefix3 p u w.val j.castSucc) (w.val j)) =
        inverseSig ((taggedPermutationGraph p).tag (actualArc3 p (endpointPrefix3 p u w.val i.castSucc) (w.val i))) at hh'
      rw [actualArcLabel3,actualArcLabel3] at hh'
      exact w.property.2 i j hij hh'
  · intro w
    refine ⟨fun i => TG.tag (w.val.2 i), ?_,?_⟩
    · exact (endpointPrefixLast3 p u _).symm.trans
        ((endpointPrefixFromWalk3 p u v w _).trans w.property.2.2.2)
    · intro i j hij heq
      have hIndex : i.succ = j.castSucc := Fin.ext hij.symm
      have hSource : G.source (w.val.2 j) = G.source (G.opposite (w.val.2 i)) :=
        (w.property.1 j).1.symm.trans (hIndex.symm ▸ (w.property.1 i).2)
      have hTag : TG.tag (w.val.2 j) = TG.tag (G.opposite (w.val.2 i)) :=
        heq.trans (TG.tag_opposite (w.val.2 i)).symm
      apply w.property.2.1 i j hij
      calc
        w.val.2 j = actualArc3 p (G.source (w.val.2 j)) (TG.tag (w.val.2 j)) := (actualArcIdentity3 p _).symm
        _ = actualArc3 p (G.source (G.opposite (w.val.2 i))) (TG.tag (G.opposite (w.val.2 i))) := by rw [hSource,hTag]
        _ = G.opposite (w.val.2 i) := actualArcIdentity3 p _
  · intro w
    apply Subtype.ext
    funext j
    exact actualArcLabel3 p _ _
  · intro w
    apply Subtype.ext
    apply Prod.ext
    · exact funext (endpointPrefixFromWalk3 p u v w)
    · funext j
      change actualArc3 p (endpointPrefix3 p u (fun i => TG.tag (w.val.2 i)) j.castSucc) (TG.tag (w.val.2 j)) =
        w.val.2 j
      rw [endpointPrefixFromWalk3 p u v w,(w.property.1 j).1,actualArcIdentity3]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.reducedWalkMatrix3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :
    irreducibleWalkMatrix (permutationGraph p) k u v = (Nat.card (ReducedFinWalk3 p u v k) : ℝ) := by
  classical
  rw [Nat.card_congr (reducedWalkEquiv3 p u v k),irreducibleWalkMatrix,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply congrArg (fun k : ℕ => (k : ℝ))
  apply congrArg Finset.card
  ext X
  simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.paritySet3 (k : ℕ) : Finset ℕ := open Classical in
  (Finset.range (k+1)).filter (fun i => Even (k-i))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.ParityIndex3 (k : ℕ) := (↑(paritySet3 k) : Type)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.ReducedTarget3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ) :=
  Σ i : ParityIndex3 k, ReducedFinWalk3 p u v i.val

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.rawTarget3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n)
    (w : RawFinWalk3 p u v k) : ReducedTarget3 p u v k := by
  let L := FreeGroup.reduce (List.ofFn w.val)
  have hI : L.length ∈ paritySet3 k := by
    obtain ⟨j,hj⟩ := (FreeGroup.reduce.red (L := List.ofFn w.val)).length
    rw [List.length_ofFn] at hj
    change k = L.length + 2*j at hj
    simp only [paritySet3,Finset.mem_filter,Finset.mem_range]
    refine ⟨by omega,⟨j,by omega⟩⟩
  let w₀ := L.get
  have hL : List.ofFn w₀ = L := List.ofFn_get L
  have hRed : FreeGroup.IsReduced (List.ofFn w₀) := by
    rw [hL,FreeGroup.isReduced_iff_reduce_eq]
    exact FreeGroup.reduce.idem
  refine ⟨⟨L.length,hI⟩,w₀,?_,reducedOfFnIrreducible3 w₀ hRed⟩
  rw [hL,←wordEndpointReduction3 p u FreeGroup.reduce.red]
  exact w.property

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.targetWord3 {s n k : ℕ} {p : Fin s → Equiv.Perm (Fin n)} {u v : Fin n}
    (a : ReducedTarget3 p u v k) : List (Letter s) := List.ofFn a.2.val

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.targetWordInjective3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) :
    Function.Injective (@targetWord3 s n k p u v) := by
  rintro ⟨i,L⟩ ⟨j,T⟩ h
  have hi : i = j := Subtype.ext (by simpa [targetWord3] using congrArg List.length h)
  subst j
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (List.ofFn_injective h)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.rawTargetWord3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n)
    (w : RawFinWalk3 p u v k) :
    targetWord3 (rawTarget3 p u v w) = FreeGroup.reduce (List.ofFn w.val) := List.ofFn_get _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.rawReductionFiberEquiv3 {s n k : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n)
    (a : ReducedTarget3 p u v k) :
    {w : RawFinWalk3 p u v k // rawTarget3 p u v w = a} ≃ ReductionFiber3 s k (targetWord3 a) where
  toFun w := ⟨w.val.val, (rawTargetWord3 p u v w.val).symm.trans
    (congrArg targetWord3 w.property)⟩
  invFun w := by
    let f : RawFinWalk3 p u v k := ⟨w.val,
      (wordEndpointReduction3 p u FreeGroup.reduce.red).trans
        ((congrArg (wordEndpoint3 p u) w.property).trans a.2.property.1)⟩
    refine ⟨f,targetWordInjective3 p u v ?_⟩
    exact (rawTargetWord3 p u v f).trans w.property
  left_inv w := Subtype.ext (Subtype.ext rfl)
  right_inv w := Subtype.ext rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardRawThroughReduced3 {s n : ℕ} (p : Fin s → Equiv.Perm (Fin n)) (u v : Fin n) (k : ℕ)
    (hs : 0 < s) :
    Nat.card (RawFinWalk3 p u v k) =
      ∑ i : ParityIndex3 k, numberOfReductions s k (List.replicate i.val (⟨0,hs⟩,false)) *
        Nat.card (ReducedFinWalk3 p u v i.val) := by
  classical
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (rawTarget3 p u v)).symm,Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hFiber (a : ReducedTarget3 p u v k) :
      Fintype.card {w : RawFinWalk3 p u v k // rawTarget3 p u v w = a} =
        numberOfReductions s k (List.replicate a.1.val (⟨0,hs⟩,false)) := by
    rw [←Nat.card_eq_fintype_card,Nat.card_congr (rawReductionFiberEquiv3 p u v a),←cardReductionFiber3]
    exact reductionCountIndependent3 s k a.1.val hs a.2.val a.2.property.2
  simp only [hFiber]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,mul_comm]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation3 : equation3 := by
  classical
  intro s n hs p k
  let G := permutationGraph p
  have hs0 : 0 < s := by omega
  refine ⟨?_,fun i w hw => reductionCountIndependent3 s k i hs0 w hw⟩
  ext u v
  change (adjacency G ^ k) u v =
    (∑ i ∈ paritySet3 k,
      (numberOfReductions s k (List.replicate i (⟨0,hs0⟩,false)) : ℝ) • irreducibleWalkMatrix G i) u v
  rw [rawWalkMatrix3 p u v k,cardRawThroughReduced3 p u v k hs0,Nat.cast_sum,Matrix.sum_apply]
  have h₀ (i : ParityIndex3 k) :
      ((numberOfReductions s k (List.replicate i.val (⟨0,hs0⟩,false)) *
        Nat.card (ReducedFinWalk3 p u v i.val) : ℕ) : ℝ) =
      (((numberOfReductions s k (List.replicate i.val (⟨0,hs0⟩,false))) : ℝ) •
        irreducibleWalkMatrix G i.val) u v := by
    rw [Matrix.smul_apply,reducedWalkMatrix3 p u v,Nat.cast_mul,smul_eq_mul]
  simp_rw [h₀]
  exact (Finset.sum_subtype (paritySet3 k) (fun _ => Iff.rfl) (fun i =>
    ((numberOfReductions s k (List.replicate i (⟨0,hs0⟩,false)) : ℝ) • irreducibleWalkMatrix G i) u v)).symm






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.schurNonnegativePow24 {V : Type} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℝ) (hT : ∀ i j, 0 ≤ T i j) (k : ℕ) (i j : V) :
    0 ≤ (T^k) i j := by
  induction k generalizing i j with
  | zero => by_cases h : i=j <;> simp [h]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (hT i z) (ih z j))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.schurWeightBound24 {V : Type} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℝ) (w : V → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hT : ∀ i j, 0 ≤ T i j) (hRow : ∀ i, (T *ᵥ w) i ≤ R*w i) :
    ∀ k i, (T^k *ᵥ w) i ≤ R^k*w i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i
    rw [pow_succ',←Matrix.mulVec_mulVec]
    calc
      (T *ᵥ (T^k *ᵥ w)) i ≤ ∑ j, T i j * (R^k*w j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hT i j))
      _ = R^k * (T *ᵥ w) i := by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ R^(k+1)*w i := by
        rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hRow i) (pow_nonneg hR _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
set_option maxHeartbeats 600000 in
theorem Friedman0405020LateReadback.schurEvenEntryBound24 {V : Type} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℝ) (w : V → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hT : ∀ i j, 0 ≤ T i j) (hSym : Tᵀ = T) (hw : ∀ i, 0 < w i)
    (hRow : ∀ i, (T *ᵥ w) i ≤ R*w i) (k : ℕ) (hk : Even k) (i j : V) :
    (T^k) i j ≤ R^k := by
  classical
  have diag (x : V) : (T^k) x x ≤ R^k := by
    have hh : (T^k) x x * w x ≤ (T^k *ᵥ w) x :=
      Finset.single_le_sum (f := fun y => (T^k) x y*w y)
        (fun y _ => mul_nonneg (schurNonnegativePow24 T hT k x y) (hw y).le) (Finset.mem_univ x)
    exact le_of_mul_le_mul_right (hh.trans (schurWeightBound24 T w R hR hT hRow k x)) (hw x)
  obtain ⟨m,rfl⟩ := hk
  have hSymm : (T^m)ᵀ = T^m := by rw [Matrix.transpose_pow,hSym]
  have hRep (a b : V) : (T^(m+m)) a b = ∑ x, (T^m) a x * (T^m) b x := by
    rw [pow_add,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun x _ => by
      have h := congrFun (congrFun hSymm x) b
      rw [←h]
      rfl)
  calc
    (T^(m+m)) i j = ∑ x, (T^m) i x * (T^m) j x := hRep i j
    _ ≤ Real.sqrt (∑ x, (T^m) i x * (T^m) i x) *
        Real.sqrt (∑ x, (T^m) j x * (T^m) j x) :=
      by simpa only [pow_two] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ((T^m) i) ((T^m) j)
    _ = Real.sqrt ((T^(m+m)) i i)*Real.sqrt ((T^(m+m)) j j) := by rw [←hRep,←hRep]
    _ ≤ Real.sqrt (R^(m+m))*Real.sqrt (R^(m+m)) :=
      mul_le_mul (Real.sqrt_le_sqrt (diag i)) (Real.sqrt_le_sqrt (diag j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = R^(m+m) := Real.mul_self_sqrt (pow_nonneg hR _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.offDiag24 (d : ℝ) (i : ℕ) : ℝ :=
  if i=0 then Real.sqrt d else Real.sqrt (d-1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.jacobi24 (d : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if j.val=i.val+1 then offDiag24 d i.val else 0) +
    (if i.val=j.val+1 then offDiag24 d j.val else 0)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiNonnegative24 (d : ℝ) (N : ℕ) (i j : Fin N) : 0 ≤ jacobi24 d N i j := by
  unfold jacobi24 offDiag24
  split_ifs <;> positivity

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiSymmetric24 (d : ℝ) (N : ℕ) : (jacobi24 d N)ᵀ = jacobi24 d N := by
  ext i j
  exact add_comm _ _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiMulVec24 (d : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (jacobi24 d N *ᵥ x) i =
      (if h : i.val+1<N then offDiag24 d i.val * x ⟨i.val+1,h⟩ else 0) +
        (if 0 < i.val then offDiag24 d (i.val-1) * x ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  unfold Matrix.mulVec dotProduct jacobi24
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · let j : Fin N := ⟨i.val+1,h⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro z _ hz
        have hv : z.val ≠ i.val+1 := fun hz' => hz (Fin.ext hz')
        simp [hv]
      · simp
    · apply Finset.sum_eq_zero
      intro j _
      have hj : j.val ≠ i.val+1 := by omega
      simp [hj]
  · split_ifs with h
    · let j : Fin N := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single j]
      · have hj : i.val = j.val+1 := by dsimp [j]; omega
        rw [ite_eq_left hj]
      · intro z _ hz
        have hv : i.val ≠ z.val+1 := by
          intro hv
          exact hz (Fin.ext (by dsimp [j]; omega))
        simp [hv]
      · simp
    · apply Finset.sum_eq_zero
      intro j _
      have hj : i.val ≠ j.val+1 := by omega
      simp [hj]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiMatrixMul24 (d : ℝ) {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (jacobi24 d N*X) i j =
      (if h : i.val+1<N then offDiag24 d i.val * X ⟨i.val+1,h⟩ j else 0) +
        (if 0 < i.val then offDiag24 d (i.val-1) * X ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j else 0) := by
  exact jacobiMulVec24 d (fun a => X a j) i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.schurVec24 (d : ℝ) {N : ℕ} (i : Fin N) : ℝ :=
  if i.val=0 then Real.sqrt (d-1)/Real.sqrt d else 1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.schurVecPositive24 {d : ℝ} (hd : 2 ≤ d) {N : ℕ} (i : Fin N) :
    0 < schurVec24 d i := by
  unfold schurVec24
  split_ifs
  · exact div_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
  · norm_num

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiRows24 {d : ℝ} (hd : 2 ≤ d) {N : ℕ} (i : Fin N) :
    (jacobi24 d N *ᵥ schurVec24 d) i ≤ (2*Real.sqrt (d-1))*schurVec24 d i := by
  rw [jacobiMulVec24]
  have hA : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have hB : 0 < Real.sqrt (d-1) := Real.sqrt_pos.2 (by linarith)
  have hAA : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  have hBB : Real.sqrt (d-1)*Real.sqrt (d-1) = d-1 := Real.mul_self_sqrt (by linarith)
  by_cases hi : i.val=0
  · have hdown : ¬ (0 < i.val) := by omega
    rw [ite_eq_right hdown,add_zero]
    have hw : schurVec24 d i = Real.sqrt (d-1)/Real.sqrt d := ite_eq_left hi
    rw [hw]
    split_ifs with hup
    · have hUp : (⟨i.val+1,hup⟩ : Fin N).val ≠ 0 := Nat.succ_ne_zero _
      have hwUp : schurVec24 d (⟨i.val+1,hup⟩ : Fin N) = 1 := ite_eq_right hUp
      have hb : offDiag24 d i.val = Real.sqrt d := ite_eq_left hi
      rw [hwUp,hb,mul_one,←mul_div_assoc]
      apply (le_div_iff₀ hA).2
      rw [hAA,mul_assoc,hBB]
      linarith
    · exact mul_nonneg (by positivity) (div_nonneg hB.le hA.le)
  · have hip : 0 < i.val := Nat.pos_of_ne_zero hi
    have htop (hiup : i.val+1 < N) : offDiag24 d i.val * schurVec24 d (⟨i.val+1,hiup⟩ : Fin N) =
        Real.sqrt (d-1) := by simp [offDiag24,schurVec24,hi]
    have hlow : offDiag24 d (i.val-1) * schurVec24 d (⟨i.val-1,by omega⟩ : Fin N) = Real.sqrt (d-1) := by
      by_cases h0 : i.val-1=0
      · simp only [offDiag24,schurVec24,h0,ite_true]
        field_simp
      · simp [offDiag24,schurVec24,h0]
    rw [ite_eq_left hip,hlow]
    change (if h : i.val+1 < N then offDiag24 d i.val * schurVec24 d ⟨i.val+1,h⟩ else 0) +
      Real.sqrt (d-1) ≤ 2*Real.sqrt (d-1)*(if i.val=0 then Real.sqrt (d-1)/Real.sqrt d else 1)
    rw [ite_eq_right hi,mul_one]
    split_ifs with hup
    · rw [htop hup]
      linarith
    · linarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.radialWeight24 (d : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 1 else Real.sqrt d * (Real.sqrt (d-1))^(i-1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.radialWeightUp24 (d : ℝ) (hd : 2 ≤ d) (i : ℕ) :
    offDiag24 d i * radialWeight24 d (i+1) =
      (if i=0 then d else d-1) * radialWeight24 d i := by
  cases i with
  | zero => simp [offDiag24,radialWeight24,Real.mul_self_sqrt (show 0 ≤ d by linarith)]
  | succ i =>
    have hB : Real.sqrt (d-1)*Real.sqrt (d-1) = d-1 := Real.mul_self_sqrt (by linarith)
    simp only [offDiag24,radialWeight24,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [pow_succ]
    linear_combination (Real.sqrt d * Real.sqrt (d-1)^i)*hB

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.radialWeightDown24 (d : ℝ) (i : ℕ) (hi : 0 < i) :
    offDiag24 d (i-1)*radialWeight24 d (i-1) = radialWeight24 d i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  cases j with
  | zero => simp [offDiag24,radialWeight24]
  | succ j => simp [offDiag24,radialWeight24,pow_succ]; ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.jacobiPowRadial24 (s N : ℕ) (hs : 0 < s) (hN : 0 < N) :
    ∀ k, ∀ i : Fin N, i.val+k<N →
      (jacobi24 (2*s : ℝ) N ^ k) i ⟨0,hN⟩ =
        radialWeight24 (2*s : ℝ) i.val * (radialCount3 s k i.val : ℝ) := by
  let d : ℝ := 2*s
  have hd : 2 ≤ d := by
    dsimp [d]
    exact_mod_cast (show 2 ≤ 2*s by omega)
  intro k
  induction k with
  | zero =>
    intro i _
    by_cases hi : i.val=0
    · have he : i = ⟨0,hN⟩ := Fin.ext hi
      subst i
      simp [radialWeight24,radialCount3]
    · have he : i ≠ ⟨0,hN⟩ := fun h => hi (congrArg Fin.val h)
      simp [he,radialWeight24,radialCount3,hi]
  | succ k ih =>
    intro i hk
    have hTop : i.val+1<N := by omega
    have hTopK : (⟨i.val+1,hTop⟩ : Fin N).val+k<N := by change i.val+1+k<N; omega
    rw [pow_succ',jacobiMatrixMul24,dite_eq_left hTop,ih _ hTopK,←mul_assoc,radialWeightUp24 d hd]
    by_cases ho : i.val=0
    · have hi : i = (⟨0,hN⟩ : Fin N) := Fin.ext ho
      subst i
      simp [d,radialCount3,radialWeight24]
    · have hp := Nat.pos_of_ne_zero ho
      have hDownK : (⟨i.val-1,by omega⟩ : Fin N).val+k<N := by change i.val-1+k<N; omega
      rw [ite_eq_left hp,ih _ hDownK,←mul_assoc]
      have hRep : offDiag24 d (i.val-1) * radialWeight24 d (i.val-1) = radialWeight24 d i.val :=
        radialWeightDown24 d i.val hp
      change ((if i.val=0 then d else d-1) * radialWeight24 d i.val) *
          (radialCount3 s k (i.val+1) : ℝ) +
          (offDiag24 d (i.val-1)*radialWeight24 d (i.val-1)) *
            (radialCount3 s k (i.val-1) : ℝ) =
        radialWeight24 d i.val * (radialCount3 s (k+1) i.val : ℝ)
      rw [hRep,ite_eq_right ho]
      have he : radialCount3 s (k+1) i.val =
          radialCount3 s k (i.val-1)+(2*s-1)*radialCount3 s k (i.val+1) := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ho
        rw [hj]
        rfl
      rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ 2*s by omega),Nat.cast_one]
      push_cast
      ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.invRadialWeight24 {d : ℝ} (hd : 2 ≤ d) (i : ℕ) (hi : 0 < i) :
    (radialWeight24 d i)⁻¹ = (d-1)^(-(i : ℝ)/2)*Real.sqrt ((d-1)/d) := by
  have hRpos : 0 < Real.sqrt (d-1) := Real.sqrt_pos.2 (by linarith)
  have hDpos : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have hRpow : (d-1)^((i : ℝ)/2) = (Real.sqrt (d-1))^i := by
    rw [div_eq_mul_inv,mul_comm,Real.rpow_mul (by linarith),Real.rpow_natCast]
    ring_nf
    rw [Real.sqrt_eq_rpow]
  rw [radialWeight24,ite_eq_right hi.ne',show -(i : ℝ)/2 = -((i : ℝ)/2) by ring,
    Real.rpow_neg (by linarith),hRpow,Real.sqrt_div (by linarith)]
  have hPow : (Real.sqrt (d-1))^i = (Real.sqrt (d-1))^(i-1)*Real.sqrt (d-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hi]
    rfl
  rw [hPow]
  field_simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveLemma24 : lemma24 := by
  intro s k i hs hk _ w hw
  let d : ℝ := 2*s
  have hd : 2 ≤ d := by
    dsimp [d]
    exact_mod_cast (show 2 ≤ 2*s by omega)
  let N := i+k+1
  have hN : 0 < N := by dsimp [N]; omega
  let row : Fin N := ⟨i,by dsimp [N]; omega⟩
  let zero : Fin N := ⟨0,hN⟩
  have hPow := schurEvenEntryBound24 (jacobi24 d N) (schurVec24 d) (2*Real.sqrt (d-1))
    (by positivity) (jacobiNonnegative24 d N) (jacobiSymmetric24 d N)
    (schurVecPositive24 hd) (jacobiRows24 hd) k hk row zero
  change (jacobi24 d N ^ k) row zero ≤ (2*Real.sqrt (d-1))^k at hPow
  rw [jacobiPowRadial24 s N (by omega) hN k row (by dsimp [row,N]; omega)] at hPow
  have hRad := reductionsRadial3 s k (List.ofFn w) (ofFnReduced3 w hw)
  rw [List.length_ofFn] at hRad
  dsimp only
  rw [hRad]
  refine ⟨?_,?_⟩
  · intro hi
    have hp : 0 < radialWeight24 d i := by
      rw [radialWeight24,ite_eq_right hi.ne']
      exact mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (Real.sqrt_pos.2 (by linarith)) _)
    have hBound : (radialCount3 s k i : ℝ) ≤ (2*Real.sqrt (d-1))^k / radialWeight24 d i :=
      (le_div_iff₀ hp).2 (by rw [mul_comm]; exact hPow)
    exact hBound.trans_eq (by rw [div_eq_mul_inv,invRadialWeight24 hd i hi]; ring)
  · intro hi
    simpa [row,hi,radialWeight24,d] using hPow







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.pairedLoopless25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G) (e : E) :
    G.source e ≠ G.target e := by
  intro h
  apply hG (G.source e) [e]
  refine ⟨by simp,?_,by simp [reduced],by simp⟩
  exact ⟨rfl,h.symm⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.pairedSimple25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G) : SimpleGraph V where
  Adj := G.adjacent
  symm := ⟨by
    intro u v h
    obtain ⟨a,ha,hb⟩ := h
    exact ⟨G.opposite a,hb,by
      change G.source (G.opposite (G.opposite a)) = u
      rw [G.opposite_involutive,ha]⟩⟩
  loopless := ⟨by
    intro u h
    obtain ⟨a,ha,hb⟩ := h
    exact pairedLoopless25 G hG a (ha.trans hb.symm)⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.pairedNoParallel25 {V E : Type} (G : PairedGraph V E)
    (hG : undirectedAcyclic G) (a b : E) (hsrc : G.source a = G.source b)
    (htgt : G.target a = G.target b) : a=b := by
  by_contra hab
  apply hG (G.source a) [a,G.opposite b]
  refine ⟨by simp,?_,?_,?_⟩
  · exact ⟨rfl,htgt,by change G.source (G.opposite (G.opposite b)) = G.source a; rw [G.opposite_involutive,hsrc]⟩
  · simp only [reduced,List.isChain_cons_cons,List.isChain_singleton,and_true,nonbacktrackingStep,
      PairedGraph.target]
    exact ⟨htgt,G.opposite_involutive.injective.ne hab⟩
  · have hu : G.source a ≠ G.source (G.opposite b) := by
      change G.source a ≠ G.target b
      rw [←htgt]
      exact pairedLoopless25 G hG a
    simpa using hu

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.dartArc25 {V E : Type} (G : PairedGraph V E)
    (hG : undirectedAcyclic G) (d : (pairedSimple25 G hG).Dart) : E :=
  Classical.choose d.adj

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.dartArcSource25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G)
    (d : (pairedSimple25 G hG).Dart) : G.source (dartArc25 G hG d)=d.fst :=
  (Classical.choose_spec d.adj).1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.dartArcTarget25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G)
    (d : (pairedSimple25 G hG).Dart) : G.target (dartArc25 G hG d)=d.snd :=
  (Classical.choose_spec d.adj).2

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.pairedWalk25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G)
    {u v : V} (p : (pairedSimple25 G hG).Walk u v) :
    (graphAsVLG G).isWalk u (p.darts.map (dartArc25 G hG)) v := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    rw [SimpleGraph.Walk.darts_cons,List.map_cons,DirectedVLG.isWalk]
    let a : (pairedSimple25 G hG).Dart := ⟨(u,w),h⟩
    change u = G.source (dartArc25 G hG a) ∧ (graphAsVLG G).isWalk
      (G.target (dartArc25 G hG a)) (List.map (dartArc25 G hG) p.darts) v
    rw [dartArcSource25,dartArcTarget25]
    exact ⟨rfl,ih⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.pairedTree25 {V E : Type} (G : PairedGraph V E)
    (hG : undirectedAcyclic G) (hConn : G.connected) : (pairedSimple25 G hG).IsTree := by
  classical
  let S := pairedSimple25 G hG
  refine ⟨?_,?_⟩
  · obtain ⟨root,hr⟩ := hConn
    have h (v : V) : S.Reachable root v := (S.reachable_iff_reflTransGen _ _).2 (hr v)
    let : Nonempty V := ⟨root⟩
    exact ⟨fun x y => (h x).symm.trans (h y)⟩
  · rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v p hp
    let es := p.darts.map (dartArc25 G hG)
    apply hG v es
    refine ⟨?_,pairedWalk25 G hG p,?_,?_⟩
    · intro h
      have hw : p.darts = [] := List.map_eq_nil_iff.mp h
      have hnil : p = SimpleGraph.Walk.nil := by
        cases p with
        | nil => rfl
        | cons e r => simp at hw
      exact hp.ne_nil hnil
    · unfold reduced
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i+1 < p.darts.length := by simpa [es] using hi
      let a := p.darts[i]'(by omega)
      let b := p.darts[i+1]
      have hab : a.snd = b.fst := by
        have h := p.isChain_dartAdj_darts
        rw [List.isChain_iff_getElem] at h
        exact h i hi'
      simp only [es,List.getElem_map,nonbacktrackingStep]
      change G.target (dartArc25 G hG a) = G.source (dartArc25 G hG b) ∧
        G.opposite (dartArc25 G hG a) ≠ dartArc25 G hG b
      refine ⟨(dartArcTarget25 G hG a).trans (hab.trans (dartArcSource25 G hG b).symm),?_⟩
      intro h
      have hab' : a.fst=b.snd := by
        rw [←dartArcSource25 G hG a,←dartArcTarget25 G hG b,←h,PairedGraph.target,G.opposite_involutive]
      have he : a.edge = b.edge := by
        change s(a.fst,a.snd) = s(b.fst,b.snd)
        rw [hab,hab',Sym2.eq_swap]
      have hN := hp.isTrail.edges_nodup
      rw [p.edges_eq_map_darts] at hN
      have hii : (p.darts.map SimpleGraph.Dart.edge)[i]'(by simpa using Nat.lt_of_succ_lt hi') =
          (p.darts.map SimpleGraph.Dart.edge)[i+1]'(by simpa using hi') := by simpa only [List.getElem_map] using he
      exact (Nat.ne_of_lt (Nat.lt_succ_self i)) (hN.getElem_inj_iff.mp hii)
    · have hmap :
          es.map G.source = p.darts.map (·.fst) := by
        simp only [es,List.map_map]
        apply congrArg (fun f => p.darts.map f)
        funext a
        exact dartArcSource25 G hG a
      rw [hmap,p.map_fst_darts]
      exact hp.nodup_dropLast_support

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.closerUnique25 {V : Type} (S : SimpleGraph V) (hS : S.IsTree)
    (root v a b : V) (ha : S.Adj a v) (hb : S.Adj b v)
    (hA : S.dist root a+1 = S.dist root v) (hB : S.dist root b+1 = S.dist root v) :
    a=b := by
  obtain ⟨pa,_,hpA⟩ := hS.connected.exists_path_of_dist root a
  obtain ⟨pb,_,hpB⟩ := hS.connected.exists_path_of_dist root b
  have hPa := (pa.concat ha).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat,hpA,hA])
  have hPb := (pb.concat hb).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat,hpB,hB])
  have h := (hS.isAcyclic.subsingleton_path root v).elim
    (⟨pa.concat ha,hPa⟩ : S.Path root v) (⟨pb.concat hb,hPb⟩ : S.Path root v)
  simpa using congrArg (fun P : S.Path root v => P.val.penultimate) h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.treeWeight25 {V : Type} (S : SimpleGraph V) (root : V) (r : ℝ) (v : V) : ℝ :=
  (r^S.dist root v)⁻¹

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.treeWeightPos25 {V : Type} (S : SimpleGraph V) (root : V) (r : ℝ) (hr : 0 < r) (v : V) :
    0 < treeWeight25 S root r v := inv_pos.mpr (pow_pos hr _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.treeRatioCloser25 {V : Type} (S : SimpleGraph V) (root v u : V) (r : ℝ)
    (hr : 0 < r) (h : S.dist root u+1 = S.dist root v) :
    treeWeight25 S root r u / treeWeight25 S root r v = r := by
  rw [treeWeight25,treeWeight25,←h,pow_succ]
  field_simp [ne_of_gt hr]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.treeRatioFarther25 {V : Type} (S : SimpleGraph V) (root v u : V) (r : ℝ)
    (hr : 0 < r) (h : S.dist root v+1 = S.dist root u) :
    treeWeight25 S root r u / treeWeight25 S root r v = r⁻¹ := by
  have h' := treeRatioCloser25 S root u v r hr h
  exact (inv_div (treeWeight25 S root r v) (treeWeight25 S root r u)).symm.trans (congrArg Inv.inv h')

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.From25 {V E : Type} (G : PairedGraph V E) (v : V) := {e : E // G.source e = v}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.treeRatioRow25 {V E : Type} (G : PairedGraph V E) (hG : undirectedAcyclic G)
    (hConn : G.connected) (d : ℕ) (hd : 2 ≤ d) (hReg : undirectedRegular G d)
    (root v : V) :
    (∑' e : From25 G v, treeWeight25 (pairedSimple25 G hG) root (Real.sqrt ((d : ℝ)-1)) (G.target e.val) /
      treeWeight25 (pairedSimple25 G hG) root (Real.sqrt ((d : ℝ)-1)) v) ≤ 2*Real.sqrt ((d : ℝ)-1) := by
  classical
  let S := pairedSimple25 G hG
  have hS := pairedTree25 G hG hConn
  let r := Real.sqrt ((d : ℝ)-1)
  have hdR : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrr : r*r = (d : ℝ)-1 := Real.mul_self_sqrt (by linarith)
  have hdPos : 1 ≤ d := by omega
  let w := treeWeight25 S root r
  let near := fun a : From25 G v => S.dist root (G.target a.val)+1 = S.dist root v
  let : Finite (From25 G v) := (hReg v).1
  let : Fintype (From25 G v) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hCount : Fintype.card (From25 G v) = d := Nat.card_eq_fintype_card.symm.trans (hReg v).2
  have hAdj (a : From25 G v) : S.Adj v (G.target a.val) := ⟨a.val,a.property,rfl⟩
  have hRatioFar (a : From25 G v) (ha : ¬ near a) : w (G.target a.val)/w v = r⁻¹ :=
    treeRatioFarther25 S root v (G.target a.val) r hr
      ((hS.dist_eq_dist_add_one_of_adj root (hAdj a)).resolve_left (by simpa [near,eq_comm] using ha)).symm
  change ∑ a : From25 G v, w (G.target a.val)/w v ≤ 2*r
  by_cases h : ∃ a, near a
  · obtain ⟨a,ha⟩ := h
    have hu (b : From25 G v) (hb : near b) : b=a := by
      apply Subtype.ext
      exact pairedNoParallel25 G hG b.val a.val (b.property.trans a.property.symm)
        (closerUnique25 S hS root v _ _ (hAdj b).symm (hAdj a).symm hb ha)
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have he : (∑ b ∈ Finset.univ.erase a, w (G.target b.val)/w v) =
      ∑ _b ∈ Finset.univ.erase a, r⁻¹ :=
      Finset.sum_congr rfl (fun b hb => hRatioFar b (fun h => Finset.ne_of_mem_erase hb (hu b h)))
    rw [he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,hCount,
      nsmul_eq_mul,Nat.cast_sub hdPos,Nat.cast_one,treeRatioCloser25 S root v _ r hr ha,←hrr]
    field_simp [ne_of_gt hr]
    norm_num
  · push Not at h
    have he : (∑ a : From25 G v, w (G.target a.val)/w v) = ∑ _a : From25 G v, r⁻¹ :=
      Finset.sum_congr rfl (fun a _ => hRatioFar a (h a))
    rw [he,Finset.sum_const,Finset.card_univ,hCount,nsmul_eq_mul,←div_eq_mul_inv]
    apply (div_le_iff₀ hr).2
    nlinarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.graphLpSquared25 {V : Type} (f : GraphL2 V) :
    (∑' v, ENNReal.ofReal ((f v)^2)) = ENNReal.ofReal (‖f‖^2) := by
  have hSum := lp.hasSum_norm (f := f) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hs : HasSum (fun v : V => (f v)^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hSum
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,hs.tsum_eq]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.fromSigmaEquiv25 {V E : Type} (G : PairedGraph V E) :
    (Σ v : V, From25 G v) ≃ E where
  toFun e := e.2.val
  invFun e := ⟨G.source e,e,rfl⟩
  left_inv := fun ⟨v,e,he⟩ => by subst v; rfl
  right_inv _ := rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
set_option maxHeartbeats 1000000 in
theorem Friedman0405020LateReadback.sumBySource25 {V E : Type} (G : PairedGraph V E) (F : E → ℝ≥0∞) :
    (∑' v : V, ∑' e : From25 G v, F e.val) = ∑' e : E, F e := by
  rw [←tsum_sigma' (fun a : Σ v, From25 G v => F a.2.val)]
  exact (fromSigmaEquiv25 G).tsum_eq F

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.squareAdjacencyBound25 {V E : Type} (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V) (hA : adjacencyOperator G A)
    (hFin : ∀ v, Finite (From25 G v)) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (R : ℝ) (hR : 0 ≤ R)
    (hRow : ∀ v : V, (∑' e : From25 G v, w (G.target e.val)/w v) ≤ R) :
    ‖A‖ ≤ R := by
  classical
  let (v : V) : Finite (From25 G v) := hFin v
  let (v : V) : Fintype (From25 G v) := Fintype.ofFinite _
  apply A.opNorm_le_bound hR
  intro f
  let forward (e : E) : ℝ := w (G.target e)/w (G.source e)
  let reverse (e : E) : ℝ := w (G.source e)/w (G.target e)
  let out (e : E) : ℝ≥0∞ := ENNReal.ofReal (reverse e * f (G.target e)^2)
  let incoming (e : E) : ℝ≥0∞ := ENNReal.ofReal (forward e * f (G.source e)^2)
  have hfwd (e : E) : 0 < forward e := div_pos (hw _) (hw _)
  have hrev (e : E) : 0 < reverse e := div_pos (hw _) (hw _)
  have hSwap (a : E) : out (G.opposite a) = incoming a := by
    have ht : G.target (G.opposite a) = G.source a := congrArg G.source (G.opposite_involutive a)
    simp only [out,incoming,reverse,forward,ht]
    rfl
  have hRow' (v : V) : (∑' a : From25 G v, forward a.val) ≤ R := by
    refine le_of_eq_of_le ?_ (hRow v)
    exact tsum_congr (fun a => by simp [forward,a.property])
  have hLocal (v : V) : ENNReal.ofReal (((A f) v)^2) ≤
      ENNReal.ofReal R * (∑' a : From25 G v, out a.val) := by
    have hPt : ((A f) v)^2 ≤ R * ∑' a : From25 G v, reverse a.val * f (G.target a.val)^2 := by
      rw [hA,tsum_fintype,tsum_fintype]
      calc
        (∑ a : From25 G v, f (G.target a.val))^2 ≤
            (∑ a : From25 G v, forward a.val) * ∑ a : From25 G v, reverse a.val * f (G.target a.val)^2 := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
            (fun a _ => (hfwd a.val).le) (fun a _ => mul_nonneg (hrev a.val).le (sq_nonneg _)) ?_
          intro a _
          dsimp only [forward,reverse]
          have hn₀ := (hw (G.source a.val)).ne'
          have hn₁ := (hw (G.target a.val)).ne'
          field_simp
          rfl
        _ ≤ R * ∑ a : From25 G v, reverse a.val * f (G.target a.val)^2 := by
          have hr := hRow' v
          rw [tsum_fintype] at hr
          exact mul_le_mul_of_nonneg_right hr
            (Finset.sum_nonneg (fun a _ => mul_nonneg (hrev a.val).le (sq_nonneg _)))
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun a : From25 G v =>
      mul_nonneg (hrev a.val).le (sq_nonneg _)) (hasSum_fintype _).summable,←ENNReal.ofReal_mul hR]
    exact ENNReal.ofReal_le_ofReal hPt
  have hPoint (v : V) : (∑' a : From25 G v, incoming a.val) ≤
      ENNReal.ofReal R * ENNReal.ofReal ((f v)^2) := by
    have hStep : ∑' a : From25 G v, incoming a.val =
        (∑' a : From25 G v, ENNReal.ofReal (forward a.val)) * ENNReal.ofReal ((f v)^2) := by
      rw [←ENNReal.tsum_mul_right]
      apply tsum_congr
      intro a
      simp only [incoming,a.property,ENNReal.ofReal_mul (hfwd a.val).le]
    rw [hStep,←ENNReal.ofReal_tsum_of_nonneg (fun a : From25 G v => (hfwd a.val).le) (hasSum_fintype _).summable]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hRow' v)) le_rfl
  have hS : ENNReal.ofReal (‖A f‖^2) ≤ ENNReal.ofReal ((R*‖f‖)^2) := calc
    ENNReal.ofReal (‖A f‖^2) = ∑' v, ENNReal.ofReal (((A f) v)^2) := (graphLpSquared25 (A f)).symm
    _ ≤ ∑' v : V, ENNReal.ofReal R * (∑' e : From25 G v, out e.val) := tsum_le_tsum hLocal
    _ = ENNReal.ofReal R * ∑' e : E, out e := by rw [ENNReal.tsum_mul_left,sumBySource25]
    _ = ENNReal.ofReal R * ∑' e : E, incoming e := by
      congr 1
      let inv : E ≃ E := ⟨G.opposite,G.opposite,G.opposite_involutive,G.opposite_involutive⟩
      exact (inv.tsum_eq out).symm.trans (tsum_congr hSwap)
    _ = ENNReal.ofReal R * ∑' v : V, ∑' e : From25 G v, incoming e.val := by rw [sumBySource25]
    _ ≤ ENNReal.ofReal R * ∑' v : V, ENNReal.ofReal R * ENNReal.ofReal ((f v)^2) :=
      mul_le_mul' le_rfl (tsum_le_tsum hPoint)
    _ = ENNReal.ofReal ((R*‖f‖)^2) := by
      rw [ENNReal.tsum_mul_left,graphLpSquared25,mul_pow,pow_two,pow_two,
        ENNReal.ofReal_mul (mul_nonneg hR hR),ENNReal.ofReal_mul hR,
        ENNReal.ofReal_mul (norm_nonneg _)]
      ac_rfl
  have hSquare := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hS
  nlinarith [norm_nonneg (A f),mul_nonneg hR (norm_nonneg f)]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveSublemma25 : sublemma25 := by
  intro d V E _ _ G A hd hConn hAcyc hReg hA
  have ht := hConn
  obtain ⟨root,_⟩ := ht
  let r := Real.sqrt ((d : ℝ)-1)
  let w := treeWeight25 (pairedSimple25 G hAcyc) root r
  have hdR : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  exact squareAdjacencyBound25 G A hA (fun v => (hReg v).1) w
    (treeWeightPos25 _ root r hr) (2*r) (by positivity)
    (treeRatioRow25 G hAcyc hConn d hd hReg root)







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.memReps58 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    i ∈ reps24 f ↔ first24 f i = i := by
  constructor
  · rintro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ((firstEqual24 f i j).mpr (hj ▸ firstValue24 f j)).trans hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstIff58 {m : ℕ} {A : Type} (f : Fin m → A) (i : Fin m) :
    first24 f i = i ↔ ¬ ∃ j < i, f j = f i := by
  constructor
  · intro h
    rintro ⟨j,hji,hf⟩
    exact (not_le_of_gt hji) (h ▸ firstMinimal24 f i j hf)
  · intro h
    exact le_antisymm (firstMinimal24 f i i rfl)
      (le_of_not_gt (fun hlt => h ⟨first24 f i,hlt,firstValue24 f i⟩))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.repsCardImage58 {m : ℕ} {A : Type} [DecidableEq A] (f : Fin m → A) :
    (reps24 f).card = (Finset.univ.image f).card := by
  have h : (reps24 f).image f = Finset.univ.image f := by
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,memReps58]
    constructor
    · rintro ⟨i,_,hi⟩
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨first24 f i,(memReps58 f _).mp
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩),(firstValue24 f i).trans hi⟩
  rw [← h,Finset.card_image_of_injOn]
  intro i hi j hj he
  exact ((memReps58 f i).mp hi).symm.trans (((firstEqual24 f i j).mpr he).trans
    ((memReps58 f j).mp hj))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.newVertices58 {k : ℕ} (t : Itinerary (k+1) k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => first24 t i.succ = i.succ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countNewVertices58 {k : ℕ} (t : Itinerary (k+1) k) :
    visited t = (newVertices58 t).card + 1 := by
  unfold visited
  rw [← repsCardImage58]
  have h : reps24 t = insert 0 ((newVertices58 t).map (Fin.succEmb k)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [memReps58,firstIff58]
    · simp [memReps58,newVertices58]
  rw [h,Finset.card_insert_of_notMem,Finset.card_map]
  simp [Fin.ext_iff]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.countEdgeKeys58 {s k : ℕ} (x : WalkPair s (k+1) k) :
    (reps24 (edgeKey24 x)).card = forced x.1 x.2 := by
  let E := Finset.univ.image (edgeKey24 x)
  rw [repsCardImage58]
  change E.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  let Ej := E.filter (fun p => p.1 = j)
  have h : Ej.image Prod.snd = (stepPositions x.1 j).image (source x.1 x.2) := by
    ext a
    constructor
    · intro ha
      obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp ha
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (congrArg Prod.fst hi).trans (Finset.mem_filter.mp hy).2⟩,
        (congrArg Prod.snd hi).trans hy'⟩
    · intro ha
      obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨edgeKey24 x i,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,(Finset.mem_filter.mp hi).2⟩,hi'⟩
  change Ej.card = ((stepPositions x.1 j).image (source x.1 x.2)).card
  rw [← h,Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.oldDestination58 {s k : ℕ} {x : WalkPair s (k+1) k}
    {p : Fin s → Equiv.Perm (Fin (k+1))} (hp : walkConstraints24 p x)
    {i j : Fin k} (h : edgeKey24 x j = edgeKey24 x i) :
    x.2 (if (x.1 i).2 = (x.1 j).2 then j.succ else j.castSucc) = x.2 i.succ := by
  have hE := numberedEndpoints24 hp h
  rcases hE with ⟨hS,hT⟩
  cases hb : (x.1 i).2 <;> cases hc : (x.1 j).2 <;>
    first | simpa [source,target,hb,hc] using hT | simpa [source,target,hb,hc] using hS

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.freshForNew58 {s k : ℕ} {x : WalkPair s (k+1) k}
    {p : Fin s → Equiv.Perm (Fin (k+1))} (hp : walkConstraints24 p x) :
    newVertices58 x.2 ⊆ reps24 (edgeKey24 x) := by
  intro i hi
  rw [memReps58, firstIff58]
  rintro ⟨j,hji,he⟩
  have hn : first24 x.2 i.succ = i.succ := (Finset.mem_filter.mp hi).2
  apply (firstIff58 _ _).mp hn
  refine ⟨if (x.1 i).2 = (x.1 j).2 then j.succ else j.castSucc, ?_, oldDestination58 hp he⟩
  split
  · exact Fin.succ_lt_succ_iff.mpr hji
  · change j.val < i.val+1
    exact Nat.lt_succ_of_lt hji

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.coincidences58 {s k : ℕ} (x : WalkPair s (k+1) k) : Finset (Fin k) :=
  reps24 (edgeKey24 x) \ newVertices58 x.2

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.numberCoincidences58 {s k r : ℕ} {x : WalkPair s (k+1) k}
    {p : Fin s → Equiv.Perm (Fin (k+1))} (hp : walkConstraints24 p x)
    (hOrder : order x.1 x.2 ≤ (r : ℤ)-1) : (coincidences58 x).card ≤ r := by
  have hC := Finset.card_sdiff_add_card_eq_card (freshForNew58 hp)
  have hV := countNewVertices58 x.2
  have hE := countEdgeKeys58 x
  change (forced x.1 x.2 : ℤ) - (visited x.2 : ℤ) ≤ _ at hOrder
  change (coincidences58 x).card + (newVertices58 x.2).card = _ at hC
  omega

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.priorKeyTest58 {s k : ℕ} {x : WalkPair s (k+1) k}
    {p : Fin s → Equiv.Perm (Fin (k+1))} (hp : walkConstraints24 p x)
    (i j : Fin k) :
    edgeKey24 x j = edgeKey24 x i ↔ (x.1 j).1 = (x.1 i).1 ∧
      (if (x.1 i).2 then target x.1 x.2 j else source x.1 x.2 j) = x.2 i.castSucc := by
  have h' : (x.1 j).1 = (x.1 i).1 →
      (target x.1 x.2 j = target x.1 x.2 i ↔ source x.1 x.2 j = source x.1 x.2 i) := by
    intro h
    have hj := hp j
    rw [h] at hj
    rw [← hj, ← hp i, (p (x.1 i).1).injective.eq_iff]
  constructor
  · intro h
    have hL := congrArg Prod.fst h
    have hS := congrArg Prod.snd h
    change source x.1 x.2 j = source x.1 x.2 i at hS
    refine ⟨hL,?_⟩
    cases hB : (x.1 i).2
    · simpa [source,hB] using hS
    · simpa [target,hB] using (h' hL).mpr hS
  · rintro ⟨hL,hE⟩
    change ((x.1 j).1, source x.1 x.2 j) = ((x.1 i).1, source x.1 x.2 i)
    refine @Prod.ext (Fin s) (Fin (k+1)) _ _ hL ?_
    change source x.1 x.2 j = source x.1 x.2 i
    cases hB : (x.1 i).2
    · simpa [source,hB] using hE
    · exact (h' hL).mp (by simpa [target,hB] using hE)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.priorPreserved58 {s k : ℕ} {w : Word s k} {t u : Itinerary (k+1) k}
    {p q : Fin s → Equiv.Perm (Fin (k+1))}
    (hp : walkConstraints24 p (w,t)) (hq : walkConstraints24 q (w,u))
    {i j : Fin k} (hji : j < i)
    (h : ∀ a ≤ i.castSucc, t a = u a) :
    edgeKey24 (w,t) j = edgeKey24 (w,t) i ↔
      edgeKey24 (w,u) j = edgeKey24 (w,u) i := by
  rw [priorKeyTest58 hp,priorKeyTest58 hq]
  have hj₀ := h j.castSucc (show j.val ≤ i.val from hji.le)
  have hj₁ := h j.succ (show j.val+1 ≤ i.val from hji)
  have hi := h i.castSucc le_rfl
  cases hB : (w i).2 <;> cases hC : (w j).2 <;>
    simp [source,target,hB,hC,hj₀,hj₁,hi]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.EncodedCoincidences58 (k r : ℕ) :=
  Σ S : {S : Finset (Fin k) // S.card ≤ r}, (S.val → Fin k)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.earlierIndex58 {s k : ℕ} (x : WalkPair s (k+1) k)
    (i : Fin k) (hi : i ∈ coincidences58 x) : Fin k := by
  have hd : first24 x.2 i.succ ≠ i.succ := by
    intro he
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  have hle := firstMinimal24 x.2 i.succ i.succ rfl
  have hlt := lt_of_le_of_ne hle hd
  change (first24 x.2 i.succ).val < i.val+1 at hlt
  exact ⟨_,hlt.trans_le i.isLt⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.earlierIndexLe58 {s k : ℕ} (x : WalkPair s (k+1) k) (i : Fin k)
    (hi : i ∈ coincidences58 x) : (earlierIndex58 x i hi).castSucc ≤ i.castSucc := by
  have hd : first24 x.2 i.succ ≠ i.succ := by
    intro he
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  have hlt := lt_of_le_of_ne (firstMinimal24 x.2 i.succ i.succ rfl) hd
  change (first24 x.2 i.succ).val < i.val+1 at hlt
  change (first24 x.2 i.succ).val ≤ i.val
  exact Nat.le_of_lt_succ hlt

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.earlierIndexValue58 {s k : ℕ} (x : WalkPair s (k+1) k) (i : Fin k)
    (hi : i ∈ coincidences58 x) : x.2 (earlierIndex58 x i hi).castSucc = x.2 i.succ :=
  firstValue24 x.2 i.succ

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.SmallClasses58 {s k : ℕ} (w : Word s k) (r : ℕ) :=
    {t : Itinerary (k+1) k // initialNaming t ∧ walkFeasible w t ∧ order w t ≤ (r : ℤ)-1}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.coincidenceCode58 {s k : ℕ} (w : Word s k) (r : ℕ) (t : SmallClasses58 w r) :
    EncodedCoincidences58 k r := by
  let S := coincidences58 (w,t.val)
  have hp : walkConstraints24 (Classical.choose t.property.2.1) (w,t.val) :=
    Classical.choose_spec t.property.2.1
  have hr := numberCoincidences58 hp t.property.2.2
  exact ⟨⟨S,hr⟩,fun i => earlierIndex58 (w,t.val) i.val i.property⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.probeCode58 {k r : ℕ} (C : EncodedCoincidences58 k r) (i : Fin k) :
    Option (Fin k) := if h : i ∈ C.1.val then some (C.2 ⟨i,h⟩) else none

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstVertex58 {k : ℕ} {t : Itinerary (k+1) k} (ht : initialNaming t) :
    t 0 = 0 := by
  by_contra h
  have hv : (0 : Fin (k+1)) < t 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h)
  obtain ⟨j,hj,hjv⟩ := ht 0 0 hv
  rw [Fin.le_zero_iff.mp hj] at hjv
  exact h hjv

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.firstNewAgrees58 {k : ℕ} {t u : Itinerary (k+1) k}
    (ht : initialNaming t) (hu : initialNaming u) (i : Fin k)
    (htn : first24 t i.succ = i.succ) (hun : first24 u i.succ = i.succ)
    (h : ∀ j ≤ i.castSucc, t j = u j) : t i.succ = u i.succ := by
  rcases lt_trichotomy (t i.succ) (u i.succ) with hv | he | hv
  · obtain ⟨j,hj,he⟩ := hu i.succ (t i.succ) hv
    have hj' : j < i.succ := lt_of_le_of_ne hj (fun he' => hv.ne (he' ▸ he).symm)
    have he' := (h j (show j.val ≤ i.val from Nat.le_of_lt_succ hj')).trans he
    exact False.elim ((firstIff58 t i.succ).mp htn ⟨j,hj',he'⟩)
  · exact he
  · obtain ⟨j,hj,he⟩ := ht i.succ (u i.succ) hv
    have hj' : j < i.succ := lt_of_le_of_ne hj (fun he' => hv.ne (he' ▸ he).symm)
    have he' := (h j (show j.val ≤ i.val from Nat.le_of_lt_succ hj')).symm.trans he
    exact False.elim ((firstIff58 u i.succ).mp hun ⟨j,hj',he'⟩)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.coincidenceCodeInjective58 {s k r : ℕ} (w : Word s k) :
    Function.Injective (coincidenceCode58 w r) := by
  intro t u he
  obtain ⟨p,hp⟩ := t.property.2.1
  obtain ⟨q,hq⟩ := u.property.2.1
  have hSet : coincidences58 (w,t.val) = coincidences58 (w,u.val) :=
    congrArg (fun z : EncodedCoincidences58 k r => z.1.val) he
  apply Subtype.ext
  suffices h : ∀ j : Fin (k+1), ∀ a ≤ j, t.val a = u.val a from
    funext fun j => h j j le_rfl
  intro j
  induction j using Fin.inductionOn with
  | zero =>
    intro a ha
    rw [Fin.le_zero_iff.mp ha]
    exact (firstVertex58 t.property.1).trans (firstVertex58 u.property.1).symm
  | succ i ih =>
    intro a ha
    by_cases hprev : a ≤ i.castSucc
    · exact ih a hprev
    have ha' : a = i.succ := Fin.ext (Nat.le_antisymm ha
      (Nat.succ_le_of_lt (lt_of_not_ge (show ¬ a.val ≤ i.val from hprev))))
    subst a
    by_cases hFresh : first24 (edgeKey24 (w,t.val)) i = i
    · have hFresh' : first24 (edgeKey24 (w,u.val)) i = i :=
        (firstIff58 _ _).mpr (by
          rintro ⟨b,hb,hkey⟩
          exact ((firstIff58 _ _).mp hFresh) ⟨b,hb,(priorPreserved58 hp hq hb ih).mpr hkey⟩)
      by_cases hi : i ∈ coincidences58 (w,t.val)
      · have hi' : i ∈ coincidences58 (w,u.val) := hSet ▸ hi
        have hE := congrArg (fun z => probeCode58 z i) he
        have hIdx : earlierIndex58 (w,t.val) i hi = earlierIndex58 (w,u.val) i hi' := by
          apply Option.some.inj
          change (if h : i ∈ coincidences58 (w,t.val) then some (earlierIndex58 (w,t.val) i h) else none) =
            (if h : i ∈ coincidences58 (w,u.val) then some (earlierIndex58 (w,u.val) i h) else none) at hE
          simpa only [dite_eq_left hi,dite_eq_left hi'] using hE
        calc
          _ = t.val (earlierIndex58 (w,t.val) i hi).castSucc :=
            (earlierIndexValue58 (w,t.val) i hi).symm
          _ = u.val (earlierIndex58 (w,t.val) i hi).castSucc := ih _ (earlierIndexLe58 _ _ _)
          _ = _ := by
            rw [hIdx]
            exact earlierIndexValue58 (w,u.val) i hi'
      · have hi' : i ∉ coincidences58 (w,u.val) := hSet ▸ hi
        have htn : first24 t.val i.succ = i.succ := by
          by_contra! hn
          apply hi
          exact Finset.mem_sdiff.mpr ⟨(memReps58 _ _).mpr hFresh,
            fun he => hn (Finset.mem_filter.mp he).2⟩
        have hun : first24 u.val i.succ = i.succ := by
          by_contra! hn
          apply hi'
          exact Finset.mem_sdiff.mpr ⟨(memReps58 _ _).mpr hFresh',
            fun he => hn (Finset.mem_filter.mp he).2⟩
        exact firstNewAgrees58 t.property.1 u.property.1 i htn hun ih
    · obtain ⟨b,hb,hk⟩ := Classical.not_not.mp (fun h => hFresh ((firstIff58 _ _).mpr h))
      have hk' := (priorPreserved58 hp hq hb ih).mp hk
      let c := if (w i).2 = (w b).2 then b.succ else b.castSucc
      have hc : c ≤ i.castSucc := by
        dsimp only [c]
        split
        · exact show b.val+1 ≤ i.val from hb
        · exact show b.val ≤ i.val from hb.le
      exact (oldDestination58 (x:=(w,t.val)) hp hk).symm.trans
        ((ih c hc).trans (oldDestination58 (x:=(w,u.val)) hq hk'))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.cardCoincidenceCodes58 (k r : ℕ) :
    Fintype.card (EncodedCoincidences58 k r) = classPolynomialBound k r := by
  classical
  let e : {S : Finset (Fin k) // S.card ≤ r} ≃
      (Σ j : Fin (r+1), {S : Finset (Fin k) // S.card = j.val}) :=
    { toFun := fun S => ⟨⟨S.val.card,Nat.lt_succ_of_le S.property⟩,S.val,rfl⟩
      invFun := fun S => ⟨S.2.val, S.2.property.le.trans (Nat.le_of_lt_succ S.1.isLt)⟩
      left_inv := fun S => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨j,hj⟩,⟨S,hS⟩⟩
        change S.card = j at hS
        subst j
        rfl }
  calc
    Fintype.card (EncodedCoincidences58 k r) =
        ∑ S : {S : Finset (Fin k) // S.card ≤ r}, k^S.val.card := by
      simp only [EncodedCoincidences58,Fintype.card_sigma,Fintype.card_fun,
        Fintype.card_coe,Fintype.card_fin]
    _ = ∑ S : (Σ j : Fin (r+1), {S : Finset (Fin k) // S.card = j.val}), k^S.2.val.card :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ j : Fin (r+1), k.choose j.val * k^j.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ _ : {S : Finset (Fin k) // S.card = j.val}, k^j.val :=
          Finset.sum_congr rfl (fun S _ => congrArg (k^·) S.property)
        _ = _ := by
          simp [Fintype.card_finset_len]
    _ = classPolynomialBound k r := by
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => k.choose j*k^j) (r+1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveLemma58 : lemma58 := by
  classical
  intro r
  refine ⟨(r : ℝ)+1,by positivity,?_⟩
  intro s k _ hk w _
  refine ⟨?_,?_⟩
  · have h := Fintype.card_le_of_injective _ (coincidenceCodeInjective58 (r:=r) w)
    rw [cardCoincidenceCodes58] at h
    simpa only [SmallClasses58,Fintype.card_subtype,countSmallClass] using h
  · exact_mod_cast classPolynomialBoundEstimate k r hk

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.classBoundGeometric58 (k : ℕ) (hk : 2 ≤ k) (r : ℕ) :
    3 * classPolynomialBound k r ≤ 4*k^(2*r) := by
  induction r with
  | zero => simp [classPolynomialBound]
  | succ r ih =>
    have hStep : k.choose (r+1)*k^(r+1) ≤ k^(2*(r+1)) := by
      calc
        _ ≤ k^(r+1)*k^(r+1) := Nat.mul_le_mul_right _ (Nat.choose_le_pow k (r+1))
        _ = _ := by rw [← pow_add,two_mul]
    have h4 : 4*k^(2*r) ≤ k^(2*(r+1)) := by
      rw [show 2*(r+1) = 2+2*r by omega,pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ k^2)
    change 3 * (∑ j ∈ Finset.range (r+1+1), k.choose j*k^j) ≤ _
    rw [Finset.sum_range_succ,Nat.mul_add]
    change 3*classPolynomialBound k r + 3*(k.choose (r+1)*k^(r+1)) ≤ _
    omega

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.classBoundOne58 (r : ℕ) : classPolynomialBound 1 r ≤ 2 := by
  cases r with
  | zero => simp [classPolynomialBound]
  | succ r =>
    have h := Finset.sum_subset (Finset.range_mono (show 2 ≤ r+1+1 by omega))
      (f := fun j => (1 : ℕ).choose j * 1^j) (by
        intro j _ hj
        have hj' : 1 < j := by simpa [Finset.mem_range] using hj
        rw [Nat.choose_eq_zero_of_lt hj',zero_mul])
    unfold classPolynomialBound
    rw [← h]
    decide

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.printedLemma58Uniform : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r s k : ℕ, 0 < s → 0 < k →
    ∀ w : Word s k, Friedman0405020WalkReadback.irreducible w →
      countSmallClass w r ≤ classPolynomialBound k r ∧
      (classPolynomialBound k r : ℝ) ≤ C*(k : ℝ)^(2*r) ∧
      (2 ≤ k → (classPolynomialBound k r : ℝ) ≤ (4/3 : ℝ)*(k : ℝ)^(2*r))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.provePrintedLemma58Uniform : printedLemma58Uniform := by
  refine ⟨2,by norm_num,?_⟩
  intro r s k hs hk w hw
  have hUpper (h : 2 ≤ k) :
      (classPolynomialBound k r : ℝ) ≤ (4/3 : ℝ)*(k : ℝ)^(2*r) := by
    have h' : 3*(classPolynomialBound k r : ℝ) ≤ 4*(k : ℝ)^(2*r) := by
      exact_mod_cast classBoundGeometric58 k h r
    linarith
  obtain ⟨C,hC,hF⟩ := proveLemma58 r
  refine ⟨(hF s k hs hk w hw).1,?_,hUpper⟩
  rcases eq_or_ne k 1 with rfl | h
  · simp only [Nat.cast_one, one_pow, mul_one]
    exact_mod_cast classBoundOne58 r
  · exact (hUpper (by omega)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.normalizedFactor17 (n a : ℕ) : ℝ :=
  ∏ i ∈ Finset.range a, (1 - (i : ℝ) / (n : ℝ))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingFactorialNormalized17 {n a : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    (n.descFactorial a : ℝ) = (n : ℝ)^a * normalizedFactor17 n a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  unfold normalizedFactor17
  have hp : (∏ _i ∈ Finset.range a, (n : ℝ)) = (n : ℝ)^a := by simp
  rw [← hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans ha)]
  field_simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.factorialRatio17 {n a : ℕ} (ha : a ≤ n) :
    ((n - a).factorial : ℝ) / (n.factorial : ℝ) = (n.descFactorial a : ℝ)⁻¹ := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hd : (n.descFactorial a : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr ha).ne'
  have h : (n.descFactorial a : ℝ) * ((n-a).factorial : ℝ) = (n.factorial : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial ha
  field_simp
  linarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.visitedBound17 {n k : ℕ} (t : Itinerary n k) : visited t ≤ k + 1 := by
  simpa [visited] using Finset.card_image_le (s := (Finset.univ : Finset (Fin (k+1)))) (f := t)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.prescribedBound17 {s n k : ℕ} (w : Word s k) (t : Itinerary n k) (j : Fin s) :
    prescribed w t j ≤ k :=
  Finset.card_image_le.trans (by simpa using Finset.card_le_univ (stepPositions w j))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftedFeasible17 {s n m k : ℕ} (h : m ≤ n) (w : Word s k) (t : Itinerary m k)
    (ht : walkFeasible w t) : walkFeasible w (Fin.castLE h ∘ t) := by
  obtain ⟨p,hp⟩ := ht
  let e : Fin m ↪ Fin n := Fin.castLEEmb h
  refine ⟨fun j => (p j).viaEmbedding e, ?_⟩
  intro i
  have hs : source w (Fin.castLE h ∘ t) i = e (source w t i) := by
    unfold source
    split_ifs <;> rfl
  have hd : target w (Fin.castLE h ∘ t) i = e (target w t i) := by
    unfold target
    split_ifs <;> rfl
  rw [hs,hd,Equiv.Perm.viaEmbedding_apply,hp i]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftedVisited17 {n m k : ℕ} (h : m ≤ n) (t : Itinerary m k) :
    visited (Fin.castLE h ∘ t) = visited t := by
  unfold visited
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ (show Function.Injective (Fin.castLE h) from
    (Fin.castLEEmb h).injective)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.liftedPrescribed17 {s n m k : ℕ} (h : m ≤ n) (w : Word s k)
    (t : Itinerary m k) (j : Fin s) :
    prescribed w (Fin.castLE h ∘ t) j = prescribed w t j := by
  have he : source w (Fin.castLE h ∘ t) = Fin.castLE h ∘ source w t := by
    funext i
    simp only [source, Function.comp_apply]
    split_ifs <;> rfl
  unfold prescribed
  rw [he, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (show Function.Injective (Fin.castLE h) from
    (Fin.castLEEmb h).injective)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.normalizedSymmetrized17 {s k n : ℕ} (hs : 0 < s) (hk : 0 < k) (hn : k+1 ≤ n)
    (w : Word s k) (t : Itinerary (k+1) k) (ht : walkFeasible w t) :
    symmetrized w (Fin.castLE hn ∘ t) * (n : ℝ)^(order w t) =
      normalizedFactor17 n (visited t) / (∏ j : Fin s, normalizedFactor17 n (prescribed w t j)) := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hv := (visitedBound17 t).trans hn
  have ha (j : Fin s) := (prescribedBound17 w t j).trans (by omega : k ≤ n)
  have hp := proveEquation16 s n k hs hn0 hk w _ (liftedFeasible17 hn w t ht)
  rw [symmetrized, hp, liftedVisited17]
  simp_rw [liftedPrescribed17, factorialRatio17 (ha _), fallingFactorialNormalized17 hn0 hv,
    fallingFactorialNormalized17 hn0 (ha _)]
  rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [order, forced, zpow_sub₀ hn', zpow_natCast, zpow_natCast]
  field_simp [hn']

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.seriesValue17 (x : ℝ) (P : PowerSeries ℝ) (y : ℝ) : Prop :=
  Summable (fun i : ℕ => ‖PowerSeries.coeff i P * x^i‖) ∧
    HasSum (fun i : ℕ => PowerSeries.coeff i P * x^i) y

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.seriesValueMul17 {x a b : ℝ} {P Q : PowerSeries ℝ}
    (hP : seriesValue17 x P a) (hQ : seriesValue17 x Q b) :
    seriesValue17 x (P * Q) (a * b) := by
  have h (i : ℕ) : PowerSeries.coeff i (P * Q) * x^i =
      ∑ ij ∈ Finset.antidiagonal i,
        (PowerSeries.coeff ij.1 P * x^ij.1) * (PowerSeries.coeff ij.2 Q * x^ij.2) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    ring
  unfold seriesValue17
  simp_rw [h]
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨hs, ?_⟩
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1
  rw [hP.2.tsum_eq, hQ.2.tsum_eq] at hm
  exact hm.symm ▸ hs.of_norm.hasSum

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.seriesValueOne17 (x : ℝ) : seriesValue17 x (1 : PowerSeries ℝ) 1 := by
  have h (i : ℕ) : PowerSeries.coeff i (1 : PowerSeries ℝ) * x^i =
      if i = 0 then 1 else 0 := by cases i <;> simp [PowerSeries.coeff_one]
  unfold seriesValue17
  simp_rw [h]
  exact ⟨(hasSum_single (0 : ℕ) (by intro j hj; simp [hj])).summable,
    hasSum_single (0 : ℕ) (by intro j hj; simp [hj])⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.seriesValueProd17 {ι : Type*} {x : ℝ} (s : Finset ι)
    (P : ι → PowerSeries ℝ) (y : ι → ℝ)
    (h : ∀ i ∈ s, seriesValue17 x (P i) (y i)) :
    seriesValue17 x (∏ i ∈ s, P i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seriesValueOne17 x
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact seriesValueMul17 (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.seriesValueLinear17 (i : ℕ) (x : ℝ) :
    seriesValue17 x (Friedman0405020WalkReadback.linearFactor i) (1 - (i : ℝ)*x) := by
  have h (r : ℕ) : PowerSeries.coeff r (Friedman0405020WalkReadback.linearFactor i) * x^r =
      (if r = 0 then 1 else 0) - (if r = 1 then (i : ℝ)*x else 0) := by
    by_cases hr : r = 0
    · subst r; simp [Friedman0405020WalkReadback.linearFactor]
    · by_cases h1 : r = 1
      · subst r; simp [Friedman0405020WalkReadback.linearFactor]
      · simp [Friedman0405020WalkReadback.linearFactor, PowerSeries.coeff_one,
          PowerSeries.coeff_X, hr, h1]
  have h0 : HasSum (fun r : ℕ => if r = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_single 0 (by intro j hj; simp [hj])
  have h1 : HasSum (fun r : ℕ => if r = 1 then (i : ℝ)*x else 0) ((i : ℝ)*x) :=
    hasSum_single 1 (by intro j hj; simp [hj])
  unfold seriesValue17
  simp_rw [h]
  refine ⟨?_, h0.sub h1⟩
  have hs : HasSum (fun r : ℕ => if r = 1 then ‖(i : ℝ)*x‖ else 0) ‖(i : ℝ)*x‖ :=
    hasSum_single 1 (by intro j hj; simp [hj])
  refine (h0.summable.add hs.summable).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  by_cases h0' : r = 0
  · subst r; simp
  · by_cases h1' : r = 1
    · subst r; simp
    · simp [h0', h1']

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.inverseLinearFactorCoefficients17 (i : ℕ) (r : ℕ) :
    PowerSeries.coeff r ((Friedman0405020WalkReadback.linearFactor i)⁻¹) = (i : ℝ)^r := by
  let G : PowerSeries ℝ := PowerSeries.mk fun r => (i : ℝ)^r
  have h : G = (Friedman0405020WalkReadback.linearFactor i)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [Friedman0405020WalkReadback.linearFactor])).mpr
    rw [Friedman0405020WalkReadback.linearFactor, show G * (1 - PowerSeries.C (i : ℝ)*PowerSeries.X) =
      G - PowerSeries.C (i : ℝ)*(G*PowerSeries.X) by ring]
    ext n
    cases n with
    | zero => simp [G]
    | succ n => simp [G, PowerSeries.coeff_succ_mul_X, pow_succ']
  rw [← h]
  exact PowerSeries.coeff_mk _ _

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.seriesValueInverseLinear17 (i : ℕ) (x : ℝ) (h : ‖(i : ℝ)*x‖ < 1) :
    seriesValue17 x ((Friedman0405020WalkReadback.linearFactor i)⁻¹) (1 - (i : ℝ)*x)⁻¹ := by
  unfold seriesValue17
  simp_rw [inverseLinearFactorCoefficients17, ← mul_pow]
  exact ⟨by simpa only [norm_pow] using (hasSum_geometric_of_lt_one (norm_nonneg _) h).summable,
    hasSum_geometric_of_norm_lt_one h⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.coefficientHasSumEq17 {s k n : ℕ} (hs : 0 < s) (hk : 0 < k) (hn : k+1 ≤ n)
    (w : Word s k) (t : Itinerary (k+1) k) (ht : walkFeasible w t) :
    HasSum (fun r : ℕ => coefficient w t r / (n : ℝ)^r)
      (symmetrized w (Fin.castLE hn ∘ t) * (n : ℝ)^(order w t)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := (n : ℝ)⁻¹
  have hv := seriesValueProd17 (Finset.range (visited t))
    Friedman0405020WalkReadback.linearFactor (fun i => 1 - (i : ℝ)*x)
    (fun i _ => seriesValueLinear17 i x)
  have hd : seriesValue17 x
      (∏ j : Fin s, ∏ i ∈ Finset.range (prescribed w t j), (Friedman0405020WalkReadback.linearFactor i)⁻¹)
      (∏ j : Fin s, ∏ i ∈ Finset.range (prescribed w t j), (1 - (i : ℝ)*x)⁻¹) := by
    apply seriesValueProd17
    intro j _
    apply seriesValueProd17
    intro i hi
    apply seriesValueInverseLinear17
    have hin : i < n := (Finset.mem_range.mp hi).trans_le ((prescribedBound17 w t j).trans (by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [x]; positivity)]
    change (i : ℝ) * (n : ℝ)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hn']
    exact_mod_cast hin
  have H := (seriesValueMul17 hv hd).2
  rw [normalizedSymmetrized17 hs hk hn w t ht]
  simp only [x, normalizedFactor17, div_eq_mul_inv, Finset.prod_inv_distrib, inv_pow] at H ⊢
  exact H






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.powerSumPolynomial17 (j : ℕ) : Polynomial ℚ :=
  Polynomial.C (((j : ℚ)+1)⁻¹) *
    (Polynomial.bernoulli (j+1) - Polynomial.C (auditBernoulli17 (j+1) : ℚ))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.powerSumPolynomialDegree17 (j : ℕ) :
    (powerSumPolynomial17 j).natDegree ≤ j+1 := by
  exact (Polynomial.natDegree_C_mul_le _ _).trans (show
    (Polynomial.bernoulli (j+1) - Polynomial.C (auditBernoulli17 (j+1))).natDegree ≤ j+1 from by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.bernoulli_def]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro a ha
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · simp)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.powerSumPolynomialEval17 (j n : ℕ) :
    (powerSumPolynomial17 j).eval (n : ℚ) = ∑ k ∈ Finset.range n, (k : ℚ)^j := by
  simp only [powerSumPolynomial17, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
  rw [← Polynomial.sum_range_pow_eq_bernoulli_sub]
  have hne : (j : ℚ)+1 ≠ 0 := by positivity
  rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.polynomialSum17 (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ p.support, Polynomial.C (p.coeff j) * powerSumPolynomial17 j

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.polynomialSumDegree17 (p : Polynomial ℚ) :
    (polynomialSum17 p).natDegree ≤ p.natDegree+1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((powerSumPolynomialDegree17 j).trans (Nat.add_le_add_right
      (Polynomial.le_natDegree_of_mem_supp j hj) 1))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.polynomialSumEval17 (p : Polynomial ℚ) (n : ℕ) :
    (polynomialSum17 p).eval (n : ℚ) = ∑ k ∈ Finset.range n, p.eval (k:ℚ) := by
  unfold polynomialSum17
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,powerSumPolynomialEval17]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.fallingCoefficientPolynomial17 : ℕ → Polynomial ℚ
  | 0 => 1
  | i+1 => -polynomialSum17 (Polynomial.X * fallingCoefficientPolynomial17 i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingCoefficientDegree17 (i : ℕ) :
    (fallingCoefficientPolynomial17 i).natDegree ≤ 2*i := by
  induction i with
  | zero => simp [fallingCoefficientPolynomial17]
  | succ i ih =>
    simp only [fallingCoefficientPolynomial17,Polynomial.natDegree_neg]
    refine (polynomialSumDegree17 _).trans (Nat.add_le_add_right
      ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)) _ |>.trans ?_)
    rw [Polynomial.natDegree_X]
    omega

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.fallingQ17 (m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range m, (1 - PowerSeries.C (j:ℚ)*PowerSeries.X)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.fallingR17 (m : ℕ) : PowerSeries ℝ :=
  ∏ j ∈ Finset.range m, (1 - PowerSeries.C (j:ℝ)*PowerSeries.X)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingQStep17 (m i : ℕ) :
    PowerSeries.coeff (i+1) (fallingQ17 (m+1)) =
      PowerSeries.coeff (i+1) (fallingQ17 m) - (m : ℚ)*PowerSeries.coeff i (fallingQ17 m) := by
  unfold fallingQ17
  rw [Finset.prod_range_succ,mul_sub,mul_one,←mul_assoc,map_sub,
    PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,mul_comm]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingCoefficientEvalQ17 (i n : ℕ) :
    (fallingCoefficientPolynomial17 i).eval (n:ℚ) = PowerSeries.coeff i (fallingQ17 n) := by
  induction i generalizing n with
  | zero =>
    simp [fallingCoefficientPolynomial17,fallingQ17,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ i ih =>
    induction n with
    | zero =>
      rw [fallingCoefficientPolynomial17,Polynomial.eval_neg,polynomialSumEval17]
      simp [fallingQ17,PowerSeries.coeff_one]
    | succ n hn =>
      simp only [fallingCoefficientPolynomial17,Polynomial.eval_neg,polynomialSumEval17,
        Polynomial.eval_mul,Polynomial.eval_X,Finset.sum_range_succ,neg_add_rev]
      rw [ih n,fallingQStep17]
      rw [← hn,fallingCoefficientPolynomial17,Polynomial.eval_neg,polynomialSumEval17]
      simp only [Polynomial.eval_mul,Polynomial.eval_X]
      ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.mapFallingQ17 (n : ℕ) :
    PowerSeries.map (Rat.castHom ℝ) (fallingQ17 n) = fallingR17 n := by
  simp [fallingQ17,fallingR17,PowerSeries.map_X]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingCoefficientEvalR17 (i n : ℕ) :
    ((fallingCoefficientPolynomial17 i).map (Rat.castHom ℝ)).eval (n:ℝ) =
      PowerSeries.coeff i (fallingR17 n) := by
  rw [← mapFallingQ17,PowerSeries.coeff_map,Polynomial.eval_natCast_map,fallingCoefficientEvalQ17]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.oneVariablePolynomial17 {A : Type} (j : A) (p : Polynomial ℚ) : MvPolynomial A ℝ :=
  p.eval₂ ((MvPolynomial.C : ℝ →+* MvPolynomial A ℝ).comp (Rat.castHom ℝ)) (MvPolynomial.X j)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.oneVariableDegree17 {A : Type} (j : A) (p : Polynomial ℚ) :
    (oneVariablePolynomial17 j p).totalDegree ≤ p.natDegree := by
  rw [oneVariablePolynomial17,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [RingHom.comp_apply,MvPolynomial.totalDegree_C,zero_add]
  calc
    _ ≤ i * (MvPolynomial.X j : MvPolynomial A ℝ).totalDegree := MvPolynomial.totalDegree_pow _ _
    _ ≤ p.natDegree := by simpa using Polynomial.le_natDegree_of_mem_supp i hi

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.oneVariableEval17 {A : Type} (j : A) (v : A → ℝ) (p : Polynomial ℚ) :
    MvPolynomial.eval v (oneVariablePolynomial17 j p) = (p.map (Rat.castHom ℝ)).eval (v j) := by
  rw [oneVariablePolynomial17,Polynomial.eval_map,Polynomial.hom_eval₂]
  congr 2
  · ext q
    simp
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.genericFalling17 {A : Type} (j : A) : PowerSeries (MvPolynomial A ℝ) :=
  PowerSeries.mk (fun i => oneVariablePolynomial17 j (fallingCoefficientPolynomial17 i))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.genericFallingConstant17 {A : Type} (j : A) :
    PowerSeries.constantCoeff (genericFalling17 j) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,genericFalling17,PowerSeries.coeff_mk]
  simp [fallingCoefficientPolynomial17,oneVariablePolynomial17]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.evaluatedFalling17 {A : Type} (j : A) (v : A → ℝ) (m : ℕ)
    (hm : v j = (m:ℝ)) :
    PowerSeries.map (MvPolynomial.eval v) (genericFalling17 j) = fallingR17 m := by
  ext i
  rw [PowerSeries.coeff_map,genericFalling17,PowerSeries.coeff_mk,oneVariableEval17,hm,
    fallingCoefficientEvalR17]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.gradedBound17 {A : Type} (q : PowerSeries (MvPolynomial A ℝ)) : Prop :=
  ∀ i, (PowerSeries.coeff i q).totalDegree ≤ 2*i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.genericFallingDegree17 {A : Type} (j : A) : gradedBound17 (genericFalling17 j) :=
  fun i => by
    rw [genericFalling17,PowerSeries.coeff_mk]
    exact (oneVariableDegree17 _ _).trans (fallingCoefficientDegree17 i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.degreeMultiplication17 {A : Type} {p q : PowerSeries (MvPolynomial A ℝ)}
    (hp : gradedBound17 p) (hq : gradedBound17 q) : gradedBound17 (p*q) := by
  intro i
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  have ha' := Finset.mem_antidiagonal.mp ha
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (hp a.1) (hq a.2)).trans
    (by rw [← Nat.mul_add,ha']))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.degreeProduct17 {ι A : Type} (s : Finset ι) (f : ι → PowerSeries (MvPolynomial A ℝ))
    (hf : ∀ j ∈ s, gradedBound17 (f j)) : gradedBound17 (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty,PowerSeries.coeff_one]
    split <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact degreeMultiplication17 (hf j (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.degreeNegation17 {A : Type} (q : MvPolynomial A ℝ) :
    (-q).totalDegree ≤ q.totalDegree := by
  have he : -q = MvPolynomial.C (-1 : ℝ) * q := by simp
  rw [he]
  simpa only [MvPolynomial.totalDegree_C,zero_add] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (-1 : ℝ)) q

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.degreeInverse17 {A : Type} (p : PowerSeries (MvPolynomial A ℝ))
    (hp : gradedBound17 p) : gradedBound17 (PowerSeries.invOfUnit p 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [PowerSeries.coeff_invOfUnit]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ite_eq_right hi,inv_one,Units.val_one,neg_one_mul]
      refine (degreeNegation17 _).trans ?_
      apply MvPolynomial.totalDegree_finsetSum_le
      intro a ha
      split
      · rename_i hlt
        have ha' := Finset.mem_antidiagonal.mp ha
        exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (hp _) (ih _ hlt)).trans (by rw [← Nat.mul_add,ha']))
      · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.evaluatedFallingInverse17 {A : Type} (j : A) (v : A → ℝ) (m : ℕ)
    (hm : v j = (m:ℝ)) :
    PowerSeries.map (MvPolynomial.eval v) (PowerSeries.invOfUnit (genericFalling17 j) 1) =
      (fallingR17 m)⁻¹ := by
  let g := PowerSeries.map (MvPolynomial.eval v) (PowerSeries.invOfUnit (genericFalling17 j) 1)
  have hProduct : g * fallingR17 m = 1 := by
    have hh := congrArg (PowerSeries.map (MvPolynomial.eval v))
      (PowerSeries.invOfUnit_mul (genericFalling17 j) 1 (genericFallingConstant17 j))
    simpa only [map_mul,map_one,evaluatedFalling17 j v m hm,g] using hh
  have hConst : PowerSeries.constantCoeff (fallingR17 m) = 1 := by simp [fallingR17]
  change g = _
  calc
    g = g * (fallingR17 m * (fallingR17 m)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ (hConst ▸ one_ne_zero),mul_one]
    _ = _ := by rw [← mul_assoc,hProduct,one_mul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.expansionSeries17 (s : ℕ) : PowerSeries (MvPolynomial (ExpansionVariable s) ℝ) :=
  genericFalling17 none * ∏ j : Fin s, PowerSeries.invOfUnit (genericFalling17 (some j)) 1

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.inverseFallingR17 (m : ℕ) :
    (fallingR17 m)⁻¹ =
      ∏ i ∈ Finset.range m, (Friedman0405020WalkReadback.linearFactor i)⁻¹ := by
  induction m with
  | zero => simp [fallingR17]
  | succ m ih =>
    rw [show fallingR17 (m+1) =
      fallingR17 m * Friedman0405020WalkReadback.linearFactor m from
        Finset.prod_range_succ _ _,PowerSeries.mul_inv_rev,ih,Finset.prod_range_succ,mul_comm]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.polynomialExpansionCoefficients17 (s : ℕ) :
    ∃ P : ℕ → MvPolynomial (ExpansionVariable s) ℝ,
      (∀ i, (P i).totalDegree ≤ 2*i) ∧
      ∀ n k : ℕ, ∀ (w : Word s k) (t : Itinerary n k), ∀ i,
        evaluateExpansion (P i) w t = coefficient w t i := by
  classical
  refine ⟨fun i => PowerSeries.coeff i (expansionSeries17 s), ?_,?_⟩
  · exact degreeMultiplication17 (genericFallingDegree17 _)
      (degreeProduct17 _ _ (fun j _ => degreeInverse17 _ (genericFallingDegree17 (some j))))
  · intro n k w t i
    let v : ExpansionVariable s → ℝ := fun j => match j with
      | none => visited t
      | some a => prescribed w t a
    change MvPolynomial.eval v (PowerSeries.coeff i (expansionSeries17 s)) = _
    rw [← PowerSeries.coeff_map,expansionSeries17,map_mul,map_prod]
    rw [evaluatedFalling17 none v (visited t) rfl]
    unfold coefficient
    apply congrArg (fun q => PowerSeries.coeff i (fallingR17 (visited t)*q))
    apply Finset.prod_congr rfl
    intro j _
    rw [evaluatedFallingInverse17 (some j) v (prescribed w t j) rfl,inverseFallingR17]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation17 : equation17 := by
  intro s hs
  obtain ⟨P,hDegree,hCoeff⟩ := polynomialExpansionCoefficients17 s
  refine ⟨P,hDegree,fun k hk w t ht => ⟨hCoeff (k+1) k w t,⟨k+1,?_⟩⟩⟩
  intro n hn _
  simp_rw [hCoeff]
  exact coefficientHasSumEq17 hs hk hn w t ht







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
noncomputable def Friedman0405020LateReadback.arcCount67 {V E : Type} (G : PairedGraph V E) : Matrix E E ℕ := by
  classical
  exact fun a b => if nonbacktrackingStep G a b then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.arcCount_complex67 {V E : Type} (G : PairedGraph V E) :
    (arcCount67 G).map (Nat.castRingHom ℂ) = G.nonbacktracking := by
  classical
  ext a b
  rw [Matrix.map_apply]
  unfold arcCount67 PairedGraph.nonbacktracking
  by_cases h : nonbacktrackingStep G a b
  · have h' : G.target a = G.source b ∧ G.opposite a ≠ b := h
    rw [ite_eq_left h,ite_eq_left h',map_one]
  · have h' : ¬ (G.target a = G.source b ∧ G.opposite a ≠ b) := h
    rw [ite_eq_right h,ite_eq_right h',map_zero]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.matSpectrum67 {V E : Type} [Fintype E] [DecidableEq E] (G : PairedGraph V E) (z : ℂ) :
    z ∈ spectrum ℂ G.nonbacktracking ↔ isNonbacktrackingEigenvalue G z := by
  let Φ := (Matrix.toLinAlgEquiv' : Matrix E E ℂ ≃ₐ[ℂ] Module.End ℂ (E → ℂ))
  rw [←AlgEquiv.spectrum_eq Φ G.nonbacktracking,←Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hz
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff] at hv
    exact ⟨v,hv.2,hv.1⟩
  · rintro ⟨v,hv,hev⟩
    have hEval : Φ G.nonbacktracking v = z • v := hev
    have hEV : Module.End.HasEigenvector (Φ G.nonbacktracking) z v := by
      rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
      exact ⟨hEval,hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hEV

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.irredRadius67 {V E : Type} [Fintype E] [DecidableEq E] (G : PairedGraph V E) :
    G.irredRadius = (auditSpectralRadius67 ℂ G.nonbacktracking).toReal := by
  let B := G.nonbacktracking
  have hFin : auditSpectralRadius67 ℂ B ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) B)
  have hBound (z : ℂ) (hz : isNonbacktrackingEigenvalue G z) :
      ‖z‖ ≤ (auditSpectralRadius67 ℂ B).toReal := by
    have hr : (‖z‖₊ : ℝ≥0∞) ≤ auditSpectralRadius67 ℂ B := by
      rw [auditSpectralRadius67, spectralRadius_eq_of_unital]
      exact le_iSup_of_le z (le_iSup_of_le ((matSpectrum67 G z).2 hz) le_rfl)
    exact ENNReal.toReal_mono hFin hr
  let S := insert 0 {r | ∃ z : ℂ, ∃ f : E → ℂ,
    f ≠ 0 ∧ G.nonbacktracking *ᵥ f = z • f ∧ r = ‖z‖}
  have hEach : ∀ r ∈ S, r ≤ (auditSpectralRadius67 ℂ B).toReal := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · positivity
    · obtain ⟨z,f,hf,hE,rfl⟩ := hr
      exact hBound z ⟨f,hf,hE⟩
  have hBdd : BddAbove S := ⟨_,hEach⟩
  apply le_antisymm
  · exact csSup_le ⟨0,Set.mem_insert _ _⟩ hEach
  · have hr0 : 0 ≤ G.irredRadius := le_csSup hBdd (Set.mem_insert _ _)
    have hr : auditSpectralRadius67 ℂ B ≤ ENNReal.ofReal G.irredRadius := by
      rw [auditSpectralRadius67, spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz => ?_
      have hZ := (matSpectrum67 G z).1 hz
      have hz' : ‖z‖ ≤ G.irredRadius := by
        obtain ⟨f,hf,hfE⟩ := hZ
        exact le_csSup hBdd (Set.mem_insert_of_mem _ ⟨z,f,hf,hfE,rfl⟩)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hz'
    simpa [ENNReal.toReal_ofReal hr0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.radiusLower67 {E : Type} [Fintype E] [DecidableEq E] (B : Matrix E E ℂ)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ k : ℕ, 0 < k → a^k ≤ ‖B^k‖) :
    a ≤ (auditSpectralRadius67 ℂ B).toReal := by
  have hFin : auditSpectralRadius67 ℂ B ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) B)
  have he : ENNReal.ofReal a ≤ auditSpectralRadius67 ℂ B := by
    apply ge_of_tendsto (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius B)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have h₀ : (ENNReal.ofReal a)^k ≤ (‖B^k‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow ha]
      exact ENNReal.ofReal_le_ofReal (h k hk)
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have h₁ := ENNReal.rpow_le_rpow h₀ (show 0 ≤ 1/(k : ℝ) by positivity)
    have hx : ((ENNReal.ofReal a)^k)^(1/(k : ℝ)) = ENNReal.ofReal a := by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (k : ℝ)*(1/(k : ℝ))=1 by field_simp,
        ENNReal.rpow_one]
    exact hx ▸ h₁
  simpa [ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono hFin he

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.integralPowNorm67 {E : Type} [Fintype E] [DecidableEq E] (B : Matrix E E ℕ)
    (k : ℕ) (h : 0 < ‖((B.map (Nat.castRingHom ℂ))^k)‖) :
    1 ≤ ‖((B.map (Nat.castRingHom ℂ))^k)‖ := by
  have hB : ((B.map (Nat.castRingHom ℂ))^k) ≠ 0 := norm_pos_iff.mp h
  obtain ⟨i,j,hij⟩ : ∃ i j, (B^k) i j ≠ 0 := by
    by_contra hn
    push Not at hn
    have hZero : B^k = 0 := Matrix.ext (fun i j => hn i j)
    exact hB (by rw [←Matrix.map_pow,hZero]; simp)
  have hp : 1 ≤ ‖((B.map (Nat.castRingHom ℂ))^k) i j‖ := by
    rw [←Matrix.map_pow]
    change 1 ≤ ‖((B^k) i j : ℂ)‖
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
  exact hp.trans (Matrix.norm_apply_le_linfty_opNorm _ _ _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.subsolutionNorm67 {E : Type} [Fintype E] [DecidableEq E]
    (B : Matrix E E ℕ) (w : E → ℝ) (_hw : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (a : ℝ) (ha : 0 ≤ a) (hSub : ∀ i, a*w i ≤ ∑ j, (B i j : ℝ)*w j) :
    ∀ k : ℕ, a^k ≤ ‖(B.map (Nat.castRingHom ℂ))^k‖ := by
  classical
  have hPow : ∀ k i, a^k*w i ≤ ∑ j, ((B^k) i j : ℝ) * w j := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      have h₀ : a^k*(a*w i) ≤ a^k*(∑ j, (B i j : ℝ)*w j) :=
        mul_le_mul_of_nonneg_left (hSub i) (pow_nonneg ha _)
      have h₁ : (∑ j, (B i j : ℝ)*(a^k*w j)) ≤
          ∑ j, (B i j : ℝ)*∑ m, ((B^k) j m : ℝ)*w m :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (by positivity))
      calc
        a^(k+1)*w i = a^k*(a*w i) := by ring
        _ ≤ a^k*(∑ j, (B i j : ℝ)*w j) := h₀
        _ = ∑ j, (B i j : ℝ)*(a^k*w j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ ∑ j, (B i j : ℝ)*∑ m, ((B^k) j m : ℝ)*w m := h₁
        _ = ∑ m, ((B^(k+1)) i m : ℝ)*w m := by
          simp only [pow_succ',Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul,
            Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun j _ => by ring))
  obtain ⟨q,hq⟩ := hw_pos
  let : Nonempty E := ⟨q⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w (Finset.univ_nonempty)
  have hiPos : 0 < w i := hq.trans_le (hi q (Finset.mem_univ _))
  intro k
  have hr (j : E) : ((B^k) i j : ℝ) = ‖((B.map (Nat.castRingHom ℂ))^k) i j‖ := by
    rw [←Matrix.map_pow]
    exact (Complex.norm_natCast _).symm
  have hMax : (∑ j, ‖((B.map (Nat.castRingHom ℂ))^k) i j‖) ≤
      ‖((B.map (Nat.castRingHom ℂ))^k)‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hCast := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun i : E => ∑ j : E, ‖((B.map (Nat.castRingHom ℂ))^k) i j‖₊) (Finset.mem_univ i))
    push_cast at hCast
    exact hCast
  apply le_of_mul_le_mul_right _ hiPos
  calc
    a^k*w i ≤ ∑ j, ((B^k) i j : ℝ)*w j := hPow k i
    _ ≤ ∑ j, ‖((B.map (Nat.castRingHom ℂ))^k) i j‖*w i := by
      exact Finset.sum_le_sum (fun j _ => by rw [hr j]; exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _))
    _ ≤ ‖((B.map (Nat.castRingHom ℂ))^k)‖ * w i := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hMax hiPos.le

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.absEigenCount67 {V E : Type} [Fintype E] (G : PairedGraph V E)
    (z : ℂ) (v : E → ℂ) (hv : G.nonbacktracking *ᵥ v = z • v) (i : E) :
    ‖z‖*‖v i‖ ≤ ∑ j, ((arcCount67 G) i j : ℝ)*‖v j‖ := by
  have hEq := congrFun hv i
  change (∑ j, (G.nonbacktracking i j)*v j) = z*v i at hEq
  rw [←norm_mul,←hEq]
  calc
    ‖∑ j, G.nonbacktracking i j * v j‖ ≤ ∑ j, ‖G.nonbacktracking i j * v j‖ :=
      norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl (fun j _ => by
      rw [norm_mul,←arcCount_complex67 G]
      exact congrArg (fun y : ℝ => y*‖v j‖) (Complex.norm_natCast _))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
abbrev Friedman0405020LateReadback.Retained67 {V E : Type} (G : PairedGraph V E) (e : E) :=
  {a : E // a ≠ e ∧ a ≠ G.opposite e}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
def Friedman0405020LateReadback.retainedOpp67 {V E : Type} (G : PairedGraph V E) (e : E) (a : Retained67 G e) :
    Retained67 G e :=
  ⟨G.opposite a.val,fun h => a.property.2 ((G.opposite_involutive a.val).symm.trans (congrArg G.opposite h)),
    G.opposite_involutive.injective.ne a.property.1⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.twoDiscarded67 {V E : Type} (G : PairedGraph V E) (e : E)
    (h : G.source e ≠ G.target e) : e ≠ G.opposite e := by
  intro hOpp
  exact h (congrArg G.source hOpp)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.foldTurns67 {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F)
    (e : E) (q : V → W) (f : Retained67 G e ≃ F)
    (hs : ∀ a, H.source (f a) = q (G.source a.val))
    (hr : ∀ a b, b.val = G.opposite a.val → H.opposite (f a) = f b)
    (a b : Retained67 G e) (ht : nonbacktrackingStep G a.val b.val) :
    nonbacktrackingStep H (f a) (f b) := by
  have hOpp := hr a (retainedOpp67 G e a) rfl
  refine ⟨?_,?_⟩
  · change H.source (H.opposite (f a)) = H.source (f b)
    rw [hOpp,hs (retainedOpp67 G e a),hs b]
    exact congrArg q ht.1
  · rw [hOpp]
    exact f.injective.ne (fun hh => ht.2 (congrArg Subtype.val hh))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.foldJump67 {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F)
    (e : E) (q : V → W) (f : Retained67 G e ≃ F)
    (hs : ∀ a, H.source (f a) = q (G.source a.val))
    (hr : ∀ a b, b.val = G.opposite a.val → H.opposite (f a) = f b)
    (a b : Retained67 G e) (d : E)
    (hd : G.source d ≠ G.target d) (hq : q (G.source d) = q (G.target d))
    (ha : nonbacktrackingStep G a.val d) (hb : nonbacktrackingStep G d b.val) :
    nonbacktrackingStep H (f a) (f b) := by
  have hOpp := hr a (retainedOpp67 G e a) rfl
  refine ⟨?_,?_⟩
  · change H.source (H.opposite (f a)) = H.source (f b)
    rw [hOpp,hs (retainedOpp67 G e a),hs b]
    exact (congrArg q ha.1).trans (hq.trans (congrArg q hb.1))
  · rw [hOpp]
    intro hh
    have hab := congrArg Subtype.val (f.injective hh)
    have hS : G.target a.val = G.source b.val := congrArg G.source hab
    exact hd (ha.1.symm.trans (hS.trans hb.1.symm))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.splitArcSum67 {V E : Type} [Fintype E] [DecidableEq E] (G : PairedGraph V E)
    (e : E) (hne : e ≠ G.opposite e) (w : E → ℝ) :
    (∑ a : E, w a) = (∑ a : Retained67 G e, w a.val)+w (G.opposite e)+w e := by
  classical
  have hmem : G.opposite e ∈ (Finset.univ : Finset E).erase e :=
    Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have h : ∀ a : E, a ∈ ((Finset.univ : Finset E).erase e).erase (G.opposite e) ↔
      a ≠ e ∧ a ≠ G.opposite e := by
    intro a
    simp [and_comm]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ e),←Finset.sum_erase_add _ _ hmem,Finset.sum_subtype _ h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.foldSubsolution67 {V E W F : Type} [Fintype E] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (e : E) (hne : G.source e ≠ G.target e)
    (q : V → W) (f : Retained67 G e ≃ F)
    (hq : q (G.source e) = q (G.target e))
    (hSource : ∀ a, H.source (f a) = q (G.source a.val))
    (hOpp : ∀ a b, b.val = G.opposite a.val → H.opposite (f a) = f b)
    (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (lambdaVal : ℝ) (hlambdaVal : 0 < lambdaVal)
    (hSub : ∀ i, lambdaVal*w i ≤ ∑ j, (arcCount67 G i j : ℝ)*w j) (a : Retained67 G e) :
    (lambdaVal*min 1 lambdaVal)*w a.val ≤ ∑ b, (arcCount67 H (f a) b : ℝ)*w (f.symm b).val := by
  classical
  let turn := nonbacktrackingStep G
  let P (x : E) : Finset (Retained67 G e) := Finset.univ.filter (fun b => turn x b.val)
  let Q : Finset (Retained67 G e) := Finset.univ.filter (fun b => nonbacktrackingStep H (f a) (f b))
  let val := fun b : Retained67 G e => w b.val
  have en := twoDiscarded67 G e hne
  have hOld x : lambdaVal*w x ≤
      (∑ b ∈ P x, val b)+(if turn x (G.opposite e) then w (G.opposite e) else 0)+(if turn x e then w e else 0) := by
    have h := hSub x
    rw [splitArcSum67 G e en] at h
    simp only [arcCount67,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul] at h
    rw [←Finset.sum_filter] at h
    exact h
  have hQ : (∑ b ∈ Q, val b) =
      ∑ b, (arcCount67 H (f a) b : ℝ)*w (f.symm b).val := by
    simp only [arcCount67,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_filter]
    apply Fintype.sum_equiv f
    intro b
    simp [val]
  have hP : P a.val ⊆ Q := by
    intro b hb
    have h := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,foldTurns67 G H e q f hSource hOpp a b h⟩
  have hSourceOpp : G.source (G.opposite e) = G.target e := rfl
  have hTargetOpp : G.target (G.opposite e) = G.source e := congrArg G.source (G.opposite_involutive e)
  have hNoSelf x : G.source x ≠ G.target x → ¬turn x x := fun heq hx => heq hx.1.symm
  have hNoRev x : ¬turn x (G.opposite x) := fun h => h.2 rfl
  have hT0 := (le_min zero_le_one hlambdaVal.le : 0 ≤ min 1 lambdaVal)
  rw [←hQ]
  have handle (d : E) (hdn : G.source d ≠ G.target d)
      (hqD : q (G.source d) = q (G.target d))
      (hTurn : turn a.val d)
      (hFromD : lambdaVal*w d ≤ ∑ b ∈ P d, val b)
      (haSum : lambdaVal*w a.val ≤ (∑ b ∈ P a.val, val b) + w d) :
      (lambdaVal*min 1 lambdaVal)*w a.val ≤ ∑ b ∈ Q, val b := by
    have hDP : P d ⊆ Q := by
      intro b hb
      have h := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,foldJump67 G H e q f hSource hOpp a b d hdn hqD hTurn h⟩
    have hDisjoint : Disjoint (P a.val) (P d) := by
      refine Finset.disjoint_left.mpr ?_
      intro b hb hd
      have hba := (Finset.mem_filter.mp hb).2.1
      have hbd := (Finset.mem_filter.mp hd).2.1
      exact hdn (hTurn.1.symm.trans (hba.trans hbd.symm))
    calc
      (lambdaVal*min 1 lambdaVal)*w a.val = min 1 lambdaVal*(lambdaVal*w a.val) := by ring
      _ ≤ min 1 lambdaVal*((∑ b ∈ P a.val, val b)+w d) := mul_le_mul_of_nonneg_left haSum hT0
      _ ≤ (∑ b ∈ P a.val,val b)+∑ b ∈ P d,val b := by
        rw [mul_add]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Finset.sum_nonneg fun b _ => hw b.val)).trans_eq (one_mul _))
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hw d)).trans hFromD)
      _ = ∑ b ∈ P a.val ∪ P d, val b := (Finset.sum_union hDisjoint).symm
      _ ≤ ∑ b ∈ Q, val b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset hP hDP) (fun b _ _ => hw b.val)
  by_cases he : turn a.val e
  · have hno : ¬ turn a.val (G.opposite e) := fun hx =>
      hne (he.1.symm.trans (hx.1.trans hSourceOpp))
    have hD : lambdaVal*w e ≤ ∑ b ∈ P e,val b := by
      simpa [hNoRev e,hNoSelf e hne] using hOld e
    exact handle e hne hq he hD (by simpa [he,hno] using hOld a.val)
  · by_cases ho : turn a.val (G.opposite e)
    · have hh : G.source (G.opposite e) ≠ G.target (G.opposite e) := by simpa [hSourceOpp,hTargetOpp] using hne.symm
      have hq' : q (G.source (G.opposite e)) = q (G.target (G.opposite e)) := by simpa [hSourceOpp,hTargetOpp] using hq.symm
      have hD : lambdaVal*w (G.opposite e) ≤ ∑ b ∈ P (G.opposite e),val b := by
        have hn : ¬turn (G.opposite e) e := by simpa only [G.opposite_involutive e] using hNoRev (G.opposite e)
        simpa [hn,hNoSelf (G.opposite e) hh] using hOld (G.opposite e)
      exact handle (G.opposite e) hh hq' ho hD (by simpa [he,ho] using hOld a.val)
    · have hOld' : lambdaVal*w a.val ≤ ∑ b ∈ P a.val,val b := by simpa [he,ho] using hOld a.val
      exact ((by
        have h := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) lambdaVal) (mul_nonneg hlambdaVal.le (hw a.val))
        simpa [mul_assoc,mul_left_comm,mul_comm] using h :
        (lambdaVal*min 1 lambdaVal)*w a.val ≤ lambdaVal*w a.val).trans hOld').trans
        (Finset.sum_le_sum_of_subset_of_nonneg hP (fun b _ _ => hw b.val))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.positiveRetained67 {V E : Type} [Fintype E]
    (G : PairedGraph V E) (e : E) (hne : G.source e ≠ G.target e)
    (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i) (lambdaVal : ℝ) (hlambdaVal : 0 < lambdaVal)
    (hSub : ∀ i, lambdaVal*w i ≤ ∑ j, (arcCount67 G i j : ℝ)*w j) :
    ∃ a : Retained67 G e, 0 < w a.val := by
  classical
  by_contra h
  push Not at h
  have hK (a : Retained67 G e) : w a.val = 0 := le_antisymm (h a) (hw _)
  have hNoSrc : ¬ nonbacktrackingStep G e e := fun h => hne h.1.symm
  have hNoOpp : ¬ nonbacktrackingStep G (G.opposite e) (G.opposite e) := fun h =>
    hne ((congrArg G.source (G.opposite_involutive e)).symm.trans h.1)
  have hNoRev x : ¬ nonbacktrackingStep G x (G.opposite x) := fun h => h.2 rfl
  have hE := hSub e
  have hO := hSub (G.opposite e)
  rw [splitArcSum67 G e (twoDiscarded67 G e hne)] at hE hO
  have hNoBack : ¬ nonbacktrackingStep G (G.opposite e) e := by
    simpa [G.opposite_involutive e] using hNoRev (G.opposite e)
  have hE' : lambdaVal*w e ≤ 0 := by simpa [hK,arcCount67,hNoSrc,hNoRev e] using hE
  have hO' : lambdaVal*w (G.opposite e) ≤ 0 := by simpa [hK,arcCount67,hNoOpp,hNoBack] using hO
  obtain ⟨i,hi⟩ := hw_pos
  by_cases hiE : i=e
  · subst i
    exact (mul_pos hlambdaVal hi).not_ge hE'
  · by_cases hiO : i=G.opposite e
    · subst i
      exact (mul_pos hlambdaVal hi).not_ge hO'
    · exact hi.not_ge (h ⟨i,hiE,hiO⟩)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff Matrix.Norms.Operator NNReal in
theorem Friedman0405020LateReadback.proveLemma67 : lemma67 := by
  classical
  intro V E W F _ _ _ _ G H e
  dsimp only
  intro hne hfold
  obtain ⟨q,f,_,heq,hSource,hOpp⟩ := hfold
  change G.source e ≠ G.target e at hne
  have hq : q (G.source e) = q (G.target e) := (heq _ _).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hNonneg : 0 ≤ H.irredRadius := by rw [irredRadius67]; positivity
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · exact hNonneg
  obtain ⟨z,x,hx,hE,rfl⟩ := hr
  by_cases hz : z=0
  · simpa [hz] using hNonneg
  let lambdaVal := ‖z‖
  have hlambdaVal : 0 < lambdaVal := norm_pos_iff.mpr hz
  let w := fun i => ‖x i‖
  have hw : ∀ i, 0 ≤ w i := fun _ => norm_nonneg _
  have hwPos : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    apply hx
    funext i
    exact norm_eq_zero.mp (le_antisymm (h i) (hw i))
  have hSub := absEigenCount67 G z x hE
  let w' := fun b : F => w (f.symm b).val
  have hw' : ∀ j, 0 ≤ w' j := fun _ => norm_nonneg _
  have hPos' : ∃ j, 0 < w' j := by
    obtain ⟨a,ha⟩ := positiveRetained67 G e hne w hw hwPos lambdaVal hlambdaVal hSub
    exact ⟨f a,by simpa [w'] using ha⟩
  let μ := lambdaVal*min 1 lambdaVal
  have hμ : 0 < μ := mul_pos hlambdaVal (lt_min zero_lt_one hlambdaVal)
  have hSub' (b : F) : μ*w' b ≤ ∑ j, (arcCount67 H b j : ℝ)*w' j := by
    obtain ⟨a,rfl⟩ := f.surjective b
    simpa [w',μ] using foldSubsolution67 G H e hne q f hq hSource hOpp w hw lambdaVal hlambdaVal hSub a
  have hNorm (k : ℕ) : μ^k ≤ ‖(H.nonbacktracking)^k‖ := by
    simpa only [arcCount_complex67 H] using subsolutionNorm67 (arcCount67 H) w' hw' hPos' μ hμ.le hSub' k
  rw [irredRadius67]
  change lambdaVal ≤ _
  by_cases hLarge : 1 ≤ lambdaVal
  · have hMu : μ=lambdaVal := by simp [μ,min_eq_left hLarge]
    refine radiusLower67 H.nonbacktracking lambdaVal hlambdaVal.le (fun k _ => ?_)
    rw [←hMu]
    exact hNorm k
  · have hNorm' (k : ℕ) : 1 ≤ ‖(H.nonbacktracking)^k‖ := by
      rw [←arcCount_complex67 H]
      exact integralPowNorm67 (arcCount67 H) k (by
        rw [arcCount_complex67]
        exact (pow_pos hμ _).trans_le (hNorm k))
    exact (le_of_not_ge hLarge).trans (radiusLower67 H.nonbacktracking 1 zero_le_one
      (fun k _ => by rw [one_pow]; exact hNorm' k))






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.addDegreeWord {P Q : ℝ[X]} {n : ℕ}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) : (P+Q).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le hP hQ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.lowerMonicWord (P : ℝ[X]) (n : ℕ) (hP : P.natDegree ≤ n) :
    let R := P - C (P.coeff n) * descPochhammer ℝ n
    (n = 0 → R = 0) ∧ (0 < n → R.natDegree ≤ n-1) := by
  let R := P - C (P.coeff n) * descPochhammer ℝ n
  have hcoeff (i : ℕ) (hi : n ≤ i) : R.coeff i = 0 := by
    rw [show R = P - C (P.coeff n) * descPochhammer ℝ n from rfl, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hi with rfl | hi
    · have hB : (descPochhammer ℝ n).coeff n = 1 := by
        simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℝ n).coeff_natDegree
      rw [hB,mul_one,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt ((descPochhammer_natDegree ℝ n).trans_lt hi),mul_zero,sub_zero]
  constructor
  · intro hn
    ext i
    rw [coeff_zero,hcoeff i (by omega)]
  · intro hn
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hcoeff i (by omega)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingDifferenceWord (n : ℕ) :
    (descPochhammer ℝ (n+1)).comp (X+1) =
      descPochhammer ℝ (n+1) + C ((n:ℝ)+1)*descPochhammer ℝ n := by
  have hshift : (X - 1 : ℝ[X]).comp (X+1) = X := by
    simp only [sub_comp,X_comp,one_comp]
    ring
  conv_lhs =>
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, hshift, comp_X]
  rw [descPochhammer_succ_right, ← C_eq_natCast,map_add,map_one]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.fallingDifferenceWordZero :
    (descPochhammer ℝ 0).comp (X+1) = descPochhammer ℝ 0 := by simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.modeStepWord (a b : ℝ) (Q : ℝ[X]) : ℝ[X] :=
  C a * Q.comp (X+1) - C b * Q

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modeStepWordAdd (a b : ℝ) (P Q : ℝ[X]) :
    modeStepWord a b (P+Q) = modeStepWord a b P + modeStepWord a b Q := by
  simp only [modeStepWord,add_comp]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modeStepWordScale (a b c : ℝ) (P : ℝ[X]) :
    modeStepWord a b (C c*P) = C c*modeStepWord a b P := by
  simp only [modeStepWord,mul_comp,C_comp]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modeStepWordEqual (a : ℝ) (n : ℕ) :
    modeStepWord a a (descPochhammer ℝ (n+1)) = C (a*((n:ℝ)+1))*descPochhammer ℝ n := by
  simp only [modeStepWord,fallingDifferenceWord,map_mul]
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modeStepWordUnequal (a b : ℝ) (n : ℕ) :
    modeStepWord a b (descPochhammer ℝ n) =
      C (a-b)*descPochhammer ℝ n +
        if n = 0 then 0 else C (a*(n:ℝ))*descPochhammer ℝ (n-1) := by
  cases n with
  | zero =>
    simp only [modeStepWord,fallingDifferenceWordZero,ite_true,add_zero,map_sub]
    ring
  | succ n =>
    simp only [modeStepWord,fallingDifferenceWord,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.cast_succ,map_sub,map_mul]
    ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.solveModeStepWord (a b : ℝ) (ha : a ≠ 0)
    (P : ℝ[X]) (n : ℕ) (hd : P.natDegree ≤ n) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n+1 ∧ modeStepWord a b Q = P := by
  classical
  induction n generalizing P with
  | zero =>
    have h := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    by_cases hab : a = b
    · subst b
      refine ⟨C (P.coeff 0/a) * descPochhammer ℝ 1, ?_, ?_⟩
      · exact (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℝ 1)
      · rw [modeStepWordScale,modeStepWordEqual, Nat.cast_zero,zero_add,mul_one,
          descPochhammer_zero,mul_one, ← map_mul,div_mul_cancel₀ _ ha,← h]
    · have hab' := sub_ne_zero.mpr hab
      refine ⟨C (P.coeff 0/(a-b))*descPochhammer ℝ 0, ?_, ?_⟩
      · simp
      · rw [modeStepWordScale,modeStepWordUnequal,ite_eq_left rfl,add_zero,
          descPochhammer_zero,mul_one, ← map_mul,div_mul_cancel₀ _ hab',← h]
  | succ n ih =>
    let j := n+1
    let c := P.coeff j
    let B := descPochhammer ℝ j
    let R := P - C c*B
    have hR : R.natDegree ≤ n := (lowerMonicWord P (n+1) hd).2 (by omega)
    by_cases hab : a = b
    · subst b
      let d := a*((j:ℝ)+1)
      have hd0 : d ≠ 0 := mul_ne_zero ha (by positivity)
      let A := C (c/d)*descPochhammer ℝ (j+1)
      have hA : A.natDegree ≤ j+1 := (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℝ (j+1))
      have hAS : modeStepWord a a A = C c*B := by
        dsimp [A,B]
        rw [modeStepWordScale,modeStepWordEqual,← mul_assoc,← map_mul,show a*((j:ℝ)+1) = d from rfl,
          div_mul_cancel₀ _ hd0]
      obtain ⟨Q,hQ,hQS⟩ := ih R hR
      exact ⟨A+Q,addDegreeWord hA (hQ.trans (by omega)),by rw [modeStepWordAdd,hAS,hQS]; dsimp [R]; ring⟩
    · let d := a-b
      let A := C (c/d)*B
      let S := C (c/d)*C (a*(j:ℝ))*descPochhammer ℝ n
      have hd0 : d ≠ 0 := sub_ne_zero.mpr hab
      have hA : A.natDegree ≤ j+1 := (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℝ j).le.trans (by omega))
      have hS : S.natDegree ≤ n := by
        dsimp [S]
        rw [← map_mul]
        exact (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℝ n)
      have hAS : modeStepWord a b A = C c*B + S := by
        dsimp [A,B,S]
        rw [modeStepWordScale,modeStepWordUnequal,ite_eq_right (show j ≠ 0 by omega),
          show j-1 = n from rfl,mul_add,← mul_assoc,← map_mul,show a-b = d from rfl,
          div_mul_cancel₀ _ hd0,mul_assoc]
      have hD : (R-S).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hR hS)
      obtain ⟨Q,hQ,hQS⟩ := ih (R-S) hD
      exact ⟨A+Q,addDegreeWord hA (hQ.trans (by omega)),by rw [modeStepWordAdd,hAS,hQS]; dsimp [R]; ring⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.modalWord {ι A : Type} [Fintype ι] (rho : ι → ℝ) (m : ℕ)
    (f : ℕ → A → ℝ) : Prop :=
  ∃ Q : ι → A → ℝ[X], (∀ i a, (Q i a).natDegree ≤ m) ∧ ∀ k a,
    f k a = ∑ i, rho i ^ k * (Q i a).eval (k:ℝ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sumDegreeWord {γ : Type} (s : Finset γ) (Q : γ → ℝ[X]) (n : ℕ)
    (hQ : ∀ a ∈ s, (Q a).natDegree ≤ n) : (∑ a ∈ s, Q a).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact addDegreeWord (hQ j (Finset.mem_insert_self _ _))
      (ih (fun a ha => hQ a (Finset.mem_insert_of_mem ha)))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modalLinearSumWord {ι A B : Type} [Fintype ι]
    (rho : ι → ℝ) (m : ℕ) (s : Finset B) (c : A → B → ℝ) (f : B → ℕ → ℝ)
    (h : ∀ b ∈ s, modalWord rho m (fun k (_ : Unit) => f b k)) :
    modalWord rho m (fun k a => ∑ b ∈ s, c a b * f b k) := by
  classical
  let h' := fun b : s => h b.val b.property
  choose Q hd he using h'
  let q (i : ι) (a : A) := ∑ b : s, C (c a b.val) * Q b i ()
  refine ⟨q,fun i a => sumDegreeWord _ _ m (fun b _ => (natDegree_C_mul_le _ _).trans (hd b i ())),?_⟩
  intro k a
  change ∑ b ∈ s, c a b * f b k = ∑ i, rho i^k * (q i a).eval (k:ℝ)
  rw [← Finset.sum_coe_sort]
  have hf (b : s) : f b.val k = ∑ i, rho i^k*(Q b i ()).eval (k:ℝ) := he b k ()
  simp only [hf, q, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.modalAtWord {ι A : Type} [Fintype ι] {rho : ι → ℝ} {m : ℕ}
    {f : ℕ → A → ℝ} (h : modalWord rho m f) (a : A) :
    modalWord rho m (fun k (_ : Unit) => f k a) := by
  obtain ⟨Q,hd,he⟩ := h
  exact ⟨fun i _ => Q i a,fun i _ => hd i a,fun k _ => he k a⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.solveScalarModesWord {ι : Type} [Fintype ι] (rho : ι → ℝ) (b : ℝ)
    (hrho : ∀ i, rho i ≠ 0) (y : ℕ → ℝ) (P : ι → ℝ[X]) (m : ℕ)
    (hP : ∀ i, (P i).natDegree ≤ m)
    (hy : ∀ n, y (n+1) = b*y n + ∑ i, rho i^n*(P i).eval (n:ℝ)) :
    ∃ Q : ι → ℝ[X], (∀ i, (Q i).natDegree ≤ m+1) ∧ ∀ n,
      y n = b^n*(y 0 - ∑ i, (Q i).eval 0) + ∑ i, rho i^n*(Q i).eval (n:ℝ) := by
  choose Q hD hS using fun i => solveModeStepWord (rho i) b (hrho i) (P i) m (hP i)
  have he (i : ι) (n : ℕ) : rho i*(Q i).eval ((n:ℝ)+1) =
      b*(Q i).eval (n:ℝ)+(P i).eval (n:ℝ) := by
    have h := congrArg (Polynomial.eval (n:ℝ)) (hS i)
    simp only [modeStepWord,eval_sub,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one] at h
    linarith
  refine ⟨Q,hD,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hy,ih]
    simp only [Nat.cast_succ,pow_succ,mul_assoc,he,mul_add,Finset.sum_add_distrib]
    have hs : b*(∑ i, rho i^n*(Q i).eval (n:ℝ)) =
        ∑ i, rho i^n*(b*(Q i).eval (n:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← hs]
    ring

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.matrixModesWord {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A]
    (rho : ι → ℝ) (hrho : ∀ i, rho i ≠ 0) (K : Matrix A A ℝ) (E : ι → Matrix A A ℝ)
    (hSum : ∑ i, E i = 1) (hKE : ∀ i, E i * K = rho i • E i)
    (f g : ℕ → A → ℝ) (m : ℕ)
    (hg : modalWord rho m g) (hfg : ∀ n, f (n+1) = K *ᵥ f n + g n) :
    modalWord rho (m+1) f := by
  classical
  obtain ⟨P,hP,hg⟩ := hg
  let H (i j : ι) (a : A) := ∑ c : A, C (E i a c)*P j c
  have hH (i j : ι) (a : A) : (H i j a).natDegree ≤ m :=
    sumDegreeWord _ _ m (fun c _ => (natDegree_C_mul_le _ _).trans (hP j c))
  let Y (i : ι) (a : A) (n : ℕ) := (E i *ᵥ f n) a
  have hY (i : ι) (a : A) (n : ℕ) :
      Y i a (n+1) = rho i*Y i a n + ∑ j, rho j^n*(H i j a).eval (n:ℝ) := by
    change (E i *ᵥ f (n+1)) a = _
    rw [hfg, Matrix.mulVec_add, Matrix.mulVec_mulVec, hKE, Matrix.smul_mulVec]
    change rho i*Y i a n + (E i *ᵥ g n) a = _
    congr 1
    simp only [Matrix.mulVec, dotProduct, hg,H,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext j
    congr 1
    ext c
    ring
  choose Q hD hR using fun i a =>
    solveScalarModesWord rho (rho i) hrho (Y i a) (fun j => H i j a) m (fun j => hH i j a) (hY i a)
  let q (j : ι) (a : A) :=
    C (Y j a 0 - ∑ i, (Q j a i).eval 0) + ∑ i, Q i a j
  refine ⟨q,fun j a => addDegreeWord (by rw [natDegree_C]; omega)
    (sumDegreeWord _ _ _ (fun i _ => hD i a j)),?_⟩
  intro n a
  have hRecombine : f n a = ∑ i, Y i a n := by
    change f n a = ∑ i, (E i *ᵥ f n) a
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Matrix.sum_apply]
    rw [hSum]
    exact (congrFun (Matrix.one_mulVec (f n)) a).symm
  rw [hRecombine]
  simp only [hR _ a n,q,eval_add,eval_C,eval_finsetSum,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => rho j^n*(Q i a j).eval (n:ℝ))]





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.wordTransfer {A : Type} (rev : A → A) : Matrix A A ℝ :=
  open Classical in fun a b => if rev a ≠ b then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
abbrev Friedman0405020LateReadback.WordRoute68 {A : Type} (rev : A → A) (a b : A) (k : ℕ) :=
  {w : Fin (k+1) → A // w 0 = a ∧ w (Fin.last k) = b ∧ ∀ i : Fin k,
    rev (w i.castSucc) ≠ w i.succ}

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.tailWord68 {A : Type} (rev : A → A) (a b : A) (k : ℕ) :
    WordRoute68 rev a b (k+1) ≃ Σ c : {c : A // rev a ≠ c}, WordRoute68 rev c.val b k where
  toFun w := by
    let c := w.val (Fin.succ (0 : Fin (k+1)))
    have hc : rev a ≠ c := by
      have h := w.property.2.2 0
      change rev (w.val 0) ≠ c at h
      rwa [w.property.1] at h
    exact ⟨⟨c,hc⟩,Fin.tail w.val,rfl,w.property.2.1,fun i => w.property.2.2 i.succ⟩
  invFun w := by
    refine ⟨Fin.cons a w.2.val,rfl,?_,?_⟩
    · rw [Fin.cons_last]
      exact w.2.property.2.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change rev a ≠ w.2.val 0
        rw [w.2.property.1]
        exact w.1.property
      · exact w.2.property.2.2 j
  left_inv w := Subtype.ext ((congrArg (fun x => Fin.cons x (Fin.tail w.val)) w.property.1.symm).trans
    (Fin.cons_self_tail w.val))
  right_inv w := by
    obtain ⟨⟨c,hc⟩,v,hv₀,hv₁,hv⟩ := w
    change v 0 = c at hv₀
    subst c
    rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.statsWord68 {A I : Type} (C : A → I → ℝ) {k : ℕ}
    (w : Fin k → A) (i : I) : ℝ := ∑ j, C (w j) i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.sumWord68 {A I : Type} [Fintype A] (rev : A → A) (C : A → I → ℝ)
    (s : Finset I) (b : A) (k : ℕ) (a : A) : ℝ :=
  open Classical in ∑ w : WordRoute68 rev a b k, ∏ i ∈ s, statsWord68 C w.val i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.beforeWord68 {A I : Type} (C : A → I → ℝ)
    (s t : Finset I) (a : A) : ℝ :=
  open Classical in ∏ i ∈ s \ t, C a i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.sumWordStep68 {A I : Type} [Fintype A] (rev : A → A) (C : A → I → ℝ)
    (s : Finset I) (b : A) (k : ℕ) :
    sumWord68 rev C s b (k+1) =
      wordTransfer rev *ᵥ sumWord68 rev C s b k +
        (open Classical in fun a => ∑ t ∈ s.powerset.erase s, beforeWord68 C s t a *
          (wordTransfer rev *ᵥ sumWord68 rev C t b k) a) := by
  classical
  funext a
  have hStep (t : Finset I) : (wordTransfer rev *ᵥ sumWord68 rev C t b k) a =
      ∑ c : {c : A // rev a ≠ c}, sumWord68 rev C t b k c.val := by
    simp only [Matrix.mulVec,dotProduct,wordTransfer,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun c => by simp) _
  change sumWord68 rev C s b (k+1) a =
    (wordTransfer rev *ᵥ sumWord68 rev C s b k) a +
    ∑ t ∈ s.powerset.erase s, beforeWord68 C s t a * (wordTransfer rev *ᵥ sumWord68 rev C t b k) a
  unfold sumWord68
  rw [Fintype.sum_equiv (tailWord68 rev a b k)
    (fun w => ∏ i ∈ s, statsWord68 C w.val i)
    (fun p => ∏ i ∈ s, (statsWord68 C p.2.val i+C a i))]
  swap
  · intro w
    apply Finset.prod_congr rfl
    intro i _
    unfold statsWord68
    rw [Fin.sum_univ_succ]
    change C (w.val 0) i + (∑ j : Fin (k+1), C (w.val j.succ) i) =
      (∑ j : Fin (k+1), C (w.val j.succ) i) + C a i
    rw [w.property.1,add_comm]
  simp_rw [Finset.prod_add]
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s.powerset), ← Finset.sum_mul]
  change (∑ t ∈ s.powerset, (∑ c : {c : A // rev a ≠ c}, sumWord68 rev C t b k c.val) *
      beforeWord68 C s t a) = _
  simp_rw [← hStep]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (show s ⊆ s from le_rfl))]
  simp [beforeWord68,mul_comm]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.homogeneousMatrixModesWord {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A]
    (rho : ι → ℝ) (K : Matrix A A ℝ) (E : ι → Matrix A A ℝ)
    (hSum : ∑ i, E i = 1) (hKE : ∀ i, E i * K = rho i • E i)
    (f : ℕ → A → ℝ) (hf : ∀ k, f (k+1) = K *ᵥ f k) :
    modalWord rho 0 f := by
  classical
  have h (i : ι) (k : ℕ) : E i *ᵥ f k = rho i^k • (E i *ᵥ f 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [hf,Matrix.mulVec_mulVec,hKE,Matrix.smul_mulVec,ih,smul_smul,pow_succ']
  refine ⟨fun i a => C ((E i *ᵥ f 0) a),fun _ _ => by simp,?_⟩
  intro k a
  have hcoord (i : ι) : (E i *ᵥ f k) a = rho i^k * (E i *ᵥ f 0) a := congrFun (h i k) a
  simp only [eval_C, ← hcoord]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.sum_apply]
  rw [hSum]
  exact congrFun (Matrix.one_mulVec (f k)) a |>.symm

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.monomialMatrixModesWord {ι A I : Type} [Fintype ι] [Fintype A] [DecidableEq A]
    (rho : ι → ℝ) (hρ : ∀ i, rho i ≠ 0) (rev : A → A) (E : ι → Matrix A A ℝ)
    (hSum : ∑ i, E i = 1) (hKE : ∀ i, E i * wordTransfer rev = rho i • E i)
    (C : A → I → ℝ) (b : A) (s : Finset I) :
    modalWord rho s.card (sumWord68 rev C s b) := by
  classical
  generalize hcard : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp hcard
      apply homogeneousMatrixModesWord rho (wordTransfer rev) E hSum hKE
      intro k
      rw [sumWordStep68,hs]
      funext a
      simp only [Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty,Pi.add_apply,add_zero]
    | succ n =>
      let g := fun (k : ℕ) (a : A) => ∑ t ∈ s.powerset.erase s, beforeWord68 C s t a *
        (wordTransfer rev *ᵥ sumWord68 rev C t b k) a
      have hI (t : Finset I) (ht : t ∈ s.powerset.erase s) : t.card ≤ n := by
        have hp := Finset.mem_erase.mp ht
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp hp.2,hp.1⟩)
        omega
      have hg : modalWord rho n g := by
        let B := (s.powerset.erase s) ×ˢ (Finset.univ : Finset A)
        have hgEq : g = fun k a => ∑ p ∈ B,
            (beforeWord68 C s p.1 a * wordTransfer rev a p.2)*sumWord68 rev C p.1 b k p.2 := by
          funext k a
          dsimp [g,B]
          rw [Finset.sum_product]
          simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
        rw [hgEq]
        apply modalLinearSumWord rho n B (fun a p => beforeWord68 C s p.1 a * wordTransfer rev a p.2)
          (fun p k => sumWord68 rev C p.1 b k p.2)
        rintro ⟨t,c⟩ ht
        have ht' := (Finset.mem_product.mp ht).1
        have hh := ih t.card (by have := hI t ht'; omega) t rfl
        obtain ⟨Q,hD,hE⟩ := modalAtWord hh c
        exact ⟨Q,fun i a => (hD i a).trans (hI t ht'),hE⟩
      exact matrixModesWord rho hρ (wordTransfer rev) E hSum hKE _ _ n hg
        (sumWordStep68 rev C s b)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.polyWord68 {A I : Type} [Fintype A] (rev : A → A)
    (g : A → I → ℝ) (P : MvPolynomial I ℝ) (b : A) (k : ℕ) (a : A) : ℝ :=
  open Classical in ∑ w : WordRoute68 rev a b k, MvPolynomial.eval (statsWord68 g w.val) P

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.polynomialMatrixModesWord {ι A I : Type} [Fintype ι] [Fintype A] [DecidableEq A]
    [Fintype I] (rho : ι → ℝ) (hρ : ∀ i, rho i ≠ 0) (rev : A → A) (E : ι → Matrix A A ℝ)
    (hSum : ∑ i, E i = 1) (hKE : ∀ i, E i * wordTransfer rev = rho i • E i)
    (g : A → I → ℝ) (P : MvPolynomial I ℝ) (a b : A) :
    modalWord rho P.totalDegree (fun k (_ : Unit) => polyWord68 rev g P b k a) := by
  classical
  let u := fun e : I →₀ ℕ => fun k => sumWord68 rev
    (fun a (x : Σ i : I, Fin (e i)) => g a x.1) Finset.univ b k a
  have hu (e : I →₀ ℕ) (he : e ∈ P.support) :
      modalWord rho P.totalDegree (fun k (_ : Unit) => u e k) := by
    let g' (a : A) (x : Σ i : I, Fin (e i)) := g a x.1
    have hCard : (Finset.univ : Finset (Σ i : I, Fin (e i))).card = e.sum (fun _ v => v) := by
      rw [Finset.card_univ,Fintype.card_sigma,Finsupp.sum_fintype]
      · simp
      · intros
        rfl
    have h := monomialMatrixModesWord rho hρ rev E hSum hKE g' b Finset.univ
    rw [hCard] at h
    obtain ⟨Q,hD,hQ⟩ := modalAtWord h a
    exact ⟨Q,fun i x => (hD i x).trans (MvPolynomial.le_totalDegree he),hQ⟩
  have hRewrite (k : ℕ) : polyWord68 rev g P b k a = ∑ e ∈ P.support, P.coeff e * u e k := by
    unfold polyWord68
    conv_lhs =>
      arg 2
      intro w
      rw [MvPolynomial.as_sum P]
    simp only [map_sum,MvPolynomial.eval_monomial]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [u,sumWord68]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    simp [statsWord68]
  simpa only [hRewrite] using modalLinearSumWord rho P.totalDegree P.support
    (fun (_ : Unit) e => P.coeff e) u hu

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.wordLengthShift {ι : Type} [Fintype ι] (rho : ι → ℝ) (hρ : ∀ i, rho i ≠ 0)
    (m : ℕ) (f : ℕ → ℝ) (h : modalWord rho m (fun k (_ : Unit) => f k)) :
    ∃ Q : ι → ℝ[X], (∀ i, (Q i).natDegree ≤ m) ∧
      ∀ k, 0 < k → f (k-1) = ∑ i, rho i^k * (Q i).eval (k:ℝ) := by
  obtain ⟨P,hD,hP⟩ := h
  let Q := fun i => C (rho i)⁻¹ * (P i ()).comp (X-1)
  refine ⟨Q,?_,?_⟩
  · intro i
    apply (natDegree_C_mul_le _ _).trans
    refine natDegree_comp_le.trans ?_
    rw [← C_1,natDegree_X_sub_C,mul_one]
    exact hD _ _
  · intro k hk
    obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have h : f k = ∑ i, rho i^k*(P i ()).eval (k:ℝ) := hP k ()
    rw [Nat.add_sub_cancel, h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Q,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,Nat.cast_succ,pow_succ]
    rw [add_sub_cancel_right,← mul_assoc,mul_assoc (rho i^k),mul_inv_cancel₀ (hρ i),mul_one]





open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
def Friedman0405020LateReadback.Jword (A : Type) : Matrix A A ℝ := of (fun _ _ => 1)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.Rword {A : Type} (rev : A → A) : Matrix A A ℝ :=
  open Classical in of (fun a b => if rev a = b then 1 else 0)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.Pword (A : Type) [Fintype A] : Matrix A A ℝ :=
  ((Fintype.card A : ℝ)⁻¹) • Jword A

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.transferJRWord {A : Type} (rev : A → A) : wordTransfer rev = Jword A - Rword rev := by
  ext a b
  by_cases h : rev a = b <;> simp [wordTransfer,Jword,Rword,h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.JmulJWord {A : Type} [Fintype A] : Jword A * Jword A = (Fintype.card A:ℝ) • Jword A := by
  ext a b
  simp [Jword, Matrix.mul_apply]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.JmulRWord {A : Type} [Fintype A] {rev : A → A} (hr : Function.Involutive rev) :
    Jword A * Rword rev = Jword A := by
  classical
  ext a b
  simp only [Jword,Rword,Matrix.mul_apply,of_apply,one_mul]
  rw [Finset.sum_eq_single (rev b)]
  · rw [hr b,ite_eq_left rfl]
  · intro i _ hi
    exact ite_eq_right (fun h => hi (hr.injective (h.trans (hr b).symm)))
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.RmulJWord {A : Type} [Fintype A] (rev : A → A) : Rword rev * Jword A = Jword A := by
  classical
  ext a b
  simp only [Jword,Rword,Matrix.mul_apply,of_apply,mul_one]
  rw [Finset.sum_eq_single (rev a)]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    exact ite_eq_right (Ne.symm hi)
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.RmulRWord {A : Type} [Fintype A] [DecidableEq A] {rev : A → A}
    (hr : Function.Involutive rev) : Rword rev * Rword rev = 1 := by
  classical
  ext a b
  simp only [Rword,Matrix.mul_apply,of_apply,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single (rev a)]
  · simp [hr a,Matrix.one_apply]
  · intro i _ hi
    exact ite_eq_right (Ne.symm hi)
  · simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.scalarProjWord {A : Type} [Fintype A] {rev : A → A} (hr : Function.Involutive rev) :
    Pword A * wordTransfer rev = ((Fintype.card A:ℝ)-1) • Pword A := by
  rw [transferJRWord,Pword,Matrix.smul_mul,Matrix.mul_sub,JmulJWord,JmulRWord hr]
  module

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.projRescaleWord {A : Type} [Fintype A] (hc : 0 < Fintype.card A) :
    (Fintype.card A:ℝ) • Pword A = Jword A := by
  rw [Pword,smul_smul,mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hc)),one_smul]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.matchingProjWord {A : Type} [Fintype A] [DecidableEq A] (hc : 0 < Fintype.card A) :
    (1-Pword A) * wordTransfer (id : A → A) = (-1:ℝ) • (1-Pword A) := by
  have hR : Rword (id : A → A) = 1 := by
    ext a b
    by_cases h : a = b <;> simp [Rword,Matrix.one_apply,h]
  rw [Matrix.sub_mul,Matrix.one_mul,scalarProjWord (fun _ => rfl),transferJRWord,hR,← projRescaleWord hc]
  module

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.revNegProjWord {A : Type} [Fintype A] [DecidableEq A] {rev : A → A}
    (hr : Function.Involutive rev) (hc : 0 < Fintype.card A) :
    ((1/2 : ℝ) • (1+Rword rev)-Pword A) * wordTransfer rev =
      (-1:ℝ) • ((1/2 : ℝ) • (1+Rword rev)-Pword A) := by
  rw [Matrix.sub_mul,scalarProjWord hr,transferJRWord,Matrix.smul_mul,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_sub,RmulJWord,RmulRWord hr,← projRescaleWord hc]
  module

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.revPosProjWord {A : Type} [Fintype A] [DecidableEq A] {rev : A → A}
    (hr : Function.Involutive rev) :
    ((1/2 : ℝ) • (1-Rword rev)) * wordTransfer rev = (1:ℝ) • ((1/2 : ℝ) • (1-Rword rev)) := by
  rw [transferJRWord,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,RmulJWord,RmulRWord hr]
  module

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def Friedman0405020LateReadback.gaugeWord {A B : Type} (kind : A → B) (a : A) (j : Option B) : ℝ :=
  open Classical in match j with
  | none => 1
  | some j => if kind a = j then 1 else 0

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.statsGaugeWord {A B : Type} (kind : A → B) {k : ℕ} (w : Fin k → A) (j : Option B) :
    statsWord68 (gaugeWord kind) w j = match j with
      | none => (k:ℝ)
      | some j => (open Classical in ↑((Finset.univ : Finset (Fin k)).filter (fun i => kind (w i) = j)).card) := by
  classical
  cases j with
  | none => simp [statsWord68,gaugeWord]
  | some j =>
    simp only [statsWord68,gaugeWord]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.routeEndpointsWord {A : Type} {k : ℕ} {w : Fin (k+1) → A} {a b : A} :
    (w 0 = a ∧ w (Fin.last k) = b) ↔
      (∀ i, i.val = 0 → w i = a) ∧ (∀ i, i.val+1 = k+1 → w i = b) := by
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨fun i hi => (congrArg w (Fin.ext hi)).trans h₀,
      fun i hi => (congrArg w (Fin.ext (by simp; omega))).trans h₁⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨h₀ 0 rfl,h₁ (Fin.last k) rfl⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.routeTurnsWord {A : Type} (rev : A → A) {k : ℕ} (w : Fin (k+1) → A) :
    (∀ i : Fin k, rev (w i.castSucc) ≠ w i.succ) ↔
      (∀ i j, j.val = i.val+1 → w j ≠ rev (w i)) := by
  constructor
  · intro h i j hij
    let l : Fin k := ⟨i.val,by have hh := j.isLt; omega⟩
    have hi : i = l.castSucc := Fin.ext rfl
    have hj : j = l.succ := Fin.ext hij
    rw [hi,hj]
    exact Ne.symm (h l)
  · exact fun h i => Ne.symm (h i.castSucc i.succ rfl)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.matchingRouteSumWord {d : ℕ} (P : MvPolynomial (ExpansionVariable d) ℝ)
    (a b : Fin d) (k : ℕ) :
    matchingWordSum P a b (k+1) = polyWord68 id (gaugeWord id) P b k a := by
  classical
  rw [matchingWordSum,polyWord68]
  refine (Finset.sum_subtype (p := fun w : Fin (k+1) → Fin d =>
    w 0 = a ∧ w (Fin.last k) = b ∧ ∀ i : Fin k, w i.castSucc ≠ w i.succ)
    (F := inferInstanceAs (Fintype (WordRoute68 (id : Fin d → Fin d) a b k)))
    _ (fun w => ?_) _).trans ?_
  · rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    have hh := routeEndpointsWord (k := k) (w := w) (a := a) (b := b)
    have ht := routeTurnsWord (id : Fin d → Fin d) w
    change _ ↔ (w 0 = a ∧ w (Fin.last k) = b ∧ ∀ i : Fin k, w i.castSucc ≠ w i.succ)
    simp only [id_eq] at ht
    constructor
    · rintro ⟨h, h₀,h₁⟩
      obtain ⟨h₀',h₁'⟩ := hh.mpr ⟨h₀,h₁⟩
      exact ⟨h₀',h₁',ht.mpr (fun i j hij => Ne.symm (h i j hij))⟩
    · rintro ⟨h₀,h₁,h⟩
      exact ⟨fun i j hij => Ne.symm (ht.mp h i j hij),hh.mp ⟨h₀,h₁⟩⟩
  · apply Finset.sum_congr
    · ext w
      simp only [Finset.mem_univ]
    · intro w _
      apply congrArg (fun g => MvPolynomial.eval g P)
      funext j
      have h := (statsGaugeWord id w.val j).symm
      cases j with
      | none => exact h
      | some j =>
        refine Eq.trans ?_ h
        apply congrArg (fun n : ℕ => (n:ℝ))
        apply congrArg Finset.card
        ext i
        simp

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.permutationRouteSumWord {s : ℕ} (P : MvPolynomial (ExpansionVariable s) ℝ)
    (a b : Letter s) (k : ℕ) :
    letterWeightSum P a b (k+1) = polyWord68 Letter.reverse (gaugeWord Prod.fst) P b k a := by
  classical
  rw [letterWeightSum,polyWord68]
  refine (Finset.sum_subtype (p := fun w : Word s (k+1) =>
    w 0 = a ∧ w (Fin.last k) = b ∧ ∀ i : Fin k, (w i.castSucc).reverse ≠ w i.succ)
    (F := inferInstanceAs (Fintype (WordRoute68 Letter.reverse a b k)))
    _ (fun w => ?_) _).trans ?_
  · rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and, Friedman0405020WalkReadback.irreducible]
    have hh := routeEndpointsWord (k := k) (w := w) (a := a) (b := b)
    have ht := routeTurnsWord Letter.reverse w
    change _ ↔ (w 0 = a ∧ w (Fin.last k) = b ∧ ∀ i : Fin k, (w i.castSucc).reverse ≠ w i.succ)
    constructor
    · rintro ⟨h, h₀,h₁⟩
      obtain ⟨h₀',h₁'⟩ := hh.mpr ⟨h₀,h₁⟩
      exact ⟨h₀',h₁',ht.mpr h⟩
    · rintro ⟨h₀,h₁,h⟩
      exact ⟨ht.mp h,hh.mp ⟨h₀,h₁⟩⟩
  · apply Finset.sum_congr
    · ext w
      simp only [Finset.mem_univ]
    · intro w _
      apply congrArg (fun g => MvPolynomial.eval g P)
      funext j
      have h := (statsGaugeWord Prod.fst w.val j).symm
      cases j with
      | none => exact h
      | some j =>
        refine Eq.trans ?_ h
        apply congrArg (fun n : ℕ => (n:ℝ))
        apply congrArg Finset.card
        ext i
        simp [stepPositions]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveEquation68 : equation68 := by
  classical
  intro d hd P a b
  let rho : Fin 2 → ℝ := ![(d:ℝ)-1,-1]
  let E : Fin 2 → Matrix (Fin d) (Fin d) ℝ := ![Pword (Fin d), 1-Pword (Fin d)]
  have hd0 : 0 < Fintype.card (Fin d) := by simp; omega
  have hρ : ∀ i, rho i ≠ 0 := by
    intro i
    fin_cases i
    · change (d:ℝ)-1 ≠ 0
      have h : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      linarith
    · norm_num [rho]
  have hSum : ∑ i, E i = 1 := by simp [Fin.sum_univ_two,E]
  have hKE : ∀ i, E i * wordTransfer (id : Fin d → Fin d) = rho i • E i := by
    intro i
    fin_cases i
    · simpa [E,rho] using (scalarProjWord (A := Fin d) (rev := id) (fun _ => rfl))
    · simpa [E,rho] using matchingProjWord hd0
  have hM := polynomialMatrixModesWord rho hρ id E hSum hKE (gaugeWord id) P a b
  obtain ⟨Q,_,hQ⟩ := wordLengthShift rho hρ _ _ hM
  refine ⟨Q 0,Q 1,fun k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  rw [matchingRouteSumWord]
  have h := hQ (k+1) (by omega)
  simpa [rho,Fin.sum_univ_two] using h

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
theorem Friedman0405020LateReadback.proveLemma510 : lemma510 := by
  classical
  intro s hs P a b
  let rho : Fin 3 → ℝ := ![(2*(s:ℝ))-1,-1,1]
  let rev : Letter s → Letter s := Letter.reverse
  let E : Fin 3 → Matrix (Letter s) (Letter s) ℝ :=
    ![Pword (Letter s), (1/2:ℝ) • (1+Rword rev)-Pword (Letter s), (1/2:ℝ) • (1-Rword rev)]
  have hcard : Fintype.card (Letter s) = 2*s := by simp [Letter]; omega
  have hs0 : 0 < Fintype.card (Letter s) := by omega
  have hr : Function.Involutive rev := by intro ⟨i,b⟩; cases b <;> rfl
  have hρ : ∀ i, rho i ≠ 0 := by
    intro i
    fin_cases i <;> simp [rho]
    have hh : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    linarith
  have hSum : ∑ i, E i = 1 := by simp [Fin.sum_univ_three,E]; module
  have hKE : ∀ i, E i * wordTransfer rev = rho i • E i := by
    intro i
    fin_cases i
    · simpa [E,rho,hcard] using scalarProjWord hr
    · simpa [E,rho] using revNegProjWord hr hs0
    · simpa [E,rho] using revPosProjWord hr
  have hM := polynomialMatrixModesWord rho hρ rev E hSum hKE (gaugeWord Prod.fst) P a b
  obtain ⟨Q,hD,hQ⟩ := wordLengthShift rho hρ _ _ hM
  refine ⟨Q 0,Q 1,Q 2,hD 0,hD 1,hD 2,fun k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  rw [permutationRouteSumWord]
  have h := hQ (k+1) (by omega)
  simpa [rho,Fin.sum_univ_three] using h







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
noncomputable def Friedman0405020LateReadback.factor511 (i : ℕ) : ℝ⟦X⟧ :=
  1-PowerSeries.C (i:ℝ)*PowerSeries.X

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
noncomputable def Friedman0405020LateReadback.factors511 (inv : Bool) (n : ℕ) : ℝ⟦X⟧ :=
  ∏ i ∈ Finset.range n, if inv then (factor511 i)⁻¹ else factor511 i

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.factorCoeff511 (i : ℕ) : PowerSeries.constantCoeff (factor511 i) = 1 := by
  simp [factor511]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.factorsCoeffZero511 (inv : Bool) (n : ℕ) :
    PowerSeries.coeff 0 (factors511 inv n) = 1 := by
  cases inv <;> simp [factors511,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    factorCoeff511,PowerSeries.constantCoeff_inv]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.factorIdentity511 (inv : Bool) (n : ℕ) :
    if inv then factors511 inv (n+1) * factor511 n = factors511 inv n
    else factors511 inv (n+1) = factors511 inv n * factor511 n := by
  cases inv with
  | false => simp [factors511,Finset.prod_range_succ]
  | true =>
    have hi := PowerSeries.inv_mul_cancel (factor511 n) (by simp [factorCoeff511])
    simp [factors511,Finset.prod_range_succ,mul_assoc,hi]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.factorCoeffStep511 (inv : Bool) (n r : ℕ) :
    PowerSeries.coeff (r+1) (factors511 inv (n+1)) - PowerSeries.coeff (r+1) (factors511 inv n) =
      if inv then (n:ℝ)*PowerSeries.coeff r (factors511 inv (n+1))
      else -(n:ℝ)*PowerSeries.coeff r (factors511 inv n) := by
  have hCoeff (φ : ℝ⟦X⟧) : PowerSeries.coeff (r+1) (φ * factor511 n) =
      PowerSeries.coeff (r+1) φ - (n:ℝ)*PowerSeries.coeff r φ := by
    rw [factor511,mul_sub,mul_one,map_sub,← mul_assoc, mul_comm φ (PowerSeries.C (n:ℝ)),
      mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_mul_X]
  cases inv with
  | false =>
    have h := factorIdentity511 false n
    simp only [Bool.false_eq_true,ite_false] at h ⊢
    rw [h,hCoeff]
    ring
  | true =>
    have h := congrArg (PowerSeries.coeff (r+1)) (show factors511 true (n+1) * factor511 n =
      factors511 true n from factorIdentity511 true n)
    rw [hCoeff] at h
    simp only [ite_true]
    linarith

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.factorPoly511 (inv : Bool) (r : ℕ) : ∃ P : ℝ[X], ∀ n : ℕ,
    P.eval (n:ℝ) = PowerSeries.coeff r (factors511 inv n) := by
  induction r with
  | zero => exact ⟨1,fun n => by rw [eval_one,factorsCoeffZero511]⟩
  | succ r ih =>
    obtain ⟨P,hP⟩ := ih
    let G := if inv then X*P.comp (X+1) else -X*P
    obtain ⟨Q,_,hQ⟩ := solveModeStepWord 1 1 one_ne_zero G G.natDegree le_rfl
    let R := Q+C (PowerSeries.coeff (r+1) (factors511 inv 0)-Q.eval 0)
    have hG (n : ℕ) : G.eval (n:ℝ) =
        if inv then (n:ℝ)*PowerSeries.coeff r (factors511 inv (n+1))
        else -(n:ℝ)*PowerSeries.coeff r (factors511 inv n) := by
      cases inv with
      | false => simp [G,hP]
      | true =>
        simp only [G,ite_true,eval_mul,eval_X,eval_comp,eval_add,eval_one]
        rw [← Nat.cast_succ,hP]
    have hD (n : ℕ) : R.eval ((n+1 : ℕ):ℝ) - R.eval (n:ℝ) = G.eval (n:ℝ) := by
      have h := congrArg (Polynomial.eval (n:ℝ)) hQ
      simp only [modeStepWord,eval_sub,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,one_mul] at h
      simp only [R,Nat.cast_succ,eval_add,eval_C]
      linarith
    exact ⟨R,fun n => by
      induction n with
      | zero => simp [R]
      | succ n ih =>
        have h := hD n
        rw [hG,← factorCoeffStep511,ih] at h
        linarith⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
noncomputable def Friedman0405020LateReadback.liftUnivariate511 {I : Type} (i : I) : ℝ[X] →+* MvPolynomial I ℝ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.evalLiftUnivariate511 {I : Type} (i : I) (P : ℝ[X]) (v : I → ℝ) :
    MvPolynomial.eval v (liftUnivariate511 i P) = P.eval (v i) := by
  change MvPolynomial.eval v (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = _
  rw [Polynomial.hom_eval₂]
  have hC : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℝ := by
    ext x
    simp
  rw [hC,MvPolynomial.eval_X,Polynomial.eval₂_id]


open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.coefficientPolynomial511 (s r : ℕ) :
    ∃ P : MvPolynomial (ExpansionVariable s) ℝ, ∀ n k (w : Word s k) (t : Itinerary n k),
      evaluateExpansion P w t = coefficient w t r := by
  classical
  choose Q hQ using factorPoly511
  let R (inv : Bool) (j : ExpansionVariable s) : (MvPolynomial (ExpansionVariable s) ℝ)⟦X⟧ :=
    PowerSeries.mk (fun l => liftUnivariate511 j (Q inv l))
  let P := PowerSeries.coeff r (R false none * ∏ j : Fin s, R true (some j))
  refine ⟨P,fun n k w t => ?_⟩
  let v : ExpansionVariable s → ℝ :=
    fun x => match x with | none => visited t | some j => prescribed w t j
  let count : ExpansionVariable s → ℕ :=
    fun x => match x with | none => visited t | some j => prescribed w t j
  have hv (j : ExpansionVariable s) : v j = (count j : ℝ) := by cases j <;> rfl
  have hR (inv : Bool) (j : ExpansionVariable s) :
      PowerSeries.map (MvPolynomial.eval v) (R inv j) = factors511 inv (count j) := by
    ext l
    rw [PowerSeries.coeff_map,show PowerSeries.coeff l (R inv j) =
      liftUnivariate511 j (Q inv l) from PowerSeries.coeff_mk l _,evalLiftUnivariate511,hv,hQ]
  change (MvPolynomial.eval v) P = _
  rw [show P = PowerSeries.coeff r (R false none * ∏ j : Fin s, R true (some j)) from rfl,
    ← PowerSeries.coeff_map,map_mul,map_prod,hR]
  simp_rw [hR]
  rfl







open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
def Friedman0405020LateReadback.cycleCondition511 {s k : ℕ} (w : Word s k) : Prop :=
  irreducible w ∧ ∀ i j, i.val = 0 → j.val+1 = k → w i ≠ (w j).reverse

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
def Friedman0405020LateReadback.cycleNext511 {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨if i.val+1 < k then i.val+1 else 0,by split_ifs <;> omega⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.cycleNextSource511 {k : ℕ} (hk : 0 < k) (i : Fin k) :
    firstCycle k i.succ = (cycleNext511 hk i).castSucc := by
  ext
  simp [firstCycle,cycleNext511]
  split_ifs <;> rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.cycleNextInj511 {k : ℕ} (hk : 0 < k) : Function.Injective (cycleNext511 hk) := by
  intro a b hab
  have h := congrArg Fin.val hab
  simp only [cycleNext511] at h
  apply Fin.ext
  split_ifs at h <;> omega

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.cycleNoInverse511 {s k : ℕ} {hk : 0 < k} {w : Word s k}
    (h : cycleCondition511 w) (i : Fin k) : w (cycleNext511 hk i) ≠ (w i).reverse := by
  by_cases hi : i.val+1 < k
  · exact h.1 i _ (by simp [cycleNext511,hi])
  · exact h.2 _ i (by simp [cycleNext511,hi]) (by have := i.isLt; omega)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.cycleSourceAgree511 {s k : ℕ} (hk : 0 < k) (w : Word s k) (h : cycleCondition511 w)
    (i j : Fin k) (hlabel : (w i).1 = (w j).1)
    (heq : source w (firstCycle k) i = source w (firstCycle k) j) : i = j := by
  have h0 (i : Fin k) : firstCycle k i.castSucc = i.castSucc := by simp [firstCycle,i.isLt]
  cases hi : (w i).2 <;> cases hj : (w j).2
  · simpa [source,hi,hj,h0] using heq
  · have h' : i = cycleNext511 hk j := by
      simpa [source,hi,hj,h0,cycleNextSource511 hk] using heq
    refine ((cycleNoInverse511 (hk := hk) h j) ?_).elim
    rw [← h']
    exact Prod.ext hlabel (by simp [Letter.reverse,hi,hj])
  · have h' : cycleNext511 hk i = j := by
      simpa [source,hi,hj,h0,cycleNextSource511 hk] using heq
    refine ((cycleNoInverse511 (hk := hk) h i) ?_).elim
    rw [h']
    exact Prod.ext hlabel.symm (by simp [Letter.reverse,hi,hj])
  · exact cycleNextInj511 hk (by simpa [source,hi,hj,cycleNextSource511 hk] using heq)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.cycleTargetAgree511 {s k : ℕ} (hk : 0 < k) (w : Word s k) (h : cycleCondition511 w)
    (i j : Fin k) (hlabel : (w i).1 = (w j).1)
    (heq : target w (firstCycle k) i = target w (firstCycle k) j) : i = j := by
  have h0 (i : Fin k) : firstCycle k i.castSucc = i.castSucc := by simp [firstCycle,i.isLt]
  cases hi : (w i).2 <;> cases hj : (w j).2
  · exact cycleNextInj511 hk (by simpa [target,hi,hj,cycleNextSource511 hk] using heq)
  · have h' : cycleNext511 hk i = j := by
      simpa [target,hi,hj,h0,cycleNextSource511 hk] using heq
    refine ((cycleNoInverse511 (hk := hk) h i) ?_).elim
    rw [h']
    exact Prod.ext hlabel.symm (by simp [Letter.reverse,hi,hj])
  · have h' : i = cycleNext511 hk j := by
      simpa [target,hi,hj,h0,cycleNextSource511 hk] using heq
    refine ((cycleNoInverse511 (hk := hk) h j) ?_).elim
    rw [← h']
    exact Prod.ext hlabel (by simp [Letter.reverse,hi,hj])
  · simpa [target,hi,hj,h0] using heq

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.completeFiniteBijection511 {L A : Type} [Fintype L] [Fintype A]
    {u v : L → A} (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ p : Equiv.Perm A, ∀ i, p (u i) = v i := by
  classical
  let e := Equiv.ofInjective u hu
  let f := Equiv.ofInjective v hv
  let e₀ := e.symm.trans f
  let C := { x : A // x ∉ Set.range u }
  let D := { x : A // x ∉ Set.range v }
  have hC : Fintype.card C = Fintype.card D := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ Set.range u))
    have h2 := Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ Set.range v))
    have he := Fintype.card_congr e₀
    rw [Fintype.card_sum] at h1 h2
    exact Nat.add_left_cancel ((h1.trans h2.symm).trans (congrArg (fun c => c + Fintype.card D) he.symm))
  let E := Equiv.sumCompl (fun x => x ∈ Set.range u)
  let F := Equiv.sumCompl (fun x => x ∈ Set.range v)
  let p : Equiv.Perm A := E.symm.trans ((Equiv.sumCongr e₀ (Fintype.equivOfCardEq hC)).trans F)
  refine ⟨p,fun i => ?_⟩
  have h := congrArg p (show E (Sum.inl (e i)) = u i from rfl)
  change p (E (Sum.inl (e i))) = _ at h
  have heIn : E.symm (u i) = Sum.inl (e i) := E.symm_apply_apply (Sum.inl (e i))
  change F (Equiv.sumCongr e₀ (Fintype.equivOfCardEq hC) (E.symm (u i))) = v i
  rw [heIn]
  change (f (e.symm (e i))).val = v i
  rw [e.symm_apply_apply]
  rfl

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.stslFeasible511 {s k : ℕ} (hk : 0 < k) (w : Word s k) (h : cycleCondition511 w) :
    walkFeasible w (firstCycle k) := by
  classical
  have hP (j : Fin s) : ∃ p : Equiv.Perm (Fin (k+1)),
      ∀ i : {i : Fin k // (w i).1 = j}, p (source w (firstCycle k) i.val) = target w (firstCycle k) i.val := by
    apply completeFiniteBijection511
    · intro i i' hi
      exact Subtype.ext (cycleSourceAgree511 hk w h _ _ (i.property.trans i'.property.symm) hi)
    · intro i i' hi
      exact Subtype.ext (cycleTargetAgree511 hk w h _ _ (i.property.trans i'.property.symm) hi)
  choose p hp using hP
  exact ⟨p,fun i => hp (w i).1 ⟨i,rfl⟩⟩

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.stslCounts511 {s k : ℕ} (hk : 0 < k) (w : Word s k) (h : cycleCondition511 w) :
    (∀ j, prescribed w (firstCycle k) j = (stepPositions w j).card) ∧ order w (firstCycle k) = 0 := by
  classical
  have hCounts (j : Fin s) : prescribed w (firstCycle k) j = (stepPositions w j).card := by
    unfold prescribed
    apply Finset.card_image_of_injOn
    intro i hi i' hi' he
    have hi₁ : (w i).1 = j := (Finset.mem_filter.mp hi).2
    have hi₂ : (w i').1 = j := (Finset.mem_filter.mp hi').2
    exact cycleSourceAgree511 hk w h i i' (hi₁.trans hi₂.symm) he
  refine ⟨hCounts,?_⟩
  unfold order forced
  rw [firstCycleVisited k hk]
  simp_rw [hCounts,stepPositions,Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have h (i : Fin k) : (∑ j : Fin s, if (w i).1 = j then (1:ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (w i).1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp [h]

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.uniqueStslName511 {k : ℕ} (hk : 0 < k) {t : Itinerary (k+1) k}
    (hN : initialNaming t) (hC : t 0 = t (Fin.last k))
    (hI : Function.Injective (t ∘ Fin.castSucc (n := k))) : t = firstCycle k := by
  have hprefix (i : Fin (k+1)) (hi : i.val < k) : t i = i := by
    generalize hm : i.val = m
    induction m using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      obtain hless | heq | hgreater := lt_trichotomy (t i).val i.val
      · have hti := ih (t i).val (by omega) (t i) (by omega) rfl
        have hf : t (⟨(t i).val,by omega⟩ : Fin k).castSucc = t (⟨i.val,hi⟩ : Fin k).castSucc := hti
        have habs : (t i).val = i.val := congrArg (fun x : Fin k => x.val) (hI hf)
        omega
      · exact Fin.ext heq
      · obtain ⟨j,hji,hj⟩ := hN i i hgreater
        have hjne : j ≠ i := fun h => (ne_of_gt hgreater) (by subst j; exact congrArg Fin.val hj)
        have hjlt : j.val < i.val := lt_of_le_of_ne hji (fun hj' => hjne (Fin.ext hj'))
        have hji' := ih j.val (by omega) j (by omega) rfl
        have he := congrArg Fin.val (hji'.symm.trans hj)
        omega
  funext i
  by_cases hi : i.val < k
  · simpa [firstCycle,hi] using hprefix i hi
  · have hl : i = Fin.last k := Fin.ext (by simp; omega)
    subst i
    rw [← hC,hprefix 0 hk]
    simp [firstCycle]






open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020PolynomialReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.stslClassSum511 {s i k : ℕ} (hk : 0 < k)
    (P : MvPolynomial (ExpansionVariable s) ℝ)
    (hP : ∀ w : Word s k, evaluateExpansion P w (firstCycle k) = coefficient w (firstCycle k) i) :
    walkCollectionCoefficient (s := s) (stslCollection (s := s)) i k =
      (open Classical in ∑ w ∈ (Finset.univ : Finset (Word s k)).filter cycleCondition511,
        MvPolynomial.eval (fun x => match x with
          | none => (k:ℝ) | some j => (stepPositions w j).card) P) := by
  classical
  let a : Word s k ↪ WalkPair s (k+1) k := ⟨fun w => (w,firstCycle k),fun _ _ h => congrArg Prod.fst h⟩
  let S := (Finset.univ : Finset (Word s k)).filter cycleCondition511
  have hS : (Finset.univ.filter (fun x : WalkPair s (k+1) k =>
      x ∈ stslCollection (k+1) k ∧ initialNaming x.2 ∧
      0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ (i:ℤ))) = S.map a := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,S]
    constructor
    · rintro ⟨hx,hN,_,_⟩
      have hT := uniqueStslName511 hk hN hx.2.1.2.1 hx.2.1.2.2
      exact ⟨x.1,⟨hx.2.1.1,hx.2.2⟩,Prod.ext rfl hT.symm⟩
    · rintro ⟨w,hw,rfl⟩
      change (w,firstCycle k) ∈ stslCollection (k+1) k ∧ initialNaming (firstCycle k) ∧ _
      have hOrder := (stslCounts511 hk w hw).2
      have hF : Function.Injective (firstCycle k ∘ Fin.castSucc (n := k)) := by
        intro i j h
        apply Fin.ext
        simpa [firstCycle,i.isLt,j.isLt] using congrArg Fin.val h
      have hC : firstCycle k 0 = firstCycle k (Fin.last k) := by simp [firstCycle,hk]
      exact ⟨⟨stslFeasible511 hk w hw,⟨hw.1,hC,hF⟩,hw.2⟩, firstCycleNaming k,
        by change 0 ≤ order w (firstCycle k); rw [hOrder],
        by change order w (firstCycle k) ≤ (i:ℤ); rw [hOrder]; exact Int.natCast_nonneg _⟩
  rw [walkCollectionCoefficient,hS,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w hw
  have hCond := (Finset.mem_filter.mp hw).2
  have hC := stslCounts511 hk w hCond
  change coefficient w (firstCycle k) (((i:ℤ)-order w (firstCycle k)).toNat) = _
  rw [hC.2,sub_zero,Int.toNat_natCast,← hP]
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun x =>
    match x with
    | none => by simp [firstCycleVisited k hk]
    | some j => by simp [hC.1 j])

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020PolynomialReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.stslEndpointSum511 {s k : ℕ} (hk : 0 < k)
    (P : MvPolynomial (ExpansionVariable s) ℝ) :
    (open Classical in ∑ w ∈ (Finset.univ : Finset (Word s k)).filter cycleCondition511,
      MvPolynomial.eval (fun x => match x with
        | none => (k:ℝ) | some j => (stepPositions w j).card) P) =
      (open Classical in ∑ p ∈ (Finset.univ : Finset (Letter s × Letter s)).filter
        (fun p => p.1 ≠ p.2.reverse), letterWeightSum P p.1 p.2 k) := by
  classical
  let lo : Fin k := ⟨0,hk⟩
  let hi : Fin k := ⟨k-1,by omega⟩
  have hlast : hi.val+1 = k := by dsimp [hi]; omega
  let z (w : Word s k) := MvPolynomial.eval (fun x => match x with
        | none => (k:ℝ) | some j => (stepPositions w j).card) P
  let eligible (p : Letter s × Letter s) (w : Word s k) :=
    irreducible w ∧ (∀ i, i.val = 0 → w i = p.1) ∧ (∀ i, i.val+1 = k → w i = p.2)
  let T := (Finset.univ : Finset (Letter s × Letter s)).filter (fun p => p.1 ≠ p.2.reverse)
  change ∑ w ∈ Finset.univ.filter cycleCondition511, z w =
    ∑ p ∈ T, ∑ w ∈ Finset.univ.filter (eligible p), z w
  have hChange : (∑ p ∈ T, ∑ w ∈ Finset.univ.filter (eligible p), z w) =
      ∑ p ∈ T, ∑ w, if eligible p w then z w else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_filter]
  rw [Finset.sum_filter,hChange,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  change (if cycleCondition511 w then z w else 0) =
      ∑ p ∈ (Finset.univ : Finset (Letter s × Letter s)).filter
        (fun p => p.1 ≠ p.2.reverse), (if eligible p w then z w else 0)
  have heligible (p : Letter s × Letter s) :
      eligible p w ↔ irreducible w ∧ p = (w lo,w hi) := by
    constructor
    · rintro ⟨h,h₀,h₁⟩
      exact ⟨h,Prod.ext (h₀ lo rfl).symm (h₁ hi hlast).symm⟩
    · rintro ⟨h,rfl⟩
      refine ⟨h,fun i hi' => congrArg w (Fin.ext hi'),fun i hi' => ?_⟩
      exact congrArg w (Fin.ext (by omega))
  have hcycle : cycleCondition511 w ↔ irreducible w ∧ w lo ≠ (w hi).reverse := by
    constructor
    · intro h
      exact ⟨h.1,h.2 lo hi rfl hlast⟩
    · intro h
      refine ⟨h.1,fun i j hi' hj' => ?_⟩
      have iEq : i = lo := Fin.ext hi'
      have jEq : j = hi := Fin.ext (by omega)
      simpa only [iEq,jEq] using h.2
  by_cases hgood : cycleCondition511 w
  · rw [ite_eq_left hgood, Finset.sum_eq_single (w lo,w hi)]
    · rw [ite_eq_left ((heligible _).2 ⟨hgood.1,rfl⟩)]
    · intro p _ hp
      rw [ite_eq_right (fun h => hp ((heligible p).1 h).2)]
    · intro hm
      exact (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcycle.mp hgood).2⟩)).elim
  · rw [ite_eq_right hgood]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [ite_eq_right]
    intro hh
    obtain ⟨hirr,hp'⟩ := (heligible p).1 hh
    subst p
    exact hgood (hcycle.2 ⟨hirr,(Finset.mem_filter.mp hp).2⟩)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020PolynomialReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.polyBound511 (P : ℝ[X]) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, 0 < k →
    |P.eval (k:ℝ)| ≤ A*(k:ℝ)^P.natDegree := by
  let A := ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i|
  refine ⟨A,Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun k hk => ?_⟩
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hk1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020PolynomialReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.residualBound511 (P Q : ℝ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      |(-1:ℝ)^k*P.eval (k:ℝ) + Q.eval (k:ℝ)| ≤ C*(k:ℝ)^C := by
  obtain ⟨A,hA,hP⟩ := polyBound511 P
  obtain ⟨B,hB,hQ⟩ := polyBound511 Q
  let C : ℝ := A+B+P.natDegree+Q.natDegree+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun k hk => ?_⟩
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : (k:ℝ)^P.natDegree ≤ (k:ℝ)^C := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk1
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]
  have hq : (k:ℝ)^Q.natDegree ≤ (k:ℝ)^C := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk1
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]
  calc
    _ ≤ |P.eval (k:ℝ)| + |Q.eval (k:ℝ)| := by
      simpa [abs_mul,abs_pow] using abs_add_le ((-1:ℝ)^k*P.eval (k:ℝ)) (Q.eval (k:ℝ))
    _ ≤ A*(k:ℝ)^C+B*(k:ℝ)^C :=
      add_le_add ((hP k hk).trans (mul_le_mul_of_nonneg_left hp hA))
        ((hQ k hk).trans (mul_le_mul_of_nonneg_left hq hB))
    _ ≤ C*(k:ℝ)^C := by
      rw [← add_mul]
      have hAB : A+B ≤ C := by
        change A+B ≤ A+B+(P.natDegree:ℝ)+(Q.natDegree:ℝ)+1
        have hp0 : 0 ≤ (P.natDegree:ℝ) := Nat.cast_nonneg _
        have hq0 : 0 ≤ (Q.natDegree:ℝ) := Nat.cast_nonneg _
        linarith
      exact mul_le_mul_of_nonneg_right hAB (by positivity)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020PolynomialReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff PowerSeries in
theorem Friedman0405020LateReadback.proveCorollary511 : corollary511 := by
  classical
  intro s hs i
  obtain ⟨P,hP⟩ := coefficientPolynomial511 s i
  let S := (Finset.univ : Finset (Letter s × Letter s)).filter (fun p => p.1 ≠ p.2.reverse)
  have hwords (p : Letter s × Letter s) := proveLemma510 s (by omega) P p.1 p.2
  choose A B C hA hB hC hABC using hwords
  let Q := ∑ p ∈ S, A p
  let R := ∑ p ∈ S, B p
  let T := ∑ p ∈ S, C p
  obtain ⟨K,hK,hbound⟩ := residualBound511 R T
  have hα : 1 ≤ Real.sqrt (((2*s : ℕ):ℝ)-1) := by
    have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*(s:ℝ)-1 by linarith)
  refine ⟨by linarith, Q,K,hK,fun k hk => ?_⟩
  have hsum : walkCollectionCoefficient (s := s) stslCollection i k =
      ((2*s:ℝ)-1)^k*Q.eval (k:ℝ) + (-1:ℝ)^k*R.eval (k:ℝ) + T.eval (k:ℝ) := by
    rw [stslClassSum511 hk P (fun w => hP (k+1) k w (firstCycle k)),stslEndpointSum511 hk]
    simp only [hABC _ k hk, Q,R,T,S,eval_finsetSum,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hsum]
  have heq : ((2*s:ℝ)-1)^k * Q.eval (k:ℝ) + (-1:ℝ)^k * R.eval (k:ℝ) + T.eval (k:ℝ) -
      ((↑(2*s):ℝ)-1)^k * Q.eval (k:ℝ) = (-1:ℝ)^k * R.eval (k:ℝ) + T.eval (k:ℝ) := by push_cast; ring
  rw [heq]
  exact (hbound k hk).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simpa using hα)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .permutations d ε (⌈permutationExponent d⌉-1) ⌊permutationExponent d⌋

theorem refute_claim_1 : ¬ claim_1 := @Friedman0405020LateReadback.refutePrintedTheorem11

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_2 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .cyclicPermutations d ε (⌈matchingExponent d⌉-1)
      (if d=4 then 2 else ⌊matchingExponent d⌋)

theorem refute_claim_2 : ¬ claim_2 := @Friedman0405020LateReadback.refutePrintedTheorem12

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_3 : Prop :=
  ∀ (d : ℕ) (ε : ℝ) (model : Model) (D : Set ℕ) (L : ∀ n : ℕ, Measure (ObservedGraph (n+2))),
    2 ≤ d → 0 < ε → (∀ n, n ∈ D → modelDomain model n) →
    (model = .permutations ∨ model = .cyclicPermutations → Even d) →
    (∀ n : ℕ, n ∈ D → IsProbabilityMeasure (L n) ∧ L n {G | observedDRegular G d} = 1) →
    (∀ A : ∀ n : ℕ, Set (ObservedGraph (n+2)),
      Tendsto (fun n => referenceProbability model d n (A n)) (eventuallyOn D) (𝓝 0) →
      Tendsto (fun n => (L n (A n)).toReal) (eventuallyOn D) (𝓝 0)) →
    Tendsto (fun n => (L n {G | badSpectrum G (rootEdge d+ε)}).toReal) (eventuallyOn D) (𝓝 0)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_4 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < d → Even d → 0 < ε →
    mainBounds .matchings d ε (⌈matchingExponent d⌉-1) ⌊matchingExponent d⌋ ∧
    mainBounds .nearMatchings d ε (⌈permutationExponent d⌉-1) ⌊permutationExponent d⌋

theorem refute_claim_4 : ¬ claim_4 := @Friedman0405020LateReadback.refutePrintedTheorem13

open Friedman0405020SpectrumReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_5 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ η : ℝ, 0 < η ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |permutationProbability (spectralGapEvent22 (m := m) (n := n) η) -
        (1 - 1 / ((n : ℝ) + 2) ^ (2*m-1))| ≤ C / ((n : ℝ) + 2) ^ (4*m-2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |permutationProbability (equalityEvent22 (m := m) (n := n)) -
        1 / ((n : ℝ) + 2) ^ (2*m-1)| ≤ C / ((n : ℝ) + 2) ^ (4*m-2))

theorem refute_claim_5 : ¬ claim_5 := @Friedman0405020SpectrumReadback.refutePrintedLemma22

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020ChebyshevReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_6 : Prop :=
  lemma23 ∧ ∀ s : ℕ, 2 ≤ s →
    let d : ℝ := 2*s
    q23 d 1 = X ∧ q23 d 2 = X^2-C d ∧
    (∀ k : ℕ, (q23 d (k+3)) = X*q23 d (k+2)-C (d-1)*q23 d (k+1)) ∧
    (∀ k : ℕ, 0 < k → (q23 d k).natDegree = k ∧
      Continuous (fun θ : ℝ => (q23 d k).eval (2*Real.sqrt (d-1)*Real.cos θ)))

theorem prove_claim_6 : claim_6 := @Friedman0405020LateReadback.proveLemma23Full

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_7 : Prop :=
  ∀ (s n : ℕ) (hs : 2 ≤ s) (p : Fin s → Equiv.Perm (Fin n)) (k : ℕ),
    let G := permutationGraph p
    ((adjacency G)^k =
      ∑ i ∈ (Finset.range (k+1)).filter (fun i => Even (k-i)),
        (numberOfReductions s k (List.replicate i (⟨0,by omega⟩,false)) : ℝ) •
          irreducibleWalkMatrix G i) ∧
    (∀ i : ℕ, ∀ w : Word s i, Friedman0405020WalkReadback.irreducible w →
      numberOfReductions s k (List.ofFn w) = numberOfReductions s k (List.replicate i (⟨0,by omega⟩,false)))

theorem prove_claim_7 : claim_7 := @Friedman0405020LateReadback.proveEquation3

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_8 : Prop :=
  ∀ s k i : ℕ, 2 ≤ s → Even k → Even i → ∀ w : Word s i, Friedman0405020WalkReadback.irreducible w →
    let R : ℝ := (2*Real.sqrt ((2*s : ℝ)-1))^k
    (0 < i → (numberOfReductions s k (List.ofFn w) : ℝ) ≤
      R*((2*s : ℝ)-1)^(-(i : ℝ)/2)*Real.sqrt (((2*s : ℝ)-1)/(2*s))) ∧
    (i = 0 → (numberOfReductions s k (List.ofFn w) : ℝ) ≤ R)

theorem prove_claim_8 : claim_8 := @Friedman0405020LateReadback.proveLemma24

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_9 : Prop :=
  ∀ (d : ℕ) (V E : Type) [Countable V] [Countable E]
    (G : PairedGraph V E) (A : GraphL2 V →L[ℝ] GraphL2 V), 2 ≤ d → G.connected →
    undirectedAcyclic G → undirectedRegular G d → adjacencyOperator G A →
      ‖A‖ ≤ 2*Real.sqrt ((d : ℝ)-1)

theorem prove_claim_9 : claim_9 := @Friedman0405020LateReadback.proveSublemma25

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_10 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |loopSum (fun x => x ∈ irreducibleClosedCollection (s := s) n k) -
      ∑ i : Fin r, gCoefficient s i.val k/(n : ℝ)^i.val| ≤
      C*((2*s : ℝ)-1)^(k-1)*(k : ℝ)^(4*r+2)/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_11 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → r ≤ 2*s → (∀ i : ℕ, i ≤ r → dTreelike (2*s) (gCoefficient s i)) →
    dTreePrincipal (2*s) (gCoefficient s 0) (Polynomial.C ((2*s : ℝ)/((2*s : ℝ)-1))) ∧
    (∀ i : ℕ, 0 < i → i ≤ r → dTreePrincipal (2*s) (gCoefficient s i) 0)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_12 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → r ≤ 2*s → (∀ i : ℕ, i ≤ r → dTreelike (2*s) (gCoefficient s i)) →
    ∃ C : ℝ, ∀ n k : ℕ, 0 < n → 0 < k →
      (k : ℝ) ≤ (r+1 : ℝ)*Real.log n/Real.log ((2*s : ℝ)/rootEdge (2*s)) →
      spectralMoment s n k ≤ (rootEdge (2*s) * ((2*s : ℝ)/rootEdge (2*s))^(1/(r+1 : ℝ)) *
        (1+C*Real.log (Real.log n)/Real.log n))^k

open scoped RealInnerProductSpace in
open Friedman0405020SpectrumReadback in
noncomputable def claim_13 : Prop :=
  ∀ (n : ℕ) {A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ} (hA : A.IsHermitian)
    {u v : EuclideanSpace ℝ (Fin (n+2))} (hu : u ≠ 0) (hv : v ≠ 0),
    ⟪u,v⟫ = 0 → ⟪A.toEuclideanLin u,v⟫ = 0 →
    min (rayleigh29 A.toEuclideanLin u) (rayleigh29 A.toEuclideanLin v) ≤ orderedEig hA 1

theorem prove_claim_13 : claim_13 := @Friedman0405020SpectrumReadback.lemma29

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_14 : Prop :=
  ∀ s m : ℕ, 2 ≤ s → 1 ≤ m → m ≤ s →
    lowerFixedPointProbability (2*s) m ⟨fun _ eig => (2*m : ℝ) ≤ eig 1⟩

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_15 : Prop :=
  ∀ s m : ℕ, 2 ≤ s → 1 ≤ m → m ≤ s → 2*(m : ℝ)-1 > Real.sqrt ((2*s : ℕ)-1) →
    lowerFixedPointProbability (2*s) m (boundSecond (rootEdge (2*s)))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_16 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 2 ≤ s →
    ¬ ∀ i : ℕ, (i : ℝ) ≤ C*Real.sqrt (2*s : ℝ)*Real.log (2*s : ℝ) →
      dTreelike (2*s) (gCoefficient s i)

open Friedman0405020LateReadback Polynomial Filter Set in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_17 : Prop :=
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (S : Set E),
    (∀ u v k, (subdivideDirected G S).walkCount (Sum.inl u) (Sum.inl v) k = G.walkCount u v k) ∧
      (subdivideDirected G S).perron = G.perron) ∧
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E) (U : Set V),
    G.stronglyConnected →
      (∀ (u v : U) k, (realizeVLG G U).walkCount u v k = G.walkCount u.val v.val k) ∧
      (realizeVLG G U).perron = G.perron)

theorem refute_claim_17 : ¬ claim_17 := @Friedman0405020LateReadback.refutePrintedDirectedOperationsInvariant

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_18 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E), G.stronglyConnected →
    ∀ v : V, ∀ k₁ k₂ : ℕ, G.walkCount v v (k₁+k₂) ≤ G.walkCount v v k₁ * G.walkCount v v k₂

theorem refute_claim_18 : ¬ claim_18 := @Friedman0405020LateReadback.refutePrintedWalkProduct

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_19 : Prop :=
  (∀ (V E : Type) [Countable V] [Countable E] (G : DirectedVLG V E), G.stronglyConnected →
    (∀ u v, G.perron⁻¹ = G.radiusM u v) ∧
    (∀ [Fintype V] [DecidableEq V],
      G.perron⁻¹ = sSup {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧ spectralRadius (G.matrixZ z) < 1} ∧
      G.perron⁻¹ = sSup {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧
        ∀ y : ℝ≥0∞, 0 < y → y < z → 0 < (1-G.matrixZ y).det} ∧
      (allZRational G → IsLeast {z : ℝ≥0∞ | 0 < z ∧ z ≠ ⊤ ∧ G.zConverges z ∧
        (1-G.matrixZ z).det = 0} G.perron⁻¹))) ∧
  (∀ (V E : Type) [Finite V] [Finite E] (G : DirectedVLG V E), allZRational G ∧
    ∀ U : Set V, allZRational (realizeVLG G U))

theorem refute_claim_19 : ¬ claim_19 := @Friedman0405020LateReadback.refutePrintedTheorem35

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_20 : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] (G : DirectedVLG V E) (len : ℕ → E → ℕ)
    (P : Set E) (hp : ∀ i e, 0 < len i e),
    (∀ e ∈ P, ∀ i, len i e = G.length e) →
    (∀ e ∉ P, Tendsto (fun i => len i e) atTop atTop) →
    Tendsto (fun i => DirectedVLG.perron {G with length := len i,positive := hp i}) atTop
      (𝓝 (edgeRestriction G P).perron)

theorem refute_claim_20 : ¬ claim_20 := @Friedman0405020LateReadback.refutePrintedTheorem36

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_21 : Prop :=
  ∀ (V E W F : Type) [Countable V] [Countable E] [Countable W] [Countable F]
    (G : PairedVLG V E) (H : PairedVLG W F),
    (∀ S : Set E, isSubdivision G H S → G.irreduciblePerron = H.irreduciblePerron) ∧
    (∀ S : Set F, isSubdivision H G S → G.irreduciblePerron = H.irreduciblePerron)

theorem prove_claim_21 : claim_21 := @Friedman0405020LateReadback.proveProposition37

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_22 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E), G.connected →
    (oneLoopy G ↔ stronglyNonbacktracking G) ∧
    (oneLoopy G ↔ ¬ coversCycle G ∧ degreeAtLeastTwo G) ∧
    (∀ d : ℕ, 3 ≤ d → (∀ v, Finite {e : E // G.source e = v} ∧ Nat.card {e : E // G.source e = v} = d) →
      stronglyNonbacktracking G)

theorem refute_claim_22 : ¬ claim_22 := @Friedman0405020LateReadback.refutePrintedTheorem39

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_23 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V), G.connected → boundedDegree G → adjacencyOperator G A →
    ∀ v, (∀ k : ℕ, 0 < k → (graphAsVLG G).walkCount v v k ≤ ENNReal.ofReal (‖A‖^k)) ∧
      Tendsto (fun r : ℕ => ((graphAsVLG G).walkCount v v (2*r))^(1/(2*(r : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal ‖A‖))

theorem prove_claim_23 : claim_23 := @Friedman0405020LateReadback.proveTheorem310

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_24 : Prop :=
  ∀ (V E : Type) [Countable V] [Countable E] (G : PairedGraph V E)
    (A : GraphL2 V →L[ℝ] GraphL2 V), G.connected → boundedDegree G → adjacencyOperator G A →
    ∀ ε : ℝ, 0 < ε → ∃ f : GraphL2 V, f ≠ 0 ∧
      (Function.support (fun i => f i)).Finite ∧
      ((graphAsVLG G).perron.toReal-ε)*‖f‖ ≤ ‖A f‖

theorem prove_claim_24 : claim_24 := @Friedman0405020LateReadback.proveTheorem311

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_25 : Prop :=
  by
  classical
  exact (∀ (d v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 3 ≤ d → G.connected →
    (∀ x, (outgoing G x).card ≤ d) →
      ∀ (V E : Type) [Countable V] [Countable E] (H : PairedGraph V E),
        isTreeCompletion d G H → remarkableEquivalences d G.irredRadius (graphAsVLG H).perron.toReal) ∧
    (∀ (d : ℝ) (v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 2 < d → G.connected →
      (∀ x, ((outgoing G x).card : ℝ) ≤ d) →
        remarkableEquivalences d G.irredRadius (treeContinuation d G))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_26 : Prop :=
  ∀ (d v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), 3 ≤ d → G.connected →
    (∀ x, (outgoing G x).card ≤ d) →
    ∀ (V E : Type) [Countable V] [Countable E] (completion : PairedGraph V E)
      (A : GraphL2 V →L[ℝ] GraphL2 V), isTreeCompletion d G completion → adjacencyOperator completion A →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n+2 → ∀ H : PairedGraph (Fin (n+2)) (Fin m),
        G.includes H → ‖A‖-ε ≤ sortedSpectrum H 1

theorem refute_claim_26 : ¬ claim_26 := @Friedman0405020LateReadback.refuteLiteralTheorem42

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_27 : Prop :=
  ∀ (v e : ℕ) (G : PairedGraph (Fin v) (Fin e)), (∃! p : PruningState v e, fullyPruned G p) ∧
    (∀ p : PruningState v e, validPruningState G p → noLeaves G p ↔ edgesInCycles G p)

theorem refute_claim_27 : ¬ claim_27 := @Friedman0405020LateReadback.refuteSubgraphReading45

open Friedman0405020LateReadback Polynomial Filter Set Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_28 : Prop :=
  ∀ (s v e : ℕ) (G : TaggedGraph s (Fin v) (Fin e)), 0 < s → G.isPermutationTangle →
    0 ≤ G.toPairedGraph.order → ∀ (P : PruningState v e) (hp : validPruningState G.toPairedGraph P),
      fullyPruned G.toPairedGraph P → let H := prunedGraph G P hp
      tangleCountBound (expectedTangleCount G) (probabilityContains G) G.toPairedGraph.order (inclusionCount H H)

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_29 : Prop :=
  ∀ (nv ne mv me : ℕ) (X : Graph nv ne) (Y : Graph mv me) (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me),
    pruned X → pruned Y → includes X Y fv fe →
      order nv ne ≤ order mv me ∧ (proper fv fe → order nv ne < order mv me)

theorem refute_claim_29 : ¬ claim_29 := @Friedman0405020GraphReadback.refutePrintedLemma410

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_30 : Prop :=
  ∀ nv ne mv me : ℕ, ∀ X : Endpoints nv ne, ∀ G : Endpoints mv me,
    0 < nv → connected G → ∀ (fv : Fin nv ↪ Fin mv) (fe : Fin ne ↪ Fin me),
      (∀ e, fv (X.src e) = G.src (fe e) ∧ fv (X.dst e) = G.dst (fe e)) →
      order nv ne ≤ order mv me

theorem prove_claim_30 : claim_30 := @Friedman0405020FiniteTypesReadback.proveLemma48

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_31 : Prop :=
  ∀ (nv ne : ℕ) (G : Graph nv (ne+1)) (e : Fin (ne+1)) (side : Fin nv → Bool),
    pruned G → componentCondition (delete G e) side → ∀ b, 0 ≤ componentOrder (delete G e) side b

theorem refute_claim_31 : ¬ claim_31 := @Friedman0405020GraphReadback.refutePrintedLemma49

open Friedman0405020GraphReadback in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_32 : Prop :=
  ∀ (nv ne mv me : ℕ) (X : Graph nv ne) (Y : Graph mv me)
    (fv₁ fv₂ : Fin nv ↪ Fin mv) (fe₁ fe₂ : Fin ne ↪ Fin me),
    realized X → connected X → connected Y → includes X Y fv₁ fe₁ → includes X Y fv₂ fe₂ →
      (∀ v, (∃ x, fv₁ x = v) ∨ (∃ x, fv₂ x = v)) →
      (∀ e, (∃ x, fe₁ x = e) ∨ (∃ x, fe₂ x = e)) → proper fv₁ fe₁ → order nv ne < order mv me

theorem refute_claim_32 : ¬ claim_32 := @Friedman0405020GraphReadback.refutePrintedLemma411

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_33 : Prop :=
  ∀ (L : Type) (op : L → L) (d : ℕ) (D : Set ℕ) (μ : ∀ n : ℕ, Measure (LabeledSample L n)),
    Function.Involutive op →
    (∀ n ∈ D, IsProbabilityMeasure (μ n) ∧
      μ n {H | regular H.2.toPairedGraph d ∧ respectsOpposite op H.2} = 1) →
    (∀ n ∈ D, ∀ π : Equiv.Perm (Fin n), Measure.map (relabelSample π) (μ n) = μ n) →
    (∀ v e : ℕ, ∀ T : GeneralTaggedGraph L (Fin v) (Fin e), realizableInLaw T D μ →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ∈ D, 0 < n → N ≤ n →
        |generalExpectedCount T (μ n) - 1/(n : ℝ)^T.toPairedGraph.order| ≤
          C/(n : ℝ)^(T.toPairedGraph.order+1)) →
    ∀ v e : ℕ, ∀ T : GeneralTaggedGraph L (Fin v) (Fin e), realizableInLaw T D μ →
      0 ≤ T.toPairedGraph.order → ∀ P (hp : validPruningState T.toPairedGraph P),
        fullyPruned T.toPairedGraph P →
        let H := generalPrunedGraph T P hp
        let r := T.toPairedGraph.order
        let c : ℝ := Nat.card (GeneralInclusion H H)
        ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ∈ D, 0 < n → N ≤ n →
          (|generalExpectedCount T (μ n) - 1/(n : ℝ)^r| ≤ C/(n : ℝ)^(r+1)) ∧
          (1/(c*(n : ℝ)^r)-1/(2*c^2*(n : ℝ)^(2*r))-B/(n : ℝ)^(r+1) ≤ generalProbabilityContains T (μ n))

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_34 : Prop :=
  (∀ s : ℕ, 2 ≤ s → lowerSpectralAsymptotic .cyclicPermutations (2*s)
    (if s=2 then 2 else ⌊matchingExponent (2*s)⌋) (1/2)) ∧
  (∀ d : ℕ, 3 ≤ d → lowerSpectralAsymptotic .matchings d ⌊matchingExponent d⌋ (1/2)) ∧
  (∀ d : ℕ, 3 ≤ d → lowerSpectralAsymptotic .nearMatchings d ⌊permutationExponent d⌋ 1)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_35 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k → ∀ (w : Word s k) (t : Itinerary n k),
    walkFeasible w t → walkProbability w t = ∏ j : Fin s,
      ((n-prescribed w t j).factorial : ℝ)/(n.factorial : ℝ)

theorem prove_claim_35 : claim_35 := @Friedman0405020LateReadback.proveEquation16

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_36 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ P : ℕ → MvPolynomial (ExpansionVariable s) ℝ,
    (∀ i, (P i).totalDegree ≤ 2*i) ∧
    ∀ k : ℕ, 0 < k → ∀ (w : Word s k) (t : Itinerary (k+1) k), walkFeasible w t →
      (∀ i : ℕ, evaluateExpansion (P i) w t = coefficient w t i) ∧
      ∃ N : ℕ, ∀ n : ℕ, ∀ hn : k+1 ≤ n, N ≤ n →
        HasSum (fun i : ℕ => evaluateExpansion (P i) w t/(n : ℝ)^i)
          (symmetrized w (Fin.castLE hn ∘ t)*(n : ℝ)^(order w t))

theorem prove_claim_36 : claim_36 := @Friedman0405020LateReadback.proveEquation17

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_37 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k →
    ∀ (w : Word s k) (t : Itinerary n k), 0 < walkProbability w t → ∀ q : ℕ, ∃ error : ℝ,
      symmetrized w t = (n : ℝ) ^ (-order w t) *
        ((∑ i ∈ Finset.range (q+1), coefficient w t i / (n : ℝ) ^ i) +
          error / (n : ℝ) ^ (q+1)) ∧
      |error| ≤ Real.exp (((q+1 : ℕ) : ℝ) * (k : ℝ) / ((n : ℝ) - k)) * (k : ℝ) ^ (2*q+2)

theorem refute_claim_37 : ¬ claim_37 := @Friedman0405020WalkReadback.refutePrintedTheorem55

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_38 : Prop :=
  ∀ s r : ℕ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → 0 < k → ∀ w : Word s k,
    highOrderSum (n := n) w r ≤ orderTailBound n k r ∧
    (k ≤ n / 2 → orderTailBound n k r ≤ C * (k : ℝ) ^ (2*r+2) * (n : ℝ) ^ (-(r : ℤ)))

theorem refute_claim_38 : ¬ claim_38 := @Friedman0405020WalkReadback.refutePrintedLemma57

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_39 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r s k : ℕ, 0 < s → 0 < k →
    ∀ w : Word s k, Friedman0405020WalkReadback.irreducible w →
      countSmallClass w r ≤ classPolynomialBound k r ∧
      (classPolynomialBound k r : ℝ) ≤ C*(k : ℝ)^(2*r) ∧
      (2 ≤ k → (classPolynomialBound k r : ℝ) ≤ (4/3 : ℝ)*(k : ℝ)^(2*r))

theorem prove_claim_39 : claim_39 := @Friedman0405020LateReadback.provePrintedLemma58Uniform

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_40 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ W : Collection s, isSSIIC W →
    ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 →
      |loopSum (fun x => x ∈ W n k) - (∑ i : Fin r, walkCollectionCoefficient W i.val k/(n : ℝ)^i.val)| ≤
        C*(k : ℝ)^(4*r)*((2*s : ℝ)-1)^k/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_41 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ i : ℕ, dTreelike (2*s) (walkCollectionCoefficient (s := s) stslCollection i)

theorem prove_claim_41 : claim_41 := @Friedman0405020LateReadback.proveCorollary511

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_42 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ (P : MvPolynomial (ExpansionVariable s) ℝ) (a b : Letter s),
    ∃ Q₁ Q₂ Q₃ : ℝ[X], Q₁.natDegree ≤ P.totalDegree ∧ Q₂.natDegree ≤ P.totalDegree ∧
      Q₃.natDegree ≤ P.totalDegree ∧ ∀ k : ℕ, 0 < k →
        letterWeightSum P a b k = ((2*s : ℝ)-1)^k*Q₁.eval (k : ℝ)+
          (-1 : ℝ)^k*Q₂.eval (k : ℝ)+Q₃.eval (k : ℝ)

theorem prove_claim_42 : claim_42 := @Friedman0405020LateReadback.proveLemma510

open Friedman0405020WalkReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_43 : Prop :=
  ∀ s n k : ℕ, 0 < s → 0 < n → 0 < k →
    loopSum (printedSimpleLoop (s := s) (n := n) (k := k)) =
      ∑ l ∈ k.divisors, loopSum (closedSTSL (s := s) (n := n) (k := l))

theorem refute_claim_43 : ¬ claim_43 := @Friedman0405020WalkReadback.refutePrintedEquation22

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_44 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ i : ℕ, ∃ Q : ℝ[X],
    dTreePrincipal (2*s) (walkCollectionCoefficient (s := s) slCollection i) Q ∧
    dTreePrincipal (2*s) (walkCollectionCoefficient (s := s) stslCollection i) Q

theorem refute_claim_44 : ¬ claim_44 := @Friedman0405020LateReadback.refutePrintedTheorem512

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_45 : Prop :=
  ∀ s nv ne n : ℕ, 0 < s → nv ≤ n → ∀ F : Form s nv ne, F.isForm →
    formExpected F n = (n.descFactorial nv : ℝ)*
      ∏ j, ((n-formMultiplicity F j).factorial : ℝ)/(n.factorial : ℝ)

theorem prove_claim_45 : claim_45 := @Friedman0405020LateReadback.proveEquation23

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020PolynomialReadback (ramanujanOrder) in
noncomputable def claim_46 : Prop :=
  by
  classical
  exact ∀ s : ℕ, 0 < s → ∀ W : Collection s, feasibleCollection W → symmetricCollection W →
    invariantCollection W → ∀ n k : ℕ, 0 < n → 0 < k →
      loopSum (fun x => x ∈ W n k) = ∑' F : Σ nv : ℕ, Σ ne : ℕ, Form s nv ne,
        if F.2.2.isForm then (F.2.2.classCount W k : ℝ)*formExpected F.2.2 n else 0

theorem prove_claim_46 : claim_46 := @Friedman0405020LateReadback.proveEquation24

open Friedman0405020WalkReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_47 : Prop :=
  ∀ s nv ne k : ℕ, 0 < s → 0 < k → ∀ (F : Form s nv ne), F.isForm →
    ∀ W : Collection s, feasibleCollection W → symmetricCollection W → invariantCollection W →
      F.classCount W k = (F.legalWalks k).card

theorem refute_claim_47 : ¬ claim_47 := @Friedman0405020WalkReadback.refutePrintedProposition515

open Friedman0405020FiniteTypesReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace in
noncomputable def claim_48 : Prop :=
  (∀ r : ℝ, 0 < r →
    Set.Finite {T : NumberedType | isType T.2.2 ∧ (order T.1 T.2.1 : ℝ) ≤ r}) ∧
  (∀ (nv ne : ℕ) (T : Endpoints nv ne), isType T →
    ∀ (α : Type) [Fintype α] (B : ℝ), 0 < B →
      Set.Finite {N : NewTypeData α ne | admissibleData B N})

theorem prove_claim_48 : claim_48 := @Friedman0405020FiniteTypesReadback.proveTheorem520

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def claim_49 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b →
    ∀ T : Endpoints nv b, isType T → ∀ ℓ : Lettering s b,
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∃ S₀ : ℕ, countEstimate T ℓ t S₀ C ε

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_50 : Prop :=
  ∀ (V E W F : Type) [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (e : E),
    let u := G.source e
    let v := G.target e
    u ≠ v → G.foldDeletion H u v e → G.irredRadius ≤ H.irredRadius

theorem prove_claim_50 : claim_50 := @Friedman0405020LateReadback.proveLemma67

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_51 : Prop :=
  ∀ (V E W F : Type) [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (u v w : V) (e f drop : E),
    u ≠ v → u ≠ w → v ≠ w → ¬ G.adjacent u v →
    G.source e = w → G.target e = u → G.source f = w → G.target f = v →
    (drop = e ∨ drop = G.opposite e ∨ drop = f ∨ drop = G.opposite f) →
    G.foldDeletion H u v drop → G.irredRadius ≤ H.irredRadius

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_52 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    IsLeast (supercriticalOrders .permutations d) (⌈(Real.sqrt ((d : ℝ)-1)+1)/2⌉ - 1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_53 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    IsLeast (supercriticalOrders .cyclicPermutations d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)

open Friedman0405020TangleReadback in
noncomputable def claim_54 : Prop :=
  realizable .cyclicPermutations 4 degreeFourExample ∧
    degreeFourExample.irredRadius = Real.sqrt 3

theorem prove_claim_54 : claim_54 := @Friedman0405020TangleReadback.proveDegreeFourExample

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_55 : Prop :=
  degree6Graph.irredRadius = (5 + Real.sqrt 57)/2

theorem refute_claim_55 : ¬ claim_55 := @Friedman0405020TangleReadback.refutePrintedDegree6Identification

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_56 : Prop :=
  ∀ d : ℕ, 3 ≤ d → IsLeast (supercriticalOrders .matchings d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_57 : Prop :=
  ∀ d : ℕ, 3 ≤ d → IsLeast (supercriticalOrders .nearMatchings d) (⌈Real.sqrt ((d : ℝ)-1)⌉ - 1)

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_58 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f : ℕ → ℝ) (P Q : ℝ[X]), 0 < α → α < (d : ℝ)-1 →
    ramanujanPrincipalWitness d α f P → ramanujanPrincipalWitness d α f Q →
    ∀ k : ℕ, 0 < k →
      ((d : ℝ)-1)^k * P.eval (k : ℝ) = ((d : ℝ)-1)^k * Q.eval (k : ℝ) ∧
      f k - ((d : ℝ)-1)^k * P.eval (k : ℝ) = f k - ((d : ℝ)-1)^k * Q.eval (k : ℝ)

theorem prove_claim_58 : claim_58 := @Friedman0405020PolynomialReadback.proveDefinition71Uniqueness

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_59 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f g : ℕ → ℝ),
    ramanujanOrder d α f → ramanujanOrder d α g →
    ramanujanOrder d α (fun k => f k + g k)

theorem prove_claim_59 : claim_59 := @Friedman0405020PolynomialReadback.proveRamanujanAddition

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def claim_60 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (f g : ℕ → ℝ), α < (d : ℝ) - 1 →
    ramanujanOrder d α f → ramanujanOrder d α g → ramanujanOrder d α (convolution f g)

theorem prove_claim_60 : claim_60 := @Friedman0405020PolynomialReadback.proveTheorem72

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_61 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → 0 < r → ∃ S₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (S : ℕ) (Θ : TangleSet s), 0 < S → S₀ ≤ S →
    (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) → allIncludedBelow Θ r →
    ∃ f : Fin r → ℕ → ℝ,
      (∀ i, Friedman0405020PolynomialReadback.ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1)) (f i)) ∧
      ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 → ∃ error : ℝ,
        expSelectiveTrace s n k S Θ =
          (∑ i : Fin r, f i k / (n : ℝ)^i.val) + error/(n : ℝ)^r ∧
        |error| ≤ C*(k : ℝ)^(4*r)*((2*s : ℕ)-1)^k

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def claim_62 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b → ∀ (T : Endpoints nv b), isType T →
    ∃ B₀ : ℕ, ∀ (ℓ : Lettering s b) (e : Fin s → ℕ) (S : ℕ) (Θ : TangleSet s),
      0 < S → countRange T ℓ t S → (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) →
      allSupercriticalInType T Θ →
      ∀ (B : ℕ) (fixed : Fin b → List (Sig s)), B₀ ≤ B → S < B → validFixed B t ℓ fixed →
      ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1)) (weightedTypeSum T ℓ B t fixed S Θ (wordWeights ℓ e))

open Friedman0405020TangleReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
open Friedman0405020FiniteTypesReadback (Endpoints isType) in
open Friedman0405020PolynomialReadback (Tuple below beyond tupleSum betaCondition ramanujanOrder) in
open Friedman0405020WalkReadback (Form FormWalk) in
noncomputable def claim_63 : Prop :=
  ∀ s nv b t : ℕ, 2 ≤ s → t ≤ b → ∀ T : Endpoints nv b, isType T →
    ∃ B₀ : ℕ, ∀ (ℓ : Lettering s b) (S : ℕ) (Θ : TangleSet s),
      0 < S → countRange T ℓ t S → (∀ v e ψ, ψ ∈ Θ v e → ψ.isPermutationTangle) →
      allSupercriticalInType T Θ →
      ∀ (B : ℕ) (fixed : Fin b → List (Sig s)), B₀ ≤ B → S < B → validFixed B t ℓ fixed →
      ∀ (P : Fin b → Fin 3) (power : Tuple b),
        ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1))
          (weightedTypeSum T ℓ B t fixed S Θ (specificWeight s P power)) ∧
        (∀ u : ℕ, below b u = below b t ∩ partitionPart P 0 →
          ∀ β : Tuple b → ℝ, betaCondition u β →
            ramanujanOrder (2*s) (Real.sqrt ((2*s : ℕ)-1))
              (weightedTypeSum T ℓ B t fixed S Θ (generalWeight s u P power β)))

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_64 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ nv b t u : ℕ, u ≤ t → t ≤ b →
    ∀ T : Friedman0405020FiniteTypesReadback.Endpoints nv b,
      Friedman0405020FiniteTypesReadback.isType T →
    ∀ (ℓ : Tuple b) (β : Tuple b → ℝ), betaCondition u β →
      ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, 0 < B → ∀ fixed m : Tuple b,
        fixedLengthsValid t B fixed → (∀ j, 0 < m j) →
      let M₁ := (tupleSum (below b t) m : ℝ)
      let M₂ := (tupleSum (beyond b t) m : ℝ)
      let f := vectorFunction d t u B ℓ fixed m β
      ∃ P : ℝ[X], principalWitness d (Real.sqrt ((d : ℝ)-1)) P f ∧
        coefficientNorm P ≤ c * ((d : ℝ)-1) ^ ((-(B : ℝ)*M₁ - M₂ + c)/2) ∧
        ∀ k : ℕ, 0 < k →
          |f k - ((d : ℝ)-1)^k * P.eval (k : ℝ)| ≤ c * (k : ℝ)^c *
            ((d : ℝ)-1) ^ (((k : ℝ) - (B : ℝ)*M₁ - M₂ + (B : ℝ)*c)/2)

theorem refute_claim_64 : ¬ claim_64 := @Friedman0405020PolynomialReadback.refutePrintedTheorem85

open Friedman0405020PolynomialReadback Polynomial Filter in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_65 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ nv b t : ℕ, t ≤ b →
    ∀ T : Friedman0405020FiniteTypesReadback.Endpoints nv b,
      Friedman0405020FiniteTypesReadback.isType T →
    ∀ B : ℕ, 0 < B → ∀ fixed : Tuple b, fixedLengthsValid t B fixed →
    ∃ c : ℝ, 0 < c ∧ ∀ split u : ℕ, split ≤ u → u ≤ t →
      ∀ β : Tuple b → ℝ, betaCondition u β →
      ∀ m : Tuple b, (∀ j, 0 < m j) →
      (∀ j ∈ below b split, m j = 1) →
      (∀ j, split ≤ j.val → j.val < u → 2 ≤ m j) → ∀ r : ℕ,
      let M₁ := (tupleSum (below b t) m : ℝ)
      let M₂ := (tupleSum (beyond b t) m : ℝ)
      |remainderFunction d split t u B fixed m β r| ≤ c * (r : ℝ)^c *
        ((d : ℝ)-1)^(((r : ℝ)-(B : ℝ)*M₁-M₂+(B : ℝ)*c)/2)

theorem refute_claim_65 : ¬ claim_65 := @Friedman0405020PolynomialReadback.refuteUniformReadingLemma86

open Friedman0405020PolynomialReadback in
noncomputable def claim_66 : Prop :=
  ∀ (s : ℕ) (hs : 0 < s) (ℓ : Fin s → ℕ),
    ∃ Q : Polynomial ℝ, ∀ k : ℕ, s ≤ k → compositionWeight ℓ k = Q.eval (k : ℝ)

theorem prove_claim_66 : claim_66 := @Friedman0405020PolynomialReadback.provePositiveLemma87

open Friedman0405020PolynomialReadback Polynomial in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial in
noncomputable def claim_67 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ C₂ C₂tail : ℝ, 0 < C₂ ∧ 0 < C₂tail ∧
    ∀ (C₁ ρ : ℝ) (g : ℕ → ℝ) (Q : ℝ[X]), ρ < 1 →
      (∀ r : ℕ, |g r| ≤ C₁ * (r : ℝ) ^ D * ρ ^ r) → Q.degree ≤ D →
    (∃ H : ℝ[X], coefficientLimit (translatePart Q g 0) H ∧ H.degree = Q.degree ∧
      coefficientNorm H ≤ C₁ * C₂ * (1-ρ) ^ (-(2*D : ℤ)) * coefficientNorm Q) ∧
    (∀ u : ℕ, 0 < u → ∃ H : ℝ[X], coefficientLimit (translatePart Q g u) H ∧ H.degree = Q.degree ∧
      coefficientNorm H ≤ C₁ * C₂tail * (u : ℝ) ^ (2*D) *
        (1-ρ) ^ (-(2*D : ℤ)) * ρ ^ u * coefficientNorm Q)

theorem refute_claim_67 : ¬ claim_67 := @Friedman0405020PolynomialReadback.refutePrintedLemma88

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_68 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ r : ℤ, hasFiniteRepresentatives (minSupercritical (s := s) r)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_69 : Prop :=
  selectedExpansion true

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_70 : Prop :=
  selectedExpansion false

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_71 : Prop :=
  ∀ (s n k S : ℕ) (Θ Θ' : TangleSet s),
    expectedByTangles true s n k S Θ Θ' =
      ∑ x : WalkPair s n k, expectedSingleWitness S Θ Θ' x.1 x.2

theorem prove_claim_71 : claim_71 := @Friedman0405020LateReadback.proveEquation37

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020WalkReadback Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_72 : Prop :=
  ∀ (s n k S : ℕ) (Θ Θ' : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ),
    2 ≤ s → 0 < n → 0 < k → validTheta Θ → derivedRepresentatives Θ R → mobiusEquation R μ →
    (∑ x : WalkPair s n k, expectedSingleWitness S Θ Θ' x.1 x.2) =
      truncatedWalkTangleSum s n k S 0 Θ' R μ false

theorem prove_claim_72 : claim_72 := @Friedman0405020LateReadback.proveEquation38

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_73 : Prop :=
  ∀ (s : ℕ) (Θ Θ' : TangleSet s) (R : Set (Tangle s)) (μ : Tangle s → ℝ),
    2 ≤ s → validTheta Θ → derivedRepresentatives Θ R → mobiusEquation R μ →
    ∀ r : ℕ, 0 < r → Set.Finite {H ∈ R | tangleOrder H < (r : ℤ)} ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n k S : ℕ, 0 < n → 0 < k → k ≤ n/2 →
        |truncatedWalkTangleSum s n k S r Θ' R μ false -
         truncatedWalkTangleSum s n k S r Θ' R μ true| ≤
          C*((2*s : ℕ)-1)^k/(n : ℝ)^r*(k : ℝ)^(2*r)

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_74 : Prop :=
  ∀ (s : ℕ) (Θ : TangleSet s) (R : Set (Tangle s)), 2 ≤ s → validTheta Θ →
    derivedRepresentatives Θ R → ∃ μ : Tangle s → ℝ, mobiusEquation R μ

theorem prove_claim_74 : claim_74 := @Friedman0405020LateReadback.proveProposition95

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_75 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d → ∀ k : ℕ, 0 < k →
    (strongTrace G k : ℂ) = nonbacktrackingSpectrumPower G k + (if k=1 then (halfLoops G : ℂ) else 0)

theorem prove_claim_75 : claim_75 := @Friedman0405020LateReadback.proveEquation43

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_76 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d → ∀ k : ℕ, 0 < k →
    (halfLoops G = 0 → (strongTrace G k : ℂ) = ∑ i : Fin n, tildeQ d k (sortedSpectrum G i)) ∧
    (noWholeLoops G → (strongTrace G k : ℂ) = ∑ i : Fin n, hatQ d k (sortedSpectrum G i))

theorem prove_claim_76 : claim_76 := @Friedman0405020LateReadback.proveTheorem103

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_77 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), regular G d →
    (∀ k : ℕ, 2 ≤ k → (irreducibleTrace G k : ℝ) = (strongTrace G k : ℝ) +
      ((d : ℝ)-2) * (∑ i ∈ Finset.Icc 1 ((k-1)/2),
        ((d : ℝ)-1)^(i-1)*(strongTrace G (k-2*i) : ℝ)) +
      (if Even k then 0 else ((d : ℝ)-1)^((k-3)/2)*(halfLoops G : ℝ))) ∧
    (∀ k : ℕ, 4 ≤ k ∨ (k = 3 ∧ halfLoops G = 0) →
      (irreducibleTrace G k : ℝ)-((d : ℝ)-1)*(irreducibleTrace G (k-2) : ℝ) =
        (strongTrace G k : ℝ)-(strongTrace G (k-2) : ℝ))

theorem prove_claim_77 : claim_77 := @Friedman0405020LateReadback.proveLemma104

open Friedman0405020LateReadback Polynomial Filter Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology in
noncomputable def claim_78 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 2 < d → 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (n m : ℕ) (G : PairedGraph (Fin n) (Fin m)), 0 < n → regular G d →
      (∀ i : Fin n, 0 < i.val → |sortedSpectrum G i| ≤ (d : ℝ)-ε) →
      isNonbacktrackingEigenvalue G ((d : ℂ)-1) ∧
      (∀ μ, isNonbacktrackingEigenvalue G μ → ‖μ‖ ≤ (d : ℝ)-η)

theorem prove_claim_78 : claim_78 := @Friedman0405020LateReadback.proveTheorem105

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_79 : Prop :=
  ∀ (r : ℕ) (rBound : ℤ) (d degreeBound : ℕ), 2 < d →
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ (p : Fin (r+1) → ℝ[X]) (D : ℕ) (c : ℝ) (L : SidesteppingLaw D),
        (∀ j, (p j).natDegree ≤ degreeBound) → satisfiesSidesteppingBounds L d →
        sidesteppingInput L d rBound c p → ∃ n₀ : ℕ, ∀ n k : ℕ,
          0 < n → n₀ ≤ n → 0 < k → (k : ℝ) ≤ (n : ℝ)^γ →
          ‖sidesteppingMoment L n k true‖ ≤ K *
            ((D : ℝ)*(n : ℝ)^(1-(r : ℝ)/3) + (k : ℝ)^c*((d : ℝ)-1)^(-(k : ℝ)/2))

theorem refute_claim_79 : ¬ claim_79 := @Friedman0405020LateReadback.refutePrintedLemma111UniformConstant

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_80 : Prop :=
  ∀ (s : ℕ) (g : ℝ[X]) (a b : ℤ),
    1 < s → (g = 0 ∨ g.natDegree < s) → a ≤ b →
    (∀ j : ℤ, a ≤ j → j ≤ b → |g.eval (j : ℝ)| ≤ 1) →
    ∀ i : ℤ, (a : ℝ)-((b : ℝ)-a)/((s : ℝ)-1) ≤ (i : ℝ) → i ≤ a →
      |g.eval (i : ℝ)| ≤ (2 : ℝ)^s-1

theorem prove_claim_80 : claim_80 := by
  intro s g a b _
  exact Friedman0405020LateReadback.provePrintedSublemma112 s g a b

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_81 : Prop :=
  ∀ (d n m : ℕ) (G : PairedGraph (Fin n) (Fin m)) (γ : ℝ),
    regular G d → spreader G γ → spreaderEigenBound G d γ

theorem refute_claim_81 : ¬ claim_81 := @Friedman0405020LateReadback.refuteLiteralTheorem122

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_82 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ s : ℕ, 2 ≤ s →
    ∀ τ : ℤ, IsLeast (supercriticalOrders .permutations (2*s)) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      permutationSpreaderFailure false s n γ ≤ C*(n : ℝ)^(-τ)

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_83 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (n m : ℕ) (μ : ℝ),
    N ≤ n → 0 ≤ μ → μ ≤ 1 → μ*(n : ℝ) = (m : ℝ) →
    |Real.log (m.factorial : ℝ)/(n : ℝ) -
      (μ*Real.log ((n : ℝ)/Real.exp 1)+μ*Real.log μ)| ≤ C*Real.log n/(n : ℝ)

theorem prove_claim_83 : claim_83 := @Friedman0405020LateReadback.proveEquation61

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_84 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → |x-y| ≤ ε →
    |Real.negMulLog x-Real.negMulLog y| ≤ Real.negMulLog |x-y|

theorem prove_claim_84 : claim_84 := @Friedman0405020LateReadback.proveEquation62

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_85 : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    |Real.negMulLog x-Real.negMulLog y| ≤
      max (Real.negMulLog |x-y|) (Real.negMulLog (1-|x-y|))

theorem prove_claim_85 : claim_85 := @Friedman0405020LateReadback.proveGlobalEntropyModulus

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_86 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1/2 →
    -C*(γ*α)*Real.log (γ*α) ≤ -α*Real.log α

theorem prove_claim_86 : claim_86 := @Friedman0405020LateReadback.proveEquation64

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal fwdDiff in
noncomputable def claim_87 : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∀ s : ℕ, 2 ≤ s →
    ∀ τ : ℤ, IsLeast (supercriticalOrders .cyclicPermutations (2*s)) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      permutationSpreaderFailure true s n γ ≤ C*(n : ℝ)^(-τ)) ∧
  (∀ (ε : ℝ), 0 < ε → ∀ d : ℕ, 3 ≤ d → ∀ near : Bool,
    ∀ τ : ℤ, IsLeast (supercriticalOrders (if near then .nearMatchings else .matchings) d) τ →
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      (if near then Odd n else Even n) → matchingSpreaderFailure near d n γ ≤ C*(n : ℝ)^(-τ))

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_88 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (P : MvPolynomial (ExpansionVariable d) ℝ) (a b : Fin d),
    ∃ Q₁ Q₂ : ℝ[X], ∀ k : ℕ, 0 < k →
      matchingWordSum P a b k = ((d : ℝ)-1)^k*Q₁.eval (k : ℝ)+(-1 : ℝ)^k*Q₂.eval (k : ℝ)

theorem prove_claim_88 : claim_88 := @Friedman0405020LateReadback.proveEquation68

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_89 : Prop :=
  ∀ s n v e : ℕ, 2 ≤ s → 0 < n → v ≤ n → ∀ F : Form s v e, F.isForm →
    (∀ j, formMultiplicity F j < n) →
    (∃ p : Fin s → Equiv.Perm (Fin n), (∀ j, isFullCycle (p j)) ∧ (Form.tagged F).includes (taggedPermutationGraph p)) →
    cycleFormExpected F n = (n.descFactorial v : ℝ) *
      ∏ j, ((n-formMultiplicity F j-1).factorial : ℝ)/((n-1).factorial : ℝ)

theorem prove_claim_89 : claim_89 := @Friedman0405020LateReadback.proveEquation69

open Friedman0405020LateReadback in
noncomputable def claim_90 : Prop :=
  ∀ (d : ℕ), 0 < d →
    (matchingWordMatrix d).charpoly = (Polynomial.X - Polynomial.C ((d : ℝ)-1)) *
      (Polynomial.X+1)^(d-1)

theorem prove_claim_90 : claim_90 := @Friedman0405020LateReadback.matchingWordCharacteristicPolynomial

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_91 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∃ r' : ℕ, ∀ s : ℕ, 2 ≤ s →
    ∀ q : ℤ, ∃ P : Fin r → MvPolynomial (Fin s) ℝ,
      (∀ i : Fin r, (i.val : ℤ) < q → P i=0) ∧
      ∀ n k v e : ℕ, 0 < n → 0 < k → v ≤ n → e ≤ k → (k : ℝ) ≤ (n : ℝ)/c₁ →
        ∀ F : Form s v e, F.isForm → (Form.tagged F).toPairedGraph.order = q →
        0 < cycleFormExpected F n →
        |cycleFormExpected F n - (∑ i : Fin r, (MvPolynomial.eval (fun j => (formMultiplicity F j : ℝ))
          (P i))/(n : ℝ)^i.val)| ≤ C*(k : ℝ)^r'/(n : ℝ)^r

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_92 : Prop :=
  section14MatchingExpansion false

open Friedman0405020LateReadback Polynomial Filter Set MeasureTheory Matrix Friedman0405020TangleReadback Friedman0405020WalkReadback in
open scoped BigOperators Matrix RealInnerProductSpace Polynomial Topology ENNReal in
noncomputable def claim_93 : Prop :=
  section14MatchingExpansion true

end Audit.A9224
