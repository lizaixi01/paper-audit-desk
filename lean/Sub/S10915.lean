import Mathlib
import Audit.A3636

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10915

open Audit.A3636


open Polynomial

-- Determinants of polynomial evaluations can be computed on the multiset
-- of roots without requiring a basis of eigenvectors.
theorem detPolynomialS {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℂ[X]) :
    (aeval A p).det = (A.charpoly.roots.map fun z => p.eval z).prod := by
  let m := A.charpoly.roots
  have hc : m.card = Fintype.card I :=
    (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm.trans A.charpoly_natDegree_eq_dim
  let good := fun f : ℂ[X] => (aeval A f).det = (m.map fun z => f.eval z).prod
  have constant (x : ℂ) : good (C x) := by
    unfold good
    simp only [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.det_smul,Matrix.det_one,mul_one,eval_C]
    rw [show (fun _ : ℂ => x) = Function.const ℂ x from rfl,
      Multiset.map_const,Multiset.prod_replicate,hc]
  have mul (f g : ℂ[X]) (hf : good f) (hg : good g) : good (f*g) := by
    unfold good at *
    simp only [map_mul,Matrix.det_mul,hf,hg,eval_mul,Multiset.prod_map_mul]
  have factor (x : ℂ) : good (C x-X) := by
    unfold good
    rw [map_sub,aeval_X,aeval_C]
    change (Matrix.scalar I x - A).det = _
    rw [← Matrix.eval_charpoly]
    have s := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
    change A.charpoly = (m.map fun z => X-C z).prod at s
    rw [s,eval_multiset_prod,Multiset.map_map]
    simp only [Function.comp_def,eval_sub,eval_X,eval_C]
  have factors (r : Multiset ℂ) : good ((r.map fun z => X-C z).prod) := by
    induction r using Multiset.induction_on with
    | empty => simpa using constant 1
    | cons x r ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      refine mul _ _ ?_ ih
      have e : X-C x = C (-1)*(C x-X) := by rw [map_neg,map_one];ring
      rw [e]
      exact mul _ _ (constant _) (factor x)
  change good p
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact mul _ _ (constant _) (factors _)

theorem tracePowerS {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map fun z => z^k).sum := by
  let m := A.charpoly.roots.map fun z => z^k
  have h : (A^k).charpoly = (m.map fun z => X-C z).prod := by
    apply Polynomial.funext
    intro x
    have e := detPolynomialS A (C x-X^k)
    simp only [map_sub,map_pow,aeval_C,aeval_X,eval_sub,eval_C,eval_pow,eval_X] at e
    rw [Matrix.eval_charpoly,eval_multiset_prod]
    simp only [m,Multiset.map_map,Function.comp_def,eval_sub,eval_X,eval_C]
    exact e
  rw [Matrix.trace_eq_sum_roots_charpoly,h,roots_multiset_prod_X_sub_C]

-- Lagrange interpolation recovers each multiplicity, including that of zero.
theorem momentExtS {m t : Multiset ℂ}
    (eq : ∀ k : ℕ, (m.map fun z => z^k).sum = (t.map fun z => z^k).sum) : m = t := by
  classical
  have poly (p : ℂ[X]) :
      (m.map fun z => p.eval z).sum = (t.map fun z => p.eval z).sum := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [eval_add,Multiset.sum_map_add,hf,hg]
    | monomial n a =>
      simp only [eval_monomial,Multiset.sum_map_mul_left,eq]
  apply Multiset.ext.mpr
  intro a
  let S := insert a (m.toFinset ∪ t.toFinset)
  let P := Lagrange.basis S id a
  have point (z : ℂ) (hz : z ∈ S) : P.eval z = if a = z then 1 else 0 := by
    by_cases e : a = z
    · subst z
      rw [ite_eq_left rfl]
      have inj : Set.InjOn (@id ℂ) (S : Set ℂ) := fun _ _ _ _ h => h
      exact Lagrange.eval_basis_self inj hz
    rw [ite_eq_right e]
    exact Lagrange.eval_basis_of_ne (v:=id) e hz
  have count (r : Multiset ℂ) (hr : ∀ z ∈ r, z ∈ S) :
      (r.map fun z => P.eval z).sum = (r.count a : ℂ) := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons z r ih =>
      have u := ih (fun y hy => hr y (Multiset.mem_cons_of_mem hy))
      rw [Multiset.map_cons,Multiset.sum_cons,point z (hr z (by simp)),u,
        Multiset.count_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,add_comm]
  have em : ∀ z ∈ m, z ∈ S := fun z hz => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hz))
  have et : ∀ z ∈ t, z ∈ S := fun z hz => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz))
  have e := poly P
  rw [count m em,count t et] at e
  exact_mod_cast e

theorem traceRootsS {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (z : I → ℂ) :
    rdRoots A z ↔ ∀ k : ℕ, Matrix.trace (A^k) = ∑ i, (z i)^k := by
  let m := (Finset.univ : Finset I).val.map z
  have fact : rdRoots A z ↔ A.charpoly = (m.map fun x => X - C x).prod := by
    rw [rdRoots,Finset.prod_eq_multiset_prod]
    simp only [m,Multiset.map_map,Function.comp_def]
  have eq (k : ℕ) : (∑ i, (z i)^k) = (m.map fun x => x^k).sum := by
    rw [Finset.sum_eq_multiset_sum]
    simp only [m,Multiset.map_map,Function.comp_def]
  rw [fact]
  constructor
  · intro roots k
    rw [tracePowerS,roots,roots_multiset_prod_X_sub_C,eq]
  intro traces
  have e : A.charpoly.roots = m := by
    apply momentExtS
    intro k
    rw [←tracePowerS,traces,eq]
  have h := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [e] at h
  exact h




open Audit.A3636 Finset
open scoped Kronecker

-- [REPAIR] L202 and L211 invoke simultaneous diagonalization, which
-- need not hold for these arbitrary square matrices. Instead, insert
-- one extra monomial in each trace and induct on the power of the sum.
-- This proves the same spectrum statements, including multiplicities,
-- even when a factor has nontrivial Jordan blocks.
-- [REPAIR] L199,L205: finite index types relabel eigenvalues and also permit zero-dimensional matrices.
-- [REPAIR] L205: Nonempty I makes the positive number of factors ν in the paper explicit.
-- [REPAIR] L207: allow q=0 in addition to positive q, with empty sum the zero matrix.
theorem familyRootsK8 {J T : Type} [Fintype J] [DecidableEq J] [AddMonoid T]
    (P : T → Matrix J J ℂ) (f : T → J → ℂ)
    (e : P 0 = 1) (u : ∀ j, f 0 j = 1)
    (m : ∀ a b, P (a+b) = P a * P b)
    (s : ∀ a b j, f (a+b) j = f a j * f b j)
    (tr : ∀ a, Matrix.trace (P a) = ∑ j, f a j) :
    (∀ a, rdRoots (P a) (f a)) ∧
    ∀ (Q : Type) [Fintype Q] (t : Q → T),
      rdRoots (∑ q, P (t q)) (fun j => ∑ q, f (t q) j) := by
  have sums (Q : Type) [Fintype Q] (t : Q → T) :
      rdRoots (∑ q, P (t q)) (fun j => ∑ q, f (t q) j) := by
    apply (traceRootsS _ _).mpr
    intro k
    have ex (a : T) : Matrix.trace ((∑ q, P (t q))^k * P a) =
        ∑ j, (∑ q, f (t q) j)^k * f a j := by
      induction k generalizing a with
      | zero => simpa using tr a
      | succ k ih =>
        rw [pow_succ,mul_assoc,sum_mul,mul_sum,Matrix.trace_sum]
        simp_rw [← m,ih,s,← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [←sum_mul,←mul_sum,pow_succ]
    simpa only [e,u,mul_one] using ex 0
  refine ⟨fun a => ?_,sums⟩
  simpa using sums Unit (fun _ => a)

-- [REPAIR] The index in the range for μ_j at L199 is j.
theorem prove_claim_7 : Audit.A3636.claim_7 := by
  intro U W _ _ _ _ A B z w hA hB
  let P := fun p : ℕ × ℕ => (A ^ p.1) ⊗ₖ (B ^ p.2)
  let f := fun (p : ℕ × ℕ) (j : U × W) => z j.1 ^ p.1 * w j.2 ^ p.2
  have e : P 0 = 1 := by
    simp only [P,Prod.fst_zero,Prod.snd_zero,pow_zero]
    exact Matrix.one_kronecker_one
  have u (j : U × W) : f 0 j = 1 := by simp [f]
  have m (a b : ℕ × ℕ) : P (a + b) = P a * P b := by
    simp only [P,Prod.fst_add,Prod.snd_add,pow_add]
    exact Matrix.mul_kronecker_mul _ _ _ _
  have s (a b : ℕ × ℕ) (j : U × W) : f (a + b) j = f a j * f b j := by
    simp only [f,Prod.fst_add,Prod.snd_add,pow_add]
    ring
  have tr (a : ℕ × ℕ) : Matrix.trace (P a) = ∑ j, f a j := by
    unfold P f
    rw [Matrix.trace_kronecker,(traceRootsS _ _).mp hA,(traceRootsS _ _).mp hB,
      Fintype.sum_prod_type,sum_mul]
    simp only [mul_sum]
  obtain ⟨one,many⟩ := familyRootsK8 P f e u m s tr
  constructor
  · simpa [P,f] using one (1,1)
  simpa [P,f,Fintype.sum_bool] using many Bool (fun b => if b then (1,0) else (0,1))

theorem prove_claim_8 : Audit.A3636.claim_8 := by
  intro I _ _ _ X _ _ M z h
  let f := fun (a : I → ℕ) (j : ∀ i, X i) => ∏ i, z i (j i) ^ a i
  have e : rdMon M 0 = 1 := by
    change qvTP (fun i => M i ^ ((0 : I → ℕ) i)) = 1
    simp only [Pi.zero_apply,pow_zero]
    exact qvTPone X
  have u (j : ∀ i, X i) : f 0 j = 1 := by simp [f]
  have m (a b : I → ℕ) : rdMon M (a + b) = rdMon M a * rdMon M b := by
    change qvTP (fun i => M i ^ ((a + b) i)) =
      qvTP (fun i => M i ^ a i) * qvTP (fun i => M i ^ b i)
    rw [qvTPmul]
    simp only [Pi.add_apply,pow_add]
  have s (a b : I → ℕ) (j : ∀ i, X i) : f (a + b) j = f a j * f b j := by
    simp only [f,Pi.add_apply,pow_add,prod_mul_distrib]
  have tr (a : I → ℕ) : Matrix.trace (rdMon M a) = ∑ j, f a j := by
    calc
      _ = ∏ i, Matrix.trace (M i ^ a i) := by
        simp only [Matrix.trace,Matrix.diag_apply,rdMon,Matrix.of_apply]
        exact (Fintype.prod_sum (fun i j => (M i ^ a i) j j)).symm
      _ = ∏ i, ∑ j, z i j ^ a i :=
        prod_congr rfl fun i _ => (traceRootsS _ _).mp (h i) (a i)
      _ = ∑ j, f a j := Fintype.prod_sum (fun i j => z i j ^ a i)
  obtain ⟨one,many⟩ := familyRootsK8 (rdMon M) f e u m s tr
  exact ⟨one,fun q => many (Fin q)⟩

end Sub.S10915
