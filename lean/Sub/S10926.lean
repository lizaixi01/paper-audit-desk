import Mathlib
import Audit.A3636

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10926

open Audit.A3636

def chainIndexS {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  if hk : k < n then ⟨k,hk⟩ else ⟨0,hn⟩

theorem chainIndexValS {n : ℕ} (hn : 0 < n) (i : Fin n) : chainIndexS hn i.val = i := by
  simp [chainIndexS,i.isLt]

-- Along the spanning path take the product of edge signs from the first vertex.
theorem chainFactorS {n : ℕ} {A : SgM (Fin n)} (hn : 0 < n) (g : sgGraph A)
    (step : ∀ i j : Fin n, i.val+1 = j.val → A i j ≠ 0)
    (edges : ∀ i j : Fin n, A i j ≠ 0 →
      i.val+1 = j.val ∨ j.val+1 = i.val ∨
      ((i.val+1 = n ∧ j.val = 0) ∨ (j.val+1 = n ∧ i.val = 0)) ∧ sgProd A n (chainIndexS hn) = 1) :
    ∃ u : Fin n → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j := by
  let v := chainIndexS hn
  let u : Fin n → ℝ := fun i => sgProd A i.val v
  have unit (i : Fin n) : u i * u i = 1 := by
    unfold u sgProd
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k hk
    have lt := Finset.mem_range.mp hk
    have nxt : (v k).val + 1 = (v (k+1)).val := by
      simp [v,chainIndexS,show k < n by omega,show k+1 < n by omega]
    rcases (g.2.2 _ _).resolve_left (step _ _ nxt) with z|z <;> rw [z] <;> norm_num
  have next (i j : Fin n) (o : i.val+1 = j.val) : A i j = u i * u j := by
    have h : u j = u i * A i j := by
      unfold u sgProd v
      rw [←o,Finset.prod_range_succ,chainIndexValS,o,chainIndexValS]
    rw [h,←mul_assoc,unit,one_mul]
  have last (i j : Fin n) (h : i.val+1 = n ∧ j.val = 0)
      (p : sgProd A n v = 1) : A i j = u i * u j := by
    have eq : v (i.val+1) = j := by
      apply Fin.ext
      simp [v,chainIndexS,h.1,h.2]
    have m : u i * A i j = 1 := by
      have q : sgProd A (i.val+1) v = 1 := by rw [h.1,p]
      rw [sgProd,Finset.prod_range_succ,eq,show v i.val = i from chainIndexValS hn i] at q
      exact q
    have base : u j = 1 := by simp [u,sgProd,h.2]
    rw [base,←m,←mul_assoc,unit,one_mul]
  refine ⟨u,unit,?_⟩
  intro i j e
  rcases edges i j e with l|l|⟨l|l,p⟩
  · exact next i j l
  · rw [g.2.1,mul_comm]; exact next j i l
  · exact last i j l p
  · rw [g.2.1,mul_comm]; exact last j i l p

theorem pathFactorS {n r : ℕ} {A : SgM (Fin n)} (a : sgPath A r) :
    ∃ u : Fin n → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j := by
  obtain ⟨hn,_,g,_,e⟩ := a
  apply chainFactorS hn g
  · intro i j o z
    have := e i j
    norm_num [z,sgNext,o,show ¬ j.val+1 = i.val by omega] at this
  intro i j b
  by_cases l : i.val+1 = j.val
  · exact Or.inl l
  by_cases m : j.val+1 = i.val
  · exact Or.inr (Or.inl m)
  exact False.elim (b (abs_eq_zero.mp (by simp [e,sgNext,l,m])))

-- Orient a cycle forward. Each negative edge contributes to exactly one forward
-- count and one reverse count, so the factor 1/2 in sgNegEdges cancels.
open Audit.A3636 Finset
open scoped Matrix

theorem pathSum23 {n : ℕ} (i : Fin n) (w : ℝ → ℝ) :
    (∑ j, (sgNext i j + sgNext j i) * w j.val) =
      (if i.val+1 = n then 0 else w ((i.val:ℝ)+1)) +
      (if i.val = 0 then 0 else w ((i.val:ℝ)-1)) := by
  simp only [add_mul,sum_add_distrib]
  congr 1
  · by_cases h : i.val+1 = n
    · rw [ite_eq_left h]
      refine sum_eq_zero fun j _ => ?_
      rw [sgNext,ite_eq_right (by omega),zero_mul]
    let k : Fin n := ⟨i.val+1,by omega⟩
    have kv : k.val = i.val+1 := rfl
    rw [ite_eq_right h,sum_eq_single_of_mem k (mem_univ k)]
    · rw [sgNext,ite_eq_left kv.symm,one_mul,kv,Nat.cast_add,Nat.cast_one]
    intro j _ ne
    rw [sgNext,ite_eq_right (by omega),zero_mul]
  by_cases h : i.val = 0
  · rw [ite_eq_left h]
    refine sum_eq_zero fun j _ => ?_
    rw [sgNext,ite_eq_right (by omega),zero_mul]
  let k : Fin n := ⟨i.val-1,by omega⟩
  have kv : k.val+1 = i.val := by dsimp [k];omega
  have kr : (k.val:ℝ)+1 = i.val := by exact_mod_cast kv
  rw [ite_eq_right h,sum_eq_single_of_mem k (mem_univ k)]
  · rw [sgNext,ite_eq_left kv,one_mul,←kr,add_sub_cancel_right]
  intro j _ ne
  rw [sgNext,ite_eq_right (by omega),zero_mul]

theorem pathRoot23 {n r : ℕ} {A : SgM (Fin n)} (a : sgPath A r)
    (w : ℝ → ℝ) (d x : ℝ) (nz : w 0 ≠ 0)
    (recurr : ∀ t : ℝ, w (t-1)+w (t+1)=x*w t)
    (left : w (-1)=d*w 0) (right : w n=d*w ((n:ℝ)-1)) :
    (d=0 → A.charpoly.IsRoot x) ∧ (d=1 → (sgL A).charpoly.IsRoot (2-x)) := by
  obtain ⟨u,unit,edge⟩ := pathFactorS a
  let y := fun i : Fin n => u i * w i.val
  have nonzero : y ≠ 0 := by
    let z : Fin n := ⟨0,a.1⟩
    have uz : u z ≠ 0 := by
      intro eq
      simpa [eq] using unit z
    apply Function.ne_iff.mpr
    exact ⟨z,mul_ne_zero uz (by simpa [z] using nz)⟩
  have char (B : SgM (Fin n)) (t : ℝ) (act : ∀ i, (B *ᵥ y) i = t * y i) :
      B.charpoly.IsRoot t := by
    rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=y)
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    exact ⟨by funext i;rw [Matrix.toLin'_apply,Pi.smul_apply,smul_eq_mul,act],nonzero⟩
  -- Multiplying by vertex signs reduces the signed action to the two neighbours.
  have action (i : Fin n) : (A *ᵥ y) i = (x - d*(2-sgDeg A i))*y i := by
    have sum : (A *ᵥ y) i = u i * (∑ j, (sgNext i j + sgNext j i) * w j.val) := by
      rw [mul_sum,Matrix.mulVec,dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rw [←a.2.2.2.2]
      by_cases z : A i j = 0
      · simp [z]
      have ab : |A i j| = 1 := by
        rcases ((a.2.2.1).2.2 i j).resolve_left z with t|t <;> norm_num [t]
      rw [ab,one_mul,edge i j z]
      unfold y
      rw [mul_assoc,←mul_assoc (u j),unit,one_mul]
    -- Each missing neighbour has the prescribed boundary value d*w i.
    -- The two corrections also apply when n = 1.
    have l : (if i.val = 0 then 0 else w ((i.val:ℝ)-1)) =
        w ((i.val:ℝ)-1) - d*(if i.val = 0 then 1 else 0)*w i.val := by
      by_cases h : i.val = 0 <;> simp [h,left]
    have q : (if i.val+1 = n then 0 else w ((i.val:ℝ)+1)) =
        w ((i.val:ℝ)+1) - d*(if i.val+1 = n then 1 else 0)*w i.val := by
      by_cases h : i.val+1 = n
      · have hr : (i.val:ℝ)+1 = n := by exact_mod_cast h
        rw [ite_eq_left h,ite_eq_left h,hr,right,←hr,add_sub_cancel_right,mul_one,sub_self]
      simp [h]
    rw [sum,pathSum23,l,q,sgPdeg a]
    unfold y
    linarith only [congrArg (fun t => u i*t) (recurr i.val)]
  constructor
  · intro h
    apply char
    intro i
    rw [action,h,zero_mul,sub_zero]
  intro h
  apply char
  intro i
  rw [sgL,sgD,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,action,h]
  ring

open Audit.A3636 Finset

theorem angleRange23 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : (n:ℝ) ≤ d)
    (i : Fin n) : Real.pi * sgI i / d ∈ Set.Icc 0 Real.pi := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have dp := np.trans_le hd
  have bound : sgI i ≤ (n:ℝ) := by
    unfold sgI
    exact_mod_cast i.isLt
  refine ⟨by unfold sgI; positivity, (div_le_iff₀ dp).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (bound.trans hd) Real.pi_pos.le

theorem cosInj23 {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun i : Fin n => 2*sgPathCos i) ∧
    Function.Injective (fun i : Fin n => 2*(1+sgPC i)) := by
  have inj (d : ℝ) (hd : (n:ℝ) ≤ d) :
      Function.Injective (fun i : Fin n => Real.cos (Real.pi * sgI i / d)) := by
    intro i j e
    have dp : 0 < d := lt_of_lt_of_le (by exact_mod_cast hn : 0 < (n:ℝ)) hd
    have eq := Real.strictAntiOn_cos.injOn (angleRange23 hn d hd i) (angleRange23 hn d hd j) e
    rw [div_left_inj₀ dp.ne', mul_right_inj' Real.pi_pos.ne', sgI, sgI, add_left_inj] at eq
    exact Fin.ext (by exact_mod_cast eq)
  constructor
  · intro i j e
    exact inj ((n:ℝ)+1) (by linarith) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)
  intro i j e
  exact inj n le_rfl (add_left_cancel (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e))

theorem pathEnds23 {n r : ℕ} {A : SgM (Fin n)} (h : sgPath A r) :
    sgAvg A = 2-2/(n:ℝ) ∧ sgL A = (2:ℝ) • (1:SgM (Fin n)) - sgEnds n - A ∧
    ∀ i : Fin n, (sgLast i → 2*(1+sgPC i)=0) ∧ (¬sgLast i → 0<2*(1+sgPC i)) := by
  have hn := h.1
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · have right (i : Fin n) : i.val + 1 = n ↔ n - 1 = i.val := by omega
    have left (i : Fin n) : i.val = 0 ↔ 0 = i.val := eq_comm
    rw [sgAvg,Fintype.card_fin]
    simp only [sgPdeg h, left, right, sum_sub_distrib, sum_add_distrib, sgPosSum,
      ite_eq_left hn, ite_eq_left (show n-1<n by omega), sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  · have diag : sgD A = (2:ℝ) • (1:SgM (Fin n)) - sgEnds n := by
      ext i j
      by_cases e : i = j
      · subst j
        simp [sgD, sgEnds, sgPdeg h]
      simp [sgD, sgEnds,e]
    rw [sgL,diag]
  intro i
  constructor
  · intro last
    have e : sgI i = (n:ℝ) := by
      unfold sgI
      exact_mod_cast (show i.val+1 = n from last)
    rw [sgPC,e,mul_div_cancel_right₀ _ np.ne',Real.cos_pi]
    norm_num
  intro notLast
  have e : sgI i < (n:ℝ) := by
    unfold sgLast at notLast
    unfold sgI
    exact_mod_cast (show i.val+1 < n by omega)
  have lt : Real.pi * sgI i / n < Real.pi :=
    (div_lt_iff₀ np).mpr (mul_lt_mul_of_pos_left e Real.pi_pos)
  have u := Real.cos_lt_cos_of_nonneg_of_le_pi (angleRange23 hn n le_rfl i).1 le_rfl lt
  rw [Real.cos_pi] at u
  unfold sgPC
  linarith

open Audit.A3636 Finset Real

theorem distinctRoots23 {n : ℕ} {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (f : Fin n → K) (inj : Function.Injective f) (r : ∀ i, M.charpoly.IsRoot (f i)) :
    M.charpoly.roots = (univ : Finset (Fin n)).val.map f := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Multiset.Nodup.map inj univ.nodup)).mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr (r i)
  exact (Polynomial.card_roots' _).trans (by simp [Matrix.charpoly_natDegree_eq_dim])

theorem adjRoot23 {n r : ℕ} {A : SgM (Fin n)} (a : sgPath A r) (i : Fin n) :
    A.charpoly.IsRoot (2*sgPathCos i) := by
  let θ := π * sgI i / ((n:ℝ)+1)
  have l : 0 < θ := by unfold θ sgI; positivity
  have u : θ < π := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    exact mul_lt_mul_of_pos_left (by unfold sgI;gcongr; exact i.isLt) pi_pos
  have nz : sin ((0+1)*θ) ≠ 0 := by
    simpa using (sin_pos_of_pos_of_lt_pi l u).ne'
  apply (pathRoot23 a (fun t => sin ((t+1)*θ)) 0 (2*cos θ) nz ?_ ?_ ?_).1 rfl
  · intro t
    rw [show (t-1+1)*θ=(t+1)*θ-θ by ring, show (t+1+1)*θ=(t+1)*θ+θ by ring,
      sin_sub,sin_add]
    ring
  · simp
  rw [show ((n:ℝ)+1)*θ=((i.val+1:ℕ):ℝ)*π by
    unfold θ sgI
    push_cast
    field_simp
    <;> ring, sin_nat_mul_pi,zero_mul]

theorem lapRoot23 {n r : ℕ} {A : SgM (Fin n)} (a : sgPath A r) (i : Fin n) :
    (sgL A).charpoly.IsRoot (2*(1+sgPC i)) := by
  let θ := π*sgI i/(n:ℝ)
  let x := π-θ
  have np : 0 < (n:ℝ) := by exact_mod_cast a.1
  have p : 0 < θ := by unfold θ sgI;positivity
  have q : θ ≤ π := by
    apply (div_le_iff₀ np).mpr
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    unfold sgI
    exact_mod_cast i.isLt
  have nz : cos ((0+1/2)*x) ≠ 0 := by
    apply ne_of_gt
    apply cos_pos_of_mem_Ioo
    unfold x
    constructor <;> linarith [pi_pos]
  have roots : sin ((n:ℝ)*x)=0 := by
    rw [show (n:ℝ)*x=((n-i.val-1:ℕ):ℝ)*π by
      unfold x θ sgI
      rw [Nat.cast_sub (by omega : 1 ≤ n-i.val), Nat.cast_sub i.isLt.le, Nat.cast_one]
      field_simp
      <;> ring]
    exact sin_nat_mul_pi _
  rw [show 2*(1+sgPC i)=2-2*cos x by
    unfold x
    rw [cos_pi_sub]
    change 2*(1+cos θ) = _
    ring]
  apply (pathRoot23 a (fun t => cos ((t+1/2)*x)) 1 (2*cos x) nz ?_ ?_ ?_).2 rfl
  · intro t
    rw [show (t-1+1/2)*x=(t+1/2)*x-x by ring,show (t+1+1/2)*x=(t+1/2)*x+x by ring,
      cos_sub,cos_add]
    ring
  · rw [show (-1+1/2)*x= -((0+1/2)*x) by ring,cos_neg,one_mul]
  rw [show ((n:ℝ)+1/2)*x=(n:ℝ)*x+x/2 by ring,
    show ((n:ℝ)-1+1/2)*x=(n:ℝ)*x-x/2 by ring,cos_add,cos_sub,roots]
  ring

-- [REPAIR] PROOF_COMPLETION L596-610: use sine modes on the adjacency
-- matrix and half-step cosine modes on the Laplacian. Both endpoint
-- corrections apply also when the two endpoints coincide at order one.
theorem prove_claim_23 : Audit.A3636.claim_23 := by
  intro n r A h
  obtain ⟨avg,mat,tail⟩ := pathEnds23 h
  obtain ⟨a,l⟩ := cosInj23 h.1
  exact ⟨avg,distinctRoots23 A _ a (adjRoot23 h),mat,distinctRoots23 (sgL A) _ l (lapRoot23 h),tail⟩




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
theorem resultS7 : Audit.A3636.claim_7 := by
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


open Polynomial

theorem realSpec24 {I : Type} [Fintype I] [DecidableEq I] {A : SgM I} {f : I → ℝ} :
    sgSpec A = sgValues f ↔ rdRoots (A.map Complex.ofReal) (fun i => (f i:ℂ)) := by
  have iff : sgSpec A = sgValues f ↔
      A.charpoly = ∏ i, (X - C (f i)) := by
    unfold sgSpec sgValues
    rw [prod_eq_multiset_prod]
    constructor
    · intro h
      have split : A.charpoly.Splits := by
        rw [splits_iff_card_roots,h]
        simp
      exact (split.eq_prod_roots_of_monic A.charpoly_monic).trans (by
        rw [h,Multiset.map_map]
        rfl)
    intro e
    let m := (univ : Finset I).val.map f
    have he : A.charpoly = (m.map (fun z => X - C z)).prod := by
      unfold m
      rw [Multiset.map_map]
      exact e
    exact (congrArg Polynomial.roots he).trans (roots_multiset_prod_X_sub_C _)
  rw [iff]
  change _ ↔ (A.map Complex.ofRealHom).charpoly = _
  rw [Matrix.charpoly_map]
  have inj : Function.Injective (Polynomial.map Complex.ofRealHom) :=
    Polynomial.map_injective _ Complex.ofReal_injective
  rw [←inj.eq_iff]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem shiftPoly24 {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (c : ℂ)
    (h : T.charpoly.roots = (univ : Finset (Fin n)).val.map z) :
    rdRoots (T+c • T^(n-1)) (fun i => z i+c*z i^(n-1)) := by
  unfold rdRoots
  apply Polynomial.funext
  intro v
  have d := detPolynomialS T (C v - (X + C c * X^(n-1)))
  rw [Matrix.eval_charpoly]
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    h,Multiset.map_map,Function.comp_def] at d
  rw [Algebra.algebraMap_eq_smul_one c,smul_mul_assoc,one_mul] at d
  refine d.trans ?_
  rw [prod_eq_multiset_prod,eval_multiset_prod]
  simp only [Multiset.map_map,Function.comp_def,eval_sub,eval_X,eval_C]

theorem cartSpec29 {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W} {a : V → ℝ} {b : W → ℝ} (ha : sgGraph A)
    (x : sgSpec A = sgValues a) (y : sgSpec B = sgValues b) :
    sgSpec (sgCartesian A B) = sgValues (fun p : V × W => a p.1 + b p.2) := by
  rw [realSpec24,sgCartMat B ha]
  have h := (resultS7 V W (A.map Complex.ofReal) (B.map Complex.ofReal)
    _ _ (realSpec24.mp x) (realSpec24.mp y)).2
  have eq : (A ⊗ₖ (1:SgM W) + (1:SgM V) ⊗ₖ B).map Complex.ofReal =
      (A.map Complex.ofReal) ⊗ₖ (1:Matrix W W ℂ) +
      (1:Matrix V V ℂ) ⊗ₖ (B.map Complex.ofReal) := by
    ext ⟨i,j⟩ ⟨l,k⟩
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Complex.ofReal_add,Complex.ofReal_mul]
    split_ifs <;> simp
  rw [eq]
  simp only [Complex.ofReal_add]
  exact h

theorem forwardProductS {n r : ℕ} {A : SgM (Fin n)} (g : sgGraph A)
    (count : sgNegEdges A = r) (s : Fin n → Fin n)
    (edge : ∀ i j, A i j ≠ 0 ↔ s i = j ∨ s j = i)
    (unique : ∀ i j, s i = j → s j ≠ i) :
    (∏ i, A i (s i)) = (-1:ℝ)^r := by
  let mark (i : Fin n) : ℕ := if A i (s i) = -1 then 1 else 0
  let f (i j : Fin n) : ℝ := if s i = j then (mark i : ℝ) else 0
  have eq (i j : Fin n) : (if A i j = -1 then (1:ℝ) else 0) = f i j + f j i := by
    by_cases a : s i = j
    · have b := unique i j a
      simp [f,mark,a,b]
    by_cases b : s j = i
    · simp [f,mark,a,b,g.2.1 i j]
    have z : A i j = 0 := by by_contra h;exact (edge i j |>.mp h).elim a b
    norm_num [f,a,b,z]
  have total : (∑ i, mark i) = r := by
    unfold sgNegEdges at count
    simp_rw [eq,Finset.sum_add_distrib] at count
    rw [Finset.sum_comm (f := fun i j => f j i)] at count
    have half : (∑ i, ∑ j, f i j) = (r:ℝ) := by linarith
    have convert : (↑(∑ i, mark i) : ℝ) = r := by
      rw [←half,Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [f]
    exact_mod_cast convert
  rw [←total,←Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have nz : A i (s i) ≠ 0 := (edge i _).mpr (Or.inl rfl)
  rcases (g.2.2 _ _).resolve_left nz with o|o <;> norm_num [mark,o]

open Audit.A3636

noncomputable def angle24 {n : ℕ} (r : ℕ) (i : Fin n) : ℝ :=
  (2 * sgI i - ↑(r%2)) * Real.pi / (n:ℝ)

theorem range24 {n : ℕ} (hn : 3 ≤ n) (r : ℕ) (i : Fin n) :
    0 < angle24 r i ∧ angle24 r i ≤ 2 * Real.pi ∧
    (angle24 r i = 2 * Real.pi ↔ sgLast i ∧ Even r) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have il : sgI i ≤ n := by
    unfold sgI
    exact_mod_cast i.isLt
  have ip : 1 ≤ sgI i := by unfold sgI; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have mb : ((r%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show r%2 ≤ 1 by omega)
  have mp : (0:ℝ) ≤ ((r%2:ℕ):ℝ) := Nat.cast_nonneg _
  have last : sgI i = n ↔ sgLast i := by unfold sgI sgLast;norm_cast
  unfold angle24
  refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) np,?_,?_⟩
  · rw [div_le_iff₀ np,show 2 * Real.pi * (n:ℝ) = 2 * n * Real.pi by ring,
      mul_le_mul_iff_left₀ Real.pi_pos]
    linarith
  rw [div_eq_iff np.ne',show 2 * Real.pi * (n:ℝ) = 2 * n * Real.pi by ring,
    mul_left_inj' Real.pi_ne_zero,←last,Nat.even_iff]
  constructor
  · intro e
    have eq : ((r%2:ℕ):ℝ) = 0 := by linarith
    exact ⟨by linarith,by exact_mod_cast eq⟩
  rintro ⟨e,m⟩
  simp [e,m]

theorem zeroRing24 {n : ℕ} (hn : 3 ≤ n) (r : ℕ) (i : Fin n) :
    (sgLast i ∧ Even r → 2*(1-sgRC r i) = 0) ∧
    (¬(sgLast i ∧ Even r) → 0 < 2*(1-sgRC r i)) := by
  obtain ⟨pos,bnd,eq⟩ := range24 hn r i
  change (_ → 2*(1-Real.cos (angle24 r i)) = 0) ∧ (_ → 0 < 2*(1-Real.cos (angle24 r i)))
  constructor
  · intro h
    rw [eq.mpr h,Real.cos_two_pi,sub_self,mul_zero]
  intro h
  have lt := bnd.lt_of_ne (fun e => h (eq.mp e))
  have p := Real.sin_pos_of_pos_of_lt_pi (x:=angle24 r i / 2) (by linarith) (by linarith)
  have c := Real.cos_two_mul' (angle24 r i / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c
  linarith only [sq_pos_of_pos p,c,Real.sin_sq_add_cos_sq (angle24 r i / 2)]

theorem phases24 {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧ (∀ i, z i ^ n = (-1:ℂ)^r) ∧
      (∀ i, z i + (-1:ℂ)^r * z i ^ (n-1) = ((2*sgRC r i : ℝ) : ℂ)) := by
  let a := fun i : Fin n => (angle24 r i : ℂ) * Complex.I
  let z := fun i => Complex.exp (a i)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Shift all angles into the same half-open interval of length 2π.
  have inject : Function.Injective z := by
    let c := (Real.pi:ℂ) * Complex.I
    have range (i : Fin n) : -Real.pi < (a i - c).im ∧ (a i - c).im ≤ Real.pi := by
      simp only [a,c,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
      obtain ⟨p,b,_⟩ := range24 hn r i
      constructor <;> linarith
    intro i j eq
    have same : Complex.exp (a i - c) = Complex.exp (a j - c) := by
      rw [Complex.exp_sub,Complex.exp_sub]
      exact congrArg (fun t => t / Complex.exp c) eq
    have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi (range i).1 (range i).2
      (range j).1 (range j).2 same
    have t := congrArg Complex.im (sub_left_inj.mp e)
    simp only [a,Complex.mul_I_im,Complex.ofReal_re,angle24,div_left_inj₀ np.ne',
      mul_left_inj' Real.pi_ne_zero,sgI] at t
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
  have power (i : Fin n) : z i ^ n = (-1:ℂ)^r := by
    have h : (n:ℝ) * angle24 r i =
        ((i.val+1:ℕ):ℝ) * (2*Real.pi) - ((r%2:ℕ):ℝ) * Real.pi := by
      unfold angle24 sgI
      rw [mul_div_cancel₀ _ np.ne',Nat.cast_add,Nat.cast_one]
      ring
    have eq : (n:ℂ) * a i =
        ((i.val+1:ℕ):ℂ) * (2*Real.pi*Complex.I) -
          ((r%2:ℕ):ℂ) * (Real.pi*Complex.I) := by
      simp only [a,←mul_assoc,←sub_mul]
      have c := congrArg Complex.ofReal h
      push_cast at c ⊢
      linear_combination Complex.I * c
    unfold z
    rw [← Complex.exp_nat_mul,eq,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I,one_pow,neg_one_pow_eq_pow_mod_two r]
    rcases Nat.mod_two_eq_zero_or_one r with m|m <;> norm_num [m]
  refine ⟨z,inject,power,?_⟩
  intro i
  have inv : (z i)⁻¹ = (-1:ℂ)^r * z i ^ (n-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_left_comm,←pow_succ',show n-1+1 = n by omega,power,←mul_pow]
    norm_num
  rw [←inv]
  change Complex.exp (a i) + (Complex.exp (a i))⁻¹ =
    ((2*Real.cos (angle24 r i):ℝ):ℂ)
  rw [←Complex.exp_neg,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,neg_mul]
  unfold a
  push_cast
  ring


open Audit.A3636 Finset
open scoped Matrix Fin.NatCast

-- One signed step in the forward direction.
noncomputable def shift24 {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i+1 = j then a i else 0

theorem shiftPower24 {n : ℕ} [NeZero n] (a : Fin n → ℂ) (k : ℕ) (i j : Fin n) :
    (shift24 a ^ k) i j = if i + (k : Fin n) = j then
      ∏ d ∈ range k, a (i + (d : Fin n)) else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    simp only [ih,ite_mul,zero_mul,Fintype.sum_ite_eq]
    rw [shift24,Matrix.of_apply,prod_range_succ,Nat.cast_succ,← add_assoc]
    split <;> simp

theorem shiftFull24 {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    shift24 a ^ n = (∏ i, a i) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  have prod : (∏ d ∈ range n, a (i + (d : Fin n))) = ∏ d, a d := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [Fin.cast_val_eq_self]
    exact Equiv.prod_comp (Equiv.addLeft i) a
  rw [shiftPower24,Fin.natCast_self,add_zero,prod,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

theorem shiftBack24 {n : ℕ} [NeZero n] (a : Fin n → ℂ) (sq : ∀ i, a i * a i = 1) :
    shift24 a * (shift24 a)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.transpose_apply,shift24,Matrix.of_apply,ite_mul,zero_mul,Fintype.sum_ite_eq]
  by_cases eq : i = j
  · subst j; simp [sq]
  simp [eq,Ne.symm eq]

theorem shiftIndex24 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i+1).val = (i.val + 1) % n := by
  have one : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add,one]

theorem shiftEigen24 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n → ℂ)
    (sq : ∀ i, a i * a i = 1) (z : ℂ) (hz : z^n = ∏ i, a i) :
    (shift24 a).charpoly.IsRoot z := by
  let u (k : ℕ) := (∏ d ∈ range k, a (d : Fin n)) * z^k
  let v := fun i : Fin n => u i.val
  have prod : (∏ i, a i) * ∏ i, a i = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun i _ => sq i)
  have loop : u n = u 0 := by
    unfold u
    rw [←Fin.prod_univ_eq_prod_range,hz]
    simp only [Fin.cast_val_eq_self]
    simp [prod]
  have next (i : Fin n) : v (i+1) = u (i.val+1) := by
    unfold v
    rw [shiftIndex24 hn]
    by_cases h : i.val+1 < n
    · rw [Nat.mod_eq_of_lt h]
    rw [show i.val+1=n by omega,Nat.mod_self,loop]
  have eig (i : Fin n) : a i * v (i+1) = z * v i := by
    rw [next]
    unfold v u
    rw [prod_range_succ,Fin.cast_val_eq_self,pow_succ]
    calc
      _ = (a i * a i) * (z * ((∏ d ∈ range i.val, a (d : Fin n)) * z ^ i.val)) := by ring
      _ = _ := by rw [sq,one_mul]
  rw [←Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  constructor
  · funext i
    simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,shift24,Matrix.of_apply,
      ite_mul,zero_mul,Fintype.sum_ite_eq,Pi.smul_apply,smul_eq_mul]
    exact eig i
  exact Function.ne_iff.mpr ⟨0,by simp [v,u]⟩

theorem shiftRing24 {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T ^ n = ((-1:ℂ)^r) • (1:Matrix (Fin n) (Fin n) ℂ) ∧
      A.map Complex.ofReal = T + ((-1:ℂ)^r) • T^(n-1) ∧
      ∀ z : ℂ, z^n = (-1:ℂ)^r → T.charpoly.IsRoot z := by
  obtain ⟨hn,_,g,count,e⟩ := h
  let _ : NeZero n := ⟨by omega⟩
  let s := fun i : Fin n => i + 1
  have desc (i j : Fin n) :
      s i = j ↔ i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0 := by
    rw [Fin.ext_iff,show (s i).val = (i.val+1)%n by exact shiftIndex24 hn i]
    by_cases k : i.val+1 < n
    · rw [Nat.mod_eq_of_lt k];omega
    rw [show i.val+1=n by omega,Nat.mod_self];omega
  have unique (i j : Fin n) : s i = j → s j ≠ i := by
    rw [desc,Ne,desc];omega
  have edge (i j : Fin n) : A i j ≠ 0 ↔ s i = j ∨ s j = i := by
    rw [desc,desc,←abs_ne_zero,e,sgNext,sgNext]
    have zer : (0:Fin n).val = 0 := rfl
    split_ifs <;> norm_num <;> omega
  let a (i : Fin n) : ℂ := A i (s i)
  have sq (i : Fin n) : a i * a i = 1 := by
    have nz := (edge i (s i)).mpr (Or.inl rfl)
    rcases (g.2.2 _ _).resolve_left nz with t|t <;> simp [a,t]
  have sign : (∏ i, a i) = (-1:ℂ)^r := by
    unfold a
    rw [←Complex.ofReal_prod,forwardProductS g count s edge unique]
    simp
  let T := shift24 a
  have full : T^n = ((-1:ℂ)^r) • (1:Matrix (Fin n) (Fin n) ℂ) :=
    (shiftFull24 a).trans (by rw [sign])
  have backward : ((-1:ℂ)^r) • T^(n-1) = Tᵀ := by
    have sqs : (-1:ℂ)^r * (-1:ℂ)^r = 1 := by rw [← mul_pow];simp
    calc
      _ = ((-1:ℂ)^r) • (T^(n-1) * (T * Tᵀ)) := by rw [shiftBack24 a sq,mul_one]
      _ = _ := by
        rw [←mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega),full,
          Matrix.smul_mul,one_mul,smul_smul,sqs,one_smul]
  refine ⟨T,full,?_,fun z hz => shiftEigen24 hn a sq z (hz.trans sign.symm)⟩
  rw [backward]
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.transpose_apply,T,shift24,Matrix.of_apply]
  change (A i j:ℂ) = (if s i = j then a i else 0) + (if s j = i then a j else 0)
  by_cases f : s i = j
  · simp [f,unique i j f,a]
  by_cases b : s j = i
  · simp [f,b,a,g.2.1 j i]
  have z : A i j = 0 := by by_contra x;exact ((edge i j).mp x).elim f b
  simp [z,f,b]


open Audit.A3636 Finset
open scoped Classical

theorem regularSpec19 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {k : ℝ} (her : A.IsHermitian) (reg : sgRegular A k) :
    sgSpec (sgL A) = (sgSpec A).map (fun x => k-x) ∧ sgEnergy A = sgLE A := by
  unfold sgRegular at reg
  have d : sgD A = k • (1:SgM V) := by
    ext i j
    simp [sgD,Matrix.diagonal_apply,Matrix.one_apply,reg i]
  have p : sgSpec (sgL A) = (sgSpec A).map (fun x => k-x) := by
    rw [sgL,d,sgRef A her]
  refine ⟨p,?_⟩
  by_cases hn : Nonempty V
  · have av : sgAvg A = k := by
      have nz : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [sgAvg,reg,sum_const,card_univ,nsmul_eq_mul]
      exact (div_eq_iff nz).mpr (mul_comm _ _)
    rw [sgLE,p,Multiset.map_map,av,sgEnergy]
    simp
  have := not_nonempty_iff.mp hn
  have empty : sgSpec A = 0 := by
    apply Multiset.card_eq_zero.mp
    simpa using sgCard her
  rw [sgEnergy,sgLE,p,empty]
  simp

-- [REPAIR] PROOF_COMPLETION L612-621: use a signed shift and its n
-- distinct complex phases. Taking the characteristic polynomial of the sum
-- of the shift and its inverse counts repeated cosine values with multiplicity.
theorem prove_claim_24 : Audit.A3636.claim_24 := by
  intro n r A h
  have hn := h.1
  obtain ⟨T,_,e,roots⟩ := shiftRing24 h
  obtain ⟨z,inz,good,proj⟩ := phases24 hn r
  have q := distinctRoots23 T z inz (fun i => roots _ (good i))
  have adj : sgSpec A = sgValues (fun i : Fin n => 2*sgRC r i) := by
    rw [realSpec24,e]
    have p := shiftPoly24 T z ((-1:ℂ)^r) q
    simp_rw [proj] at p
    exact p
  have reg : sgRegular A 2 := sgRdeg h
  have mat : sgL A = (2:ℝ) • (1:SgM (Fin n))-A := by
    unfold sgL
    congr 1
    ext i j
    simp [sgD,Matrix.diagonal_apply,Matrix.one_apply,reg i]
  refine ⟨adj,mat,?_,zeroRing24 hn r⟩
  rw [mat,sgRef A (sgHerm h.2.2.1),adj,sgValues,Multiset.map_map,sgValues]
  congr 1
  funext
  simp only [Function.comp_def]
  ring

-- [REPAIR] PROOF_COMPLETION L720-740: determine the whole torus spectrum
-- as a multiset of sums and check the zero-eigenvalue condition separately.
open Audit.A3636 Finset

theorem prove_claim_29 : Audit.A3636.claim_29 := by
  intro m n r s A B a b G x y
  obtain ⟨sa,_,_,za⟩ := prove_claim_24 m r A a
  obtain ⟨sb,_,_,zb⟩ := prove_claim_24 n s B b
  have spec : sgSpec G = sgValues (fun p => 2*x p) := by
    have eq := cartSpec29 a.2.2.1 sa sb
    simp only [x,mul_add]
    exact eq
  have her : G.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    by_cases hf : j.1 = i.1
    · simpa [G,sgCartesian,hf] using b.2.2.1.2.1 j.2 i.2
    by_cases hs : j.2 = i.2
    · simpa [G,sgCartesian,hf,Ne.symm hf,hs] using a.2.2.1.2.1 j.1 i.1
    simp [G,sgCartesian,hf,Ne.symm hf,hs,Ne.symm hs]
  have reg : sgRegular G 4 := by
    intro p
    rw [show G = sgCartesian A B from rfl,sgCartDeg B a.2.2.1,sgRdeg a,sgRdeg b]
    norm_num
  obtain ⟨lap,energy⟩ := regularSpec19 her reg
  refine ⟨spec,?_,?_,energy,?_⟩
  · rw [lap,spec,sgValues,Multiset.map_map]
    rfl
  · intro p
    have ea := za p.1
    have eb := zb p.2
    have split : y p = 2 * (1 - sgRC r p.1) + 2 * (1 - sgRC s p.2) := by
      dsimp only [y,x]
      ring
    rw [split]
    constructor
    · rintro ⟨⟨hm,hn⟩,er,es⟩
      rw [ea.1 ⟨hm,er⟩,eb.1 ⟨hn,es⟩,zero_add]
    intro ne
    by_cases u : sgLast p.1 ∧ Even r
    · have v : ¬(sgLast p.2 ∧ Even s) := fun e => ne ⟨⟨u.1,e.1⟩,u.2,e.2⟩
      rw [ea.1 u,zero_add]
      exact eb.2 v
    by_cases v : sgLast p.2 ∧ Even s
    · rw [eb.1 v,add_zero]
      exact ea.2 u
    exact add_pos (ea.2 u) (eb.2 v)
  rw [←energy,sgEnergy,spec,sgValues,Multiset.map_map]
  change (∑ p : Fin m × Fin n, |2 * x p|) = _
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),←mul_sum,Fintype.sum_prod_type]

end Sub.S10926
