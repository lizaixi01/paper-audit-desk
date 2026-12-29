import Mathlib
import Audit.A6048

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10966

open Audit.A6048 Audit.A6048.BCJTJoints MvPolynomial

theorem jtGrad (T : Finset Space) (ht : T.Nonempty) (D : ℕ)
    (hgrad : ∀ Q : MvPolynomial (Fin 3) ℝ, Q.totalDegree ≤ D →
      (∀ p ∈ T, eval p Q = 0) → ∀ i : Fin 3, ∀ p ∈ T, eval p (pderiv i Q) = 0)
    (P : MvPolynomial (Fin 3) ℝ) (hd : P.totalDegree ≤ D)
    (hz : ∀ p ∈ T, eval p P = 0) : P = 0 := by
  induction P using WellFounded.induction
      (measure (fun Q : MvPolynomial (Fin 3) ℝ => Q.totalDegree)).wf with
  | h P ih =>
    by_cases h0 : P.totalDegree = 0
    · obtain ⟨p, hp⟩ := ht
      have he := hz p hp
      rw [totalDegree_eq_zero_iff_eq_C.mp h0, eval_C] at he
      rw [totalDegree_eq_zero_iff_eq_C.mp h0, he, map_zero]
    have hpz (i : Fin 3) : pderiv i P = 0 := by
      have hlt : (pderiv i P).totalDegree < P.totalDegree := by
        refine lt_of_le_of_lt (b := P.totalDegree - 1) ?_ (by omega)
        apply Finset.sup_le
        intro m hm
        rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
        have hm' := MvPolynomial.le_totalDegree
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
        change Finsupp.degree (m + Finsupp.single i 1) ≤ P.totalDegree at hm'
        rw [map_add, Finsupp.degree_single] at hm'
        change Finsupp.degree m ≤ P.totalDegree - 1
        omega
      exact ih (pderiv i P) hlt (hlt.le.trans hd) (hgrad P hd hz i)
    exfalso
    apply h0
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    change Finsupp.degree m ≤ 0
    by_cases hm0 : m = 0
    · simp [hm0]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    let n : Fin 3 →₀ ℕ := m - Finsupp.single i 1
    have he := coeff_pderiv (i := i) P n
    rw [hpz, show n + Finsupp.single i 1 = m from tsub_add_cancel_of_le hle] at he
    exact False.elim ((mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
      (show ((n i : ℝ) + 1) ≠ 0 by positivity)) he.symm)

theorem jtExist (T : Finset Space) (d : ℕ) (hc : T.card < (d+1)^3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3*d ∧ ∀ p ∈ T, eval p P = 0 := by
  classical
  let U := restrictTotalDegree (Fin 3) ℝ (3*d)
  let e (i : Fin 3 → Fin (d+1)) := Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  have ee (i j) : e i j = (i j).val := by simp [e]
  have inj : Function.Injective e := by
    intro i k h
    funext j
    apply Fin.ext
    rw [← ee, ← ee, h]
  let M := basisMonomials (Fin 3) ℝ
  have mem (i) : M (e i) ∈ U := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    unfold M
    rw [coe_basisMonomials, totalDegree_monomial _ (one_ne_zero : (1:ℝ) ≠ 0),
      Finsupp.sum_fintype _ _ (by simp)]
    calc
      _ ≤ ∑ _j : Fin 3, d := Finset.sum_le_sum (fun j _ => by
        rw [ee]
        exact Nat.le_of_lt_succ (i j).isLt)
      _ = 3*d := by simp
  let s (i : Fin 3 → Fin (d+1)) : U := ⟨M (e i), mem i⟩
  have li : LinearIndependent ℝ s :=
    LinearIndependent.of_comp U.subtype (M.linearIndependent.comp e inj)
  have dim : (d+1)^3 ≤ Module.finrank ℝ U := by
    simpa [Fintype.card_fun] using li.fintype_card_le_finrank
  let L : U →ₗ[ℝ] (↥T → ℝ) := LinearMap.pi fun p : ↥T =>
    ((MvPolynomial.aeval p.val).toLinearMap.comp U.subtype)
  have kne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hc.trans_le dim)
  obtain ⟨P, hP, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kne
  refine ⟨P.val, (fun z => hne (Subtype.ext z)), (mem_restrictTotalDegree _ _ _).mp P.property, ?_⟩
  intro p hp
  have val := congrFun (LinearMap.mem_ker.mp hP) ⟨p, hp⟩
  change aeval p P.val = 0 at val
  rw [aeval_eq_eval] at val
  exact val

theorem jtLine (S : Finset Space) (p v : Space) (P : MvPolynomial (Fin 3) ℝ)
    (hline : ∀ q ∈ S, q ∈ affine p v) (hc : P.totalDegree < S.card)
    (hz : ∀ q ∈ S, eval q P = 0) : ∀ t : ℝ, eval (p + t • v) P = 0 := by
  classical
  let W : Fin 3 → Polynomial ℝ := fun i =>
    Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)
  let Q : Polynomial ℝ := ∑ d ∈ P.support, Polynomial.C (P.coeff d) *
    ∏ i ∈ d.support, W i ^ d i
  have he (t : ℝ) : Q.eval t = eval (p + t • v) P := by
    simp only [Q, W, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_eq, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hd (i : Fin 3) : (W i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hD : Q.natDegree ≤ P.totalDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d h
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine le_trans ?_ (MvPolynomial.le_totalDegree h)
    change (∑ i ∈ d.support, (W i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le (d i) (hd i)
  have ha (q : S) : ∃ t : ℝ, q.val = p + t • v := hline q.val q.property
  choose u hu using ha
  have hI : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    exact (hu x).trans ((congrArg (fun t : ℝ => p + t • v) e).trans (hu y).symm)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hI
    · intro q
      rw [he, ← hu q]
      exact hz q.val q.property
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt hD hc
  intro t
  rw [← he, hQ, Polynomial.eval_zero]

theorem jtDiff (p v : Space) (P : MvPolynomial (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => eval (p + t • v) P)
      (∑ i : Fin 3, eval p (pderiv i P) * v i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]; exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hf.add hg
  | mul_X f j hf =>
    have hx : HasDerivAt (fun t : ℝ => p j + t * v j) (v j) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p j))
    have hj : ∑ i : Fin 3, eval p (pderiv i (X j)) * v i = v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        rw [pderiv_X_of_ne (Ne.symm hne), map_zero, zero_mul]
      · simp
    have hs : (∑ i : Fin 3, eval p (pderiv i (f * X j)) * v i) =
        (∑ i : Fin 3, eval p (pderiv i f) * v i) * p j + eval p f * v j := by
      simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · conv => rhs; rw [← hj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    rw [hs]
    simpa only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      zero_smul, add_zero, zero_mul] using! hf.mul hx

theorem jtVanishDir (p v : Space) (P : MvPolynomial (Fin 3) ℝ)
    (hz : ∀ t : ℝ, eval (p + t • v) P = 0) :
    (∑ i : Fin 3, eval p (pderiv i P) * v i) = 0 := by
  have h := jtDiff p v P
  rw [show (fun t : ℝ => eval (p + t • v) P) = (fun _ => 0) from funext hz] at h
  exact h.unique (hasDerivAt_const _ _)

theorem jtPeel (θ : ℝ) (hθ : 0 < θ) (d : ℕ) (L : Finset (Set Space)) (T : Finset Space)
    (ht : ∀ p ∈ T, IsTransverseJoint L θ p) (hc : T.card < (d+1)^3) :
    T.card ≤ 3 * d * L.card := by
  classical
  induction L using Finset.strongInductionOn generalizing T with
  | _ L ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · simp [he]
    have sparse : ∃ l ∈ L, (T.filter (fun p => p ∈ l)).card ≤ 3*d := by
      by_contra! hdense
      obtain ⟨P,hP,hdeg,hz⟩ := jtExist T d hc
      apply hP
      refine jtGrad T hne (3*d) ?_ P hdeg hz
      intro Q hq hzero i p hp
      obtain ⟨v, _, hv, hl⟩ := ht p hp
      have hdet := abs_pos.mp (hθ.trans_le hv)
      have hzeroGrad : (fun k => eval p (pderiv k Q)) = (0 : Space) := by
        apply Matrix.eq_zero_of_vecMul_eq_zero hdet
        funext j
        have hbig := hdense _ (hl j)
        exact jtVanishDir p (v j) Q (jtLine _ p (v j) Q
          (fun q h => (Finset.mem_filter.mp h).2) (hq.trans_lt hbig)
          (fun q h => hzero q (Finset.mem_filter.mp h).1))
      exact congrFun hzeroGrad i
    obtain ⟨l, hl, hs⟩ := sparse
    have hr : ∀ p ∈ T.filter (fun p => p ∉ l), IsTransverseJoint (L.erase l) θ p := by
      intro p hp
      obtain ⟨hp0, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨v,hunit,hdet,hmem⟩ := ht p hp0
      refine ⟨v,hunit,hdet,fun i => Finset.mem_erase.mpr ⟨?_, hmem i⟩⟩
      intro heq
      exact hp1 (heq ▸ center_mem p (v i))
    have hsmall := ih (L.erase l) (Finset.erase_ssubset hl) _ hr
      ((Finset.card_filter_le _ _).trans_lt hc)
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∈ l)
    have hcount : 3 * d * L.card = 3 * d * (L.erase l).card + 3*d := by
      conv => lhs; rw [← Finset.card_erase_add_one hl, Nat.mul_add, Nat.mul_one]
    omega

theorem jtBound (θ : ℝ) (hθ : 0 < θ) (L : Finset (Set Space)) (hl : ∀ l ∈ L, IsLine l) :
    Set.Finite {p | IsTransverseJoint L θ p} ∧
    (Nat.card {p // IsTransverseJoint L θ p} : ℝ) ≤ 6 * (L.card : ℝ) ^ (3/2 : ℝ) := by
  classical
  have hf : Set.Finite {p | IsTransverseJoint L θ p} := by
    apply (provePrintedQuadraticJointUpper L hl).1.subset
    intro p hp
    obtain ⟨v,_,hd,hmem⟩ := hp
    exact ⟨v,Matrix.linearIndependent_cols_of_det_ne_zero (abs_pos.mp (hθ.trans_le hd)),hmem⟩
  refine ⟨hf,?_⟩
  let T := hf.toFinset
  have hcard : Nat.card {p // IsTransverseJoint L θ p} = T.card := by
    exact (Set.ncard_def _).symm.trans (Set.ncard_eq_toFinset_card _ hf)
  rw [hcard]
  let d := Nat.nthRoot 3 T.card
  have hd : d ^ 3 ≤ T.card := Nat.pow_nthRoot_le (.inl (by decide))
  have hc : T.card ≤ 3*d*L.card :=
    jtPeel θ hθ d L T (fun _ hp => hf.mem_toFinset.mp hp)
      (Nat.lt_pow_nthRoot_add_one (by decide) T.card)
  have hsq : T.card ^ 2 ≤ 27 * L.card ^ 3 := by
    by_cases h : T.card = 0
    · simp [h]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    calc
      T.card * T.card ^ 2 = T.card ^ 3 := by ring
      _ ≤ (3*d*L.card)^3 := Nat.pow_le_pow_left hc 3
      _ = 27 * d^3 * L.card^3 := by ring
      _ ≤ 27 * T.card * L.card^3 := by gcongr
      _ = T.card * (27 * L.card^3) := by ring
  have hreal : (T.card : ℝ)^2 ≤ 27 * (L.card : ℝ)^3 := by exact_mod_cast hsq
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (3/2:ℝ) * (↑(2:ℕ)) = 3 by norm_num,
      Real.rpow_ofNat]
  exact hreal.trans (by gcongr; norm_num)

-- [REPAIR] L2302-L2307: independent polynomial proof. The determinant condition suffices. The estimate 6 n^(3/2) is uniform in the allowed angle and the number of lines.
theorem prove_claim_17 : claim_17 := by
  intro ε hε
  refine ⟨6,by norm_num,?_⟩
  intro θ hθ hθ1 L hl
  obtain ⟨hfin,hcard⟩ := jtBound θ hθ L hl
  refine ⟨hfin,hcard.trans ?_⟩
  have hpow : (L.card : ℝ) ^ (3/2 : ℝ) ≤ (L.card : ℝ) ^ (3/2+ε) := by
    rcases Nat.eq_zero_or_pos L.card with h|h
    · rw [h, Nat.cast_zero, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0),
          Real.zero_rpow (by linarith : (3/2:ℝ)+ε ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 6)).trans
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1 (by linarith)))

-- [REPAIR] L2460-L2469: prove the asserted removal of the loss in n unconditionally with the same polynomial argument. No endpoint assumption is needed for this proof.
theorem prove_claim_32 : claim_32 := by
  intro _ ε hε
  refine ⟨6,by norm_num,?_⟩
  intro θ hθ hθ1 L hl
  obtain ⟨hfin,hcard⟩ := jtBound θ hθ L hl
  exact ⟨hfin,hcard.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1 (by linarith)))⟩

end Sub.S10966
