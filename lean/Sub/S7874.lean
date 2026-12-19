import Mathlib
import Audit.A4064

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7874

open Audit.A4064 Matrix Filter Topology Finset
open scoped Matrix.Norms.L2Operator Classical
variable {d k : ℕ}

abbrev M (d k : ℕ) := Matrix (Fin d) (Fin k) ℝ
abbrev Sq (d : ℕ) := M d d

variable {A Q S : Sq d} {R : Sq k} {B : M d k} {K L : M k d}

noncomputable def block (F H : Sq d) (j : ℕ) := (Fᵀ ^ j) * H * F ^ j

theorem lyapunov {F H : Sq d} (h : Summable (block F H)) :
    (∑' j, block F H j) = H + Fᵀ * (∑' j, block F H j) * F := by
  rw [←h.tsum_mul_left,←(h.mul_left _).tsum_mul_right,h.tsum_eq_zero_add]
  have step (j : ℕ) : block F H (j+1) = Fᵀ * block F H j * F := by
    rw [block,block,pow_succ' Fᵀ,pow_succ F]
    simp only [Matrix.mul_assoc]
  rw [show block F H 0 = H by simp [block]]
  simp_rw [step]

theorem valueEq (h : lqrStable A B Q R S K) :
    lqrP A B Q R K = Q + Kᵀ*R*K + (lqrF A B K)ᵀ * lqrP A B Q R K * lqrF A B K :=
  lyapunov (F := lqrF A B K) (H := Q+Kᵀ*R*K) h.1

theorem stateEq (h : lqrStable A B Q R S K) :
    lqrSig A B S K = S + lqrF A B K * lqrSig A B S K * (lqrF A B K)ᵀ := by
  have summ : Summable (block (lqrF A B K)ᵀ S) := by
    unfold block
    simpa only [transpose_transpose] using h.2
  simpa only [block,transpose_transpose,lqrSig] using lyapunov summ

theorem psdCongr {H : Sq d} (h : H.PosSemidef) (V : M d k) :
    (Vᵀ * H * V).PosSemidef := by
  simpa using h.conjTranspose_mul_mul_same V

theorem seriesPSD {F H : Sq d} (h : Summable (block F H)) (p : H.PosSemidef) :
    (∑' j, block F H j).PosSemidef := by
  apply isClosed_setOfPred_posSemidef.mem_of_tendsto h.hasSum
  filter_upwards with s
  apply Matrix.posSemidef_sum
  intro i _
  simpa [block,transpose_pow] using psdCongr p (F^i)

theorem valuePSD (hq : Q.PosDef) (hr : R.PosDef) (h : lqrStable A B Q R S K) :
    (lqrP A B Q R K).PosSemidef :=
  seriesPSD (F := lqrF A B K) h.1 (hq.posSemidef.add (psdCongr hr.posSemidef _))

theorem statePSD (hs : S.PosSemidef) (h : lqrStable A B Q R S K) :
    (lqrSig A B S K).PosSemidef := by
  have summ : Summable (block (lqrF A B K)ᵀ S) := by
    unfold block
    simpa only [transpose_transpose] using h.2
  simpa only [block,transpose_transpose,lqrSig] using seriesPSD summ hs

theorem sym {H : Sq d} (h : H.PosSemidef) : Hᵀ = H := by
  simpa using h.isHermitian.eq

theorem transport (P : Sq d) (h : lqrStable A B Q R S L) :
    trace (P*S) = trace (lqrSig A B S L * (P - (lqrF A B L)ᵀ * P * lqrF A B L)) := by
  let U := lqrSig A B S L
  let F := lqrF A B L
  have e : U - F*U*Fᵀ = S := sub_eq_iff_eq_add.mpr (stateEq h)
  change trace (P*S) = trace (U * (P - Fᵀ*P*F))
  rw [←e,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_mul_comm P U]
  congr 1
  calc
    _ = trace (Fᵀ * (P * (F * U))) := trace_mul_cycle' P (F*U) Fᵀ
    _ = trace ((Fᵀ*P*F)*U) := by simp [Matrix.mul_assoc]
    _ = _ := trace_mul_comm _ _

theorem diffMatrix (A : Sq d) (B : M d k) (R : Sq k) (P : Sq d)
    (K L : M k d) (p : Pᵀ=P) (r : Rᵀ=R) :
    let H := R+Bᵀ*P*B
    let E := H*K-Bᵀ*P*A
    let D := K-L
    Lᵀ*R*L + (A-B*L)ᵀ*P*(A-B*L) - (Kᵀ*R*K + (A-B*K)ᵀ*P*(A-B*K)) =
      Dᵀ*H*D - Dᵀ*E - Eᵀ*D := by
  dsimp only
  simp only [transpose_sub,transpose_add,transpose_mul,transpose_transpose,p,r,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem symmetricTrace (U : Sq d) (D E : M k d) (h : Uᵀ = U) :
    trace (U * Eᵀ * D) = trace (U * Dᵀ * E) := by
  rw [←trace_transpose,transpose_mul,transpose_mul,h,transpose_transpose,
      ← Matrix.mul_assoc,trace_mul_cycle]

theorem prove_claim_1 : Audit.A4064.claim_1 := by
  intro d k A B Q R S hq hr hs K L h h'
  let P := lqrP A B Q R K
  let Z := lqrP A B Q R L
  let U := lqrSig A B S L
  let F := lqrF A B L
  let D := K-L
  let E := lqrE A B Q R K
  let H := R + Bᵀ*P*B
  have balance : Z - Fᵀ*Z*F - (P-Fᵀ*P*F) = Dᵀ*H*D - Dᵀ*E - Eᵀ*D := by
    have eqZ : Z - Fᵀ*Z*F = Q + Lᵀ*R*L := sub_eq_iff_eq_add.mpr (valueEq h')
    have eqP : P = Q + Kᵀ*R*K + (lqrF A B K)ᵀ*P*lqrF A B K := valueEq h
    rw [eqZ]
    refine Eq.trans ?_ (diffMatrix A B R P K L (sym (valuePSD hq hr h)) (sym hr.posSemidef))
    change Q + Lᵀ*R*L - (P-Fᵀ*P*F) =
      Lᵀ*R*L + Fᵀ*P*F - (Kᵀ*R*K + (lqrF A B K)ᵀ*P*lqrF A B K)
    conv_lhs => arg 2;arg 1;rw [eqP]
    abel
  change trace (Z*S) - trace (P*S) =
    -2*trace (U*Dᵀ*E) + trace (U*Dᵀ*H*D)
  rw [transport Z h',transport P h',←trace_sub,←Matrix.mul_sub,balance,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub]
  simp only [← Matrix.mul_assoc]
  rw [symmetricTrace U D E (sym (statePSD hs h'))]
  ring

-- Scalar controllable counterexample to the printed unit Gauss-Newton
-- step. With A=0, B=Q=R=S₀=1, both K=1/2 and K=-1/2 are stable.
-- The printed gradient 2 E_K Σ_K makes this update reflect K to -K.
noncomputable def sc (x : ℝ) : Sq 1 := x • (1 : Sq 1)
noncomputable def cost (x : ℝ) := lqrC 0 1 1 1 1 (sc x)

theorem sc0 : sc 0 = 0 := zero_smul _ _
theorem sc1 : sc 1 = 1 := one_smul _ _
theorem scT (x) : (sc x)ᵀ = sc x := by simp [sc]
theorem scMul (x y) : sc x * sc y = sc (x*y) := by
  simp [sc,smul_smul,mul_comm]
theorem scPow (x) (j : ℕ) : sc x ^ j = sc (x^j) := by simp [sc,smul_pow]
theorem scAdd (x y) : sc x + sc y = sc (x+y) := (add_smul _ _ _).symm
theorem scTr (x) : (sc x).trace = x := by simp [sc]
theorem scInv (x : ℝ) (h : x ≠ 0) : (sc x)⁻¹ = sc x⁻¹ := by
  have eq : sc x * sc x⁻¹ = 1 := by rw [scMul,mul_inv_cancel₀ h,sc1]
  exact Matrix.inv_eq_right_inv eq

theorem scSmall (x : ℝ) (h : 0 ≤ x) : smin (sc x) = x := by
  have setEq : {q : ℝ | ∃ v : Fin 1 → ℝ, (∑ i, v i ^ 2) = 1 ∧
      q = dotProduct v (((sc x)ᵀ * sc x).mulVec v)} = {x^2} := by
    ext q
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,scT,scMul]
    constructor
    · rintro ⟨v,hv,rfl⟩
      simp only [sc,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,dotProduct,Fin.sum_univ_one] at hv ⊢
      linear_combination (x*x)*hv
    · rintro rfl
      exact ⟨fun _ => 1,by simp,by simp [sc,dotProduct,sq,Matrix.smul_mulVec]⟩
  rw [smin,setEq,csInf_singleton,Real.sqrt_sq h]

theorem scGeom {x : ℝ} (lt : x^2 < 1) (c : ℝ) :
    HasSum (fun t : ℕ => sc (-x) ^ t * sc c * sc (-x) ^ t)
      (sc ((1 - x^2)⁻¹ * c)) := by
  have h := (hasSum_geometric_of_lt_one (sq_nonneg x) lt).smul_const (sc c)
  convert h using 1
  · funext t
    rw [scPow,scMul,scMul,mul_right_comm,←pow_two,←pow_mul,Nat.mul_comm,pow_mul,neg_sq]
    simp [sc,smul_smul]
  · simp [sc,smul_smul]

theorem scalarData {x : ℝ} (lt : x^2 < 1) :
    lqrStable 0 1 1 1 1 (sc x) ∧
    lqrSig 0 1 1 (sc x) = sc ((1-x^2)⁻¹) ∧
    lqrP 0 1 1 1 (sc x) = sc ((1-x^2)⁻¹ * (1+x^2)) ∧
    cost x = (1-x^2)⁻¹*(1+x^2) := by
  have e : lqrF 0 1 (sc x) = sc (-x) := by simp [lqrF,sc]
  have q : 1 + (sc x)ᵀ*1*sc x = sc (1+x^2) := by
    rw [scT,Matrix.mul_one,scMul,←scAdd,sc1,sq]
  have a := scGeom lt (1+x^2)
  have b := scGeom lt 1
  rw [sc1,mul_one] at b
  simp only [Matrix.mul_one] at b
  unfold lqrStable lqrSig cost lqrC lqrP
  simp only [q]
  simp only [e,scT,Matrix.mul_one]
  exact ⟨⟨a.summable,b.summable⟩,b.tsum_eq,a.tsum_eq,by rw [a.tsum_eq,scTr]⟩

open scoped MatrixOrder

theorem tracePSD {H J : Sq d} (p : H.PosSemidef) (q : J.PosSemidef) :
    0 ≤ trace (H * J) := by
  let W := CFC.sqrt H
  have hw : W.PosSemidef := (CFC.sqrt_nonneg H).posSemidef
  have e : W*W = H := CFC.sqrt_mul_sqrt_self H p.nonneg
  have le := (psdCongr q W).trace_nonneg
  rwa [sym hw,trace_mul_cycle,e] at le

theorem noIncreaseAtZero {A Q S : Sq d} {B : M d k} {R : Sq k} {K L : M k d}
    (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosSemidef) (h : lqrStable A B Q R S K)
    (h' : lqrStable A B Q R S L) (zero : lqrE A B Q R K = 0) :
    lqrC A B Q R S K ≤ lqrC A B Q R S L := by
  have hm := hr.posSemidef.add (psdCongr (valuePSD hq hr h) B)
  have h0 := tracePSD (statePSD hs h') (psdCongr hm (K-L))
  apply sub_nonneg.mp
  unfold lqrC
  rw [prove_claim_1 d k A B Q R S hq hr hs K L h h',zero,Matrix.mul_zero,trace_zero,mul_zero,zero_add]
  simpa only [Matrix.mul_assoc] using h0

theorem prove_claim_4 : Audit.A4064.claim_4 := by
  intro d k A B Q R S hq hr hs _ K _ h grad
  by_cases lt : (lqrSig A B S K).rank < d
  · exact Or.inr lt
  have eq := le_antisymm (rank_le_card_width (lqrSig A B S K)) (by simpa using le_of_not_gt lt)
  have inv := Matrix.mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr eq)
  unfold lqrGrad at grad
  have e := congrArg (fun V : M k d => V * (lqrSig A B S K)⁻¹) grad
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp inv),
    Matrix.mul_one,Matrix.zero_mul] at e
  have zero := (smul_eq_zero.mp e).resolve_left (by norm_num)
  exact Or.inl ⟨h,fun _ h' => noIncreaseAtZero hq hr hs h h' zero⟩

theorem optimum : lqrOpt 0 1 1 1 1 (sc 0) := by
  have st := (scalarData (x:=0) (by norm_num)).1
  refine ⟨st,fun L h => noIncreaseAtZero PosDef.one PosDef.one PosDef.one.posSemidef st h ?_⟩
  simp [lqrE,sc0]

theorem reflect : lqrUGN 0 1 1 1 1 (sc (1/2)) = sc (-1/2) := by
  obtain ⟨_,sig,valP,_⟩ := scalarData (x:=1/2) (by norm_num)
  have e : 1 + (1 : Sq 1)ᵀ*lqrP 0 1 1 1 (sc (1/2))*1 = sc (8/3) := by
    rw [transpose_one,Matrix.one_mul,Matrix.mul_one,valP,←sc1,scAdd]
    norm_num
  rw [lqrUGN,lqrGrad,lqrE,e,sig]
  norm_num only [Matrix.mul_zero,sub_zero]
  rw [scInv _ (by norm_num),scInv _ (by norm_num),scMul]
  rw [show ∀ r : ℝ, (2:ℝ) • sc r = sc (2*r) by intro r;rw [sc,smul_smul,sc]]
  rw [scMul,scMul,scMul,sub_eq_add_neg,show ∀ a : ℝ, -sc a = sc (-a) by intro a;simp [sc],scAdd]
  norm_num

theorem unitSmall : smin (1 : Sq 1) = 1 := by rw [←sc1,scSmall _ zero_le_one]
theorem unitSig : lqrSig 0 1 1 (sc 0) = 1 := by
  rw [(scalarData (x:=0) (by norm_num)).2.1]
  norm_num [sc1]
theorem initStable : lqrStable 0 1 1 1 1 (sc (1/2)) :=
  (scalarData (x:=1/2) (by norm_num)).1

theorem refute_claim_2 : ¬ Audit.A4064.claim_2 := by
  intro h
  have ps : 0 < smin (lqrSig 0 1 1 (sc (1/2))) := by
    rw [(scalarData (x:=1/2) (by norm_num)).2.1,scSmall _ (by norm_num)]
    norm_num
  have step := h 1 1 0 1 1 1 1 PosDef.one PosDef.one PosDef.one.posSemidef
    (sc (1/2)) (sc (-1/2)) (sc 0) 1 optimum initStable ps le_rfl (by rw [one_smul];exact reflect.symm)
  rw [unitSmall,unitSig,norm_one] at step
  change cost (-1/2) - cost 0 ≤ (1-1*1/1)*(cost (1/2)-cost 0) at step
  rw [(scalarData (x:=-1/2) (by norm_num)).2.2.2,
    (scalarData (x:=0) (by norm_num)).2.2.2] at step
  norm_num at step

theorem refute_claim_6 : ¬ Audit.A4064.claim_6 := by
  intro h
  have c0 := (scalarData (x:=0) (by norm_num)).2.2.2
  have start := (scalarData (x:=1/2) (by norm_num)).2.2.2
  have finish := (scalarData (x:=-1/2) (by norm_num)).2.2.2
  have it := (h 1 1 0 1 1 1 1 PosDef.one PosDef.one PosDef.one.posSemidef
    (sc (1/2)) (sc 0) optimum initStable (by rw [unitSmall]; exact one_pos)
    (1/3) (by norm_num)).1 1
  rw [unitSig,norm_one,unitSmall,lqrSeq,lqrSeq,reflect] at it
  change (↑(1:ℕ) ≥ (1:ℝ)/1 * Real.log ((cost (1/2)-cost 0)/(1/3))) →
    cost (-1/2)-cost 0 ≤ 1/3 at it
  rw [c0,start,finish] at it
  norm_num at it
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem gramPSD (T : M d k) : (Tᵀ*T).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self T

theorem squareNorm (x : Fin d → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by
  simp [dotProduct,sq]

theorem gramForm (W : Sq d) (x : Fin d → ℝ) :
    x ⬝ᵥ ((Wᵀ*W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
  rw [←mulVec_mulVec,dotProduct_transpose_mulVec]

theorem minPos (hq : Q.PosDef) (hd : 0 < d) : 0 < smin Q := by
  let unit := {x : Fin d → ℝ | ∑ i, x i^2 = 1}
  let f := fun x : Fin d → ℝ => x ⬝ᵥ ((Qᵀ * Q) *ᵥ x)
  have compact : IsCompact unit := by
    apply (isCompact_Icc (a := fun _ : Fin d => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · exact isClosed_eq (f := fun x : Fin d → ℝ => ∑ i, x i^2) (by fun_prop) continuous_const
    · intro x hx
      have le (i : Fin d) : x i^2 ≤ 1 :=
        (single_le_sum (f := fun j => x j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq hx
      exact ⟨fun i => by change -1 ≤ x i; nlinarith [le i],
        fun i => by change x i ≤ 1; nlinarith [le i]⟩
  let j : Fin d := ⟨0,hd⟩
  have ex : unit.Nonempty := ⟨fun i => if j=i then 1 else 0,by simp [unit]⟩
  have cf : Continuous f := by unfold f Matrix.mulVec dotProduct; fun_prop
  obtain ⟨x,hx,best⟩ := compact.exists_isMinOn ex cf.continuousOn
  have ne : x ≠ 0 := by intro eq; simp [unit,eq] at hx
  have irr := Matrix.mulVec_injective_iff_isUnit.mpr hq.isUnit
  have nz : Q *ᵥ x ≠ 0 := fun e => ne (irr (e.trans (mulVec_zero _).symm))
  have pos : 0 < f x := by
    rw [show f x = _ from gramForm Q x]
    simpa using (PosDef.one : (1 : Sq d).PosDef).dotProduct_mulVec_pos nz
  apply Real.sqrt_pos.mpr
  refine lt_of_lt_of_le pos (le_csInf ⟨f x,x,hx,rfl⟩ ?_)
  rintro _ ⟨v,hv,rfl⟩
  exact best hv

theorem squareLower (T : Sq d) : (Tᵀ*T - (smin T)^2 • (1 : Sq d)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(gramPSD T).isHermitian.sub
    (PosDef.one.posSemidef.smul (sq_nonneg (smin T))).isHermitian,?_⟩
  intro x
  by_cases zero : x = 0
  · simp [zero]
  have pos : 0 < x ⬝ᵥ x := by
    simpa using (PosDef.one : (1 : Sq d).PosDef).dotProduct_mulVec_pos zero
  let t := Real.sqrt (x ⬝ᵥ x)
  have ht : 0 < t := Real.sqrt_pos.mpr pos
  have en : t^2 = x ⬝ᵥ x := Real.sq_sqrt pos.le
  have unit : ∑ i, (t⁻¹ • x) i ^ 2 = 1 := by
    rw [←squareNorm,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←en]
    field_simp
  let f := fun v : Fin d → ℝ => v ⬝ᵥ ((Tᵀ*T) *ᵥ v)
  let U := {q : ℝ | ∃ v : Fin d → ℝ, (∑ i, v i ^ 2) = 1 ∧ q = f v}
  have mem : f (t⁻¹ • x) ∈ U := ⟨_,unit,rfl⟩
  have nn : 0 ∈ lowerBounds U := by
    rintro _ ⟨v,_,rfl⟩
    simpa [f] using (gramPSD T).dotProduct_mulVec_nonneg v
  have bd : smin T ^ 2 ≤ f (t⁻¹ • x) := by
    change Real.sqrt (sInf U) ^ 2 ≤ _
    rw [Real.sq_sqrt (le_csInf ⟨_,mem⟩ nn)]
    exact csInf_le ⟨_,nn⟩ mem
  unfold f at bd
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at bd
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg,←en]
  field_simp at bd
  nlinarith

theorem minLower (h : S.PosSemidef) : (S - smin S • (1 : Sq d)).PosSemidef := by
  have nn : 0 ≤ smin S := Real.sqrt_nonneg _
  have herm := h.isHermitian.sub (PosDef.one.posSemidef.smul nn).isHermitian
  rw [herm.posSemidef_iff_eigenvalues_nonneg]
  intro j
  let x := (herm.eigenvectorBasis j).ofLp
  let a := herm.eigenvalues j
  have unit : x ⬝ᵥ x = 1 := by
    have e := EuclideanSpace.inner_eq_star_dotProduct (herm.eigenvectorBasis j)
      (herm.eigenvectorBasis j)
    simpa only [star_trivial,real_inner_self_eq_norm_sq,herm.eigenvectorBasis.orthonormal.1,
      one_pow] using e.symm
  have eq : S *ᵥ x = (a + smin S) • x := by
    have e := herm.mulVec_eigenvectorBasis j
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_iff_eq_add] at e
    rw [add_smul]
    exact e
  have pos := h.dotProduct_mulVec_nonneg x
  rw [star_trivial,eq,dotProduct_smul,smul_eq_mul,unit,mul_one] at pos
  have le := (squareLower S).dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,gramForm,eq,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,unit,smul_eq_mul,smul_eq_mul,
    smul_eq_mul] at le
  change 0 ≤ a
  nlinarith

theorem maxUpper (h : S.PosSemidef) : (‖S‖ • (1 : Sq d) - S).PosSemidef := by
  have herm := (PosDef.one.posSemidef.smul (norm_nonneg S)).isHermitian.sub h.isHermitian
  rw [herm.posSemidef_iff_eigenvalues_nonneg]
  intro j
  let x := herm.eigenvectorBasis j
  let a := herm.eigenvalues j
  have eq : S *ᵥ x.ofLp = (‖S‖ - a) • x.ofLp := by
    have e := herm.mulVec_eigenvectorBasis j
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_iff_eq_add] at e
    rw [sub_smul]
    change ‖S‖ • x.ofLp = a • x.ofLp + S *ᵥ x.ofLp at e
    rw [e,add_comm,add_sub_cancel_right]
  have le := l2_opNorm_mulVec S x
  rw [eq,map_smul,norm_smul,Real.norm_eq_abs] at le
  have unit : ‖x‖ = 1 := herm.eigenvectorBasis.orthonormal.1 _
  change |‖S‖ - a| * ‖x‖ ≤ ‖S‖ * ‖x‖ at le
  rw [unit,mul_one,mul_one] at le
  change 0 ≤ a
  linarith [le_abs_self (‖S‖ - a)]

-- Complete the square at a comparison policy and keep the stronger
-- constant in terms of E. No inverse of a possibly singular covariance is used.
theorem completeBound {r : ℝ} {H : Sq k} (D E : M k d)
    (hs : S.PosSemidef) (hr : 0 < r) (hh : (H-r • (1:Sq k)).PosSemidef) :
    r*(2*trace (S*Dᵀ*E) - trace (S*Dᵀ*H*D)) ≤ ‖S‖ * trace (Eᵀ*E) := by
  have lo := tracePSD hs (psdCongr hh D)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.one_mul,←Matrix.mul_assoc,trace_sub,trace_smul,smul_eq_mul] at lo
  have hi := tracePSD (maxUpper hs) (gramPSD E)
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,←Matrix.mul_assoc,trace_sub,
    trace_smul,smul_eq_mul] at hi
  have sq := tracePSD hs (gramPSD (r • D-E))
  simp only [transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,trace_sub,trace_smul,smul_eq_mul] at sq
  rw [symmetricTrace S D E (sym hs)] at sq
  linarith [mul_nonneg hr.le lo]

theorem lowerSquare {s : ℝ} (hs : S.PosSemidef) (ns : 0 ≤ s)
    (lo : (S - s • (1 : Sq d)).PosSemidef) :
    (S*S - s^2 • (1 : Sq d)).PosSemidef := by
  have add := (gramPSD (S - s • (1:Sq d))).add (lo.smul (show 0 ≤ 2*s from by positivity))
  convert add using 1
  simp only [transpose_sub,transpose_smul,transpose_one,sym hs,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,
    sq,mul_assoc]
  module

theorem gradBound {s : ℝ} (E : M k d) (hs : S.PosSemidef)
    (ns : 0 ≤ s) (lo : (S - s • (1 : Sq d)).PosSemidef) :
    s^2 * trace (Eᵀ*E) ≤ trace ((((2:ℝ) • E)*S)ᵀ * (((2:ℝ) • E)*S)) := by
  have h := tracePSD (lowerSquare hs ns lo) (gramPSD E)
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul] at h
  have e : trace (S*S*(Eᵀ*E)) = trace (S*Eᵀ*(E*S)) := by
    rw [Matrix.mul_assoc S S,trace_mul_comm S (S*(Eᵀ*E))]
    simp only [Matrix.mul_assoc]
  have pos : 0 ≤ trace (Eᵀ*E) := (gramPSD E).trace_nonneg
  rw [e] at h
  simp only [transpose_mul,transpose_smul,sym hs,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    smul_eq_mul]
  linarith [mul_nonneg (sq_nonneg s) pos]

theorem domination {s : ℝ} (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosSemidef)
    (h : lqrStable A B Q R S K) (h' : lqrStable A B Q R S L) (pos : 0 < s)
    (lo : (lqrSig A B S K - s • (1:Sq d)).PosSemidef) :
    lqrC A B Q R S K - lqrC A B Q R S L ≤
      ‖lqrSig A B S L‖ / (s^2 * smin R) *
      trace ((lqrGrad A B Q R S K)ᵀ * lqrGrad A B Q R S K) := by
  by_cases hk : k = 0
  · subst k
    have eq : K=L := Subsingleton.elim _ _
    rw [eq,sub_self]
    apply mul_nonneg _ (gramPSD _).trace_nonneg
    exact div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  have r := minPos hr (Nat.pos_of_ne_zero hk)
  have p := (minLower hr.posSemidef).add (psdCongr (valuePSD hq hr h) B)
  rw [sub_add_eq_add_sub] at p
  have gap := completeBound (K-L) (lqrE A B Q R K) (statePSD hs h') r p
  have step := prove_claim_1 d k A B Q R S hq hr hs K L h h'
  have c : smin R * (lqrC A B Q R S K - lqrC A B Q R S L) ≤
      ‖lqrSig A B S L‖ * trace ((lqrE A B Q R K)ᵀ * lqrE A B Q R K) := by
    unfold lqrC
    rw [←neg_sub,step]
    linarith
  have bound := gradBound (lqrE A B Q R K) (statePSD hs h) pos.le lo
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < s^2 * smin R),lqrGrad]
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg s),
    mul_le_mul_of_nonneg_left bound (norm_nonneg (lqrSig A B S L))]

theorem prove_claim_3 : Audit.A4064.claim_3 := by
  intro d k A B Q R S hq hr hs K L opt h pos
  exact domination hq hr hs h opt.1 pos (minLower (statePSD hs h))

theorem prove_claim_5 : Audit.A4064.claim_5 := by
  intro d k A B Q R S hq hr hs pos K L opt h
  apply domination hq hr hs h opt.1 pos
  have move := psdCongr (statePSD hs h) (lqrF A B K)ᵀ
  rw [transpose_transpose] at move
  have le := (minLower hs).add move
  rw [sub_add_eq_add_sub,←stateEq h] at le
  exact le

-- A finite value series and positive state cost imply decay of every
-- column of the closed loop, without a separate stability assumption.
open scoped Matrix.Norms.Frobenius in
theorem frobTrace (T : Sq d) : ‖T‖ = Real.sqrt (trace (Tᵀ*T)) := by
  rw [trace_mul_comm,frobenius_norm_def,Real.sqrt_eq_rpow]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,sq]

open scoped Matrix.Norms.Frobenius in
theorem powersDecay (hq : Q.PosDef) (hr : R.PosDef) (h : lqrStable A B Q R S K)
    (hd : 0 < d) : Tendsto (fun j : ℕ => (lqrF A B K)^j) atTop (𝓝 0) := by
  let F := lqrF A B K
  let W := Q + Kᵀ * R * K
  have r := minPos hq hd
  have lo := (minLower hq.posSemidef).add (psdCongr hr.posSemidef K)
  rw [sub_add_eq_add_sub] at lo
  have tr : Tendsto (fun j => trace (block F W j)) atTop (𝓝 0) := by
    have ht : Tendsto (block F W) atTop (𝓝 0) := h.1.tendsto_atTop_zero
    have c : Continuous (fun T : Sq d => trace T) := continuous_id.matrix_trace
    simpa only [Function.comp_def,trace_zero] using (c.tendsto 0).comp ht
  have upper (j : ℕ) : trace ((F^j)ᵀ * F^j) ≤ trace (block F W j)/smin Q := by
    have le := (psdCongr lo (F^j)).trace_nonneg
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
      trace_sub,trace_smul,smul_eq_mul] at le
    rw [le_div_iff₀ r,mul_comm,block,←transpose_pow]
    exact sub_nonneg.mp le
  have small : Tendsto (fun j : ℕ => trace ((F^j)ᵀ * F^j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => trace (block F W j)/smin Q) atTop (𝓝 0) from
        by simpa using tr.div_const (smin Q)) _ upper
    exact fun j => (gramPSD _).trace_nonneg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [frobTrace]
  simpa [F] using small.sqrt

theorem blockBound (F H : Sq d) (i : ℕ) :
    ‖block F H i‖ ≤ ‖F^i‖ * ‖H‖ * ‖F^i‖ := by
  have eq : ‖(F^i)ᵀ‖ = ‖F^i‖ := by simpa using l2_opNorm_conjTranspose (F^i)
  rw [block,←transpose_pow]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans_eq (by rw [eq])) (norm_nonneg _))

theorem powerEnvelope {F : Sq d} (decay : Tendsto (fun j : ℕ => F^j) atTop (𝓝 0)) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧
      ∀ᶠ W : Sq d in 𝓝 F, ∀ j : ℕ, ‖W^j‖ ≤ C*r^j := by
  obtain ⟨N,lt,hN⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp decay).eventually
    (gt_mem_nhds one_pos) |>.and (eventually_gt_atTop 0)).exists
  have hr : ∀ᶠ r in 𝓝[<] (1:ℝ), ‖F^N‖ < r^N :=
    eventually_nhdsWithin_of_eventually_nhds ((continuous_pow N).continuousAt.eventually
      (lt_mem_nhds (by simpa using lt)))
  have hp : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
  have hn : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r,l,p,small⟩ := (hr.and (hp.and hn)).exists
  obtain ⟨k,_,big⟩ := exists_max_image (range N) (fun j => ‖F^j‖/r^j) ⟨0,mem_range.mpr hN⟩
  let C := ‖F^k‖/r^k + 1
  have cp : 0 < C := by unfold C;positivity
  have all : ∀ᶠ W : Sq d in 𝓝 F, ∀ j ∈ range N, ‖W^j‖ < C*r^j := by
    apply (eventually_all_finite (range N).finite_toSet).mpr
    intro j hj
    have le : ‖F^j‖ < C*r^j :=
      (div_lt_iff₀ (by positivity : 0 < r^j)).mp ((big _ hj).trans_lt (by unfold C;linarith))
    exact (continuous_pow j).norm.continuousAt.eventually (gt_mem_nhds le)
  have near : ∀ᶠ W : Sq d in 𝓝 F, ‖W^N‖ < r^N :=
    (continuous_pow N).norm.continuousAt.eventually (gt_mem_nhds l)
  refine ⟨r,C,p,small,cp,?_⟩
  filter_upwards [all,near] with W hw h
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge j N with left|right
    · exact (hw j (mem_range.mpr left)).le
    have prev := ih (j-N) (by omega)
    calc
      _ = ‖W^(j-N)*W^N‖ := by rw [←pow_add,Nat.sub_add_cancel right]
      _ ≤ ‖W^(j-N)‖*‖W^N‖ := norm_mul_le _ _
      _ ≤ C*r^(j-N) * r^N := mul_le_mul prev h.le (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc,←pow_add,Nat.sub_add_cancel right]

theorem control (r C : ℝ) (pr : 0 < r) (small : r < 1) (pc : 0 < C)
    (H : Sq d) :
    Summable (fun j : ℕ => C^2 * ‖H‖ * (r^2)^j) ∧
    ∀ F : Sq d, (∀ j : ℕ, ‖F^j‖ ≤ C*r^j) →
    ∀ j : ℕ, ‖block F H j‖ ≤ C^2 * ‖H‖ * (r^2)^j := by
  constructor
  · exact (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith : r^2 < 1)).mul_left _
  intro F h j
  calc
    _ ≤ _ := blockBound F H j
    _ ≤ C*r^j * ‖H‖ * (C*r^j) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)) (h j) (norm_nonneg _)
        (by positivity)
    _ = _ := by rw [←pow_mul,Nat.mul_comm,pow_mul];ring

theorem nearStable (hq : Q.PosDef) (hr : R.PosDef) (h : lqrStable A B Q R S K)
    (hd : 0 < d) :
    (∀ᶠ L in 𝓝 K, lqrStable A B Q R S L) ∧ ContinuousAt (lqrSig A B S) K := by
  obtain ⟨r,C,pr,small,pc,all⟩ := powerEnvelope (powersDecay hq hr h hd)
  have cf : Continuous (lqrF A B) := by unfold lqrF;fun_prop
  have near := (cf.tendsto K).eventually all
  let F := fun L => (lqrF A B L)ᵀ
  have eq (L) (i) : ‖F L ^ i‖ = ‖lqrF A B L ^ i‖ := by
    unfold F
    rw [←transpose_pow]
    simpa using l2_opNorm_conjTranspose (lqrF A B L ^ i)
  have b := control r C pr small pc S
  have dom : ∀ᶠ L in 𝓝 K, ∀ i, ‖block (F L) S i‖ ≤ C^2*‖S‖*(r^2)^i := by
    filter_upwards [near] with L hL
    exact b.2 (F L) (fun j => (eq L j).trans_le (hL j))
  constructor
  · filter_upwards [near,dom] with L hL bd
    have a := control r C pr small pc (Q + Lᵀ*R*L)
    have summ : Summable (block (F L) S) := Summable.of_norm_bounded b.1 bd
    refine ⟨Summable.of_norm_bounded a.1 (a.2 _ hL),?_⟩
    unfold block F at summ
    simpa only [transpose_transpose] using summ
  · have e : lqrSig A B S = fun L => ∑' i, block (F L) S i := by
      funext L; simp only [lqrSig,block,F,transpose_transpose]
    rw [e]
    apply tendsto_tsum_of_dominated_convergence b.1 _ dom
    intro i
    apply Continuous.tendsto
    unfold block F lqrF
    fun_prop

noncomputable def err (A : Sq d) (B : M d k) (Q : Sq d) (R : Sq k) (S : Sq d)
    (K D : M k d) :=
  (2 : ℝ) • (lqrE A B Q R K * (lqrSig A B S (K+D) - lqrSig A B S K)) +
    (R+Bᵀ*lqrP A B Q R K*B) * D * lqrSig A B S (K+D)

theorem errorFormula (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosSemidef)
    (h : lqrStable A B Q R S K) (D : M k d) (h' : lqrStable A B Q R S (K+D)) :
    lqrC A B Q R S (K+D) - lqrC A B Q R S K -
        2 * trace (lqrE A B Q R K * lqrSig A B S K * Dᵀ) =
      trace (err A B Q R S K D * Dᵀ) := by
  let T := lqrSig A B S (K+D)
  let H := R + Bᵀ*lqrP A B Q R K*B
  have cycle : trace (T*Dᵀ*H*D) = trace (H*D*T*Dᵀ) := by
    rw [Matrix.mul_assoc (T*Dᵀ),trace_mul_comm (T*Dᵀ),←Matrix.mul_assoc]
  unfold lqrC err
  rw [prove_claim_1 d k A B Q R S hq hr hs K (K+D) h h',show K-(K+D) = -D by abel,
    transpose_neg,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,trace_neg,cycle,trace_mul_cycle,
    Matrix.add_mul _ _ Dᵀ,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,trace_add,trace_smul,trace_sub,
    smul_eq_mul]
  unfold T
  ring

theorem errorSmall (cont : ContinuousAt (lqrSig A B S) K) :
    Tendsto (err A B Q R S K) (𝓝 0) (𝓝 0) := by
  have trans : Continuous (fun D : M k d => K+D) := by fun_prop
  have a : Tendsto (fun D => lqrSig A B S (K+D)) (𝓝 0) (𝓝 (lqrSig A B S K)) :=
    cont.tendsto.comp (by simpa only [add_zero] using trans.tendsto 0)
  have b : ContinuousAt (err A B Q R S K) 0 := by
    have localCont : ContinuousAt (fun D => lqrSig A B S (K+D)) 0 := by
      simpa only [ContinuousAt,add_zero] using a
    unfold err
    fun_prop
  simpa [err] using b.tendsto

open scoped Matrix.Norms.Frobenius in
theorem traceControl (P D : M k d) :
    ‖trace (P*Dᵀ)‖ ≤ (k:ℝ) * d * ‖P‖ * ‖D‖ := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  calc
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin d, ‖P‖ * ‖D‖ := by
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro i _
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (norm_apply_le_frobenius_norm P i j)
        (norm_apply_le_frobenius_norm D i j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp;ring

open scoped Matrix.Norms.Frobenius in
theorem prove_claim_7 : Audit.A4064.claim_7 := by
  intro d k A B Q R S hq hr hs K h
  apply Asymptotics.IsLittleO.of_bound
  intro ε pos
  by_cases zd : d = 0
  · subst d
    filter_upwards with D
    rw [show D = 0 from Subsingleton.elim _ _]
    simp
  obtain ⟨stable,cont⟩ := nearStable hq hr h (Nat.pos_of_ne_zero zd)
  have small := errorSmall (Q := Q) (R := R) cont
  have tends : Tendsto (fun D => (k:ℝ)*d*‖err A B Q R S K D‖) (𝓝 0) (𝓝 0) := by
    simpa using small.norm.const_mul ((k:ℝ)*d)
  have add : Tendsto (fun D => K+D) (𝓝 0) (𝓝 K) := by
    have trans : Continuous (fun D : M k d => K+D) := by fun_prop
    simpa only [add_zero] using trans.tendsto 0
  filter_upwards [add.eventually stable,tends.eventually (gt_mem_nhds pos)] with D st sm
  rw [errorFormula hq hr hs h D st,norm_norm]
  exact (traceControl _ D).trans (mul_le_mul_of_nonneg_right sm.le (norm_nonneg _))

end Sub.S7874
