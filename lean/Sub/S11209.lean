import Audit.A10728
import Audit.A10728s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11209

open Matrix Audit.A10728
open scoped ComplexOrder



variable {M G : ℕ} {r K : Fin G → ℕ} {P : ℝ}

noncomputable def f (U : Beams M r) (A : Reduced r K) (p : Powers K) :=
  Real.log ‖fullDet U A (toCov p)‖

noncomputable def q (A : Reduced r K) (p : Powers K) :=
  ∑ g, Real.log ‖groupDet A (toCov p) g‖

lemma fromPower {p : Powers K} (hp : p ∈ budget K P) : toCov p ∈ feasible K P := by
  refine ⟨fun g => ⟨Matrix.isDiag_diagonal _, ?_⟩, ?_⟩
  · exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hp.1 g i)
  · simpa only [toCov, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re] using hp.2

lemma encode {S : Cov K} (h : S ∈ feasible K P) :
    ∃ p ∈ budget K P, toCov p = S := by
  let p : Powers K := fun g i => (S g i i).re
  have hentry (g : Fin G) (i : Fin (K g)) : 0 ≤ (S g i i).re ∧ (S g i i).im = 0 :=
    ⟨(Complex.nonneg_iff.mp (h.1 g).2.diag_nonneg).1,
      (Complex.nonneg_iff.mp (h.1 g).2.diag_nonneg).2.symm⟩
  refine ⟨p, ⟨fun g i => (hentry g i).1, ?_⟩, ?_⟩
  · simpa only [p, Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h.2
  · funext g
    rw [← (h.1 g).1.diagonal_diag]
    change Matrix.diagonal _ = Matrix.diagonal _
    exact congrArg Matrix.diagonal (funext fun i => Complex.ext rfl (hentry g i).2.symm)

lemma images {X : Type} (a : Cov K → X) (b : Powers K → X)
    (hb : ∀ p ∈ budget K P, a (toCov p) = b p) :
    a '' feasible K P = b '' budget K P := by
  ext x
  constructor
  · rintro ⟨S, h, rfl⟩
    obtain ⟨p, hp, rfl⟩ := encode h
    exact ⟨p, hp, (hb p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨toCov p, fromPower hp, hb p hp⟩

lemma realNorm {z : ℂ} (hz : 0 < z) : z.re = ‖z‖ := by
  have he : (z.re : ℂ) = z := Complex.ext rfl (Complex.pos_iff.mp hz).2
  exact (Real.norm_of_nonneg (Complex.pos_iff.mp hz).1.le).symm.trans
    ((Complex.norm_real _).symm.trans (congrArg norm he))

lemma blockPSD (A : Reduced r K) {S : Cov K} (hs : S ∈ feasible K P) (g : Fin G) :
    (block A S g).PosSemidef := (hs.1 g).2.mul_mul_conjTranspose_same _

lemma fullPos (U : Beams M r) (A : Reduced r K) {S : Cov K} (hs : S ∈ feasible K P) :
    0 < fullDet U A S := by
  unfold fullDet
  refine (Matrix.PosDef.one.add_posSemidef ?_).det_pos
  apply Matrix.posSemidef_sum
  intro g _
  exact (blockPSD A hs g).mul_mul_conjTranspose_same (U g)

lemma transfer (U : Beams M r) (A : Reduced r K) (P : ℝ) :
    (fullCapacity U A P = pgpCapacity A P) ↔
      sSup (f U A '' budget K P) = sSup (q A '' budget K P) := by
  have ef : fullRate U A '' feasible K P = f U A '' budget K P := by
    apply images
    intro p hp
    exact congrArg Real.log (realNorm (fullPos U A (fromPower hp)))
  have eq : pgpRate A '' feasible K P = q A '' budget K P := by
    apply images
    intro p hp
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg Real.log (realNorm (Matrix.PosDef.one.add_posSemidef
      (blockPSD A (fromPower hp) g)).det_pos)
  unfold fullCapacity pgpCapacity
  rw [ef, eq]

theorem forward (h : Audit.A10728.claim_1) : Audit.A10728s1.claim_1 := by
  intro m n d k t V e W _ _ _ ht _ hd hv ho
  let A : Reduced d k := fun g => Matrix.diagonal (fun i => (Real.sqrt (e g i) : ℂ)) * W g
  exact (transfer V A t).mp (h m n d k V A t ht ⟨hd, hv, ho⟩).2.2.1

def prependZero {n : ℕ} {α : Type} [Zero α] (v : Fin n → α) : Fin (n+1) → α :=
  Fin.cons 0 v

def trim (p : Powers (fun g => K g + 1)) : Powers K := fun g i => p g i.succ

noncomputable def pad (A : Reduced r K) : Reduced r (fun g => K g + 1) :=
  fun g => Matrix.of fun i j => prependZero (A g i) j

lemma trimImage (K : Fin G → ℕ) (P : ℝ) :
    trim '' budget (fun g => K g + 1) P = budget K P := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun g i => hw.1 g i.succ, le_trans (Finset.sum_le_sum ?_) hw.2⟩
    intro g _
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (hw.1 g 0)
  · intro hp
    let w : Powers (fun g => K g + 1) := fun g => prependZero (p g)
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · intro g i
      change (0 : ℝ) ≤ prependZero (p g) i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_rfl
      · exact hp.1 g j
    · refine le_trans (Finset.sum_le_sum ?_) hp.2
      intro g _
      rw [Fin.sum_univ_succ]
      change (0 : ℝ) + (∑ i, p g i) ≤ ∑ i, p g i
      rw [zero_add]
    · funext g i
      rfl

lemma padBlock (A : Reduced r K) (w : Powers (fun g => K g + 1)) (g : Fin G) :
    block (pad A) (toCov w) g = block A (toCov (trim w)) g := by
  ext i j
  simp only [block, Matrix.mul_apply, toCov, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_succ]
  simp [pad, trim, prependZero]

lemma positiveCase (h : Audit.A10728s1.claim_1) {U : Beams M r} (A : Reduced r K)
    (hP : 0 ≤ P) (hU : TallUnitary U) (hM : 0 < M) (hG : 0 < G) (hk : ∀ g, 0 < K g) :
    sSup (f U A '' budget K P) = sSup (q A '' budget K P) := by
  have he := h M G r K P U (fun _ _ => 1) A
    hM hG hk hP (fun _ _ => zero_lt_one) hU.1 hU.2.1 hU.2.2
  simp only [Real.sqrt_one, Complex.ofReal_one, Matrix.diagonal_one, Matrix.one_mul] at he
  exact he

lemma viaSecond (h : Audit.A10728s1.claim_1) {U : Beams M r} (A : Reduced r K)
    (hP : 0 ≤ P) (hU : TallUnitary U) (hM : 0 < M) (hG : 0 < G) :
    fullCapacity U A P = pgpCapacity A P := by
  have heq := positiveCase h (pad A) hP hU hM hG (fun g => Nat.succ_pos _)
  apply (transfer U A P).mpr
  rw [← trimImage K P, Set.image_image, Set.image_image]
  have hf : f U (pad A) = fun w => f U A (trim w) := by
    funext w
    simp only [f, fullDet, padBlock]
  have hq : q (pad A) = fun w => q A (trim w) := by
    funext w
    simp only [q, groupDet, padBlock]
  rw [hf, hq] at heq
  exact heq

lemma optimizer (U : Beams M r) (A : Reduced r K) (hP : 0 ≤ P) :
    ∃ S ∈ feasible K P, IsMaxOn (fullRate U A) (feasible K P) S ∧
      BddAbove (pgpRate A '' feasible K P) := by
  have he : feasible K P = toCov '' budget K P := by
    ext S
    exact ⟨encode, by rintro ⟨p, hp, rfl⟩; exact fromPower hp⟩
  have bounded : budget K P ⊆ Set.Icc 0 (fun _ _ => P) := by
    intro p hp
    refine ⟨hp.1, fun g i => ?_⟩
    calc
      p g i ≤ ∑ j, p g j := Finset.single_le_sum (fun j _ => hp.1 g j) (Finset.mem_univ i)
      _ ≤ ∑ k, ∑ j, p k j := Finset.single_le_sum (f := fun k => ∑ j, p k j)
        (fun k _ => Finset.sum_nonneg fun j _ => hp.1 k j) (Finset.mem_univ g)
      _ ≤ P := hp.2
  have cs : Continuous (fun p : Powers K => ∑ g, ∑ k, p g k) :=
    continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply g)
  have hc : IsCompact (budget K P) := isCompact_Icc.of_isClosed_subset
    ((isClosed_le continuous_const continuous_id).inter (isClosed_le cs continuous_const)) bounded
  have cCov : Continuous (toCov (K := K)) := by
    refine continuous_pi fun g => ?_
    have cc : Continuous (fun p : Powers K => fun i => (p g i : ℂ)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp
        ((continuous_apply i).comp (continuous_apply g))
    exact cc.matrix_diagonal
  have hg : Continuous (fullDet U A) := by
    unfold fullDet
    refine (continuous_const.add (continuous_finsetSum _ ?_)).matrix_det
    intro g _
    exact (continuous_const.matrix_mul
      ((continuous_const.matrix_mul (continuous_apply g)).matrix_mul
        continuous_const)).matrix_mul continuous_const
  have ha : ContinuousOn (fullRate U A) (feasible K P) :=
    (Complex.continuous_re.comp hg).continuousOn.log fun S hs =>
      (Complex.pos_iff.mp (fullPos U A hs)).1.ne'
  have hz : (0 : Powers K) ∈ budget K P := ⟨le_rfl, by simpa using hP⟩
  have hf : IsCompact (feasible K P) := he.symm ▸ hc.image cCov
  obtain ⟨S, hs, hm⟩ := hf.exists_isMaxOn ⟨_, fromPower hz⟩ ha
  refine ⟨S, hs, hm, (hf.image_of_continuousOn ?_).bddAbove⟩
  unfold pgpRate
  apply continuousOn_finsetSum
  intro g _
  have hd : Continuous (fun T : Cov K => groupDet A T g) :=
    (continuous_const.add ((continuous_const.matrix_mul
      (continuous_apply g)).matrix_mul continuous_const)).matrix_det
  exact (Complex.continuous_re.comp hd).continuousOn.log fun T ht =>
    (Complex.pos_iff.mp (Matrix.PosDef.one.add_posSemidef
      (blockPSD A ht g)).det_pos).1.ne'

lemma pointwiseBound {U : Beams M r} (hU : TallUnitary U)
    (A : Reduced r K) {S : Cov K} (hS : S ∈ feasible K P) :
    fullRate U A S ≤ pgpRate A S := by
  let B := fun g => U g * block A S g * (U g)ᴴ
  have step (i : Fin G) (s : Finset (Fin G)) (hi : i ∉ s) :
      (1 + (B i + ∑ j ∈ s, B j)).det =
        groupDet A S i * (1 + ∑ j ∈ s, B j).det := by
    have cz : (∑ j ∈ s, B j) * B i = 0 := by
      rw [Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro j hj
      have hn : j ≠ i := by rintro rfl; exact hi hj
      dsimp only [B]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U j)ᴴ (U i), hU.2.2 j i hn]
      simp
    have dm : (1 + B i).det = groupDet A S i := by
      dsimp only [B, groupDet]
      rw [Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc,
        hU.2.1 i, Matrix.mul_one]
    rw [← dm, mul_comm, ← Matrix.det_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, cz, add_zero, add_assoc]
  have fac (s : Finset (Fin G)) : (1 + ∑ g ∈ s, B g).det =
      ∏ g ∈ s, groupDet A S g := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, step i s hi, ih]
  have hp (g : Fin G) : 0 < groupDet A S g :=
    (Matrix.PosDef.one.add_posSemidef (blockPSD A hS g)).det_pos
  unfold fullRate pgpRate
  rw [realNorm (fullPos U A hS), show fullDet U A S = _ from fac Finset.univ,
    norm_prod, Real.log_prod]
  · exact le_of_eq (Finset.sum_congr rfl (fun g _ => congrArg Real.log (realNorm (hp g)).symm))
  · exact fun g _ => norm_ne_zero_iff.mpr (hp g).ne'

lemma reverseBeam (h : Audit.A10728s1.claim_1) : Audit.A10728.claim_1 := by
  intro m n d k U A P hp hu
  have hc : fullCapacity U A P = pgpCapacity A P := by
    by_cases hn : 0 < n
    · by_cases hm : 0 < m
      · exact viaSecond h A hp hu hm hn
      · have hm0 := Nat.eq_zero_of_not_pos hm
        subst m
        have hd : d = fun _ => 0 := by
          funext g
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := d)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans hu.1)
        subst d
        have er : fullRate U A = pgpRate A := by
          funext S
          simp [fullRate, pgpRate, fullDet, groupDet]
        rw [fullCapacity, pgpCapacity, er]
    · have hn0 := Nat.eq_zero_of_not_pos hn
      subst n
      have er : fullRate U A = pgpRate A := by
        funext S
        simp [fullRate, pgpRate, fullDet, groupDet]
      rw [fullCapacity, pgpCapacity, er]
  refine ⟨?_, ?_, hc, ?_⟩
  · intro i
    simp only [← Matrix.mul_assoc, hu.2.1 i, Matrix.one_mul]
  · intro i j hij
    simp only [← Matrix.mul_assoc, hu.2.2 i j hij, Matrix.zero_mul]
  · obtain ⟨S, hs, hsmax, hb⟩ := optimizer U A hp
    refine ⟨S, hs, hsmax, isMaxOn_iff.mpr ?_⟩
    intro T ht
    calc
      pgpRate A T ≤ pgpCapacity A P := le_csSup hb ⟨T, ht, rfl⟩
      _ = fullCapacity U A P := hc.symm
      _ ≤ fullRate U A S := by
        refine csSup_le ⟨_, S, hs, rfl⟩ ?_
        rintro _ ⟨V, hv, rfl⟩
        exact isMaxOn_iff.mp hsmax V hv
      _ ≤ pgpRate A S := pointwiseBound hu A hs

theorem solution : Audit.A10728.claim_1 ↔ Audit.A10728s1.claim_1 :=
  ⟨forward, reverseBeam⟩

end Sub.S11209
