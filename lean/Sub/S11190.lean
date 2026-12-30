import Audit.A10800
import Audit.A10800s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11190

open Matrix


theorem sfRankIff {m k : ℕ} {F : Type} [Field F] (A : Matrix (Fin m) (Fin k) F) :
    A.rank = k ↔ Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, Matrix.rank_eq_finrank_span_cols, eq_comm]

-- Split an equality of complex measurements into two real equalities.
theorem sfComponent {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (p : ℂ →+ ℝ)
    (hp : ∀ (r : ℝ) (z : ℂ), p ((r : ℂ) * z) = r * p z) (x : Fin k → ℂ) :
    p ∘ ((A.map Complex.ofReal) *ᵥ x) = A *ᵥ (p ∘ x) := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, hp]

theorem sfRank {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (ha : A.rank = k) :
    (A.map Complex.ofReal).rank = k := by
  have hinj := (sfRankIff A).mp ha
  apply (sfRankIff _).mpr
  intro x y hxy
  have part (p : ℂ →+ ℝ) (hp : ∀ (r : ℝ) (z : ℂ), p ((r : ℂ) * z) = r * p z) :
      p ∘ x = p ∘ y := by
    apply hinj
    rw [← sfComponent A p hp, ← sfComponent A p hp, hxy]
  funext j
  exact Complex.ext (congrFun (part Complex.reAddGroupHom Complex.re_ofReal_mul) j)
    (congrFun (part Complex.imAddGroupHom Complex.im_ofReal_mul) j)

noncomputable def sfShear {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
  (Matrix.fromBlocks 1 0 B 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem sfUnit {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) : IsUnit (sfShear B) := by
  have hv : sfShear (-B) * sfShear B = 1 := by
    unfold sfShear
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hv)

theorem sfSample {n m k : ℕ} (hkn : k < n) (hK : k < n + m)
    (V : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10800.samplingMatrix (Fin.natAdd n : Fin m → Fin (n + m)) *
      Audit.A10800.firstColumns (sfShear ((Ψ * V).map Complex.ofReal)) ⟨k, hK⟩ =
      (Ψ * V.submatrix id (Fin.castLE hkn.le)).map Complex.ofReal := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Audit.A10800.samplingMatrix, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (sfShear ((Ψ * V).map Complex.ofReal))
      (Fin.natAdd n i) (Fin.castAdd m (Fin.castLE hkn.le j)) = _
  rw [sfShear, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁]
  rfl

theorem sfRealPart {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin k) (Fin m) ℂ)
    (hw : W * A.map Complex.ofReal = 1) : W.map Complex.re * A = 1 := by
  apply Matrix.ext
  intro i j
  have hij := congrArg Complex.reAddGroupHom (congrFun (congrFun hw i) j)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Complex.coe_reAddGroupHom,
    Complex.re_mul_ofReal, Matrix.one_apply] at hij
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.re] using hij


theorem samplerForward (h : Audit.A10800.claim_1) : Audit.A10800s1.claim_1 := by
  intro n m k _hm hkn V Ψ Vk _hV hr
  have hM : m < n + m := Nat.lt_add_of_pos_left (Nat.zero_lt_of_lt hkn)
  have hK : k < n + m := Nat.lt_of_lt_of_le hkn (Nat.le_add_right _ _)
  let B := (Ψ * V).map Complex.ofReal
  have hs := h (n + m) ⟨m, hM⟩ ⟨k, hK⟩ (sfShear B) (Fin.natAdd n) (sfUnit B)
  have he : Audit.A10800.samplingMatrix (Fin.natAdd n : Fin m → Fin (n + m)) *
      Audit.A10800.firstColumns (sfShear B) ⟨k, hK⟩ = (Ψ * Vk).map Complex.ofReal :=
    sfSample hkn hK V Ψ
  rw [he] at hs
  obtain ⟨W, hw⟩ := (hs (sfRank (Ψ * Vk) hr)).1
  have hu := sfRealPart (Ψ * Vk) W hw
  refine ⟨W.map Complex.re, by rw [Matrix.mul_assoc, hu], ?_⟩
  rintro x ⟨c, rfl⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem sbRank {m k : ℕ} {F : Type} [Field F] (A : Matrix (Fin m) (Fin k) F) :
    A.rank = k ↔ Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, Fintype.card_fin, Matrix.rank_eq_finrank_span_cols, eq_comm]

theorem sbReSum {k : ℕ} (f : Fin k → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reAddGroupHom f Finset.univ

theorem sbImSum {k : ℕ} (f : Fin k → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
  map_sum Complex.imAddGroupHom f Finset.univ

-- Real coordinates precede imaginary coordinates in both spaces.
noncomputable def sbBlock {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    Matrix (Fin (m+m)) (Fin (k+k)) ℝ :=
  Matrix.of (Fin.append
    (fun i => Fin.append (fun j => (A i j).re) (fun j => -(A i j).im))
    (fun i => Fin.append (fun j => (A i j).im) (fun j => (A i j).re)))

def sbPack {k : ℕ} (x : Fin (k+k) → ℝ) : Fin k → ℂ :=
  fun i => ⟨x (Fin.castAdd k i), x (Fin.natAdd k i)⟩

theorem sbPackInj {k : ℕ} : Function.Injective (@sbPack k) := by
  intro x y h
  funext i
  refine Fin.addCases (motive := fun j => x j = y j) ?_ ?_ i
  · intro j
    exact congrArg Complex.re (congrFun h j)
  · intro j
    exact congrArg Complex.im (congrFun h j)

theorem sbBlockVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (x : Fin (k+k) → ℝ) :
    A *ᵥ sbPack x = sbPack (sbBlock A *ᵥ x) := by
  funext i
  apply Complex.ext
  · simp only [mulVec, dotProduct, sbPack, sbReSum, Complex.mul_re, Finset.sum_add_distrib,
      Fin.sum_univ_add, sbBlock, Matrix.of_apply, Fin.append_left, Fin.append_right,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · simp only [mulVec, dotProduct, sbPack, sbImSum, Complex.mul_im, Finset.sum_add_distrib,
      Fin.sum_univ_add, sbBlock, Matrix.of_apply, Fin.append_left, Fin.append_right]
    exact add_comm _ _

theorem sbBlockRank {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (hr : A.rank = k) :
    (sbBlock A).rank = k+k := by
  apply (sbRank _).mpr
  intro x y hxy
  apply sbPackInj
  apply (sbRank A).mp hr
  rw [sbBlockVec, sbBlockVec, hxy]

-- Pad the measurement with zero columns and use the identity as the real basis.
theorem sbLift (h : Audit.A10800s1.claim_1) {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (hr : B.rank = k) : ∃ L : Matrix (Fin k) (Fin m) ℝ, L * B = 1 := by
  let n := m + k + 1
  have hm : m < n := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have hk : k < n := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  let Ψ : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j => if hj : j.val < k then B i ⟨j.val, hj⟩ else 0
  let V : Matrix (Fin n) (Fin n) ℝ := 1
  let W : Matrix (Fin n) (Fin k) ℝ := fun i j => V i (Fin.castLE hk.le j)
  have e : Ψ * W = B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp [W, V, Matrix.one_apply, Ψ]
  obtain ⟨L, he, _⟩ := h n m k hm hk V Ψ (by simp [V])
    (show (Ψ * W).rank = k by rw [e, hr])
  change L * Ψ * W = 1 at he
  rw [Matrix.mul_assoc, e] at he
  exact ⟨L, he⟩

-- The top block [C D] yields C Re(A) + D Im(A) = I and -C Im(A) + D Re(A) = 0.
theorem sbExtract {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (L : Matrix (Fin (k+k)) (Fin (m+m)) ℝ) (h : L * sbBlock A = 1) :
    ∃ U : Matrix (Fin k) (Fin m) ℂ, U * A = 1 := by
  let C : Matrix (Fin k) (Fin m) ℝ := fun i j => L (Fin.castAdd k i) (Fin.castAdd m j)
  let D : Matrix (Fin k) (Fin m) ℝ := fun i j => L (Fin.castAdd k i) (Fin.natAdd m j)
  refine ⟨Matrix.of (fun i j => (⟨C i j, -D i j⟩ : ℂ)), ?_⟩
  apply Matrix.ext
  intro i j
  have diag := congrFun (congrFun h (Fin.castAdd k i)) (Fin.castAdd k j)
  have off := congrFun (congrFun h (Fin.castAdd k i)) (Fin.natAdd k j)
  have disj : Fin.castAdd k i ≠ Fin.natAdd k j := by
    intro e
    have he : i.val = k + j.val := congrArg Fin.val e
    exact Nat.not_le.mpr i.isLt ((Nat.le_add_right k j.val).trans he.ge)
  simp only [Matrix.mul_apply, Fin.sum_univ_add, sbBlock, Matrix.of_apply, Fin.append_left,
    Fin.append_right, Matrix.one_apply, (Fin.castAdd_injective k k).eq_iff, disj, ite_false,
    mul_neg, Finset.sum_neg_distrib] at diag off
  apply Complex.ext
  · simp only [Matrix.mul_apply, Matrix.of_apply, sbReSum, Complex.mul_re, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib, C, D, Matrix.one_apply, apply_ite Complex.re,
      Complex.one_re, Complex.zero_re]
    exact diag
  · simp only [Matrix.mul_apply, Matrix.of_apply, sbImSum, Complex.mul_im, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, C, D, Matrix.one_apply, apply_ite Complex.im,
      Complex.one_im, Complex.zero_im, ite_self]
    simpa only [neg_add_rev, neg_neg, neg_zero, add_comm] using congrArg Neg.neg off

-- Restrict the inverse transform to its low-frequency support.
open Audit.A10800 in
theorem sbRange {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) (hV : IsUnit V)
    (x : Fin N → ℂ) (hx : bandlimited V K x) :
    ∃ c : Fin K.val → ℂ, x = firstColumns V K *ᵥ c := by
  let f := Fin.castLE K.isLt.le
  let y := graphFourier V x
  refine ⟨fun i => y (f i), ?_⟩
  have e : V *ᵥ y = x := by
    unfold y graphFourier
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det V).mp hV),
      Matrix.one_mulVec]
  refine e.symm.trans ?_
  funext i
  change (∑ j, V i j * y j) = ∑ j, V i (f j) * y (f j)
  symm
  refine Fintype.sum_of_injective f (Fin.castLE_injective _) _ _ ?_ (fun _ => rfl)
  intro j hj
  have ge : K.val ≤ j.val := by
    apply le_of_not_gt
    intro hjk
    exact hj ⟨⟨j.val, hjk⟩, rfl⟩
  exact mul_eq_zero_of_right _ (hx j ge)

open Audit.A10800 in
theorem samplerBackward (h : Audit.A10800s1.claim_1) : Audit.A10800.claim_1 := by
  intro N M K V s hV hr
  let A := samplingMatrix s * firstColumns V K
  obtain ⟨L, hL⟩ := sbLift h (sbBlock A) (sbBlockRank A hr)
  refine ⟨sbExtract A L hL, ?_⟩
  intro U hu x hx
  obtain ⟨c, rfl⟩ := sbRange V K hV x hx
  rw [Matrix.mulVec_mulVec c, Matrix.mulVec_mulVec, Matrix.mul_assoc, hu,
    Matrix.mul_one]

theorem solution : Audit.A10800.claim_1 ↔ Audit.A10800s1.claim_1 := by
  exact ⟨samplerForward, samplerBackward⟩

end Sub.S11190
