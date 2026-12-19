import Mathlib
import Audit.A3222

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8055

open Audit.A3222

open Finset Matrix Polynomial
open scoped Matrix Kronecker

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

private def rises (d : J → ℕ) (A : Matrix J J ℂ) : Prop :=
  ∀ i j, i ≠ j → A i j ≠ 0 → d i < d j

private def formFor (A : Matrix J J ℂ) (z : J → ℂ) : Prop :=
  ∃ (P T : Matrix J J ℂ) (d : J → ℕ), IsUnit P ∧ A * P = P * T ∧
    (∀ i, T i i = z i) ∧ rises d T

private lemma roots_reindex {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (e : J ≃ K) :
    rdRoots (reindexAlgEquiv ℂ ℂ e A) (z ∘ e.symm) := by
  unfold rdRoots
  rw [coe_reindexAlgEquiv, charpoly_reindex, h]
  exact (Equiv.prod_comp e.symm (fun j => Polynomial.X - Polynomial.C (z j))).symm

private lemma pull_form (A : Matrix J J ℂ) (z : J → ℂ) (e : J ≃ K)
    (h : formFor (reindexAlgEquiv ℂ ℂ e A) (z ∘ e.symm)) : formFor A z := by
  let F := reindexAlgEquiv ℂ ℂ e
  obtain ⟨P,T,d,hp,he,ht,hd⟩ := h
  refine ⟨F.symm P, F.symm T, d ∘ e, hp.map F.symm, ?_, ?_, ?_⟩
  · apply F.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact he
  · intro i
    change T (e i) (e i) = z i
    rw [ht, Function.comp_apply, Equiv.symm_apply_apply]
  · intro i j hij hne
    exact hd (e i) (e j) (e.injective.ne hij) hne

private lemma eigen_column (A : Matrix J J ℂ) (z : J → ℂ) (h : rdRoots A z) (i : J) :
    ∃ P B : Matrix J J ℂ, IsUnit P ∧ A * P = P * B ∧
      ∀ j, B j i = if j = i then z i else 0 := by
  have hr : A.charpoly.IsRoot (z i) := by
    rw [Polynomial.IsRoot.def, h, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hev : Module.End.HasEigenvalue (Matrix.toLin' A) (z i) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hr
  obtain ⟨v,hv,hv0⟩ := hev.exists_hasEigenvector
  have he : A *ᵥ v = z i • v := Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h0
    exact hv0 (funext h0)
  let U := (1 : Matrix J J ℂ).updateCol j v
  have hu : U.det = v j := by
    rw [show U = _ from rfl, ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  let P := U.submatrix id (Equiv.swap i j)
  have hp : IsUnit P.det := by
    unfold P
    rw [Matrix.det_permute', hu]
    refine IsUnit.mul ?_ (isUnit_iff_ne_zero.mpr hj)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with h'|h' <;> simp [h']
  have hcol : P.col i = v := by
    funext x
    simp [P,U]
  let B := P⁻¹ * (A * P)
  refine ⟨P,B,(isUnit_iff_isUnit_det _).mpr hp, ?_, ?_⟩
  · rw [show B = _ from rfl, ← Matrix.mul_assoc P, Matrix.mul_nonsing_inv P hp, Matrix.one_mul]
  intro x
  have h1 : B.col i = P⁻¹ *ᵥ (A *ᵥ P.col i) := by
    rw [mulVec_mulVec]
    change (P⁻¹ * (A * P)).col i = (P⁻¹ * A * P).col i
    rw [Matrix.mul_assoc]
  rw [hcol, he, mulVec_smul] at h1
  have h2 : P⁻¹ *ᵥ v = (1 : Matrix J J ℂ).col i := by
    rw [← hcol]
    change (P⁻¹ * P).col i = _
    rw [nonsing_inv_mul P hp]
  have hx := congrFun h1 x
  rw [h2] at hx
  simpa [Matrix.one_apply] using hx

private lemma split_form (A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) (z : Unit ⊕ J → ℂ)
    (h : rdRoots A z)
    (ih : ∀ (D : Matrix J J ℂ) (w : J → ℂ), rdRoots D w → formFor D w) : formFor A z := by
  obtain ⟨P,B,hp,he,hc⟩ := eigen_column A z h (.inl ())
  let L : Matrix Unit Unit ℂ := diagonal (fun _ => z (.inl ()))
  let R : Matrix Unit J ℂ := B.submatrix Sum.inl Sum.inr
  let D : Matrix J J ℂ := B.submatrix Sum.inr Sum.inr
  have hh : B = Matrix.fromBlocks L R 0 D := by
    ext (i|i) (j|j)
    · cases i; cases j
      simp [L,hc]
    · rfl
    · cases j; simp [hc]
    · rfl
  have hD : rdRoots D (z ∘ Sum.inr) := by
    have hp' : P.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det P).mp hp)
    have ha := (Matrix.charpoly_eq_of_mul_eq_mul hp' he).symm
    rw [h, hh, Matrix.charpoly_fromBlocks_zero₂₁, Fintype.prod_sum_type,
      show L = _ from rfl, Matrix.charpoly_diagonal] at ha
    simp only [Fintype.prod_unique] at ha
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) ha
  obtain ⟨Q,T,d,hq,ht,hdiag,hr⟩ := ih D _ hD
  let W := Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q
  let C := Matrix.fromBlocks L (R * Q) 0 T
  have hw : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det, show W = _ from rfl, Matrix.det_fromBlocks_zero₂₁,
      det_one, one_mul]
    exact (isUnit_iff_isUnit_det Q).mp hq
  have hbc : B * W = W * C := by
    rw [hh]
    unfold W C
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [ht]
  let w : Unit ⊕ J → ℕ := Sum.elim (fun _ => 0) (fun j => d j + 1)
  refine ⟨P * W, C, w, hp.mul hw, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc A, he, Matrix.mul_assoc, hbc, Matrix.mul_assoc]
  · rintro (i|i)
    · cases i; simp [C,L]
    exact hdiag i
  · rintro (i|i) (j|j) hij hn
    · exact (hij (by cases i; cases j; rfl)).elim
    · exact Nat.succ_pos _
    · exact (hn rfl).elim
    exact Nat.succ_lt_succ (hr i j (fun h => hij (congrArg Sum.inr h)) hn)

private lemma make_form_by_size (n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = n →
      ∀ (A : Matrix J J ℂ) (z : J → ℂ), rdRoots A z → formFor A z := by
  induction n with
  | zero =>
    intro J f d h A z _
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp h
    exact ⟨1,A,fun _ => 0,isUnit_one,by simp,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | succ n ih =>
    intro J f d h A z hr
    let e : J ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [h,add_comm])
    exact pull_form A z e (split_form _ _ (roots_reindex hr e) (ih (Fin n) (Fintype.card_fin n)))

private lemma make_form {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) :
    formFor A z := make_form_by_size _ J rfl A z h

private lemma roots_of_form {A T P : Matrix J J ℂ} {z : J → ℂ} {d : J → ℕ}
    (hp : IsUnit P) (he : A * P = P * T) (hd : ∀ i, T i i = z i)
    (hr : rises d T) : rdRoots A z := by
  have hp' := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hp)
  unfold rdRoots
  rw [Matrix.charpoly_eq_of_mul_eq_mul hp' he, charpoly, Matrix.det_apply',
    sum_eq_single (1 : Equiv.Perm J)]
  · simp [hd]
  · intro σ _ hσ
    refine mul_eq_zero_of_right _ ?_
    by_contra hn
    have hall := prod_ne_zero_iff.mp hn
    have ht (i : J) (hi : σ i ≠ i) : d (σ i) < d i := by
      refine hr _ _ hi ?_
      intro hx
      exact hall i (mem_univ _) (by simp [hi, hx])
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hs : (∑ j, d (σ j)) < ∑ j, d j := by
      apply sum_lt_sum
      · intro j _
        rcases eq_or_ne (σ j) j with hj|hj
        · rw [hj]
        exact (ht j hj).le
      exact ⟨i,mem_univ _,ht i hi⟩
    exact hs.ne (Equiv.sum_comp σ d)
  simp

omit [Fintype J] [DecidableEq J] in
private lemma grade_le {d : J → ℕ} {A : Matrix J J ℂ} (h : rises d A)
    (i j : J) (he : A i j ≠ 0) : d i ≤ d j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h _ _ hne he).le

omit [DecidableEq J] in
private lemma grade_mul {d : J → ℕ} {A B : Matrix J J ℂ} (h : rises d A)
    (g : rises d B) : rises d (A*B) := by
  intro i j hn he
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero he
  have h1 := left_ne_zero_of_mul hk
  have h2 := right_ne_zero_of_mul hk
  rcases eq_or_ne i k with rfl|hi
  · exact g _ _ hn h2
  exact (h _ _ hi h1).trans_le (grade_le g _ _ h2)

omit [DecidableEq J] in
private lemma diagonal_mul_grade {d : J → ℕ} {A B : Matrix J J ℂ} (h : rises d A)
    (g : rises d B) (i : J) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, sum_eq_single i]
  · intro j _ hj
    by_contra hn
    exact (h i j hj.symm (left_ne_zero_of_mul hn)).not_ge (grade_le g j i (right_ne_zero_of_mul hn))
  simp

private lemma grade_pow {d : J → ℕ} {A : Matrix J J ℂ} (h : rises d A)
    (k : ℕ) : rises d (A ^ k) ∧ ∀ i, (A ^ k) i i = A i i ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun i j hij he => (he (Matrix.one_apply_ne hij)).elim, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨grade_mul ih.1 h, fun i => ?_⟩
    rw [diagonal_mul_grade ih.1 h, ih.2, pow_succ]

omit [Fintype J] [DecidableEq J] in
private lemma grade_add {d : J → ℕ} {A B : Matrix J J ℂ} (h : rises d A) (g : rises d B) :
    rises d (A+B) := by
  intro i j hij he
  rcases eq_or_ne (A i j) 0 with h0|h0
  · exact g _ _ hij (by simpa [h0] using he)
  exact h _ _ hij h0

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
private lemma grade_kron {d : J → ℕ} {e : K → ℕ} {A : Matrix J J ℂ} {B : Matrix K K ℂ}
    (h : rises d A) (g : rises e B) : rises (fun x : J × K => d x.1 + e x.2) (A ⊗ₖ B) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ hn he
  change A i j * B k l ≠ 0 at he
  have h1 := left_ne_zero_of_mul he
  have h2 := right_ne_zero_of_mul he
  rcases eq_or_ne i j with rfl|hne
  · exact Nat.add_lt_add_left (g _ _ (fun h => hn (by rw [h])) h2) _
  exact Nat.add_lt_add_of_lt_of_le (h i j hne h1) (grade_le g _ _ h2)

omit [Fintype J] in
private lemma grade_one (d : J → ℕ) : rises d (1 : Matrix J J ℂ) :=
  fun _ _ hij h => (h (Matrix.one_apply_ne hij)).elim

theorem prove_claim_7 : Audit.A3222.claim_7 := by
  intro U W fU fW dU dW A B z w hA hB
  obtain ⟨P,T,d,hP,hAT,hT,hd⟩ := make_form hA
  obtain ⟨Q,S,e,hQ,hBS,hS,he⟩ := make_form hB
  have hp : IsUnit (P ⊗ₖ Q) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_kronecker]
    exact (((isUnit_iff_isUnit_det _).mp hP).pow _).mul (((isUnit_iff_isUnit_det _).mp hQ).pow _)
  unfold Matrix.kronecker
  constructor
  · refine roots_of_form hp ?_ ?_ (grade_kron hd he)
    · rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAT, hBS]
    intro i
    rw [kroneckerMap_apply, hT, hS]
  refine roots_of_form hp ?_ ?_ (grade_add (grade_kron hd (grade_one e))
    (grade_kron (grade_one d) he))
  · simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hAT, hBS,
      Matrix.one_mul, Matrix.mul_one]
  intro i
  simp only [Matrix.add_apply, kroneckerMap_apply, hT, hS, one_apply_eq, one_mul, mul_one]

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private noncomputable def tensorC (P : ∀ i, Matrix (X i) (X i) ℂ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ := Matrix.of fun u v => ∏ i, P i (u i) (v i)

omit [∀ i, DecidableEq (X i)] in
private lemma tensor_mul (P Q : ∀ i, Matrix (X i) (X i) ℂ) :
    tensorC P * tensorC Q = tensorC (fun i => P i * Q i) := by
  ext u v
  simp only [tensorC, Matrix.of_apply, Matrix.mul_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => P i (u i) j * Q i j (v i))).symm

omit [DecidableEq I] in
private lemma tensor_one (X : I → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    tensorC (fun i => (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  ext u v
  simp [tensorC, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

private lemma tensor_unit (P : ∀ i, Matrix (X i) (X i) ℂ) (h : ∀ i, IsUnit (P i)) :
    IsUnit (tensorC P) := by
  refine IsUnit.of_mul_eq_one (tensorC (fun i => (P i)⁻¹)) ?_
  rw [tensor_mul]
  have he (i : I) : P i * (P i)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h i))
  simp only [he, tensor_one]

private lemma commute_pow {A P T : Matrix J J ℂ} (h : A * P = P * T)
    (k : ℕ) : A ^ k * P = P * T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

omit [DecidableEq I] in
private lemma grade_tensor {T : ∀ i, Matrix (X i) (X i) ℂ}
    {d : ∀ i, X i → ℕ} (h : ∀ i, rises (d i) (T i)) (k : I → ℕ) :
    rises (fun u : ∀ i, X i => ∑ i, d i (u i)) (rdMon T k) := by
  intro u v huv he
  have hm (i : I) : (T i ^ k i) (u i) (v i) ≠ 0 :=
    prod_ne_zero_iff.mp he i (mem_univ i)
  have hg (i : I) := (grade_pow (h i) (k i)).1
  refine sum_lt_sum (fun i _ => grade_le (hg i) _ _ (hm i)) ?_
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, u i = v i from fun e => huv (funext e))
  exact ⟨i,mem_univ _,hg i _ _ hi (hm i)⟩

theorem prove_claim_8 : Audit.A3222.claim_8 := by
  intro I fI dI _ X fX dX M z h
  choose P T d hp he ht hr using fun i => make_form (h i)
  have hu := tensor_unit P hp
  have hh (k : I → ℕ) : rdMon M k * tensorC P = tensorC P * rdMon T k := by
    change tensorC (fun i => M i ^ k i) * _ = _ * tensorC (fun i => T i ^ k i)
    rw [tensor_mul, tensor_mul]
    exact congrArg tensorC (funext fun i => commute_pow (he i) (k i))
  have hd (k : I → ℕ) (u : ∀ i, X i) :
      rdMon T k u u = ∏ i, z i (u i) ^ k i := by
    refine prod_congr rfl fun i _ => ?_
    exact ((grade_pow (hr i) (k i)).2 (u i)).trans (by rw [ht])
  refine ⟨fun k => roots_of_form hu (hh k) (hd k) (grade_tensor hr k), ?_⟩
  intro q p
  refine roots_of_form (T := ∑ a, rdMon T (p a))
    (d := fun u : ∀ i, X i => ∑ i, d i (u i)) hu ?_ ?_ ?_
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    exact sum_congr rfl fun a _ => hh _
  · intro u
    rw [Matrix.sum_apply]
    exact sum_congr rfl fun a _ => hd _ _
  intro u v hne hsum
  rw [Matrix.sum_apply] at hsum
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hsum
  exact grade_tensor hr (p a) u v hne ha

open Finset Matrix
open scoped Matrix Kronecker

variable {p m n r t : ℕ} {V W : Type}

private lemma via_label {A : SgM V} {f : V → ℝ} (hf : rdLabel A f) : sgBalanced A := by
  intro k v hc
  have hp (m : ℕ) (hm : m ≤ k) :
      (∏ i ∈ range m, A (v i) (v (i+1))) = f (v 0) * f (v m) := by
    induction m with
    | zero => simpa using (hf.1 (v 0)).sq.symm
    | succ m ih =>
      rw [prod_range_succ, ih (by omega), hf.2 _ _ (hc.2.2.2 m hm)]
      calc
        _ = f (v 0) * (f (v m) * f (v m)) * f (v (m+1)) := by ring
        _ = _ := by rw [(hf.1 _).sq, mul_one]
  rw [sgProd, hp k le_rfl, hc.2.1, (hf.1 _).sq]

private lemma cart_label [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    {f : V → ℝ} {g : W → ℝ} (hf : rdLabel A f) (hg : rdLabel B g) :
    sgBalanced (sgCartesian A B) := by
  apply via_label (f := fun x => f x.1 * g x.2)
  refine ⟨fun x => (hf.1 _).mul (hg.1 _), ?_⟩
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  simp only [sgCartesian, Matrix.of_apply] at he ⊢
  by_cases h1 : i = u
  · subst u
    rw [ite_eq_left rfl] at he ⊢
    rw [hg.2 j v he]
    linear_combination -(g j * g v) * (hf.1 i).sq
  rw [ite_eq_right h1] at he ⊢
  rcases eq_or_ne j v with rfl|h2
  · rw [ite_eq_left rfl] at he ⊢
    rw [hf.2 i u he]
    linear_combination -(f i * f u) * (hg.1 j).sq
  simp [h2] at he

private lemma restrict_bal {A : SgM V} {B : SgM W} (h : sgBalanced B)
    (f : V → W) (hi : Function.Injective f)
    (he : ∀ i j, A i j = B (f i) (f j)) : sgBalanced A := by
  intro l v hv
  have hc : sgCycle B l (f ∘ v) :=
    ⟨hv.1, congrArg f hv.2.1, fun _ ha _ hb hxy => hv.2.2.1 ha hb (hi hxy),
      fun i hi' => by simpa only [he, Function.comp_apply] using hv.2.2.2 i hi'⟩
  simpa only [sgProd, Function.comp_apply, he] using h l _ hc

private lemma cart_left [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (hA : sgGraph A) (hB : sgGraph B) (v : W) (h : sgBalanced (sgCartesian A B)) :
    sgBalanced A := by
  refine restrict_bal h (fun i => (i,v)) (fun _ _ he => congrArg Prod.fst he) ?_
  intro i j
  by_cases he : i = j
  · subst j; simp [sgCartesian, hA.1, hB.1]
  simp [sgCartesian, he]

private lemma cart_right [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (u : V) (h : sgBalanced (sgCartesian A B)) : sgBalanced B := by
  exact restrict_bal h (fun j => (u,j)) (fun _ _ he => congrArg Prod.snd he)
    (by simp [sgCartesian])

variable [NeZero n] {A : SgM (Fin n)}

private def ix (n : ℕ) [NeZero n] (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (NeZero.pos _)⟩

private lemma ix_small (k : ℕ) (hk : k < n) : (ix n k).val = k := Nat.mod_eq_of_lt hk

private lemma ix_val (i : Fin n) : ix n i.val = i := Fin.ext (ix_small _ i.isLt)

private lemma ix_end (n : ℕ) [NeZero n] : ix n n = ix n 0 := by
  ext
  simp [ix]

private noncomputable def spin (A : SgM (Fin n)) (i : Fin n) : ℝ :=
  sgProd A i.val (ix n)

private def chainEdges (A : SgM (Fin n)) :=
  ∀ i j : Fin n, i.val + 1 = j.val → A i j ≠ 0

private lemma spin_step (A : SgM (Fin n)) (i j : Fin n) (hij : i.val+1 = j.val) :
    spin A j = spin A i * A i j := by
  rw [spin, spin, sgProd, sgProd, ← hij, prod_range_succ, ix_val, hij, ix_val]

private lemma spin_pm (hG : sgGraph A) (h : chainEdges A) (i : Fin n) : rdPM (spin A i) := by
  have hp (l : ℕ) (hl : l < n) : rdPM (sgProd A l (ix n)) := by
    induction l with
    | zero => exact .inl (by simp [sgProd])
    | succ l ih =>
      rw [sgProd, prod_range_succ]
      apply (ih (by omega)).mul
      have he := h (ix n l) (ix n (l+1)) (by rw [ix_small _ (by omega), ix_small _ hl])
      rcases hG.2.2 (ix n l) (ix n (l+1)) with hh|hh|hh
      · exact (he hh).elim
      · exact .inl hh
      · exact .inr hh
  exact hp _ i.isLt

private lemma path_spin (h : sgPath A r) : rdLabel A (spin A) := by
  have hc : chainEdges A := by
    intro i j hij he
    have hh := h.2.2.2.2 i j
    simp [sgNext, hij, he, show j.val + 1 ≠ i.val by omega] at hh
  have hp := spin_pm h.2.2.1 hc
  have aux (i j : Fin n) (hij : i.val + 1 = j.val) : A i j = spin A i * spin A j := by
    rw [spin_step A i j hij, ← mul_assoc, (hp i).sq, one_mul]
  refine ⟨hp, fun i j hij => ?_⟩
  by_cases hf : i.val+1 = j.val
  · exact aux i j hf
  by_cases hg : j.val+1 = i.val
  · rw [h.2.2.1.2.1 i j, aux j i hg, mul_comm]
  have hh := h.2.2.2.2 i j
  simp [sgNext, hf, hg, hij] at hh

private def nxt (i : Fin n) : Fin n := ix n (i.val + 1)

private lemma nxt_iff (i j : Fin n) :
    nxt i = j ↔ i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0 := by
  unfold nxt
  by_cases h : i.val+1 = n
  · rw [h, ix_end, Fin.ext_iff, ix_small _ (NeZero.pos n)]
    omega
  rw [Fin.ext_iff, ix_small _ (by omega)]
  omega

private lemma nxt_separate (hn : 3 ≤ n) (i j : Fin n) (hi : nxt i = j) : nxt j ≠ i := by
  rw [nxt_iff] at hi
  rw [Ne, nxt_iff]
  omega

private lemma ring_abs (h : sgRing A r) (i j : Fin n) :
    |A i j| = (if nxt i = j then (1:ℝ) else 0) + (if nxt j = i then 1 else 0) := by
  have he (x y : Fin n) : sgNext x y + (if y.val = 0 ∧ x.val + 1 = n then 1 else 0) =
      if nxt x = y then (1:ℝ) else 0 := by
    unfold sgNext
    simp only [nxt_iff]
    split_ifs <;> first | norm_num; done | omega
  rw [h.2.2.2.2, ← he i j, ← he j i]
  ring

private lemma forward_nonzero (h : sgRing A r) (i : Fin n) : A i (nxt i) ≠ 0 := by
  have hx := ring_abs h i (nxt i)
  rw [ite_eq_left rfl, ite_eq_right (nxt_separate h.1 _ _ rfl)] at hx
  intro hz
  simp [hz] at hx

private lemma ring_chain (h : sgRing A r) : chainEdges A := by
  intro i j he
  rw [← (nxt_iff i j).mpr (Or.inl he)]
  exact forward_nonzero h i

private lemma circular (h : sgRing A r) : sgCycle A n (ix n) := by
  refine ⟨h.1, ix_end n, ?_, ?_⟩
  · intro i hi j hj hh
    simpa only [ix_small i hi, ix_small j hj] using congrArg Fin.val hh
  intro i hi
  have hh := forward_nonzero h (ix n i)
  rw [nxt, ix_small i hi] at hh
  exact hh

private lemma ring_neg_count (h : sgRing A r) :
    ((range n).filter (fun i => A (ix n i) (ix n (i+1)) = -1)).card = r := by
  let C (i j : Fin n) := if A i j = -1 then (1:ℝ) else 0
  let F (i j : Fin n) := if nxt i = j then C i j else 0
  have he (i j : Fin n) : C i j = F i j + F j i := by
    by_cases hi : nxt i = j
    · simp [F, hi, nxt_separate h.1 i j hi]
    by_cases hj : nxt j = i
    · simp [F, C, hi, hj, h.2.2.1.2.1 j i]
    have hh := ring_abs h i j
    rw [ite_eq_right hi, ite_eq_right hj, zero_add, abs_eq_zero] at hh
    norm_num [F, C, hi, hj, hh]
  have htot : (∑ i, ∑ j, C i j) = 2 * ∑ i, C i (nxt i) := by
    conv_lhs => simp only [he, sum_add_distrib]
    rw [sum_comm (f := fun i j => F j i)]
    simp [F, two_mul]
  have hs : (∑ i, C i (nxt i)) = (r : ℝ) := by
    have hr : (∑ i, ∑ j, C i j) / 2 = (r : ℝ) := h.2.2.2.1
    rw [htot] at hr
    linarith
  have hfin := Fin.sum_univ_eq_sum_range (fun i =>
    if A (ix n i) (ix n (i+1)) = -1 then (1:ℝ) else 0) n
  conv_rhs at hfin => rw [← sum_filter]
  simp only [ix_val, sum_const, nsmul_eq_mul, mul_one] at hfin
  exact_mod_cast hfin.symm.trans hs

private lemma spin_cycle (h : sgRing A r) : sgProd A n (ix n) = (-1 : ℝ) ^ r := by
  rw [← ring_neg_count h, ← prod_const, prod_filter, sgProd]
  refine prod_congr rfl fun i hi => ?_
  have hne := (circular h).2.2.2 i (mem_range.mp hi)
  rcases h.2.2.1.2.2 (ix n i) (ix n (i+1)) with h'|h'|h'
  · contradiction
  · norm_num [h']
  · simp [h']

private lemma spin_forward (h : sgRing A r) (i : Fin n) :
    spin A i * A i (nxt i) = spin A (nxt i) *
      (if i.val+1 = n then (-1 : ℝ)^r else 1) := by
  change sgProd A i.val (ix n) * A i (ix n (i.val+1)) = _
  have he : sgProd A i.val (ix n) * A i (ix n (i.val+1)) =
      sgProd A (i.val+1) (ix n) := by
    rw [sgProd, sgProd, prod_range_succ, ix_val]
  rw [he]
  by_cases hi : i.val+1 = n
  · rw [hi, spin_cycle h, ite_eq_left rfl, spin, nxt, hi, ix_end]
    simp [ix, sgProd]
  rw [ite_eq_right hi, mul_one, spin, nxt, ix_small _ (by omega)]

private lemma ring_spin (h : sgRing A r) (hr : Even r) : rdLabel A (spin A) := by
  have hp := spin_pm h.2.2.1 (ring_chain h)
  have aux (i : Fin n) : A i (nxt i) = spin A i * spin A (nxt i) := by
    have he := spin_forward h i
    simp only [(sgEven r).mpr hr, ite_self, mul_one] at he
    rw [← he, ← mul_assoc, (hp i).sq, one_mul]
  refine ⟨hp, fun i j hij => ?_⟩
  by_cases he : nxt i = j
  · subst j; exact aux i
  by_cases hf : nxt j = i
  · subst i; rw [h.2.2.1.2.1, aux j, mul_comm]
  have hh := ring_abs h i j
  simp [he, hf, hij] at hh

private lemma balanced_ring_even (h : sgRing A r) (hb : sgBalanced A) : Even r :=
  (sgEven r).mp ((spin_cycle h).symm.trans (hb n (ix n) (circular h)))

private lemma spectral_complete {W : Type} [Fintype W] [DecidableEq W] {M : SgM W}
    (hm : M.IsHermitian) (f : W → ℝ) (hf : Function.Injective f)
    (he : ∀ i, ∃ x : W → ℝ, x ≠ 0 ∧ M *ᵥ x = f i • x) :
    sgSpec M = sgValues f := by
  have hn : (sgValues f).Nodup := Multiset.Nodup.map hf univ.nodup
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset hn]
    intro t ht
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨x,hx,hv⟩ := he i
    have hval : Module.End.HasEigenvalue (Matrix.toLin' M) (f i) :=
      Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr hv, hx⟩
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly] at hval
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr hval
  · simp [sgCard hm, sgValues]

private lemma path_degree (h : sgPath A r) : sgAvg A = 2-2/(n:ℝ) := by
  have h0 (i : Fin n) : i.val = 0 ↔ i = 0 := by simp
  let u : Fin n := ⟨n-1, by have := h.1; omega⟩
  have h1 (i : Fin n) : i.val + 1 = n ↔ i = u := by rw [Fin.ext_iff]; dsimp [u]; omega
  unfold sgAvg
  simp_rw [sgPdeg h, h0, h1]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, sum_ite_eq', mem_univ, ite_true,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  field_simp
  ring

private lemma path_lap (h : sgPath A r) : sgL A = (2:ℝ) • (1:SgM (Fin n)) - sgEnds n - A := by
  rw [sgL]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl|hne <;> simp [sgD, sgPdeg h, sgEnds, *]

private lemma path_sum (h : sgPath A r) (u : ℕ → ℝ) (i : Fin n) :
    (∑ j, |A i j| * u (j.val+1)) = u i.val + u (i.val+2) -
      (if i.val = 0 then u 0 else 0) - (if i.val+1 = n then u (n+1) else 0) := by
  have hp : (∑ j, sgNext i j * u (j.val+1)) =
      u (i.val+2) - (if i.val+1 = n then u (n+1) else 0) := by
    by_cases hi : i.val+1 = n
    · rw [ite_eq_left hi, show i.val+2 = n+1 by omega, sub_self]
      apply sum_eq_zero
      intro j _
      simp [sgNext, show i.val+1 ≠ j.val by omega]
    let k : Fin n := ⟨i.val+1, by omega⟩
    rw [ite_eq_right hi, sum_eq_single k]
    · simp [sgNext,k]
    · intro j _ hj
      have hne : i.val+1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [sgNext,hne]
    simp
  have hm : (∑ j, sgNext j i * u (j.val+1)) =
      u i.val - (if i.val = 0 then u 0 else 0) := by
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, hi, sub_self]
      exact sum_eq_zero fun j _ => by simp [sgNext,hi]
    let k : Fin n := ⟨i.val-1, by omega⟩
    have hk : k.val+1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
    rw [ite_eq_right hi, sum_eq_single k]
    · simp [sgNext,hk]
    · intro j _ hj
      simp [sgNext, show j.val+1 ≠ i.val by omega]
    simp
  simp only [h.2.2.2.2, add_mul, sum_add_distrib, hp, hm]
  ring

private noncomputable def wave (A : SgM (Fin n)) (u : ℕ → ℝ) (i : Fin n) : ℝ :=
  spin A i * u (i.val+1)

private lemma wave_nz (h : sgPath A r) {u : ℕ → ℝ} (hu : u 1 ≠ 0) : wave A u ≠ 0 := by
  intro hz
  have hv : wave A u 0 = 0 := congrFun hz 0
  exact mul_ne_zero ((path_spin h).1 0).nz hu hv

private lemma wave_eval (h : sgPath A r) (u : ℕ → ℝ) (i : Fin n) :
    (A *ᵥ wave A u) i = spin A i * (u i.val + u (i.val+2) -
      (if i.val = 0 then u 0 else 0) - (if i.val+1 = n then u (n+1) else 0)) := by
  rw [← path_sum h u i, Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  change A i j * (spin A j * u (j.val+1)) = _
  rcases eq_or_ne (A i j) 0 with he|he
  · simp [he]
  have hone : |A i j| = 1 := by
    rcases (h.2.2.1.2.2 i j).resolve_left he with hx|hx <;> simp [hx]
  rw [hone, (path_spin h).2 i j he,
    mul_assoc (spin A i), ← mul_assoc (spin A j), ((path_spin h).1 j).sq]

omit [NeZero n] in
private lemma sg_index_range (i : Fin n) : 0 < sgI i ∧ sgI i ≤ (n:ℝ) := by
  unfold sgI
  exact ⟨by positivity, by exact_mod_cast (show i.val+1 ≤ n by omega)⟩

omit [NeZero n] in
private lemma angle_range (i : Fin n) {d : ℝ} (hd : (n:ℝ) ≤ d) :
    0 < Real.pi * sgI i / d ∧ Real.pi * sgI i / d ≤ Real.pi := by
  obtain ⟨h1,h2⟩ := sg_index_range i
  have h3 := h1.trans_le (h2.trans hd)
  exact ⟨by positivity, (div_le_iff₀ h3).mpr (mul_le_mul_of_nonneg_left (h2.trans hd) Real.pi_pos.le)⟩

omit [NeZero n] in
private lemma cos_order {d : ℝ} (hd : (n:ℝ) ≤ d) :
    StrictAnti (fun i : Fin n => Real.cos (Real.pi * sgI i / d)) := by
  intro i j hij
  have hi := angle_range i hd
  have hj := angle_range j hd
  have hp := (sg_index_range i).1.trans_le ((sg_index_range i).2.trans hd)
  apply Real.strictAntiOn_cos ⟨hi.1.le,hi.2⟩ ⟨hj.1.le,hj.2⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_left (by exact_mod_cast (show i.val < j.val from hij)) _) Real.pi_pos) hp

private lemma sin_rec (a : ℝ) (k : ℕ) :
    Real.sin (k*a) + Real.sin (((k+2:ℕ):ℝ)*a) =
      2 * Real.cos a * Real.sin (((k+1:ℕ):ℝ)*a) := by
  push_cast
  rw [show (k:ℝ)*a = (k+1)*a-a by ring,
    show ((k:ℝ)+2)*a = (k+1)*a+a by ring, Real.sin_sub, Real.sin_add]
  ring

private lemma cos_rec (a : ℝ) (k : ℕ) :
    Real.cos (((k:ℝ)-1/2)*a) + Real.cos ((((k+2:ℕ):ℝ)-1/2)*a) =
      2 * Real.cos a * Real.cos ((((k+1:ℕ):ℝ)-1/2)*a) := by
  push_cast
  rw [show ((k:ℝ)-1/2)*a = (k+1-1/2)*a-a by ring,
    show ((k:ℝ)+2-1/2)*a = (k+1-1/2)*a+a by ring, Real.cos_sub, Real.cos_add]
  ring

private lemma path_adj_values (h : sgPath A r) :
    sgSpec A = sgValues (fun i : Fin n => 2 * sgPathCos i) := by
  have hin : StrictAnti (fun i : Fin n => 2 * sgPathCos i) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (cos_order (by linarith : (n:ℝ) ≤ (n:ℝ)+1) hij)
      (by norm_num : (0:ℝ) < 2)
  apply spectral_complete (sgHerm h.2.2.1) _ hin.injective
  intro i
  let a := Real.pi * sgI i / ((n:ℝ)+1)
  let u (k : ℕ) := Real.sin ((k:ℝ)*a)
  have ha : 0 < a := (angle_range i (by linarith : (n:ℝ) ≤ (n:ℝ)+1)).1
  have ha' : a < Real.pi := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr
    exact mul_lt_mul_of_pos_left (by linarith [(sg_index_range i).2]) Real.pi_pos
  have hu0 : u 0 = 0 := by simp [u]
  have hun : u (n+1) = 0 := by
    have ht : (((n+1:ℕ):ℝ)*a) = ((i.val+1:ℕ):ℝ)*Real.pi := by
      unfold a sgI
      push_cast
      field_simp
    unfold u
    rw [ht, Real.sin_nat_mul_pi]
  refine ⟨wave A u, wave_nz h ?_, ?_⟩
  · simpa [u] using (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  funext j
  have hh : u j.val + u (j.val+2) = 2 * sgPathCos i * u (j.val+1) := sin_rec a j.val
  rw [wave_eval h, hu0, hun, hh, Pi.smul_apply, wave, smul_eq_mul]
  simp only [ite_self, sub_zero]
  ring

private lemma path_lap_values (h : sgPath A r) :
    sgSpec (sgL A) = sgValues (fun i : Fin n => 2*(1+sgPC i)) := by
  have hin : StrictAnti (fun i : Fin n => 2*(1+sgPC i)) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (add_lt_add_right
      (cos_order (d := (n:ℝ)) le_rfl hij) _) (by norm_num : (0:ℝ) < 2)
  apply spectral_complete (prove_claim_44 _ _ h.2.2.1).1 _ hin.injective
  intro i
  let a := Real.pi - Real.pi * sgI i / (n:ℝ)
  let u (k : ℕ) := Real.cos (((k:ℝ)-1/2)*a)
  have ha : 0 ≤ a := sub_nonneg.mpr (angle_range i le_rfl).2
  have ha' : a < Real.pi := sub_lt_self _ (angle_range i le_rfl).1
  have hu0 : u 0 = u 1 := by
    unfold u
    rw [show (((0:ℕ):ℝ)-1/2)*a = -((((1:ℕ):ℝ)-1/2)*a) by push_cast; ring, Real.cos_neg]
  have hv : 0 < u 1 := by
    apply Real.cos_pos_of_mem_Ioo
    simp only [Nat.cast_one, Set.mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  have hun : u (n+1) = u n := by
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
    have hs : Real.sin ((n:ℝ) * a) = 0 := by
      have ht : (n:ℝ)*a = (n:ℝ)*Real.pi - ((i.val+1:ℕ):ℝ)*Real.pi := by
        unfold a sgI
        push_cast
        field_simp
      rw [ht, Real.sin_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    unfold u
    push_cast
    rw [show ((n:ℝ)+1-1/2)*a = (n:ℝ)*a+a/2 by ring,
      show ((n:ℝ)-1/2)*a = (n:ℝ)*a-a/2 by ring, Real.cos_add, Real.cos_sub, hs]
    ring
  refine ⟨wave A u, wave_nz h hv.ne', ?_⟩
  funext j
  have hrec : u j.val + u (j.val+2) = 2 * (-sgPC i) * u (j.val+1) := by
    have h0 : Real.cos a = -sgPC i := Real.cos_pi_sub _
    rw [← h0]
    exact cos_rec a j.val
  have hh (b : Prop) [Decidable b] (x y : ℝ) (hb : b → x = y) :
      (if b then x else 0) = (if b then (1:ℝ) else 0) * y := by
    split <;> simp_all
  have h1 := hh (j.val=0) (u 0) (u (j.val+1)) (fun he => by rw [he]; exact hu0)
  have h2 := hh (j.val+1=n) (u (n+1)) (u (j.val+1)) (fun he => by rw [he]; exact hun)
  rw [sgL, Matrix.sub_mulVec, Pi.sub_apply, sgD, Matrix.mulVec_diagonal, sgPdeg h,
    wave_eval h, hrec, h1, h2, Pi.smul_apply, wave, smul_eq_mul]
  ring

private lemma path_sign (i : Fin n) :
    (sgLast i → 2*(1+sgPC i) = 0) ∧ (¬sgLast i → 0 < 2*(1+sgPC i)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  constructor
  · intro hi
    have hx : sgI i = n := by unfold sgI; exact_mod_cast (show i.val+1 = n from hi)
    simp [sgPC, hx, hn]
  intro hi
  have hlt : sgI i < n := by
    unfold sgLast at hi
    unfold sgI
    exact_mod_cast (show i.val+1 < n by omega)
  have hp : (n:ℝ) > 0 := by exact_mod_cast NeZero.pos n
  have ha := angle_range i (le_refl (n:ℝ))
  have hc : Real.cos Real.pi < sgPC i :=
    Real.strictAntiOn_cos ⟨ha.1.le,ha.2⟩ ⟨Real.pi_pos.le,le_rfl⟩
      ((div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left hlt Real.pi_pos))
  rw [Real.cos_pi] at hc
  linarith

theorem prove_claim_23 : Audit.A3222.claim_23 := by
  intro n r A h
  let : NeZero n := ⟨h.1.ne'⟩
  exact ⟨path_degree h, path_adj_values h, path_lap h, path_lap_values h, path_sign⟩

private noncomputable def phase (r : ℕ) (i : Fin n) : ℝ :=
  (2 * sgI i - ↑(r%2))*Real.pi / (n:ℝ)

private noncomputable def waveRoot (r : ℕ) (i : Fin n) : ℂ :=
  Complex.exp ((phase r i : ℂ) * Complex.I)

omit [NeZero n] in
private lemma phase_range (r : ℕ) (i : Fin n) :
    0 < phase r i ∧ phase r i ≤ 2 * Real.pi := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : 1 ≤ sgI i := by unfold sgI; simp
  have hr : ((r%2 : ℕ):ℝ) ≤ 1 := by exact_mod_cast (show r%2 ≤ 1 by omega)
  have hp : 0 < 2 * sgI i - (↑(r%2) : ℝ) := by linarith
  unfold phase
  refine ⟨by positivity,(div_le_iff₀ hn).mpr ?_⟩
  rw [mul_right_comm (2:ℝ) Real.pi]
  exact mul_le_mul_of_nonneg_right (by linarith [(sg_index_range i).2,
    (Nat.cast_nonneg (r%2) : (0:ℝ) ≤ ↑(r%2))]) Real.pi_pos.le

omit [NeZero n] in
private lemma root_inj (r : ℕ) : Function.Injective (waveRoot (n := n) r) := by
  intro i j h
  have hi := phase_range r i
  have hj := phase_range r j
  have hs : Complex.exp (((phase r i - Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((phase r j - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul,
      Complex.exp_sub, Complex.exp_sub]
    exact congrArg (· / Complex.exp (Real.pi * Complex.I)) h
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simp; linarith [hi.1]) (by simp; linarith [hi.2])
    (by simp; linarith [hj.1]) (by simp; linarith [hj.2]) hs
  have hx : phase r i = phase r j :=
    sub_left_inj.mp (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hm := mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hn).mp hx)
  unfold sgI at hm
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

omit [NeZero n] in
private lemma root_power (r : ℕ) (i : Fin n) : waveRoot r i ^ n = (-1:ℂ)^r := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have he : (n:ℂ) * ((phase r i : ℂ) * Complex.I) =
      ((i.val+1 : ℕ):ℂ) * (2 * Real.pi * Complex.I) -
      ((r%2 : ℕ):ℂ) * ((Real.pi:ℂ) * Complex.I) := by
    unfold phase sgI
    push_cast
    field_simp
  rw [waveRoot, ← Complex.exp_nat_mul, he, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hr : (-1:ℂ) ^ r = (-1:ℂ) ^ (r%2) := by
    conv_lhs => rw [← Nat.mod_add_div r 2, pow_add, pow_mul]
    norm_num
  rw [hr]
  rcases Nat.mod_two_eq_zero_or_one r with h|h <;> norm_num [h]

omit [NeZero n] in
private lemma root_pair (r : ℕ) (i : Fin n) :
    waveRoot r i + (waveRoot r i)⁻¹ = ((2 * sgRC r i : ℝ) : ℂ) := by
  rw [waveRoot, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    sgRC, Complex.ofReal_cos]
  change _ = 2 * Complex.cos (phase r i)
  rw [Complex.cos]
  simp only [neg_mul]
  ring

omit [NeZero n] in
private lemma ring_sign (r : ℕ) (i : Fin n) :
    (sgLast i ∧ Even r → 2*(1-sgRC r i) = 0) ∧
    (¬(sgLast i ∧ Even r) → 0 < 2*(1-sgRC r i)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have ht : phase r i = 2 * Real.pi ↔ sgLast i ∧ Even r := by
    rw [phase, div_eq_iff hn.ne', mul_right_comm (2:ℝ) Real.pi,
      mul_left_inj' Real.pi_ne_zero, sgI, sgLast, Nat.even_iff]
    constructor
    · intro he
      have hq : 2*(i.val+1) = 2*n + r%2 := by
        exact_mod_cast (show (2:ℝ)*(i.val+1) = 2*n + ((r%2:ℕ):ℝ) by linarith)
      omega
    rintro ⟨h1,h2⟩
    rw [h2,Nat.cast_zero, sub_zero, ← Nat.cast_add_one, h1]
  change (sgLast i ∧ Even r → 2*(1-Real.cos (phase r i)) = 0) ∧
    (¬(sgLast i ∧ Even r) → 0 < 2*(1-Real.cos (phase r i)))
  constructor
  · intro he
    rw [ht.mpr he, Real.cos_two_pi]
    norm_num
  intro he
  have ha := phase_range r i
  have hlt := lt_of_le_of_ne ha.2 (mt ht.mp he)
  have hne := mt (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ha.1, Real.pi_pos]) hlt).mp ha.1.ne'
  exact mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hne))

private lemma next_permutation : Function.Bijective (nxt (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro i j he
  have h1 := (nxt_iff i (nxt j)).mp he
  have h2 := (nxt_iff j (nxt j)).mp rfl
  omega

private noncomputable def waves (A : SgM (Fin n)) (r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (spin A i : ℂ)) * (vandermonde (waveRoot r)).transpose

private lemma waves_entry (A : SgM (Fin n)) (r : ℕ) (i j : Fin n) :
    waves A r i j = spin A i * waveRoot r j ^ i.val := by
  rw [waves, Matrix.diagonal_mul, transpose_apply, vandermonde_apply]

private lemma waves_det (h : sgRing A r) : (waves A r).det ≠ 0 := by
  rw [waves, det_mul, det_diagonal, det_transpose]
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (det_vandermonde_ne_zero_iff.mpr (root_inj _))
  intro i _
  exact_mod_cast (spin_pm h.2.2.1 (ring_chain h) i).nz

private lemma waves_shift (h : sgRing A r) (i j : Fin n) :
    waves A r (nxt i) j = waveRoot r j * ((A i (nxt i) : ℂ) * waves A r i j) := by
  rw [waves_entry, waves_entry]
  have hh : (spin A i : ℂ) * A i (nxt i) =
      spin A (nxt i) * (if i.val+1 = n then (-1:ℂ)^r else 1) := by
    have ht := congrArg Complex.ofReal (spin_forward h i)
    split_ifs at ht ⊢ <;> push_cast at ht <;> exact ht
  have hz : ((-1:ℂ)^r) * ((-1:ℂ)^r) = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((spin A i : ℂ) * A i (nxt i)) * waveRoot r j ^ (i.val+1) := by
      rw [hh]
      by_cases he : i.val+1 = n
      · have hv : (nxt i).val = 0 := by rw [nxt, he, ix_end, ix_small _ (NeZero.pos _)]
        rw [ite_eq_left he, he, hv, pow_zero, root_power, mul_assoc, hz]
      rw [ite_eq_right he, mul_one, show (nxt i).val = i.val+1 from ix_small _ (by omega)]
    _ = _ := by rw [pow_succ]; ring

private lemma waves_eigen (h : sgRing A r) (i j : Fin n) :
    (∑ k, (A i k : ℂ) * waves A r k j) =
      waves A r i j * ((2 * sgRC r j : ℝ) : ℂ) := by
  let v := waves A r i j
  let z := waveRoot r j
  have hterm (k : Fin n) : (A i k : ℂ) * waves A r k j =
      (if nxt i = k then z * v else 0) + (if nxt k = i then z⁻¹ * v else 0) := by
    rcases eq_or_ne (nxt i) k with rfl|h1
    · have hs : (A i (nxt i) : ℂ) * A i (nxt i) = 1 := by
        have hpm : rdPM (A i (nxt i)) := (h.2.2.1.2.2 i _).resolve_left (forward_nonzero h i)
        exact_mod_cast hpm.sq
      rw [ite_eq_left rfl, ite_eq_right (nxt_separate h.1 _ _ rfl), add_zero, waves_shift h]
      change _ = waveRoot r j * waves A r i j
      linear_combination waveRoot r j * waves A r i j * hs
    rw [ite_eq_right h1, zero_add]
    rcases eq_or_ne (nxt k) i with h2|h2
    · rw [ite_eq_left h2, h.2.2.1.2.1 i k]
      have hh := waves_shift h k j
      rw [h2] at hh
      change _ = (waveRoot r j)⁻¹ * waves A r i j
      rw [hh, inv_mul_cancel_left₀ (show waveRoot r j ≠ 0 from Complex.exp_ne_zero _)]
    have hz := ring_abs h i k
    rw [ite_eq_right h1, ite_eq_right h2, zero_add, abs_eq_zero] at hz
    simp [h2, hz]
  have hback : (∑ k : Fin n, if nxt k = i then z⁻¹ * v else 0) = z⁻¹ * v := by
    let e := Equiv.ofBijective (nxt (n := n)) next_permutation
    have hh := Equiv.sum_comp e (fun k => if k = i then z⁻¹ * v else 0)
    exact hh.trans (by simp)
  simp_rw [hterm]
  rw [sum_add_distrib, hback, ← root_pair]
  simp only [sum_ite_eq, mem_univ, ite_true]
  dsimp [v,z]
  ring

private lemma ring_roots (h : sgRing A r) :
    rdRoots (A.map Complex.ofRealHom) (fun i : Fin n => ((2 * sgRC r i : ℝ) : ℂ)) := by
  let f (i : Fin n) : ℂ := (2 * sgRC r i : ℝ)
  have he : A.map Complex.ofRealHom * waves A r = waves A r * diagonal f := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    exact waves_eigen h i j
  exact (Matrix.charpoly_eq_of_mul_eq_mul (waves_det h) he).trans (Matrix.charpoly_diagonal f)

private lemma complex_spec {W : Type} [Fintype W] [DecidableEq W]
    {M : SgM W} (f : W → ℝ)
    (h : rdRoots (M.map Complex.ofRealHom) (fun i => (f i : ℂ))) : sgSpec M = sgValues f := by
  have hp : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (f i)) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← Matrix.charpoly_map, h, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [sgSpec, hp]
  have hh := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map f)
  rw [Multiset.map_map] at hh
  exact hh

theorem prove_claim_24 : Audit.A3222.claim_24 := by
  intro n r A h
  let : NeZero n := ⟨by have := h.1; omega⟩
  have hs := complex_spec (fun i : Fin n => 2 * sgRC r i) (ring_roots h)
  have hl : sgL A = (2:ℝ) • (1:SgM (Fin n)) - A := by
    rw [sgL]
    congr 1
    ext i j
    rcases eq_or_ne i j with rfl|hne <;> simp [sgD, sgRdeg h, *]
  refine ⟨hs,hl,?_,ring_sign r⟩
  rw [hl, sgRef A (sgHerm h.2.2.1), hs, sgValues, sgValues, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  ring

private lemma product_hermitian {m n : ℕ} {A : SgM (Fin m)} {B : SgM (Fin n)}
    (ha : sgGraph A) (hb : sgGraph B) : (sgCartesian A B).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.conjTranspose_apply, star_trivial, sgCartesian, Matrix.of_apply]
  by_cases hi : i = k
  · subst k
    simp [hb.2.1 l j]
  simp [hi, Ne.symm hi, ha.2.1 k i, eq_comm]

theorem prove_claim_29 : Audit.A3222.claim_29 := by
  intro m n r s A B ha hb G x y
  let : NeZero m := ⟨by have := ha.1; omega⟩
  let : NeZero n := ⟨by have := hb.1; omega⟩
  have hk := (prove_claim_7 _ _ _ _ _ _ (ring_roots ha) (ring_roots hb)).2
  have he : G.map Complex.ofRealHom =
      Matrix.kronecker (A.map Complex.ofRealHom) (1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin m) (Fin m) ℂ) (B.map Complex.ofRealHom) := by
    dsimp only [G]
    rw [sgCartMat B ha.2.2.1]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hs : sgSpec G = sgValues (fun p => 2*x p) := by
    apply complex_spec
    rw [he]
    have hf : (fun p => ((2*x p : ℝ) : ℂ)) =
        (fun p : Fin m × Fin n => ((2 * sgRC r p.1 : ℝ) : ℂ) + ((2 * sgRC s p.2 : ℝ) : ℂ)) := by
      funext p
      simp [x,mul_add]
    rw [hf]
    exact hk
  have hh := product_hermitian ha.2.2.1 hb.2.2.1
  have hl : sgL G = (4:ℝ) • (1 : SgM (Fin m × Fin n)) - G := by
    have ht := prove_claim_28 m n r s A B ha hb
    dsimp only [G]
    rw [ht.2, sub_sub, ← ht.1]
  have hls : sgSpec (sgL G) = sgValues y := by
    rw [hl, sgRef _ hh, hs, sgValues, Multiset.map_map]
    rfl
  have hAvg : sgAvg G = 4 := by
    have hk' : ∀ v, sgDeg G v = 4 := prove_claim_72 m n r s A B ha hb
    rw [sgAvg]
    simp only [hk', sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    field_simp
  have heng : sgEnergy G = sgLE G := by
    rw [sgEnergy, sgLE, hAvg, hl, sgRef _ hh, Multiset.map_map]
    simp [G]
  refine ⟨hs,hls,?_,heng,?_⟩
  · intro p
    have h1 := ring_sign r p.1
    have h2 := ring_sign s p.2
    dsimp only [sgEndPair, y, x]
    constructor
    · rintro ⟨⟨h3,h4⟩,h5,h6⟩
      linarith [h1.1 ⟨h3,h5⟩, h2.1 ⟨h4,h6⟩]
    intro hno
    by_cases h3 : sgLast p.1 ∧ Even r
    · have h4 : ¬ (sgLast p.2 ∧ Even s) :=
        fun hh' => hno ⟨⟨h3.1,hh'.1⟩,h3.2,hh'.2⟩
      linarith [h1.1 h3, h2.2 h4]
    by_cases h4 : sgLast p.2 ∧ Even s
    · linarith [h1.2 h3, h2.1 h4]
    linarith [h1.2 h3, h2.2 h4]
  rw [← heng, sgEnergy, hs, sgValues, Multiset.map_map]
  change (∑ i, |2*x i|) = _
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← Finset.mul_sum,
    Fintype.sum_prod_type]

end Sub.S8055
