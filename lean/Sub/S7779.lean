import Mathlib
import Audit.A1682

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7779

open Audit.A1682

open Matrix

variable {J₀ K₀ : Type} [Fintype J₀] [DecidableEq J₀] [Field K₀]

def Generates (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) : Prop :=
  ∀ U : Submodule K₀ (J₀ → K₀), x ∈ U → (∀ u ∈ U, A *ᵥ u ∈ U) → U = ⊤

noncomputable def orbitSpan (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) (m : ℕ) :
    Submodule K₀ (J₀ → K₀) :=
  Submodule.span K₀ {u | ∃ r : ℕ, r < m ∧ A^r *ᵥ x = u}

theorem orbit_mem (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) {m r : ℕ} (h : r < m) :
    A^r *ᵥ x ∈ orbitSpan A x m := Submodule.subset_span ⟨r,h,rfl⟩

theorem orbit_jump (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) (m : ℕ) :
    orbitSpan A x m ≤ orbitSpan A x (m+1) ∧
    ∀ u ∈ orbitSpan A x m, A *ᵥ u ∈ orbitSpan A x (m+1) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    exact orbit_mem A x (by omega)
  change orbitSpan A x m ≤ (orbitSpan A x (m+1)).comap A.mulVecLin
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,rfl⟩
  change A *ᵥ A^r *ᵥ x ∈ orbitSpan A x (m+1)
  rw [Matrix.mulVec_mulVec,← pow_succ']
  exact orbit_mem A x (by omega)

theorem orbit_full {A : Matrix J₀ J₀ K₀} {x : J₀ → K₀} (gen : Generates A x) :
    orbitSpan A x (Fintype.card J₀) = ⊤ := by
  have growth (m : ℕ) : orbitSpan A x m = ⊤ ∨ m ≤ Module.finrank K₀ (orbitSpan A x m) := by
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ih =>
      obtain ⟨inc,step⟩ := orbit_jump A x m
      rcases inc.eq_or_lt with e|lt
      · left
        have h : x ∈ orbitSpan A x (m+1) := by
          simpa using orbit_mem A x (show 0 < m+1 by omega)
        exact gen _ h (by rw [← e] at step ⊢; exact step)
      rcases ih with top|dim
      · exact (not_top_lt (top ▸ lt)).elim
      right
      exact dim.trans_lt (Submodule.finrank_lt_finrank_of_lt lt)
  rcases growth (Fintype.card J₀) with t|dim
  · exact t
  apply Submodule.eq_top_of_finrank_eq
  refine (Submodule.finrank_le _).antisymm ?_
  rw [Module.finrank_pi]
  exact dim

theorem cyclic_det (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀)
    (W : Matrix J₀ J₀ K₀) (col : ∀ i j, W i j = (A^(Fintype.equivFin J₀ j).val *ᵥ x) i) :
    W.det ≠ 0 ↔ Generates A x := by
  have r : LinearMap.range W.mulVecLin = orbitSpan A x (Fintype.card J₀) := by
    rw [Matrix.range_mulVecLin,orbitSpan]
    congr 1
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,(Fintype.equivFin J₀ j).isLt,funext (fun i => (col i j).symm)⟩
    rintro ⟨j,hj,rfl⟩
    refine ⟨(Fintype.equivFin J₀).symm ⟨j,hj⟩,?_⟩
    funext i
    change W i _ = _
    rw [col,Equiv.apply_symm_apply]
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  change Function.Surjective W.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top,r]
  refine ⟨?_,orbit_full⟩
  intro eq U start step
  apply top_unique
  rw [← eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  clear hk
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    exact step _ ih

theorem cyclic_iff {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (A : Matrix J₀ J₀ ℝ) (x : J₀ → ℝ) : isControllableMat A x ↔ Generates A x :=
  cyclic_det A x _ fun _ _ => rfl

open Matrix
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {A B Q : Matrix V V ℝ} {x y : V → ℝ}

theorem matrix_fix (h : isControllableMat A x) (ha : A.IsSymm)
    (q : Commute Q A) : Qᵀ = Q := by
  let W := walkMat A x
  have unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have eq : (Wᵀ * Q) * W = (Wᵀ * Qᵀ) * W := by
    let k := fun i => (Fintype.equivFin V i).val
    have mixed (R : Matrix V V ℝ) (i j : V) :
        (Wᵀ * R * W) i j = x ⬝ᵥ (A^k i * R * A^k j) *ᵥ x := by
      rw [Matrix.mul_assoc]
      change (A^k i *ᵥ x) ⬝ᵥ (R *ᵥ A^k j *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x (A^k i),
        ← Matrix.mulVec_transpose,Matrix.transpose_pow,ha.eq]
    have sym : (Wᵀ * Q * W)ᵀ = Wᵀ * Q * W := by
      ext i j
      rw [Matrix.transpose_apply,mixed,mixed,← (q.pow_right (k j)).eq,
        ← (q.pow_right (k i)).eq,Matrix.mul_assoc,Matrix.mul_assoc,← pow_add,← pow_add,
        Nat.add_comm (k i)]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc] at sym
    exact sym.symm
  have t : IsUnit Wᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
    exact unit
  exact (t.mul_left_cancel (unit.mul_right_cancel eq)).symm

theorem krylov_transform (q : SemiconjBy Q A B)
    (h : isControllableMat A x) (v : Q *ᵥ x = y) :
    walkMat B y * (walkMat A x)⁻¹ = Q := by
  have e : Q * walkMat A x = walkMat B y := by
    ext i j
    let k := (Fintype.equivFin V j).val
    change (Q *ᵥ A^k *ᵥ x) i = (B^k *ᵥ y) i
    rw [Matrix.mulVec_mulVec,(q.pow_right k).eq,← Matrix.mulVec_mulVec,v]
  rw [← e,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_one]

-- Lemma 4.6. The intertwiner transports each walk column separately.
theorem prove_claim_11 : Audit.A1682.claim_11 := by
  intro n _ X Y _ _ S T iso h _
  obtain ⟨L,unit,same,vec⟩ := iso
  have inv : L⁻¹ = Lᵀ := Matrix.inv_eq_right_inv unit
  have q : SemiconjBy L (X.adjMatrix ℝ) (Y.adjMatrix ℝ) := by
    rw [SemiconjBy,← same,Matrix.mul_assoc, mul_eq_one_comm.mp unit,Matrix.mul_one]
  have e := krylov_transform q h vec
  dsimp only
  rw [e,inv]
  exact ⟨unit,same,vec⟩

-- Corollary 4.7. The commutant of a symmetric matrix with a cyclic vector is symmetric.
theorem prove_claim_12 : Audit.A1682.claim_12 := by
  intro n _ X _ S T iso h _
  obtain ⟨L,unit,same,vec⟩ := iso
  have c : Commute L (X.adjMatrix ℝ) := by
    change L * X.adjMatrix ℝ = X.adjMatrix ℝ * L
    conv_rhs => lhs; rw [← same]
    rw [Matrix.mul_assoc (L * _),mul_eq_one_comm.mp unit,Matrix.mul_one]
  have e := krylov_transform c h vec
  have t := matrix_fix h (X.isSymm_adjMatrix (α := ℝ)) c
  dsimp only
  rw [e,pow_two]
  exact ⟨c,by rw [t] at unit; exact unit⟩

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

-- Project an invariant space onto the old vertices. The only extra term in
-- the projected evolution is a scalar multiple of the original starting vector.
omit [DecidableEq I] [DecidableEq J] in
theorem projection_full {A : Matrix I I ℝ} {x : I → ℝ} (g : Generates A x)
    {B : Matrix J J ℝ} (p : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (step : ∀ w, ∃ t : ℝ, p (B *ᵥ w) = A *ᵥ (p w) + t • x)
    (U : Submodule ℝ (J → ℝ)) (stable : ∀ w ∈ U, B *ᵥ w ∈ U)
    (kernel : ∀ w, p w = 0 → w ∈ U) (seed : ∃ w ∈ U, p w = x) : U = ⊤ := by
  have init : x ∈ U.map p := seed
  have full : U.map p = ⊤ := by
    apply g _ init
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨t,e⟩ := step w
    have h : p (B *ᵥ w) ∈ U.map p := ⟨_,stable w hw,rfl⟩
    rw [e] at h
    simpa using (U.map p).sub_mem h ((U.map p).smul_mem t init)
  apply top_unique
  intro w _
  obtain ⟨v,hv,eq⟩ := (show p w ∈ U.map p by rw [full]; trivial)
  have m := kernel (w-v) (by rw [map_sub,eq,sub_self])
  simpa using U.add_mem m hv

def pull (f : I → J) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun w := fun i => w (f i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

open SimpleGraph
variable {X : SimpleGraph (Fin n)} [DecidableRel X.Adj] {S : Finset (Fin n)}

theorem cone_project [DecidableRel (coneGraph X S).Adj] (w : Option (Fin n) → ℝ) :
    pull some ((coneGraph X S).adjMatrix ℝ *ᵥ w) =
      X.adjMatrix ℝ *ᵥ pull some w + w none • charVec S := by
  funext i
  change ((coneGraph X S).adjMatrix ℝ *ᵥ w) (some i) = _
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fintype.sum_option,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change _ = X.adjMatrix ℝ i j * w (some j)
    rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
    by_cases a : X.Adj i j
    · simp [coneGraph,fromRel_adj,a,a.ne]
    simp [coneGraph,fromRel_adj,a,mt SimpleGraph.Adj.symm a]
  rw [SimpleGraph.adjMatrix_apply]
  simp [coneGraph,fromRel_adj,charVec,mul_comm]

-- Theorem 4.4. The new vertex generates all vectors supported at the cone tip.
theorem prove_claim_9 : Audit.A1682.claim_9 := by
  intro n _ X dx S
  let C := coneGraph X S
  let : DecidableRel C.Adj := Classical.decRel _
  let x : Option (Fin n) → ℝ := fun a => if a = none then 1 else 0
  change isControllableMat (X.adjMatrix ℝ) (charVec S) ↔ isControllableMat (C.adjMatrix ℝ) x
  rw [cyclic_iff,cyclic_iff]
  constructor
  · intro g U tip stable
    refine projection_full g (pull some) (fun w => ⟨w none,cone_project w⟩) U stable ?_ ?_
    · intro w eq
      have z : w = (w none) • x := by
        funext i
        cases i with
        | none => simp [x]
        | some i =>
          have b : w (some i) = 0 := congrFun eq i
          simp [x,b]
      rw [z]; exact U.smul_mem _ tip
    refine ⟨_,stable x tip,?_⟩
    have z : pull some x = 0 := by ext; simp [pull,x]
    rw [cone_project,z,mulVec_zero,zero_add,show x none = 1 by simp [x],one_smul]
  intro g U init stable
  let p := pull (some : Fin n → Option (Fin n))
  have all : U.comap p = ⊤ := by
    apply g
    · change p x ∈ U
      rw [show p x = 0 by ext; simp [p,pull,x]]
      exact U.zero_mem
    intro w hw
    change pull some ((coneGraph X S).adjMatrix ℝ *ᵥ w) ∈ U
    rw [cone_project]
    exact U.add_mem (stable _ hw) (U.smul_mem _ init)
  apply top_unique
  intro w _
  let y : Option (Fin n) → ℝ := (Option.elim · 0 w)
  exact (show y ∈ U.comap p by rw [all]; trivial)

variable {k : ℕ}

theorem path_project [DecidableRel (pathAttachGraph (k := k) X S).Adj]
    (hk : 1 ≤ k) (w : Fin k ⊕ Fin n → ℝ) :
    pull Sum.inr ((pathAttachGraph X S).adjMatrix ℝ *ᵥ w) =
      X.adjMatrix ℝ *ᵥ pull Sum.inr w + w (.inl ⟨k-1,by omega⟩) • charVec S := by
  funext i
  change ((pathAttachGraph X S).adjMatrix ℝ *ᵥ w) (.inr i) = _
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fintype.sum_sum_type,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change _ = X.adjMatrix ℝ i j * w (.inr j)
    rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
    by_cases a : X.Adj i j
    · simp [pathAttachGraph,fromRel_adj,a,a.ne]
    simp [pathAttachGraph,fromRel_adj,a,mt SimpleGraph.Adj.symm a]
  let l : Fin k := ⟨k-1,by omega⟩
  rw [Finset.sum_eq_single l]
  · rw [SimpleGraph.adjMatrix_apply]
    simp [l,pathAttachGraph,fromRel_adj,charVec,Nat.sub_add_cancel hk,mul_comm]
  · intro j _ h
    have e : j.val+1 ≠ k := by
      intro q
      exact h (Fin.ext (by dsimp [l]; omega))
    rw [SimpleGraph.adjMatrix_apply]
    simp [pathAttachGraph,fromRel_adj,e]
  simp

def tip (n : ℕ) (i : Fin k) : Fin k ⊕ Fin n → ℝ :=
  Pi.single (.inl i) 1

omit [DecidableRel X.Adj] in
theorem tip_step [DecidableRel (pathAttachGraph (k := k) X S).Adj]
    (i : ℕ) (hi : i+1 < k) :
    (pathAttachGraph X S).adjMatrix ℝ *ᵥ tip n (⟨i,by omega⟩ : Fin k) =
      tip n ⟨i+1,hi⟩ + if h : 0 < i then tip n ⟨i-1,by omega⟩ else 0 := by
  unfold tip
  rw [Matrix.mulVec_single_one]
  funext j
  rw [Matrix.col_apply,SimpleGraph.adjMatrix_apply]
  rcases j with j|j
  · simp [pathAttachGraph,fromRel_adj,Pi.single_apply,Fin.ext_iff]
    split_ifs <;> simp [Pi.single_apply,Fin.ext_iff] <;> (try split_ifs) <;> norm_num <;> omega
  have h : i+1 ≠ k := hi.ne
  simp [pathAttachGraph,fromRel_adj,h]
  split <;> simp

-- Corollary 4.5. The endpoint vector generates every vertex of the attached path.
theorem prove_claim_10 : Audit.A1682.claim_10 := by
  intro n k hk _ X dx S
  let Y : SimpleGraph (Fin k ⊕ Fin n) := pathAttachGraph X S
  let : DecidableRel Y.Adj := Classical.decRel _
  change isControllablePair X S → isControllableMat (Y.adjMatrix ℝ) (fun a => if a = Sum.inl ⟨0,hk⟩ then 1 else 0)
  intro g
  rw [cyclic_iff]
  intro U start stable
  have gen : Generates (X.adjMatrix ℝ) (charVec S) := (cyclic_iff _ _).mp g
  have allTip (i : ℕ) (hi : i < k) : tip n ⟨i,hi⟩ ∈ U := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
        convert start using 1
        ext; simp [tip,Pi.single_apply]
      | succ i =>
        have t := stable _ (ih i (by omega) (by omega))
        change (pathAttachGraph X S).adjMatrix ℝ *ᵥ tip n (⟨i,by omega⟩ : Fin k) ∈ U at t
        rw [tip_step i hi] at t
        split at t
        · simpa using U.sub_mem t (ih (i-1) (by omega) (by omega))
        simpa using t
  let p := pull (Sum.inr : Fin n → Fin k ⊕ Fin n)
  apply projection_full gen p (fun w => ⟨_,path_project hk w⟩) U stable
  · intro w z
    have e : w = ∑ i : Fin k, w (.inl i) • tip n i := by
      funext j
      rcases j with j|j
      · simp [Finset.sum_apply,tip,Pi.single_apply]
      have t : w (.inr j) = 0 := congrFun z j
      simp [Finset.sum_apply,tip,t]
    rw [e]
    exact U.sum_mem fun i _ => U.smul_mem _ (allTip _ i.isLt)
  let m : Fin k := ⟨k-1,by omega⟩
  refine ⟨_,stable _ (allTip _ m.isLt),?_⟩
  have z : p (tip n m) = 0 := by ext; simp [p,pull,tip]
  change pull Sum.inr ((pathAttachGraph X S).adjMatrix ℝ *ᵥ tip n m) = _
  rw [path_project hk]
  change X.adjMatrix ℝ *ᵥ p (tip n m) + tip n m (.inl m) • charVec S = _
  rw [z,mulVec_zero,zero_add,show tip n m (.inl m) = 1 by simp [tip],one_smul]

open Polynomial
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

theorem eval_subspace (L : Module.End K E) (U : Submodule K E)
    (inv : ∀ u ∈ U, L u ∈ U) (x : U) (p : Polynomial K) :
    aeval L p x.val = (aeval (L.restrict inv) p x).val := by
  let T : Module.End K U := L.restrict inv
  have pow (m : ℕ) : (L^m) x.val = ((T^m) x).val := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  change aeval L p x.val = (aeval T p x).val
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hp,hq]
    rfl
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,
      map_pow,map_pow,aeval_X,aeval_X,mul_apply_eq_comp,mul_apply_eq_comp,
      Module.algebraMap_end_apply,Module.algebraMap_end_apply,pow]
    rfl

theorem irred_generates {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (ir : Irreducible M.charpoly) (u : I → K) (ne : u ≠ 0) :
    Generates M u := by
  intro U start stable
  let L := M.mulVecLin
  have inv : ∀ v ∈ U, L v ∈ U := stable
  let T : Module.End K U := L.restrict inv
  have h : Irreducible L.charpoly := by rw [Matrix.charpoly_mulVecLin]; exact ir
  by_contra proper
  have cop : IsCoprime L.charpoly T.charpoly := by
    apply h.coprime_iff_not_dvd.mpr
    intro dvd
    have le := Polynomial.natDegree_le_of_dvd dvd T.charpoly_monic.ne_zero
    rw [LinearMap.charpoly_natDegree,LinearMap.charpoly_natDegree] at le
    exact proper (Submodule.eq_top_of_finrank_eq (U.finrank_le.antisymm le))
  have ann : aeval L T.charpoly u = 0 := by
    have eq := eval_subspace L U inv ⟨u,start⟩ T.charpoly
    change aeval L T.charpoly u = (aeval T T.charpoly ⟨u,start⟩).val at eq
    rw [T.aeval_self_charpoly] at eq
    exact eq
  obtain ⟨p,q,e⟩ := cop
  have f := congrArg (fun r : Polynomial K => aeval L r u) e
  simp only [map_one,map_add,map_mul,L.aeval_self_charpoly,mul_zero,zero_add,mul_apply_eq_comp,
    ann,map_zero,one_apply_eq_self] at f
  exact ne f.symm

theorem irreducible_set (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (ir : Irreducible (X.adjMatrix ℚ).charpoly) (S : Finset (Fin n)) (pos : S.Nonempty) :
    isControllablePair X S := by
  let v : Fin n → ℚ := fun i => if i ∈ S then 1 else 0
  let A := X.adjMatrix ℚ
  let W : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    (A^(Fintype.equivFin (Fin n) j).val *ᵥ v) i
  have nz : v ≠ 0 := by
    obtain ⟨i,hi⟩ := pos
    intro e
    have bad := congrFun e i
    simp [v,hi] at bad
  have det : W.det ≠ 0 := (cyclic_det A v W (fun _ _ => rfl)).mpr (irred_generates A ir v nz)
  let f := Rat.castHom ℝ
  have adj : A.map f = X.adjMatrix ℝ := by
    ext i j
    by_cases a : X.Adj i j <;> simp [A,adjMatrix_apply,a]
  have vc : f ∘ v = charVec S := by
    ext i
    by_cases m : i ∈ S <;> simp [m,v,charVec]
  have e : f.mapMatrix W = walkMat (X.adjMatrix ℝ) (charVec S) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,W,Matrix.of_apply,walkMat]
    rw [RingHom.map_mulVec,Matrix.map_pow,adj,vc]
  unfold isControllablePair isControllableMat
  rw [← e,← RingHom.map_det]
  simpa [f] using det

-- Corollary 5.3. Work over the rationals before moving the walk determinant to ℝ.
theorem prove_claim_15 : Audit.A1682.claim_15 := by
  intro n hn X dx ir
  exact ⟨irreducible_set X ir _ ⟨⟨0,hn⟩,Finset.mem_univ _⟩,
    fun i => irreducible_set X ir _ (Finset.singleton_nonempty _)⟩

-- If a linear combination of m geometric sequences vanishes on the
-- first m positions, it vanishes everywhere. Subtracting a multiple of the
-- previous term removes one base, even when that base is zero.
omit [DecidableEq V] in
theorem zero_moments (t : Finset ℝ) (f c : V → ℝ)
    (support : ∀ i, f i ∉ t → c i = 0)
    (initial : ∀ r : ℕ, r < t.card → ∑ i, c i * f i ^ r = 0) :
    ∀ r : ℕ, ∑ i, c i * f i ^ r = 0 := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    intro r
    simp [show c = 0 from funext fun i => support i (by simp)]
  | @insert a t na ih =>
    let d := fun i => c i * (f i-a)
    have small (i : V) (m : f i ∉ t) : d i = 0 := by
      by_cases e : f i = a
      · simp [d,e]
      simp [d,support i (by simp [e,m])]
    have split (r : ℕ) :
        (∑ i, d i * f i ^ r) =
          (∑ i, c i * f i ^ (r+1)) - a * (∑ i, c i * f i ^ r) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold d
      ring
    rw [Finset.card_insert_of_notMem na] at initial
    have rest := ih d small (by
      intro r hr
      rw [split,initial (r+1) (by omega),initial r (by omega)]
      ring)
    intro r
    induction r with
    | zero => exact initial 0 (by omega)
    | succ r ind =>
      have e := rest r
      rw [split,ind,mul_zero,sub_zero] at e
      exact e

noncomputable def active (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Set ℝ :=
  {μ | ∃ v ∈ Module.End.eigenspace A.toLin' μ, v ⬝ᵥ x ≠ 0}

theorem active_finite {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (x : Fin n → ℝ) :
    (active A x).Finite := by
  apply (Set.finite_range h.eigenvalues).subset
  rintro μ ⟨v,hv,ne⟩
  rw [← h.spectrum_real_eq_range_eigenvalues,← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  intro z
  change Module.End.eigenspace A.toLin' μ = ⊥ at z
  rw [z] at hv
  have vz : v = 0 := hv
  simp [vz] at ne

theorem no_late_start {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (x : Fin n → ℝ)
    (v : Fin n) (early : ∀ r, r < (active A x).ncard → (A^r *ᵥ x) v = 0) :
    ∀ r : ℕ, (A^r *ᵥ x) v = 0 := by
  let U := h.eigenvectorUnitary.val
  let c := fun i => U v i * (Uᵀ *ᵥ x) i
  have expr (r : ℕ) :
      (A^r *ᵥ x) v = ∑ i, c i * h.eigenvalues i ^ r := by
    have e : A^r = U * diagonal (h.eigenvalues ^ r) * Uᵀ := by
      conv_lhs => rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
        Matrix.diagonal_pow,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      rfl
    rw [e,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    change (∑ i, U v i * (diagonal (h.eigenvalues ^ r) *ᵥ Uᵀ *ᵥ x) i) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal,Pi.pow_apply]
    unfold c
    ring
  let f := active_finite h x
  have support (i : Fin n) (m : h.eigenvalues i ∉ f.toFinset) : c i = 0 := by
    have z : (Uᵀ *ᵥ x) i = 0 := by
      by_contra ne
      apply m
      rw [Set.Finite.mem_toFinset]
      exact ⟨(h.eigenvectorBasis i).ofLp,
        Module.End.mem_eigenspace_iff.mpr (h.mulVec_eigenvectorBasis i),ne⟩
    simp [c,z]
  rw [Set.ncard_eq_toFinset_card _ f] at early
  intro r
  rw [expr]
  exact zero_moments f.toFinset _ c support (by intro k m; rw [← expr,early k m]) r

open SimpleGraph

theorem walk_term (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n))
    (v : Fin n) (r : ℕ) :
    (X.adjMatrix ℝ ^ r *ᵥ charVec S) v = ∑ u ∈ S, (X.adjMatrix ℝ ^ r) v u := by
  simp [mulVec,dotProduct,charVec,Finset.sum_ite_mem]

-- Lemma 4.1. A vertex with no early walk to S has no walk to S at all.
theorem prove_claim_6 : Audit.A1682.claim_6 := by
  intro n _ X dx S r least
  apply least.2
  intro v
  let d := (active (X.adjMatrix ℝ) (charVec S)).ncard
  change ∃ u ∈ S, X.Reachable v u ∧ X.dist v u ≤ d-1
  by_contra bad
  have early (k : ℕ) (hk : k < d) : (X.adjMatrix ℝ ^ k *ᵥ charVec S) v = 0 := by
    rw [walk_term]
    apply Finset.sum_eq_zero
    intro u hu
    rw [adjMatrix_pow_apply_eq_card_walk]
    have none : IsEmpty {w : X.Walk v u | w.length = k} := by
      refine ⟨?_⟩
      rintro ⟨w,h⟩
      have e : w.length = k := h
      exact bad ⟨u,hu,w.reachable,(dist_le w).trans (by omega)⟩
    simp
  obtain ⟨u,hu,reach,_⟩ := least.1 v
  obtain ⟨w,_⟩ := reach.exists_walk_length_eq_dist
  have z := no_late_start (X.isHermitian_adjMatrix ℝ) (charVec S) v early w.length
  rw [walk_term] at z
  have pos : 0 < ∑ i ∈ S, (X.adjMatrix ℝ ^ w.length) v i := by
    refine Finset.sum_pos' ?_ ⟨u,hu,?_⟩
    · intro i _
      rw [adjMatrix_pow_apply_eq_card_walk]
      positivity
    rw [adjMatrix_pow_apply_eq_card_walk]
    have ne : Nonempty {p : X.Walk v u | p.length = w.length} := ⟨w,rfl⟩
    positivity
  exact pos.ne' z

variable {r : ℝ} {z : V → ℝ}

theorem equal_eigen_minor (ctrl : isControllableMat A z) (ha : A.IsSymm)
    (ex : A *ᵥ x = r • x) (ey : A *ᵥ y = r • y) (i j : V) :
    x i * y j = x j * y i := by
  have c : Commute (vecMulVec x y) A := by
    change vecMulVec x y * A = A * vecMulVec x y
    rw [vecMulVec_mul,mul_vecMulVec,← mulVec_transpose,ha.eq,ex,ey,
      vecMulVec_smul,smul_vecMulVec]
  exact congrArg (fun Q => Q j i) (matrix_fix ctrl ha c)

theorem simple_eigen (ctrl : isControllableMat A z) (h : A.IsHermitian) :
    Function.Injective h.eigenvalues := by
  intro i j e
  by_contra ne
  let u := (h.eigenvectorBasis i).ofLp
  let v := (h.eigenvectorBasis j).ofLp
  have orth : v ⬝ᵥ u = 0 := by
    have t := h.eigenvectorBasis.orthonormal.inner_eq_zero ne
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at t
    exact t
  have un : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have vn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero j)
  have uv (k l) : u k * v l = u l * v k :=
    equal_eigen_minor ctrl h.isSymm (h.mulVec_eigenvectorBasis i)
      (show A *ᵥ v = h.eigenvalues i • v by rw [e]; exact h.mulVec_eigenvectorBasis j) k l
  apply vn
  funext l
  have t : v l * (u ⬝ᵥ u) = u l * (v ⬝ᵥ u) := by
    rw [dotProduct,dotProduct,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← mul_assoc,← mul_assoc,mul_comm (v l),uv k l]
  rw [orth,mul_zero] at t
  exact (mul_eq_zero.mp t).resolve_right (mt dotProduct_self_eq_zero.mp un)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem transported (e : G ≃g G) (ex : G.adjMatrix ℝ *ᵥ x = r • x) :
    G.adjMatrix ℝ *ᵥ (x ∘ e) = r • (x ∘ e) := by
  funext i
  have t := congrFun ex (e i)
  rw [mulVec,dotProduct,← Equiv.sum_comp e.toEquiv] at t
  simpa [mulVec,dotProduct,adjMatrix_apply,e.map_adj_iff] using t

theorem constant_size (tr : ∀ i j, ∃ e : G ≃g G, e i = j)
    (ctrl : isControllableMat (G.adjMatrix ℝ) z) (ex : G.adjMatrix ℝ *ᵥ x = r • x)
    (ne : x ≠ 0) (u v : V) : |x u| = |x v| := by
  obtain ⟨m,_,big⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    (show (Finset.univ : Finset V).Nonempty from ⟨u,Finset.mem_univ _⟩)
  have p : 0 < |x m| := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    exact (abs_pos.mpr hk).trans_le (big k (Finset.mem_univ _))
  have at_m (i : V) : |x i| = |x m| := by
    obtain ⟨e,t⟩ := tr i m
    have d := equal_eigen_minor ctrl G.isSymm_adjMatrix ex (transported e ex) i m
    simp only [Function.comp_apply,t] at d
    refine (big i (Finset.mem_univ _)).antisymm ?_
    apply le_of_mul_le_mul_right _ p
    rw [← abs_mul,← d,abs_mul]
    exact mul_le_mul_of_nonneg_left (big (e m) (Finset.mem_univ _)) (abs_nonneg _)
  rw [at_m u,at_m v]

theorem possible_values (tr : ∀ i j, ∃ e : G ≃g G, e i = j)
    (ctrl : isControllableMat (G.adjMatrix ℝ) z) (ex : G.adjMatrix ℝ *ᵥ x = r • x)
    (ne : x ≠ 0) (v : V) :
    ∃ k : Fin (G.degree v + 1), r = 2 * (k.val : ℝ) - G.degree v := by
  classical
  let B := (G.neighborFinset v).filter fun i => x i = x v
  have bound : B.card ≤ G.degree v :=
    (Finset.card_filter_le _ _).trans (G.card_neighborFinset_eq_degree v).le
  refine ⟨⟨_,Nat.lt_succ_of_le bound⟩,?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have nz : x v ≠ 0 := abs_pos.mp ((constant_size tr ctrl ex ne v j).symm ▸ abs_pos.mpr hj)
  apply mul_right_cancel₀ nz
  change r * x v = (2*(B.card : ℝ) - G.degree v) * x v
  have ev := congrFun ex v
  rw [adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at ev
  rw [← ev]
  have point (i : V) : x i = (if x i = x v then (2:ℝ) * x v else 0) - x v := by
    rcases abs_eq_abs.mp (constant_size tr ctrl ex ne i v) with e|e
    · rw [ite_eq_left e,e]; ring
    have a : x i ≠ x v := by intro b; exact nz (by linarith)
    rw [ite_eq_right a,e]; ring
  calc
    _ = ∑ i ∈ G.neighborFinset v, ((if x i = x v then (2:ℝ) * x v else 0) - x v) :=
      Finset.sum_congr rfl fun i _ => point i
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
          G.card_neighborFinset_eq_degree]
      simp only [B,nsmul_eq_mul]
      ring

-- Lemma 4.2. In a transitive graph, simple eigenspaces have constant
-- coordinate magnitudes. A degree d vertex allows only d+1 eigenvalues.
theorem prove_claim_7 : Audit.A1682.claim_7 := by
  intro n hn X dx tr S ctrl
  let h := X.isHermitian_adjMatrix ℝ
  have universal (v : Fin n) : X.IsUniversal v := by
    have allowed (i : Fin n) : ∃ k : Fin (X.degree v + 1),
        h.eigenvalues i = 2*(k.val : ℝ) - X.degree v :=
      possible_values tr ctrl (h.mulVec_eigenvectorBasis i)
        ((WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)) v
    choose f hf using allowed
    have inj : Function.Injective f := by
      intro i j e
      exact simple_eigen ctrl h (by rw [hf i,hf j,e])
    have b := Fintype.card_le_of_injective f inj
    have a := X.degree_lt_card_verts v
    exact (X.degree_eq_card_sub_one v).mp (by simp only [Fintype.card_fin] at *; omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,hn⟩
  have ab : a ≠ b := by simp [a,b]
  have ca : c ≠ a := by simp [a,c]
  have cb : c ≠ b := by simp [b,c]
  let y : Fin n → ℝ := Pi.single a 1 - Pi.single b 1
  have eig : X.adjMatrix ℝ *ᵥ y = (-1 : ℝ) • y := by
    unfold y
    rw [mulVec_sub,mulVec_single_one,mulVec_single_one]
    funext i
    have adj (j) : X.Adj i j ↔ i ≠ j := ⟨fun e => e.ne,fun t => universal i t⟩
    simp [Matrix.col_apply,adjMatrix_apply,adj,Pi.single_apply]
    split_ifs <;> ring
  have ne : y ≠ 0 := by
    intro z
    have eq := congrFun z a
    simp [y,ab] at eq
  have bad := constant_size tr ctrl eig ne a c
  simp [y,ab,ca,cb] at bad

end Sub.S7779
