import Audit.A3591
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11333

open Audit.A3591 Finset Matrix


variable {V W : Type} {n m r s : ℕ}

def idx (hn : 0 < n) (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩

lemma idx_val (hn : 0 < n) (i : Fin n) : idx hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/- Distinct real eigenvalues, one per column, exhaust the characteristic
   roots with multiplicity. This does not require a spectral theorem. -/
lemma read_eigenvectors [Fintype V] [DecidableEq V] (A : SgM V) (f : V → ℝ)
    (hf : Function.Injective f)
    (h : ∀ i, ∃ u : V → ℝ, u ≠ 0 ∧ A *ᵥ u = f i • u) :
    sgSpec A = sgValues f := by
  choose v hv he using h
  let U : SgM V := Matrix.of fun i j => v j i
  have hu : LinearIndependent ℝ U.col := by
    apply Module.End.eigenvectors_linearIndependent' A.mulVecLin f hf v
    intro i
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨he i, hv i⟩
  have u := (Matrix.isUnit_iff_isUnit_det U).mp (linearIndependent_col_iff_isUnit.mp hu)
  have e : A * U = U * diagonal f := by
    ext i j
    rw [mul_diagonal]
    exact (congrFun (he j) i).trans (mul_comm (f j) (v j i))
  have eq : A.charpoly = (diagonal f).charpoly := by
    rw [← mul_one A, ← mul_nonsing_inv U u, ← Matrix.mul_assoc, e,
      charpoly_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul U u, one_mul]
  rw [sgSpec, eq, charpoly_diagonal, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp [sgValues]

/- Products of edge signs along the initial segment give a nonzero
   switching factor at each vertex. -/


lemma path_switch {A : SgM (Fin n)} (h : sgPath A r) :
    ∃ f : Fin n → ℝ, (∀ i, f i ≠ 0) ∧
      ∀ i j, A i j * f j = f i * (sgNext i j + sgNext j i) := by
  obtain ⟨hn, _, ha, _, he⟩ := h
  let f := fun i : Fin n => sgProd A i.val (idx hn)
  have forward (i j : Fin n) (e : i.val+1 = j.val) : f i * A i j = f j := by
    unfold f sgProd
    conv => rhs; rw [← e, prod_range_succ]
    rw [idx_val, e, idx_val]
  have nz (i j : Fin n) (e : i.val+1 = j.val) : A i j ≠ 0 := by
    intro hh
    have t := he i j
    simp [hh, sgNext, e, show j.val+1 ≠ i.val by omega] at t
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply prod_ne_zero_iff.mpr
    intro k hk
    have h := mem_range.mp hk
    apply nz
    simp only [idx, Nat.mod_eq_of_lt (show k < n by omega),
      Nat.mod_eq_of_lt (show k+1 < n by omega)]
  · intro i j
    by_cases p : i.val+1 = j.val
    · rw [← forward i j p, mul_left_comm, show A i j * A i j = 1 by
          rcases ha.2.2 i j with h|h|h
          · exact (nz i j p h).elim
          · simp [h]
          · simp [h]]
      simp [sgNext, p, show j.val+1 ≠ i.val by omega]
    by_cases q : j.val+1 = i.val
    · rw [ha.2.1, mul_comm, forward j i q]
      simp [sgNext, q, p]
    have hz : A i j = 0 := abs_eq_zero.mp (by simp [he, sgNext, p, q])
    simp [hz, sgNext, p, q]

/- At vertex i, a scalar mode w is sampled at i+1. The two boundary
   values are w 0 and w (n+1), both omitted from the adjacency sum. -/
lemma right_step (w : ℕ → ℝ) (i : Fin n) :
    (∑ j : Fin n, sgNext i j * w (j.val+1)) =
      w (i.val+2) - (if i.val+1=n then 1 else 0)*w (n+1) := by
  by_cases h : i.val+1 = n
  · have hz (j : Fin n) : n ≠ j.val := by omega
    simp [sgNext, hz, h, show i.val+2 = n+1 by omega]
  let k : Fin n := ⟨i.val+1, by omega⟩
  have e (j : Fin n) : i.val+1 = j.val ↔ k = j := by rw [Fin.ext_iff]
  simp [sgNext, e, h, k]

lemma left_step (w : ℕ → ℝ) (i : Fin n) :
    (∑ j : Fin n, sgNext j i * w (j.val+1)) =
      w i.val - (if i.val=0 then 1 else 0)*w 0 := by
  by_cases h : i.val = 0
  · simp [sgNext,h]
  let k : Fin n := ⟨i.val-1, by omega⟩
  have e (j : Fin n) : j.val+1 = i.val ↔ k = j := by rw [Fin.ext_iff]; unfold k; dsimp; omega
  simp [sgNext, e, h, k, Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

noncomputable def mode (f : Fin n → ℝ) (w : ℕ → ℝ) (i : Fin n) := f i * w (i.val+1)

lemma mode_ne (hn : 0 < n) {f : Fin n → ℝ} (hf : ∀ i, f i ≠ 0) {w : ℕ → ℝ}
    (hw : w 1 ≠ 0) : mode f w ≠ 0 :=
  fun h => mul_ne_zero (hf ⟨0,hn⟩) hw (congrFun h ⟨0,hn⟩)

lemma apply_mode {A : SgM (Fin n)} {f : Fin n → ℝ}
    (h : ∀ i j, A i j * f j = f i * (sgNext i j + sgNext j i))
    (w : ℕ → ℝ) (i : Fin n) :
    (A *ᵥ mode f w) i = f i * (w i.val + w (i.val+2) -
      (if i.val=0 then 1 else 0)*w 0 - (if i.val+1=n then 1 else 0)*w (n+1)) := by
  change (∑ j, A i j * (f j * w (j.val+1))) = _
  simp_rw [← mul_assoc, h, mul_assoc, add_mul]
  rw [← Finset.mul_sum, sum_add_distrib, right_step, left_step]
  ring

lemma path_average {A : SgM (Fin n)} (h : sgPath A r) :
    sgAvg A = 2-2/(n:ℝ) := by
  have hn := h.1
  have e (i : Fin n) : i.val+1=n ↔ n-1=i.val := by omega
  have z (i : Fin n) : i.val=0 ↔ 0=i.val := eq_comm
  unfold sgAvg
  simp_rw [sgPdeg h, e, z]
  rw [sum_sub_distrib, sum_add_distrib, sgPosSum, sgPosSum, ite_eq_left hn,
    ite_eq_left (show n-1<n by omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma path_lap {A : SgM (Fin n)} (h : sgPath A r) :
    sgL A = (2:ℝ) • (1:SgM (Fin n)) - sgEnds n - A := by
  unfold sgL sgD sgEnds
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e,sgPdeg h]

/- The angle families for the two matrices share the same strictly
   monotone cosine ordering on the closed interval [0, π]. -/
noncomputable def angle (d : ℝ) (j : Fin n) : ℝ := Real.pi * sgI j / d

lemma idx_bounds (j : Fin n) : 0 < sgI j ∧ sgI j ≤ n := by
  unfold sgI
  exact ⟨by positivity, by exact_mod_cast j.isLt⟩

lemma angle_pos {d : ℝ} (hd : (n:ℝ) ≤ d) (j : Fin n) : 0 < angle d j := by
  obtain ⟨h, hi⟩ := idx_bounds j
  exact div_pos (mul_pos Real.pi_pos h) (h.trans_le (hi.trans hd))

lemma angle_le {d : ℝ} (hd : (n:ℝ) ≤ d) (j : Fin n) : angle d j ≤ Real.pi := by
  obtain ⟨h, hi⟩ := idx_bounds j
  rw [angle, div_le_iff₀ (h.trans_le (hi.trans hd))]
  exact mul_le_mul_of_nonneg_left (hi.trans hd) Real.pi_pos.le

lemma angle_lt {d : ℝ} {j : Fin n} (h : sgI j < d) : angle d j < Real.pi := by
  rw [angle, div_lt_iff₀ ((idx_bounds j).1.trans h)]
  exact mul_lt_mul_of_pos_left h Real.pi_pos

lemma cosine_injective {d : ℝ} (hd : (n:ℝ) ≤ d) :
    Function.Injective (fun j : Fin n => Real.cos (angle d j)) := by
  intro i j e
  have hx (k : Fin n) : angle d k ∈ Set.Icc 0 Real.pi :=
    ⟨(angle_pos hd k).le, angle_le hd k⟩
  have eq := Real.strictAntiOn_cos.injOn (hx i) (hx j) e
  obtain ⟨h, hi⟩ := idx_bounds i
  have hz := (h.trans_le (hi.trans hd)).ne'
  have ee := mul_left_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ hz).mp eq)
  unfold sgI at ee
  apply Fin.ext
  exact_mod_cast add_right_cancel ee

lemma lap_zero (i : Fin n) :
    (sgLast i → 2*(1+sgPC i) = 0) ∧ (¬sgLast i → 0 < 2*(1+sgPC i)) := by
  have hp := angle_pos (le_refl (n:ℝ)) i
  constructor
  · intro h
    have he : sgI i = (n:ℝ) := by unfold sgI; exact_mod_cast h
    have hn : (n:ℝ) ≠ 0 := ((idx_bounds i).1.trans_le (idx_bounds i).2).ne'
    rw [sgPC, he, mul_div_cancel_right₀ _ hn, Real.cos_pi]
    norm_num
  · intro h
    have hu : sgI i < (n:ℝ) := by
      unfold sgLast at h
      unfold sgI
      exact_mod_cast (show i.val+1 < n by omega)
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl (angle_lt hu)
    rw [Real.cos_pi] at hcos
    change 0 < 2*(1 + Real.cos (angle n i))
    linarith

/- The sine recurrence with zero boundary values diagonalizes adjacency. -/
lemma sine_mode {A : SgM (Fin n)} (h : sgPath A r) (j : Fin n) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ A *ᵥ u = (2 * sgPathCos j) • u := by
  obtain ⟨f, hf, he⟩ := path_switch h
  let a := angle ((n:ℝ)+1) j
  let w (m : ℕ) := Real.sin (m*a)
  have ap : 0 < a := angle_pos (by linarith) j
  have au : a < Real.pi := angle_lt (by linarith [(idx_bounds j).2])
  have hw : w 1 ≠ 0 := by
    simpa [w] using (Real.sin_pos_of_pos_of_lt_pi ap au).ne'
  have hl : w 0 = 0 := by simp [w]
  have hr : w (n+1) = 0 := by
    have ee : ((n+1:ℕ):ℝ)*a = ((j.val+1:ℕ):ℝ)*Real.pi := by
      unfold a angle sgI
      push_cast
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [show w (n+1) = Real.sin (((n+1:ℕ):ℝ)*a) from rfl, ee, Real.sin_nat_mul_pi]
  have recw (m : ℕ) : w m + w (m+2) = 2 * Real.cos a * w (m+1) := by
    unfold w
    push_cast
    rw [add_comm, Real.sin_add_sin,
      show (((m:ℝ)+2)*a + m*a)/2 = ((m:ℝ)+1)*a by ring,
      show (((m:ℝ)+2)*a - m*a)/2 = a by ring]
    ring
  refine ⟨mode f w, mode_ne h.1 hf hw, ?_⟩
  funext i
  rw [apply_mode he, hl, hr, recw]
  change _ = (2*Real.cos a) * (f i * w (i.val+1))
  ring

lemma path_adjacency {A : SgM (Fin n)} (h : sgPath A r) :
    sgSpec A = sgValues (fun i : Fin n => 2*sgPathCos i) := by
  apply read_eigenvectors A _ _ (sine_mode h)
  intro i j e
  exact cosine_injective (d := (n:ℝ)+1) (by linarith) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)

/- For the Laplacian, use a half-shifted cosine with reflecting
   boundaries. The complementary angle keeps the paper's indexing. -/
lemma cosine_mode {A : SgM (Fin n)} (h : sgPath A r) (j : Fin n) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ sgL A *ᵥ u = (2 * (1 + sgPC j)) • u := by
  obtain ⟨f, hf, he⟩ := path_switch h
  let a := Real.pi - angle n j
  let w (m : ℕ) := Real.cos (((m:ℝ)-1/2)*a)
  have ap : 0 ≤ a := sub_nonneg.mpr (angle_le le_rfl j)
  have au : a < Real.pi := sub_lt_self _ (angle_pos le_rfl j)
  have hw : w 1 ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    push_cast
    constructor <;> linarith [Real.pi_pos]
  have hl : w 0 = w 1 := by
    unfold w
    push_cast
    rw [show ((0:ℝ) - 1/2)*a = -((1 - 1/2)*a) by ring, Real.cos_neg]
  have hr : w (n+1) = w n := by
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
    have hn0 : Real.sin (n*a) = 0 := by
      have ee : (n:ℝ)*a = (n:ℝ)*Real.pi - ((j.val+1:ℕ):ℝ)*Real.pi := by
        unfold a angle sgI
        push_cast
        field_simp
      rw [ee, Real.sin_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    unfold w
    push_cast
    rw [show ((n:ℝ)+1-1/2)*a = n*a + a/2 by ring,
      show ((n:ℝ)-1/2)*a = n*a - a/2 by ring, Real.cos_add, Real.cos_sub, hn0]
    ring
  have recw (m : ℕ) : w m + w (m+2) = -(2 * sgPC j) * w (m+1) := by
    unfold w
    push_cast
    rw [add_comm, Real.cos_add_cos,
      show (((m:ℝ)+2-1/2)*a + (m-1/2)*a)/2 = ((m:ℝ)+1-1/2)*a by ring,
      show (((m:ℝ)+2-1/2)*a - (m-1/2)*a)/2 = a by ring,
      show Real.cos a = -sgPC j from Real.cos_pi_sub _]
    ring
  refine ⟨mode f w, mode_ne h.1 hf hw, ?_⟩
  funext i
  have cl : (if i.val=0 then (1:ℝ) else 0)*w 0 =
      (if i.val=0 then (1:ℝ) else 0)*w (i.val+1) := by
    by_cases hi : i.val=0 <;> simp [hi,hl]
  have cr : (if i.val+1=n then (1:ℝ) else 0)*w (n+1) =
      (if i.val+1=n then (1:ℝ) else 0)*w (i.val+1) := by
    by_cases hi : i.val+1=n <;> simp [hi,hr]
  rw [sgL, sgD, sub_mulVec, Pi.sub_apply, mulVec_diagonal, sgPdeg h,
    apply_mode he, cl, cr, recw, Pi.smul_apply, smul_eq_mul]
  unfold mode
  ring

lemma path_laplacian {A : SgM (Fin n)} (h : sgPath A r) :
    sgSpec (sgL A) = sgValues (fun i : Fin n => 2*(1+sgPC i)) := by
  apply read_eigenvectors (sgL A) _ _ (cosine_mode h)
  intro i j e
  apply cosine_injective (le_refl (n:ℝ))
  change sgPC i = sgPC j
  dsimp at e
  linarith

theorem prove_claim_23 : Audit.A3591.claim_23 := by
  -- L586 and L597-606 include a path with a single vertex. Its two endpoint corrections coincide.
  intro n r A h
  exact ⟨path_average h, path_adjacency h, path_lap h, path_laplacian h, lap_zero⟩

lemma idx_end (hn : 0 < n) : idx hn n = idx hn 0 := by
  ext; simp [idx]

lemma consecutive (hn : 0 < n) (i j : Fin n) :
    j = idx hn (i.val+1) ↔ i.val + 1 = j.val ∨ i.val+1 = n ∧ j.val = 0 := by
  rw [Fin.ext_iff]
  by_cases h : i.val+1 = n
  · simp [idx,h]; omega
  · simp [idx,Nat.mod_eq_of_lt (by omega : i.val + 1 < n),h,eq_comm]

lemma ring_edges {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) (i j : Fin n) :
    A i j ≠ 0 ↔ j = idx hn (i.val+1) ∨ i = idx hn (j.val+1) := by
  rw [consecutive,consecutive,← abs_ne_zero, h.2.2.2.2]
  unfold sgNext
  split_ifs <;> norm_num <;> omega

lemma ring_data {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) :
    sgCycle A n (idx hn) ∧ sgProd A n (idx hn) = (-1 : ℝ) ^ r := by
  have hc : sgCycle A n (idx hn) := by
    refine ⟨h.1,idx_end hn,?_,?_⟩
    · intro i hi j hj e
      have eq := congrArg Fin.val e
      change i < n at hi
      change j < n at hj
      simpa only [idx,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eq
    · intro i hi
      apply (ring_edges h hn _ _).mpr
      exact .inl (by simp [idx,Nat.mod_eq_of_lt hi])
  let b : Fin n → Fin n → ℝ := fun i j =>
    if j = idx hn (i.val+1) ∧ A i j = -1 then 1 else 0
  have both (i j : Fin n) :
      (if A i j = -1 then (1:ℝ) else 0) = b i j + b j i := by
    have hg := h.1
    dsimp [b]
    rw [h.2.2.1.2.1 j i]
    by_cases e : A i j = -1
    · have hor := (ring_edges h hn i j).mp (by rw [e]; norm_num)
      have dis : ¬(j = idx hn (i.val+1) ∧ i = idx hn (j.val+1)) := by
        rw [consecutive,consecutive]; omega
      rcases hor with k|k
      · rw [ite_eq_left e, ite_eq_left ⟨k,e⟩, ite_eq_right (fun q => dis ⟨k,q.1⟩),add_zero]
      · rw [ite_eq_left e, ite_eq_right (fun q => dis ⟨q.1,k⟩), ite_eq_left ⟨k,e⟩,zero_add]
    · simp [e]
  let Q := fun i : ℕ => A (idx hn i) (idx hn (i+1)) = -1
  have row (i : Fin n) : (∑ j, b i j) = if Q i.val then (1:ℝ) else 0 := by
    simp [b,Q,ite_and,idx_val]
  have count : ((range n).filter Q).card = r := by
    have rev : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
    have k := h.2.2.2.1
    simp only [sgNegEdges,both,sum_add_distrib,rev,row] at k
    rw [Fin.sum_univ_eq_sum_range (fun i => if Q i then (1:ℝ) else 0),← sum_filter] at k
    simp only [sum_const,nsmul_eq_mul,mul_one] at k
    exact_mod_cast (show (((range n).filter Q).card : ℝ) = r by linarith)
  refine ⟨hc,?_⟩
  rw [← count,sgProd,← prod_const,prod_filter]
  refine prod_congr rfl fun i hi => ?_
  rcases h.2.2.1.2.2 (idx hn i) (idx hn (i+1)) with e|e|e
  · exact (hc.2.2.2 _ (mem_range.mp hi) e).elim
  · norm_num [e]
  · simp [e]

open Matrix
open scoped Kronecker

def basisFor {V : Type} [Fintype V] [DecidableEq V] (A : SgM V) (f : V → ℝ) : Prop :=
  ∃ U : Matrix V V ℂ, U.det ≠ 0 ∧
    A.map Complex.ofRealHom * U = U * diagonal (fun i => (f i : ℂ))

lemma read_spectrum [Fintype V] [DecidableEq V] {A : SgM V} {f : V → ℝ}
    (h : basisFor A f) : sgSpec A = sgValues f := by
  obtain ⟨U,hu,he⟩ := h
  have eq : A.charpoly = (diagonal f).charpoly := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← charpoly_map,← charpoly_map]
    have hd : (diagonal f).map Complex.ofRealHom = diagonal (fun i => (f i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have u := isUnit_iff_ne_zero.mpr hu
    rw [hd,← mul_one (A.map Complex.ofRealHom),← mul_nonsing_inv U u,← Matrix.mul_assoc,
      he,charpoly_mul_comm,← Matrix.mul_assoc,nonsing_inv_mul U u,one_mul]
  rw [sgSpec,eq,charpoly_diagonal,Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])]
  simp [sgValues]

lemma degree_lap [DecidableEq V] [Fintype V] {A : SgM V} {d : ℝ}
    (h : ∀ i, sgDeg A i = d) : sgL A = d • (1:SgM V) - A := by
  unfold sgL sgD
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e,h]

lemma lap_basis [DecidableEq V] [Fintype V] {A : SgM V} {d : ℝ}
    {f : V → ℝ} (h : ∀ i, sgDeg A i = d) (b : basisFor A f) :
    basisFor (sgL A) (fun i => d - f i) := by
  obtain ⟨U,hu,he⟩ := b
  refine ⟨U,hu,?_⟩
  have diag : (sgL A).map Complex.ofRealHom =
      (d:ℂ) • (1 : Matrix V V ℂ) - A.map Complex.ofRealHom := by
    rw [degree_lap h]
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [diag,sub_mul,smul_mul_assoc,one_mul,he]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,Complex.ofReal_sub]
  ring

noncomputable def theta (r : ℕ) (j : Fin n) : ℝ :=
  (2 * sgI j - (r%2:ℕ)) * Real.pi / (n:ℝ)
noncomputable def freq (r : ℕ) (j : Fin n) : ℂ :=
  Complex.exp ((theta r j : ℂ) * Complex.I)

lemma theta_range (r : ℕ) (j : Fin n) : 0 < theta r j ∧ theta r j ≤ 2 * Real.pi := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt j.isLt)
  have hq : ((r%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show r%2 ≤ 1 by omega)
  have hj : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  unfold theta sgI
  constructor
  · apply div_pos _ hn
    exact mul_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j.val]) Real.pi_pos
  · rw [div_le_iff₀ hn,show 2 * Real.pi * n = 2 * (n:ℝ) * Real.pi by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (r%2)]) Real.pi_pos.le

lemma freq_inj (r : ℕ) : Function.Injective (freq (n:=n) r) := by
  intro i j e
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have eq : theta r i = theta r j + (k:ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    rw [hk]; ring
  obtain ⟨ip,iu⟩ := theta_range r i
  obtain ⟨jp,ju⟩ := theta_range r j
  have hz : k = 0 := by
    rcases lt_trichotomy k 0 with hn|he|hp
    · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    · exact he
    · have h : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      nlinarith [Real.pi_pos]
  simp only [hz,Int.cast_zero,zero_mul,add_zero,theta] at eq
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne')
  have e' := mul_right_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ hn).mp eq)
  unfold sgI at e'
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

lemma theta_eq (r : ℕ) (j : Fin n) : sgRC r j = 1 ↔ sgLast j ∧ Even r := by
  change Real.cos (theta r j) = 1 ↔ _
  obtain ⟨hp,hu⟩ := theta_range r j
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt j.isLt)
  have iff : Real.cos (theta r j) = 1 ↔ theta r j = 2 * Real.pi := by
    constructor
    · intro e
      obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp e
      have h : k = 1 := by
        rcases lt_trichotomy k 1 with h|h|h
        · have k0 : (k:ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          nlinarith [Real.pi_pos]
        · exact h
        · have k2 : (2:ℝ) ≤ k := by exact_mod_cast (show (2:ℤ) ≤ k by omega)
          nlinarith [Real.pi_pos]
      simpa [h] using hk.symm
    · intro e; rw [e,Real.cos_two_pi]
  rw [iff,theta,div_eq_iff hn.ne',show 2*Real.pi*n = (2*(n:ℝ))*Real.pi by ring,
    mul_left_inj' Real.pi_pos.ne',sgLast,Nat.even_iff,sgI]
  rw [sub_eq_iff_eq_add]
  norm_cast
  omega


lemma freq_nz (r : ℕ) (j : Fin n) : freq r j ≠ 0 := Complex.exp_ne_zero _

lemma freq_sum (r : ℕ) (j : Fin n) :
    freq r j + (freq r j)⁻¹ = ((2 * sgRC r j : ℝ) : ℂ) := by
  change _ = ((2 * Real.cos (theta r j) : ℝ) : ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.two_cos,
    neg_mul,Complex.exp_neg]
  rfl

lemma freq_pow (r : ℕ) (j : Fin n) : freq r j ^ n = (-1 : ℂ) ^ r := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have law : (n:ℂ) * ((theta r j:ℂ) * Complex.I) =
      ((j.val+1:ℕ):ℂ) * (2 * Real.pi * Complex.I) +
        ((r%2:ℕ):ℂ) * (-(Real.pi * Complex.I)) := by
    unfold theta sgI
    push_cast
    field_simp
    ring
  rw [freq,← Complex.exp_nat_mul,law,Complex.exp_add,
    Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,Complex.exp_neg,
    Complex.exp_pi_mul_I,one_pow,one_mul,inv_neg,inv_one]
  conv => rhs; rw [← Nat.mod_add_div r 2,pow_add,pow_mul]
  simp

lemma sgn_square {A : SgM V} (ha : sgGraph A) {i j : V} (e : A i j ≠ 0) :
    (A i j:ℂ) * A i j = 1 := by
  rcases ha.2.2 i j with t|t|t
  · contradiction
  · simp [t]
  · simp [t]

noncomputable def ph (A : SgM (Fin n)) (hn : 0 < n) (i : Fin n) : ℂ :=
  (sgProd A i.val (idx hn) : ℂ)

lemma ph_ne {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) (i : Fin n) :
    ph A hn i ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply prod_ne_zero_iff.mpr
  intro k hk
  exact (ring_data h hn).1.2.2.2 _ (lt_trans (mem_range.mp hk) i.isLt)

noncomputable def waves (A : SgM (Fin n)) (hn : 0 < n) (r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (diagonal (ph A hn)) * (vandermonde (freq (n:=n) r))ᵀ

lemma waves_entry (A : SgM (Fin n)) (hn : 0 < n) (r : ℕ) (i j : Fin n) :
    waves A hn r i j = ph A hn i * freq r j ^ i.val := by
  rw [waves,diagonal_mul,transpose_apply,vandermonde_apply]

lemma waves_det {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) :
    (waves A hn r).det ≠ 0 := by
  rw [waves,det_mul,det_transpose,det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ph_ne h hn i)
    (det_vandermonde_ne_zero_iff.mpr (freq_inj r))


lemma left_vertex (hn : 0 < n) (i : Fin n) : ∃ p : Fin n, i = idx hn (p.val + 1) := by
  by_cases e : i.val = 0
  · refine ⟨⟨n-1,by omega⟩, (consecutive hn _ _).mpr (Or.inr ⟨?_, e⟩)⟩
    simp only; omega
  · refine ⟨⟨i.val-1,by omega⟩,(consecutive hn _ _).mpr (Or.inl ?_)⟩
    simp only; omega

lemma wave_forward {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) (i j : Fin n) :
    (A i (idx hn (i.val+1)):ℂ) * waves A hn r (idx hn (i.val+1)) j =
      waves A hn r i j * freq r j := by
  let k := idx hn (i.val+1)
  have e : A i k ≠ 0 := (ring_edges h hn i k).mpr (.inl rfl)
  have sq := sgn_square h.2.2.1 e
  have c : waves A hn r k j =
      (sgProd A (i.val+1) (idx hn) : ℂ) * freq r j ^ (i.val+1) := by
    rw [waves_entry]
    by_cases last : i.val+1 = n
    · have ek : k.val = 0 := by simp [k,idx,last]
      rw [ph,ek,last,(ring_data h hn).2,freq_pow]
      simp only [sgProd,range_zero,prod_empty,Complex.ofReal_one,pow_zero,
        Complex.ofReal_pow,Complex.ofReal_neg,mul_one,← mul_pow]
      simp
    · have ek : k.val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [ph,ek]
  change (A i k : ℂ) * waves A hn r k j = _
  rw [c,waves_entry,ph,sgProd,sgProd,prod_range_succ,idx_val,Complex.ofReal_mul,pow_succ]
  change (A i k:ℂ) * ((_ * (A i k:ℂ)) * _) = _
  linear_combination
    (↑(∏ x ∈ range i.val, A (idx hn x) (idx hn (x+1))) * freq r j ^ i.val * freq r j) * sq

lemma wave_row {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) (i j : Fin n) :
    (A.map Complex.ofRealHom * waves A hn r) i j =
      waves A hn r i j * ((2 * sgRC r j : ℝ):ℂ) := by
  obtain ⟨p,hp⟩ := left_vertex hn i
  let k := idx hn (i.val+1)
  have hk : k = idx hn (i.val+1) := rfl
  have pk : p ≠ k := by
    have b := h.1
    rw [consecutive] at hp hk
    intro he; subst p; omega
  have v : (A i p:ℂ) * waves A hn r p j = waves A hn r i j * (freq r j)⁻¹ := by
    have g := wave_forward h hn p j
    rw [← hp,h.2.2.1.2.1 p i] at g
    have q : A i p ≠ 0 := (ring_edges h hn i p).mpr (.inr hp)
    apply mul_right_cancel₀ (freq_nz r j)
    rw [mul_assoc,← g,← mul_assoc,sgn_square h.2.2.1 q,one_mul,
      mul_assoc,inv_mul_cancel₀ (freq_nz r j),mul_one]
  let F : Fin n → ℂ := fun l => (A i l:ℂ) * waves A hn r l j
  have sub : (∑ l, F l) = ∑ l ∈ ({p,k} : Finset (Fin n)), F l := by
    apply (sum_subset (subset_univ _) ?_).symm
    intro l _ hl
    have z : A i l = 0 := by
      by_contra e
      rcases (ring_edges h hn i l).mp e with a|a
      · exact hl (by simp [a,hk])
      · have eq : l = p := by
          rw [consecutive] at hp a
          omega
        exact hl (by simp [eq])
    simp [F,z]
  rw [Matrix.mul_apply]
  change ∑ l, F l = _
  rw [sub,sum_pair pk]
  unfold F
  rw [v,hk,wave_forward h hn,← freq_sum,mul_add,add_comm]

lemma cycle_basis {A : SgM (Fin n)} (h : sgRing A r) : basisFor A (fun i => 2 * sgRC r i) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) h.1
  refine ⟨waves A hn r,waves_det h hn,?_⟩
  ext i j
  rw [wave_row h hn,mul_diagonal]


lemma cycle_le (r : ℕ) (j : Fin n) : sgRC r j ≤ 1 := Real.cos_le_one _

theorem prove_claim_24 : Audit.A3591.claim_24 := by
  -- L73 and L585-587 concern simple graphs, so each cycle has at least three vertices.
  -- L113 defines [r] by parity. The frequencies use the paper's indices 1 through n.
  intro n r A h
  have b := cycle_basis h
  have d := sgRdeg h
  refine ⟨read_spectrum b,degree_lap d,?_,?_⟩
  · rw [read_spectrum (lap_basis d b)]
    congr 1
    funext i; ring
  · intro i
    rw [← theta_eq]
    constructor
    · intro e; rw [e]; norm_num
    · intro e
      exact mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_ne (cycle_le _ _) e))


lemma cart_map [DecidableEq V] [DecidableEq W] {A : SgM V} (B : SgM W)
    (h : sgGraph A) :
    (sgCartesian A B).map Complex.ofRealHom =
    (A.map Complex.ofRealHom) ⊗ₖ (1 : Matrix W W ℂ) +
    (1 : Matrix V V ℂ) ⊗ₖ (B.map Complex.ofRealHom) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases a : i=u <;> by_cases b : j=v <;>
    simp [sgCartesian,kroneckerMap_apply,h.1,a,b]

lemma cart_diag [DecidableEq V] [DecidableEq W] (f : V → ℝ) (g : W → ℝ) :
    diagonal (fun p : V × W => ((f p.1 + g p.2:ℝ):ℂ)) =
    diagonal (fun i => (f i:ℂ)) ⊗ₖ (1 : Matrix W W ℂ) +
    (1 : Matrix V V ℂ) ⊗ₖ diagonal (fun j => (g j:ℂ)) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases a : i=u <;> by_cases b : j=v <;>
    simp [kroneckerMap_apply,a,b]

lemma cart_basis [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W} {f : V → ℝ} {g : W → ℝ} (ha : sgGraph A)
    (a : basisFor A f) (b : basisFor B g) :
    basisFor (sgCartesian A B) (fun p => f p.1 + g p.2) := by
  obtain ⟨U,hu,eu⟩ := a
  obtain ⟨V',hv,ev⟩ := b
  refine ⟨U ⊗ₖ V',?_,?_⟩
  · rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
  · rw [cart_map B ha,cart_diag f g,add_mul,mul_add,← mul_kronecker_mul,
      ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      eu,ev,one_mul,one_mul,mul_one,mul_one]


lemma sum_values [Fintype V] (f : V → ℝ) (g : ℝ → ℝ) :
    ((sgValues f).map g).sum = ∑ i, g (f i) := by
  rw [sgValues,Multiset.map_map]
  rfl

lemma torus_zero (r s : ℕ) (p : Fin m × Fin n) :
    (sgEndPair p ∧ Even r ∧ Even s → 4 - 2 * (sgRC r p.1 + sgRC s p.2) = 0) ∧
    (¬(sgEndPair p ∧ Even r ∧ Even s) → 0 < 4 - 2 * (sgRC r p.1 + sgRC s p.2)) := by
  constructor
  · rintro ⟨⟨i,j⟩,a,b⟩
    rw [(theta_eq r _).mpr ⟨i,a⟩,(theta_eq s _).mpr ⟨j,b⟩]
    norm_num
  · intro h
    have u := cycle_le r p.1
    have v := cycle_le s p.2
    by_contra! he
    have a := (theta_eq r p.1).mp (by linarith)
    have b := (theta_eq s p.2).mp (by linarith)
    exact h ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem prove_claim_29 : Audit.A3591.claim_29 := by
  -- L720-736 use two simple cycles. The tensor product retains all multiplicities.
  intro m n r s A B a b
  let G := sgCartesian A B
  let x := fun p : Fin m × Fin n => sgRC r p.1 + sgRC s p.2
  let y := fun p => 4 - 2 * x p
  have d (p : Fin m × Fin n) : sgDeg G p = 4 := by
    rw [sgCartDeg B a.2.2.1,sgRdeg a,sgRdeg b]
    norm_num
  have e : basisFor G (fun p => 2 * x p) := by
    simpa only [G,x,mul_add] using cart_basis a.2.2.1 (cycle_basis a) (cycle_basis b)
  have u := read_spectrum e
  have v : sgSpec (sgL G) = sgValues y := read_spectrum (lap_basis d e)
  have avg : sgAvg G = 4 := by
    have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) a.1
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) b.1
    simp only [sgAvg,d,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨u,v,torus_zero r s,?_,?_⟩
  · change sgEnergy G = sgLE G
    rw [sgEnergy,sgLE,u,v,avg,sum_values,sum_values]
    apply sum_congr rfl
    intro p _
    dsimp only [y]
    rw [show 4-2*x p-4 = -(2*x p) by ring, abs_neg]
  · change sgLE G = 2 * ∑ i : Fin m, ∑ j : Fin n, |x (i,j)|
    rw [sgLE,v,avg,sum_values,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [y]
    rw [show 4-2*x (i,j)-4 = -(2*x (i,j)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

end Sub.S11333
