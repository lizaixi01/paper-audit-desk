import Mathlib
import Audit.A3696
import Audit.A3696s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4510

open scoped RealInnerProductSpace BigOperators
open Finset
open Audit.A3696


noncomputable def matLinear {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    Vec m →ₗ[ℝ] Vec p :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.comp
    (F.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)

lemma matLinear_apply {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (x : Vec m) :
    matLinear F x = WithLp.toLp 2 (F.mulVec x.ofLp) := by
  simp [matLinear, LinearMap.comp_apply, WithLp.linearEquiv_apply,
    WithLp.linearEquiv_symm_apply, WithLp.addEquiv_apply,
    WithLp.addEquiv_symm_apply]

def frameSet {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (s : ℕ) : Set ℝ :=
  {δ | ∀ T : Finset (Fin m), T.card ≤ s → ∀ c : Fin m → ℝ,
    (1 - δ) * (∑ j ∈ T, c j ^ 2) ≤
      (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
    (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
      (1 + δ) * (∑ j ∈ T, c j ^ 2)}

def orthoSet {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (s t : ℕ) : Set ℝ :=
  {θ | ∀ T U : Finset (Fin m), Disjoint T U → T.card ≤ s → U.card ≤ t →
    ∀ c d : Fin m → ℝ,
      |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ k ∈ U, F i k * d k)| ≤
        θ * Real.sqrt (∑ j ∈ T, c j ^ 2) * Real.sqrt (∑ k ∈ U, d k ^ 2)}

lemma matLinear_matrix {p m : ℕ} (G : Vec m →ₗ[ℝ] Vec p) :
    matLinear (fun i j => G (EuclideanSpace.single j 1) i) = G := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  simp only [matLinear_apply, WithLp.ofLp_toLp]
  change (∑ j : Fin m, G (EuclideanSpace.single j 1) i * x.ofLp j) = G x i
  have hx : x = ∑ j : Fin m, x.ofLp j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
  calc
    (∑ j : Fin m, G (EuclideanSpace.single j 1) i * x.ofLp j) =
        (∑ j : Fin m, x.ofLp j • G (EuclideanSpace.single j 1)) i := by
      simp [Finset.sum_apply, smul_eq_mul, mul_comm]
    _ = G (∑ j : Fin m, x.ofLp j • EuclideanSpace.single j 1) i := by
      rw [map_sum]
      simp [map_smul, Finset.sum_apply]
    _ = G x i := by rw [← hx]

lemma vec_norm_sq_of_support {m : ℕ} (T : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ j, j ∉ T → c j = 0) :
    ‖(WithLp.toLp 2 c : Vec m)‖ ^ 2 = ∑ j ∈ T, c j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  symm
  apply Finset.sum_subset (Finset.subset_univ T)
  intro j _ hj
  simp [hc j hj]

lemma mat_norm_sq_of_support {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (T : Finset (Fin m)) (c : Fin m → ℝ) (hc : ∀ j, j ∉ T → c j = 0) :
    ‖(matLinear F (WithLp.toLp 2 c) : Vec p)‖ ^ 2 =
      ∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [matLinear_apply, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
  symm
  apply Finset.sum_subset (Finset.subset_univ T)
  intro j _ hj
  simp [hc j hj]

lemma mat_inner_of_support {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (T U : Finset (Fin m)) (c d : Fin m → ℝ)
    (hc : ∀ j, j ∉ T → c j = 0) (hd : ∀ j, j ∉ U → d j = 0) :
    inner ℝ (matLinear F (WithLp.toLp 2 c)) (matLinear F (WithLp.toLp 2 d)) =
      ∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ j ∈ U, F i j * d j) := by
  rw [PiLp.inner_apply]
  simp only [matLinear_apply, WithLp.ofLp_toLp, real_inner_comm,
    RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec, dotProduct]
  have hcSum : (∑ j : Fin m, F i j * c j) = ∑ j ∈ T, F i j * c j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    simp [hc j hj]
  have hdSum : (∑ j : Fin m, F i j * d j) = ∑ j ∈ U, F i j * d j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro j _ hj
    simp [hd j hj]
  rw [hcSum, hdSum, mul_comm]

lemma rip_implies_frame {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) {δ : ℝ}
    (h : RIP (matLinear F) s δ) :
    ∀ T : Finset (Fin m), T.card ≤ s → ∀ c : Fin m → ℝ,
      (1 - δ) * (∑ j ∈ T, c j ^ 2) ≤
        (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
      (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
        (1 + δ) * (∑ j ∈ T, c j ^ 2) := by
  intro T ht c
  let x : Fin m → ℝ := fun j => if j ∈ T then c j else 0
  have hx : ∀ j, j ∉ T → x j = 0 := by intro j hj; simp [x, hj]
  have hh := h.2 (WithLp.toLp 2 x) ⟨T, ht, hx⟩
  have hn := vec_norm_sq_of_support T x hx
  have hfn := mat_norm_sq_of_support F T x hx
  have hxs : (∑ j ∈ T, x j ^ 2) = ∑ j ∈ T, c j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, hj]
  rw [hxs] at hn
  have hfnx : (∑ i : Fin p, (∑ j ∈ T, F i j * x j) ^ 2) =
      ∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, hj]
  have hh' : (1 - δ) * (∑ j ∈ T, x j ^ 2) ≤
        (∑ i : Fin p, (∑ j ∈ T, F i j * x j) ^ 2) ∧
      (∑ i : Fin p, (∑ j ∈ T, F i j * x j) ^ 2) ≤
        (1 + δ) * (∑ j ∈ T, x j ^ 2) := by
    constructor
    · rw [hxs, ← hn, ← hfn]
      exact hh.1
    · rw [hxs, ← hn, ← hfn]
      exact hh.2
  simpa only [hxs, hfnx] using hh'

lemma frame_implies_rip {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ T : Finset (Fin m), T.card ≤ s → ∀ c : Fin m → ℝ,
      (1 - δ) * (∑ j ∈ T, c j ^ 2) ≤
        (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
      (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
        (1 + δ) * (∑ j ∈ T, c j ^ 2)) : RIP (matLinear F) s δ := by
  refine ⟨hδ, ?_⟩
  intro x hx
  obtain ⟨T, ht, hxc⟩ := hx
  have hh := h T ht x
  rw [vec_norm_sq_of_support T x hxc, mat_norm_sq_of_support F T x hxc]
  exact hh

lemma rop_implies_ortho {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) {θ : ℝ}
    (h : ROP (matLinear F) s t θ) :
    ∀ T U : Finset (Fin m), Disjoint T U → T.card ≤ s → U.card ≤ t →
      ∀ c d : Fin m → ℝ,
        |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ j ∈ U, F i j * d j)| ≤
          θ * Real.sqrt (∑ j ∈ T, c j ^ 2) * Real.sqrt (∑ j ∈ U, d j ^ 2) := by
  intro T U hdis ht hU c d
  let x : Fin m → ℝ := fun j => if j ∈ T then c j else 0
  let y : Fin m → ℝ := fun j => if j ∈ U then d j else 0
  have hx : OnSet T (WithLp.toLp 2 x) := by intro j hj; simp [x, hj]
  have hy : OnSet U (WithLp.toLp 2 y) := by intro j hj; simp [y, hj]
  have hh := h.2 T U ht hU hdis (WithLp.toLp 2 x) (WithLp.toLp 2 y) hx hy
  rw [mat_inner_of_support F T U x y (by intro j hj; simp [x, hj])
    (by intro j hj; simp [y, hj])] at hh
  have hnx : ‖(WithLp.toLp 2 x : Vec m)‖ = Real.sqrt (∑ j ∈ T, c j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ T)
      (by intro j _ hj; simp [x, hj])).symm.trans
      (Finset.sum_congr rfl (by intro j hj; simp [x, hj]))
  have hny : ‖(WithLp.toLp 2 y : Vec m)‖ = Real.sqrt (∑ j ∈ U, d j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ U)
      (by intro j _ hj; simp [y, hj])).symm.trans
      (Finset.sum_congr rfl (by intro j hj; simp [y, hj]))
  rw [hnx, hny] at hh
  have hxs : (∑ j ∈ T, x j ^ 2) = ∑ j ∈ T, c j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, hj]
  have hys : (∑ j ∈ U, y j ^ 2) = ∑ j ∈ U, d j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [y, hj]
  have hix (i : Fin p) : (∑ j ∈ T, F i j * x j) = ∑ j ∈ T, F i j * c j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, hj]
  have hiy (i : Fin p) : (∑ j ∈ U, F i j * y j) = ∑ j ∈ U, F i j * d j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [y, hj]
  simpa only [hix, hiy, hxs, hys] using hh

lemma ortho_implies_rop {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ)
    (h : ∀ T U : Finset (Fin m), Disjoint T U → T.card ≤ s → U.card ≤ t →
      ∀ c d : Fin m → ℝ,
        |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ j ∈ U, F i j * d j)| ≤
          θ * Real.sqrt (∑ j ∈ T, c j ^ 2) * Real.sqrt (∑ j ∈ U, d j ^ 2)) :
    ROP (matLinear F) s t θ := by
  refine ⟨hθ, ?_⟩
  intro T U ht hU hdis x y hx hy
  have hh := h T U hdis ht hU x y
  rw [mat_inner_of_support F T U x.ofLp y.ofLp hx hy,
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg y),
    vec_norm_sq_of_support T x.ofLp hx, vec_norm_sq_of_support U y.ofLp hy]
  exact hh

lemma frame_bddBelow {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (hm : 0 < m) (hs : 1 ≤ s) :
    BddBelow {δ : ℝ | ∀ T : Finset (Fin m), T.card ≤ s → ∀ c : Fin m → ℝ,
      (1 - δ) * (∑ j ∈ T, c j ^ 2) ≤
        (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
      (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
        (1 + δ) * (∑ j ∈ T, c j ^ 2)} := by
  refine ⟨-1, ?_⟩
  intro δ hδ
  let j : Fin m := ⟨0, hm⟩
  have hh := (hδ {j} (by simpa using hs) (Pi.single j (1 : ℝ) : Fin m → ℝ)).2
  have hn : 0 ≤ ∑ i : Fin p, (∑ k ∈ {j}, F i k * (Pi.single j (1 : ℝ) : Fin m → ℝ) k) ^ 2 := by positivity
  simp only [Finset.sum_singleton, Pi.single_eq_same, mul_one] at hh hn
  linarith

lemma ortho_bddBelow {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (hm : 2 ≤ m) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    BddBelow {θ : ℝ | ∀ T U : Finset (Fin m), Disjoint T U →
      T.card ≤ s → U.card ≤ t → ∀ c d : Fin m → ℝ,
        |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ k ∈ U, F i k * d k)| ≤
          θ * Real.sqrt (∑ j ∈ T, c j ^ 2) * Real.sqrt (∑ k ∈ U, d k ^ 2)} := by
  refine ⟨0, ?_⟩
  intro θ hθ
  let j : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  have hjk : j ≠ k := by simp [j, k]
  have hh := hθ {j} {k} (by simp [hjk]) (by simp; omega) (by simp; omega)
    (Pi.single j (1 : ℝ) : Fin m → ℝ) (Pi.single k (1 : ℝ) : Fin m → ℝ)
  norm_num at hh
  exact (abs_nonneg _).trans hh

lemma rip_mono {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) {δ ε : ℝ}
    (h : RIP (matLinear F) s δ) (hε : 0 ≤ ε) : RIP (matLinear F) s (δ + ε) := by
  refine ⟨add_nonneg h.1 hε, ?_⟩
  intro x hx
  have hh := h.2 x hx
  have hn := sq_nonneg ‖x‖
  have he := mul_nonneg hε hn
  constructor <;> nlinarith [hh.1, hh.2]

lemma frameSet_closed {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    IsClosed (frameSet F s) := by
  rw [show frameSet F s = ⋂ T : Finset (Fin m), ⋂ c : Fin m → ℝ,
      {δ : ℝ | T.card ≤ s →
        ((1 - δ) * (∑ j ∈ T, c j ^ 2) ≤
          (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
        (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
          (1 + δ) * (∑ j ∈ T, c j ^ 2))} by
    ext δ
    simp only [frameSet, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h T c ht
      exact h T ht c
    · intro h T ht c
      exact h T c ht]
  apply isClosed_iInter
  intro T
  apply isClosed_iInter
  intro c
  by_cases ht : T.card ≤ s
  · simp only [ht, true_implies]
    exact (isClosed_le ((continuous_const.sub continuous_id).mul continuous_const)
      continuous_const).inter
      (isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const))
  · simp [ht]

lemma orthoSet_closed {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    IsClosed (orthoSet F s t) := by
  rw [show orthoSet F s t = ⋂ T : Finset (Fin m), ⋂ U : Finset (Fin m),
      ⋂ c : Fin m → ℝ, ⋂ d : Fin m → ℝ,
      {θ : ℝ | Disjoint T U → T.card ≤ s → U.card ≤ t →
        |∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ k ∈ U, F i k * d k)| ≤
          θ * Real.sqrt (∑ j ∈ T, c j ^ 2) * Real.sqrt (∑ k ∈ U, d k ^ 2)} by
    ext θ
    simp only [orthoSet, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h T U c d hdis ht hU
      exact h T U hdis ht hU c d
    · intro h T U hdis ht hU c d
      exact h T U c d hdis ht hU]
  apply isClosed_iInter
  intro T
  apply isClosed_iInter
  intro U
  apply isClosed_iInter
  intro c
  apply isClosed_iInter
  intro d
  by_cases h : Disjoint T U ∧ T.card ≤ s ∧ U.card ≤ t
  · simp only [h, true_implies]
    exact isClosed_le continuous_const ((continuous_id.mul continuous_const).mul continuous_const)
  · by_cases hdis : Disjoint T U
    · by_cases ht : T.card ≤ s
      · by_cases hU : U.card ≤ t
        · exact False.elim (h ⟨hdis, ht, hU⟩)
        · simp [hU]
      · simp [ht]
    · simp [hdis]

lemma rip_large {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    ∃ δ : ℝ, RIP (matLinear F) s δ := by
  let T := LinearMap.toContinuousLinearMap (matLinear F)
  let C := ‖T‖
  refine ⟨C ^ 2 + 1, add_nonneg (sq_nonneg C) zero_le_one, ?_⟩
  intro x hx
  have h : ‖matLinear F x‖ ≤ C * ‖x‖ := by
    change ‖T x‖ ≤ C * ‖x‖
    exact T.le_opNorm x
  have hsq := mul_self_le_mul_self (norm_nonneg (matLinear F x)) h
  have hx0 := sq_nonneg ‖x‖
  have hC0 := mul_nonneg (sq_nonneg C) hx0
  constructor <;> dsimp [C] at * <;> nlinarith [sq_nonneg ‖matLinear F x‖]

lemma frameSet_nonempty {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    (frameSet F s).Nonempty := by
  obtain ⟨δ, hδ⟩ := rip_large (s := s) F
  exact ⟨δ, rip_implies_frame F hδ⟩

lemma orthoSet_nonempty {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) :
    (orthoSet F s t).Nonempty := by
  obtain ⟨δ, hδ⟩ := rip_large (s := s + t) F
  exact ⟨δ, rop_implies_ortho F (ripForward hδ)⟩

lemma frameSet_nonneg {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (hm : 0 < m) (hs : 1 ≤ s) {δ : ℝ} (hδ : δ ∈ frameSet F s) : 0 ≤ δ := by
  let j : Fin m := ⟨0, hm⟩
  have hh := hδ {j} (by simpa using hs) (Pi.single j (1 : ℝ) : Fin m → ℝ)
  simp only [Finset.sum_singleton, Pi.single_eq_same, mul_one] at hh
  linarith [hh.1, hh.2]

lemma orthoSet_nonneg {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (hm : 2 ≤ m) (hs : 1 ≤ s) (ht : 1 ≤ t) {θ : ℝ}
    (hθ : θ ∈ orthoSet F s t) : 0 ≤ θ := by
  let j : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  have hjk : j ≠ k := by simp [j, k]
  have hh := hθ {j} {k} (by simp [hjk]) (by simp; omega) (by simp; omega)
    (Pi.single j (1 : ℝ) : Fin m → ℝ) (Pi.single k (1 : ℝ) : Fin m → ℝ)
  norm_num at hh
  exact (abs_nonneg _).trans hh

lemma delta_isLeast {p m s : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (hm : 0 < m) (hs : 1 ≤ s) :
    Delta (matLinear F) s (Audit.A3696s3.deltaS F s) := by
  have hb := frame_bddBelow F hm hs
  change BddBelow (frameSet F s) at hb
  have hc := frameSet_closed (s := s) F
  have hn := frameSet_nonempty (s := s) F
  have hmem : Audit.A3696s3.deltaS F s ∈ frameSet F s := by
    change sInf (frameSet F s) ∈ frameSet F s
    exact hc.csInf_mem hn hb
  refine ⟨frame_implies_rip F (frameSet_nonneg F hm hs hmem) hmem, ?_⟩
  intro δ hδ
  exact csInf_le hb (rip_implies_frame F hδ)

lemma theta_isLeast {p m s t : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (hm : 2 ≤ m) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Theta (matLinear F) s t (Audit.A3696s3.thetaSSprime F s t) := by
  have hb := ortho_bddBelow F hm hs ht
  change BddBelow (orthoSet F s t) at hb
  have hc := orthoSet_closed (s := s) (t := t) F
  have hn := orthoSet_nonempty (s := s) (t := t) F
  have hmem : Audit.A3696s3.thetaSSprime F s t ∈ orthoSet F s t := by
    change sInf (orthoSet F s t) ∈ orthoSet F s t
    exact hc.csInf_mem hn hb
  refine ⟨ortho_implies_rop F (orthoSet_nonneg F hm hs ht hmem) hmem, ?_⟩
  intro θ hθ
  exact csInf_le hb (rop_implies_ortho F hθ)


open Audit.A3696

theorem solution : Audit.A3696.claim_3 ↔ Audit.A3696s3.claim_1 := by
  constructor
  · intro hA
    intro p m F S hS hSm hSS hSSS hD T c hcard hc d hd
    let G : Vec m →ₗ[ℝ] Vec p := matLinear F
    have hmain := hA m p S G (Audit.A3696s3.deltaS F S)
      (Audit.A3696s3.thetaS F S) (Audit.A3696s3.thetaSSprime F S (2 * S))
      hS (by omega) (delta_isLeast F (by omega) hS)
      (theta_isLeast F (by omega) hS hS)
      (theta_isLeast F (by omega) hS (by omega)) hD
      (WithLp.toLp 2 c) ⟨T, hcard, hc⟩
    have hdG : G (WithLp.toLp 2 d) = G (WithLp.toLp 2 c) := by
      simpa only [G, matLinear_apply, WithLp.ofLp_toLp] using
        congrArg (WithLp.toLp 2) hd
    constructor
    · by_cases he : d = c
      · subst d
        exact le_rfl
      · have hne : (WithLp.toLp 2 d : Vec m) ≠ WithLp.toLp 2 c := by
          intro h
          apply he
          simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp h
        have hh := hmain (WithLp.toLp 2 d) hdG hne
        simpa [Audit.A3696.lOne, Audit.A3696s3.l1norm] using hh.le
    · intro hle
      by_contra hne
      have hne' : (WithLp.toLp 2 d : Vec m) ≠ WithLp.toLp 2 c := by
        intro h
        apply hne
        simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp h
      have hh := hmain (WithLp.toLp 2 d) hdG hne'
      have hle' : Audit.A3696s3.l1norm d ≤ Audit.A3696s3.l1norm c := by
        simpa [Audit.A3696.lOne, Audit.A3696s3.l1norm] using hle
      exact (not_lt_of_ge hle') (by simpa [Audit.A3696.lOne, Audit.A3696s3.l1norm] using hh)
  · intro hB
    intro m p s G d b a hs hm hd hb ha h c hc
    let F : Matrix (Fin p) (Fin m) ℝ := fun i j => G (EuclideanSpace.single j 1) i
    have hGF : matLinear F = G := matLinear_matrix G
    have hdF : Audit.A3696.RIP (matLinear F) s d := by rw [hGF]; exact hd.1
    have hbF : Audit.A3696.ROP (matLinear F) s s b := by rw [hGF]; exact hb.1
    have haF : Audit.A3696.ROP (matLinear F) s (2 * s) a := by rw [hGF]; exact ha.1
    have hdinf : Audit.A3696s3.deltaS F s ≤ d := by
      apply csInf_le (frame_bddBelow F (by omega) hs)
      exact rip_implies_frame F hdF
    have hbinf : Audit.A3696s3.thetaS F s ≤ b := by
      apply csInf_le (ortho_bddBelow F (by omega) hs hs)
      exact rop_implies_ortho F hbF
    have hainf : Audit.A3696s3.thetaSSprime F s (2 * s) ≤ a := by
      apply csInf_le (ortho_bddBelow F (by omega) hs (by omega))
      exact rop_implies_ortho F haF
    have hD : Audit.A3696s3.deltaS F s + Audit.A3696s3.thetaS F s +
        Audit.A3696s3.thetaSSprime F s (2 * s) < 1 := by linarith
    obtain ⟨T, ht, hTc⟩ := hc
    intro y hy hne
    have hyF : matLinear F (WithLp.toLp 2 y) = matLinear F (WithLp.toLp 2 c) := by
      rwa [hGF]
    have hy' : F.mulVec y = F.mulVec c := by
      have hh := congrArg WithLp.ofLp hyF
      simpa only [matLinear_apply, WithLp.ofLp_toLp] using hh
    have hres := hB p m F s hs (by omega) (by omega) (by omega) hD T c ht hTc y hy'
    have hne' : Audit.A3696s3.l1norm c ≠ Audit.A3696s3.l1norm y := by
      intro he
      apply hne
      have hyc := hres.2 he.symm.le
      simpa only [WithLp.ofLp_toLp] using congrArg (WithLp.toLp 2) hyc
    simpa only [Audit.A3696.lOne, Audit.A3696s3.l1norm] using
      lt_of_le_of_ne hres.1 hne'

end Sub.S4510
