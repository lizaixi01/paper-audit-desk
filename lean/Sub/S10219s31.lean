import Mathlib
import Audit.A10219
import Audit.A10219s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s31

open scoped BigOperators Matrix

private lemma tangent_iff_range {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hU : Audit.A10219.frame U) (hV : Audit.A10219.frame V)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X ∈ LinearMap.range (Audit.A10219.tangentLin U V) ↔ Audit.A10219.tangent U V X := by
  have hU_eq : Uᵀ * U = 1 := hU
  have hV_eq : Vᵀ * V = 1 := hV
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨Uᵀ * Y, (Y - U * (Uᵀ * Y)) * V, ?_⟩
    change Audit.A10219.proj U * Y + Y * Audit.A10219.proj V -
        Audit.A10219.proj U * Y * Audit.A10219.proj V =
      U * (Uᵀ * Y) + (Y - U * (Uᵀ * Y)) * V * Vᵀ
    simp only [Audit.A10219.proj, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  · rintro ⟨B, A, rfl⟩
    refine ⟨U * B + A * Vᵀ, ?_⟩
    change Audit.A10219.proj U * (U * B + A * Vᵀ) + (U * B + A * Vᵀ) * Audit.A10219.proj V -
        Audit.A10219.proj U * (U * B + A * Vᵀ) * Audit.A10219.proj V =
      U * B + A * Vᵀ
    have hUU : Audit.A10219.proj U * U = U := by
      simp [Audit.A10219.proj, Matrix.mul_assoc, hU_eq]
    have hVV : Vᵀ * Audit.A10219.proj V = Vᵀ := by
      calc Vᵀ * (V * Vᵀ) = (Vᵀ * V) * Vᵀ := by simp [Matrix.mul_assoc]
        _ = Vᵀ := by rw [hV_eq, Matrix.one_mul]
    calc Audit.A10219.proj U * (U * B + A * Vᵀ) + (U * B + A * Vᵀ) * Audit.A10219.proj V -
            Audit.A10219.proj U * (U * B + A * Vᵀ) * Audit.A10219.proj V
        = (U * B + Audit.A10219.proj U * (A * Vᵀ)) + (U * B * Audit.A10219.proj V + A * Vᵀ) -
            (U * B * Audit.A10219.proj V + Audit.A10219.proj U * (A * Vᵀ)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hUU]
            simp only [Matrix.mul_assoc, hVV]
      _ = U * B + A * Vᵀ := by abel

private lemma finrank_frame_le {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (hU : Audit.A10219.frame U) : r ≤ m := by
  have hinj : Function.Injective U.mulVec := by
    intro x y hxy
    have : (Uᵀ * U).mulVec x = (Uᵀ * U).mulVec y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa [show Uᵀ * U = 1 from hU] using this
  have hle := LinearMap.finrank_le_finrank_of_injective (f := U.mulVecLin) hinj
  simpa [Module.finrank_pi] using hle

private lemma vec_eq_frame_span {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (hU : Audit.A10219.frame U) (W : Submodule ℝ (Fin m → ℝ))
    (hspan : W = Submodule.span ℝ {v | ∃ a : Fin r, v = fun i => U i a}) :
    W = LinearMap.range U.mulVecLin := by
  rw [hspan]
  ext x
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro v ⟨a, rfl⟩
      refine ⟨Pi.single a 1, ?_⟩
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · exact ⟨0, by simp⟩
    · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
      exact ⟨cy + cz, map_add _ _ _⟩
    · rintro c y _ ⟨cy, rfl⟩
      exact ⟨c • cy, map_smul _ _ _⟩
  · rintro ⟨c, rfl⟩
    have : U.mulVecLin c = ∑ a : Fin r, c a • (fun i : Fin m => U i a) := by
      funext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨a, rfl⟩

private lemma tangentSpace_eq_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hU : Audit.A10219.frame U) (hV : Audit.A10219.frame V)
    (hcol : Audit.A10219s31.claimColSpace M = LinearMap.range U.mulVecLin)
    (hrow : Audit.A10219s31.claimRowSpace M = LinearMap.range V.mulVecLin)
    (hsq : m = n) :
    ∀ (hm : m = n),
    Audit.A10219s31.claimTangentSpace (hm ▸ M) =
      LinearMap.range (Audit.A10219.tangentLin (hm ▸ U) V) := by
  intro hm
  subst hm
  dsimp only
  ext X
  rw [tangent_iff_range U V hU hV]
  constructor
  · intro hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro A (⟨u, hu, x, rfl⟩ | ⟨y, v, hv, rfl⟩)
      · rw [hcol] at hu
        rcases hu with ⟨c, rfl⟩
        refine ⟨Matrix.of fun a j => c a * x j, 0, ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.zero_mul, add_zero, Matrix.of_apply,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      · rw [hrow] at hv
        rcases hv with ⟨d, rfl⟩
        refine ⟨0, Matrix.of fun i a => y i * d a, ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.mul_zero, zero_add, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    · exact ⟨0, 0, by simp⟩
    · rintro X₁ X₂ _ _ ⟨B₁, A₁, rfl⟩ ⟨B₂, A₂, rfl⟩
      exact ⟨B₁ + B₂, A₁ + A₂, by simp [Matrix.mul_add, Matrix.add_mul]; abel⟩
    · rintro c X₁ _ ⟨B₁, A₁, rfl⟩
      exact ⟨c • B₁, c • A₁, by simp [Matrix.mul_smul, Matrix.smul_mul, smul_add]⟩
  · rintro ⟨B, A, rfl⟩
    have hUB : U * B ∈ Audit.A10219s31.claimTangentSpace M := by
      have hdecomp : U * B = ∑ a : Fin r, (fun i j => U i a * B a j) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
      left
      refine ⟨fun i => U i a, ?_, fun j => B a j, rfl⟩
      rw [hcol]
      refine ⟨Pi.single a 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hAV : A * Vᵀ ∈ Audit.A10219s31.claimTangentSpace M := by
      have hdecomp : A * Vᵀ = ∑ a : Fin r, (fun i j => A i a * V j a) := by
        ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
      right
      refine ⟨fun i => A i a, fun j => V j a, ?_, rfl⟩
      rw [hrow]
      refine ⟨Pi.single a 1, ?_⟩
      funext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact Submodule.add_mem _ hUB hAV

private lemma exists_frame_of_submodule {n r : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hr : Module.finrank ℝ W = r) :
    ∃ U : Matrix (Fin n) (Fin r) ℝ, Audit.A10219.frame U ∧
      W = LinearMap.range U.mulVecLin := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.comap e.toLinearMap
  have hr' : Module.finrank ℝ W' = r := by
    rw [← hr]
    have hmap : Submodule.map e.toLinearMap W' = W := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨e.symm x, by simpa [W'] using hx, by simp⟩
    rw [← hmap]
    exact (e.submoduleMap W').finrank_eq
  let b : OrthonormalBasis (Fin r) ℝ W' := (stdOrthonormalBasis ℝ W').reindex (Fintype.equivOfCardEq (by simp [hr']))
  let U : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i a => (b a : EuclideanSpace ℝ (Fin n)) i
  have hU : Audit.A10219.frame U := by
    ext a c
    have horth := (orthonormal_iff_ite.mp b.orthonormal) a c
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      U, dotProduct, star_trivial] at horth ⊢
    convert horth using 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨U, hU, ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : e.symm x ∈ W' := by simpa [W'] using hx
    let coords : Fin r → ℝ := b.repr ⟨e.symm x, hx'⟩
    refine ⟨coords, ?_⟩
    have hsum := b.sum_repr ⟨e.symm x, hx'⟩
    funext i
    have hi := congr_arg (fun v : W' => (v : EuclideanSpace ℝ (Fin n)) i) hsum
    have hsum_val : ((∑ a : Fin r, b.repr ⟨e.symm x, hx'⟩ a • b a : W') : EuclideanSpace ℝ (Fin n)) i =
        ∑ a : Fin r, b.repr ⟨e.symm x, hx'⟩ a * (b a : EuclideanSpace ℝ (Fin n)) i := by
      have : ((∑ a : Fin r, b.repr ⟨e.symm x, hx'⟩ a • b a : W') : EuclideanSpace ℝ (Fin n)) =
          ∑ a : Fin r, b.repr ⟨e.symm x, hx'⟩ a • (b a : EuclideanSpace ℝ (Fin n)) := by
        simp
      rw [this]
      simp [smul_eq_mul]
    rw [hsum_val] at hi
    simpa [Matrix.mulVec, dotProduct, U, coords, e, mul_comm] using hi
  · rintro ⟨c, rfl⟩
    have hmem : ∑ a : Fin r, c a • (b a : EuclideanSpace ℝ (Fin n)) ∈ W' :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (b a).2
    have hmap : e (∑ a : Fin r, c a • (b a : EuclideanSpace ℝ (Fin n))) ∈ W := hmem
    convert hmap using 1
    funext i
    simp [Matrix.mulVec, dotProduct, U, e, mul_comm]

private lemma colSpace_eq_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219s31.claimColSpace M = LinearMap.range M.mulVecLin := by
  ext x
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro v ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    · exact ⟨0, by simp⟩
    · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩; exact ⟨cy + cz, map_add _ _ _⟩
    · rintro c y _ ⟨cy, rfl⟩; exact ⟨c • cy, map_smul _ _ _⟩
  · rintro ⟨c, rfl⟩
    have : M.mulVecLin c = ∑ j : Fin n, c j • (fun i : Fin m => M i j) := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma rowSpace_eq_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219s31.claimRowSpace M = LinearMap.range Mᵀ.mulVecLin := by
  exact colSpace_eq_range Mᵀ

private def pad_frame {m d r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i a => if h : i.val < m then U ⟨i.val, h⟩ a else 0

private lemma pad_frame_is_frame {m d r : ℕ} (hmd : m ≤ d) (U : Matrix (Fin m) (Fin r) ℝ)
    (hU : Audit.A10219.frame U) :
    Audit.A10219.frame (pad_frame (d := d) U) := by
  ext a c
  have h1 := congr_fun₂ hU a c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pad_frame, Matrix.of_apply] at h1 ⊢
  rw [← h1]
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin d => i.val < m)]
  · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      have hv := congr_arg Fin.val h
      exact Fin.ext hv
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hmd⟩, by simp [j.isLt], rfl⟩
    · intro i hi; simp [(Finset.mem_filter.mp hi).2]
  · intro i _ hne; exact by_contra fun h => hne (by simp [h])

theorem solution : Audit.A10219.claim_31 ↔ Audit.A10219s31.claim_1 := by
  constructor
  · intro h n r hn hrn
    refine ⟨by simp [Module.finrank_matrix, sq], ?_⟩
    intro M hrank
    have hcol := colSpace_eq_range M
    have hrow := rowSpace_eq_range M
    have hrow_rank : Module.finrank ℝ (Audit.A10219s31.claimRowSpace M) = r := by
      rw [hrow]
      rw [hcol] at hrank
      have : Mᵀ.rank = M.rank := Matrix.rank_transpose M
      simpa [Matrix.rank] using this.trans hrank
    rcases exists_frame_of_submodule (Audit.A10219s31.claimColSpace M) hrank with ⟨U, hU, hUeq⟩
    rcases exists_frame_of_submodule (Audit.A10219s31.claimRowSpace M) hrow_rank with ⟨V, hV, hVeq⟩
    have htan := tangentSpace_eq_range M U V hU hV hUeq hVeq rfl rfl
    have hdim := (h n n r U V hU hV).2
    rw [htan]
    have hdim_nat : Module.finrank ℝ (LinearMap.range (Audit.A10219.tangentLin U V)) = (2 * n - r) * r := by
      have hcast : ((Module.finrank ℝ (LinearMap.range (Audit.A10219.tangentLin U V)) : ℕ) : ℝ) =
          (((2 * n - r) * r : ℕ) : ℝ) := by
        rw [hdim]
        push_cast [Nat.cast_sub (by omega : r ≤ 2 * n)]
        ring
      exact_mod_cast hcast
    exact hdim_nat
  · intro h m n r U V hU hV
    refine ⟨tangent_iff_range U V hU hV, ?_⟩
    have hrm : r ≤ m := finrank_frame_le U hU
    have hrn : r ≤ n := finrank_frame_le V hV
    by_cases hm0 : m = 0
    · subst hm0
      have hr0 : r = 0 := by omega
      subst hr0
      have : Subsingleton (LinearMap.range (Audit.A10219.tangentLin U V)) := by
        infer_instance
      simp [Module.finrank_zero_of_subsingleton]
    by_cases hn0 : n = 0
    · subst hn0
      have hr0 : r = 0 := by omega
      subst hr0
      have : Subsingleton (LinearMap.range (Audit.A10219.tangentLin U V)) := by
        infer_instance
      simp [Module.finrank_zero_of_subsingleton]
    set d : ℕ := max m n
    have hd : 0 < d := by omega
    have hrd : r ≤ d := by omega
    let U' : Matrix (Fin d) (Fin r) ℝ := pad_frame U
    let V' : Matrix (Fin d) (Fin r) ℝ := pad_frame V
    have hU' : Audit.A10219.frame U' := pad_frame_is_frame (le_max_left m n) U hU
    have hV' : Audit.A10219.frame V' := pad_frame_is_frame (le_max_right m n) V hV
    let M' : Matrix (Fin d) (Fin d) ℝ := U' * V'ᵀ
    have hcolM' : Audit.A10219s31.claimColSpace M' = LinearMap.range U'.mulVecLin := by
      rw [colSpace_eq_range]
      ext x; constructor
      · rintro ⟨c, rfl⟩; exact ⟨V'ᵀ.mulVec c, by simp only [M', Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]⟩
      · rintro ⟨c, rfl⟩; refine ⟨V'.mulVec c, ?_⟩
        simp only [M', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [show V'ᵀ * V' = 1 from hV', Matrix.mul_one]
    have hrowM' : Audit.A10219s31.claimRowSpace M' = LinearMap.range V'.mulVecLin := by
      rw [rowSpace_eq_range]
      have hMt : M'ᵀ = V' * U'ᵀ := by simp [M', Matrix.transpose_mul]
      rw [hMt]
      ext x; constructor
      · rintro ⟨c, rfl⟩; exact ⟨U'ᵀ.mulVec c, by simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]⟩
      · rintro ⟨c, rfl⟩; refine ⟨U'.mulVec c, ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [show U'ᵀ * U' = 1 from hU', Matrix.mul_one]
    have hU'_rank : Module.finrank ℝ (Audit.A10219s31.claimColSpace M') = r := by
      rw [hcolM']
      have hinj : Function.Injective U'.mulVecLin := by
        intro x y hxy
        have : (U'ᵀ * U').mulVec x = (U'ᵀ * U').mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congr_arg U'ᵀ.mulVec hxy
        simpa [show U'ᵀ * U' = 1 from hU'] using this
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have hdd_dim : Module.finrank ℝ (LinearMap.range (Audit.A10219.tangentLin U' V')) = (2 * d - r) * r := by
      have htan := tangentSpace_eq_range M' U' V' hU' hV' hcolM' hrowM' rfl rfl
      rw [← htan]
      exact (h d r hd hrd).2 M' hU'_rank
    -- Exact restriction map φ : range (tangentLin U' V') →ₗ (range (U*·) × range (·*Vᵀ))
    -- Actually φ extracts the top-right (Fin m × Fin (d-n)) and bottom-left (Fin (d-m) × Fin n) blocks!
    let topRight : LinearMap.range (Audit.A10219.tangentLin U' V') →ₗ[ℝ]
        (Matrix (Fin m) (Fin (d - n)) ℝ) :=
      { toFun := fun X => Matrix.of fun i j =>
          X.1 ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
            ⟨n + j.val, by omega⟩
        map_add' := fun X Y => by ext i j; rfl
        map_smul' := fun c X => by ext i j; rfl }
    let botLeft : LinearMap.range (Audit.A10219.tangentLin U' V') →ₗ[ℝ]
        (Matrix (Fin (d - m)) (Fin n) ℝ) :=
      { toFun := fun X => Matrix.of fun i j =>
          X.1 ⟨m + i.val, by omega⟩
            ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩
        map_add' := fun X Y => by ext i j; rfl
        map_smul' := fun c X => by ext i j; rfl }
    let φ := topRight.prod botLeft
    let R1 : Submodule ℝ (Matrix (Fin m) (Fin (d - n)) ℝ) :=
      LinearMap.range ({ toFun := fun B : Matrix (Fin r) (Fin (d - n)) ℝ => U * B
                         map_add' := fun B₁ B₂ => Matrix.mul_add U B₁ B₂
                         map_smul' := fun c B => by
                           ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] } :
        Matrix (Fin r) (Fin (d - n)) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin (d - n)) ℝ)
    let R2 : Submodule ℝ (Matrix (Fin (d - m)) (Fin n) ℝ) :=
      LinearMap.range ({ toFun := fun A : Matrix (Fin (d - m)) (Fin r) ℝ => A * Vᵀ
                         map_add' := fun A₁ A₂ => Matrix.add_mul A₁ A₂ Vᵀ
                         map_smul' := fun c A => by
                           ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] } :
        Matrix (Fin (d - m)) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin (d - m)) (Fin n) ℝ)
    have hker_eq : Module.finrank ℝ (LinearMap.ker φ) =
        Module.finrank ℝ (LinearMap.range (Audit.A10219.tangentLin U V)) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨X, hX⟩ =>
            ⟨Matrix.of fun i j => X.1 ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
              ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩, ?_⟩
          invFun := fun ⟨X, hX⟩ =>
            ⟨⟨Matrix.of fun i j => if hi : i.val < m then
                if hj : j.val < n then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0, ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      · rcases (tangent_iff_range U' V' hU' hV' X.1).mp X.2 with ⟨B', A', hXeq⟩
        rw [tangent_iff_range U V hU hV]
        refine ⟨Matrix.of fun a j => B' a ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩,
                Matrix.of fun i a => A' ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩ a, ?_⟩
        ext i j
        have hpt := congr_fun₂ hXeq ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
          ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩
        simpa [Matrix.mul_apply, U', V', pad_frame, i.isLt, j.isLt] using hpt
      · rcases (tangent_iff_range U V hU hV X).mp hX with ⟨B, A, hXeq⟩
        rw [tangent_iff_range U' V' hU' hV']
        refine ⟨Matrix.of fun a j => if hj : j.val < n then B a ⟨j.val, hj⟩ else 0,
                Matrix.of fun i a => if hi : i.val < m then A ⟨i.val, hi⟩ a else 0, ?_⟩
        ext i j
        by_cases hi : i.val < m <;> by_cases hj : j.val < n
        · have hpt := congr_fun₂ hXeq ⟨i.val, hi⟩ ⟨j.val, hj⟩
          simpa [Matrix.mul_apply, U', V', pad_frame, hi, hj] using hpt
        · simp [Matrix.mul_apply, U', V', pad_frame, hi, hj]
        · simp [Matrix.mul_apply, U', V', pad_frame, hi, hj]
        · simp [Matrix.mul_apply, U', V', pad_frame, hi, hj]
      · rw [LinearMap.mem_ker]
        apply Prod.ext <;> ext i j <;> simp [φ, topRight, botLeft]
      · rintro ⟨⟨X, hX⟩, hker⟩
        rw [LinearMap.mem_ker] at hker
        have h1 := congr_arg Prod.fst hker
        have h2 := congr_arg Prod.snd hker
        rcases (tangent_iff_range U' V' hU' hV' X).mp hX with ⟨B', A', hXeq⟩
        apply Subtype.ext; apply Subtype.ext; ext i j
        by_cases hi : i.val < m <;> by_cases hj : j.val < n
        · simp [hi, hj]
        · have hj' : j.val - n < d - n := by omega
          have hpt := congr_fun₂ h1 ⟨i.val, hi⟩ ⟨j.val - n, hj'⟩
          have hfeq : (⟨n + (j.val - n), by have := j.isLt; omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
          have hX0 : X ⟨i.val, lt_of_lt_of_le hi (le_max_left m n)⟩ ⟨n + (j.val - n), by have := j.isLt; omega⟩ = 0 := hpt
          rw [show (⟨i.val, lt_of_lt_of_le hi (le_max_left m n)⟩ : Fin d) = i from rfl, hfeq] at hX0
          simpa [hi, hj] using hX0.symm
        · have hi' : i.val - m < d - m := by omega
          have hpt := congr_fun₂ h2 ⟨i.val - m, hi'⟩ ⟨j.val, hj⟩
          have hfeq : (⟨m + (i.val - m), by have := i.isLt; omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          have hX0 : X ⟨m + (i.val - m), by have := i.isLt; omega⟩ ⟨j.val, lt_of_lt_of_le hj (le_max_right m n)⟩ = 0 := hpt
          rw [hfeq, show (⟨j.val, lt_of_lt_of_le hj (le_max_right m n)⟩ : Fin d) = j from rfl] at hX0
          simpa [hi, hj] using hX0.symm
        · have hpt := congr_fun₂ hXeq i j
          simpa [Matrix.mul_apply, U', V', pad_frame, hi, hj] using hpt.symm
      · rintro ⟨X, _⟩; apply Subtype.ext; ext i j; simp
    have hrange_eq : LinearMap.range φ = R1.prod R2 := by
      ext ⟨P, Q⟩
      constructor
      · rintro ⟨⟨X, hX⟩, hPQ⟩
        have hP := congr_arg Prod.fst hPQ
        have hQ := congr_arg Prod.snd hPQ
        rcases (tangent_iff_range U' V' hU' hV' X).mp hX with ⟨B', A', hXeq⟩
        constructor
        · refine ⟨Matrix.of fun a j => B' a ⟨n + j.val, by omega⟩, ?_⟩
          rw [← hP]; ext i j
          have hpt := congr_fun₂ hXeq ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
            ⟨n + j.val, by omega⟩
          change (U * Matrix.of fun a j => B' a ⟨n + j.val, by omega⟩) i j =
            X ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩ ⟨n + j.val, by omega⟩
          rw [hpt]
          simp [Matrix.mul_apply, U', V', pad_frame, i.isLt]
        · refine ⟨Matrix.of fun i a => A' ⟨m + i.val, by omega⟩ a, ?_⟩
          rw [← hQ]; ext i j
          have hpt := congr_fun₂ hXeq ⟨m + i.val, by omega⟩
            ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩
          change (Matrix.of (fun i a => A' ⟨m + i.val, by omega⟩ a) * Vᵀ) i j =
            X ⟨m + i.val, by omega⟩ ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩
          rw [hpt]
          simp [Matrix.mul_apply, U', V', pad_frame, j.isLt]
      · rintro ⟨⟨B₂, hB₂⟩, ⟨A₂, hA₂⟩⟩
        let B' : Matrix (Fin r) (Fin d) ℝ :=
          Matrix.of fun a j => if hj : j.val < n then 0 else B₂ a ⟨j.val - n, by omega⟩
        let A' : Matrix (Fin d) (Fin r) ℝ :=
          Matrix.of fun i a => if hi : i.val < m then 0 else A₂ ⟨i.val - m, by omega⟩ a
        refine ⟨⟨U' * B' + A' * V'ᵀ, (tangent_iff_range U' V' hU' hV' _).mpr ⟨B', A', rfl⟩⟩, ?_⟩
        apply Prod.ext
        · rw [← hB₂]; ext i j
          change (U' * B' + A' * V'ᵀ) ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
            ⟨n + j.val, by omega⟩ = (U * B₂) i j
          simp [Matrix.mul_apply, U', V', pad_frame, B', A', i.isLt,
            show ¬(n + j.val < n) by omega, show n + j.val - n = j.val by omega]
        · rw [← hA₂]; ext i j
          change (U' * B' + A' * V'ᵀ) ⟨m + i.val, by omega⟩
            ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩ = (A₂ * Vᵀ) i j
          simp [Matrix.mul_apply, U', V', pad_frame, B', A', j.isLt,
            show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega]
    have hR1_dim : Module.finrank ℝ R1 = r * (d - n) := by
      have hinj : Function.Injective (fun B : Matrix (Fin r) (Fin (d - n)) ℝ => U * B) := by
        intro B₁ B₂ hB
        have : Uᵀ * (U * B₁) = Uᵀ * (U * B₂) := congr_arg (Uᵀ * ·) hB
        simpa [← Matrix.mul_assoc, show Uᵀ * U = 1 from hU] using this
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin, Module.finrank_self, mul_one]
    have hR2_dim : Module.finrank ℝ R2 = (d - m) * r := by
      have hinj : Function.Injective (fun A : Matrix (Fin (d - m)) (Fin r) ℝ => A * Vᵀ) := by
        intro A₁ A₂ hA
        have : A₁ * Vᵀ * V = A₂ * Vᵀ * V := congr_arg (· * V) hA
        simpa [Matrix.mul_assoc, show Vᵀ * V = 1 from hV] using this
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin, Module.finrank_self, mul_one]
    have hprod_dim : Module.finrank ℝ (R1.prod R2) = Module.finrank ℝ R1 + Module.finrank ℝ R2 := by
      let eProd : (R1.prod R2) ≃ₗ[ℝ] (R1 × R2) :=
        { toFun := fun ⟨x, hx⟩ => (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩)
          invFun := fun ⟨a, b⟩ => ⟨(a.1, b.1), ⟨a.2, b.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eProd.finrank_eq, Module.finrank_prod]
    have hrn_eq := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_eq, hprod_dim, hR1_dim, hR2_dim, hker_eq, hdd_dim] at hrn_eq
    have hnat : Module.finrank ℝ (LinearMap.range (Audit.A10219.tangentLin U V)) =
        (m + n - r) * r := by
      have h1 : (2 * d - r) * r = (m + n - r) * r + (r * (d - n) + (d - m) * r) := by
        have hdm : m ≤ d := le_max_left m n
        have hdn : n ≤ d := le_max_right m n
        zify [show r ≤ 2 * d by omega, show r ≤ m + n by omega, hdm, hdn]
        ring
      omega
    rw [hnat]
    push_cast [Nat.cast_sub (by omega : r ≤ m + n)]
    ring

end Sub.S10219s31
