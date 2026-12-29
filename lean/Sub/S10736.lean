import Audit.A10219
import Audit.A10219s38
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10736

open Audit.A10219 Audit.A10219s38

private theorem col_range {n : ℕ} (M : RMat n n) (j : Fin n) :
    M.col j ∈ LinearMap.range M.mulVecLin := by
  exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩

private theorem outer_rank {n : ℕ} {z w : Fin n → ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    matrixRank (outer z w) = 1 := by
  apply Nat.le_antisymm (Matrix.rank_vecMulVec_le z w)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  apply Module.finrank_pos_iff.mpr
  refine ⟨⟨⟨_, col_range (outer z w) j⟩, 0, ?_⟩⟩
  intro h
  exact mul_ne_zero hi hj (congrArg (fun x => x.val i) h)

private theorem factor_rank {n : ℕ} (M : RMat n n) (h : matrixRank M = 1) :
    ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ M = outer z w := by
  unfold matrixRank at h
  obtain ⟨z, hz, gen⟩ := finrank_eq_one_iff'.mp h
  have cert (j : Fin n) : ∃ a : ℝ, a • z.val = M.col j := by
    obtain ⟨a, ha⟩ := gen ⟨_, col_range M j⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  choose w hw using cert
  have e : M = outer z.val w := by
    ext i j
    change M.col j i = z.val i * w j
    rw [← hw j, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨z.val, w, fun h' => hz (Subtype.ext h'), ?_, e⟩
  intro hw0
  have m0 : M = 0 := by
    rw [e, hw0]
    ext i j
    change z.val i * 0 = 0
    exact mul_zero _
  obtain ⟨x,hx⟩ := z.property
  apply hz
  apply Subtype.ext
  rw [← hx, Matrix.mulVecLin_apply, m0, Matrix.zero_mulVec]
  rfl

theorem solution : Audit.A10219.claim_38 ↔ Audit.A10219s38.claim_1 := by
  classical
  constructor
  · intro nclaim n hn v hv
    let o : Fin n := ⟨0, hn⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have he0 : stdBasisVec n o ≠ 0 := by
      intro h
      have q := congrFun h o
      simp [stdBasisVec] at q
    obtain ⟨hr, ho, ha⟩ := nclaim n o v hv0
    refine ⟨outer_rank he0 hv0, hr, fun i hi j => ho i j hi, ?_⟩
    rintro Ω ⟨j, hj⟩
    obtain ⟨z, w, hz, hw, ha', hd⟩ := ha Ω.toFinset ⟨j, by simpa using hj⟩
    refine ⟨outer z w, outer_rank hz hw, ?_, hd⟩
    exact fun p hp => ha' p.1 p.2 (Set.mem_toFinset.mpr hp)
  · intro av n i y hy
    let o : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩
    let e := stdBasisVec n i
    let τ := Equiv.swap i o
    have hs : 0 < ∑ j, (y j)^2 := by
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨b, Finset.mem_univ b, sq_pos_of_ne_zero hb⟩
    let d := Real.sqrt (∑ j, (y j)^2)
    have hd : d ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    let v : Fin n → ℝ := fun j => y j / d
    have norm : ∑ j, (v j)^2 = 1 := by
      simp only [v, div_pow, ← Finset.sum_div, d, Real.sq_sqrt hs.le, div_self hs.ne']
    let B := rankOneOuter (stdBasisVec n o) v
    obtain ⟨_, hrow, hoff, hmissing⟩ := av n o.isLt v norm
    have back (a b) : d * B (τ a) b = outer e y a b := by
      by_cases h : a = i
      · subst a
        have hτ : τ i = o := Equiv.swap_apply_left _ _
        rw [hτ, show B o b = v b from hrow b]
        change d * (y b / d) = (if i = i then (1:ℝ) else 0) * y b
        simp [mul_div_cancel₀ _ hd]
      · have hτ : τ a ≠ o := fun he => h (τ.injective (he.trans (Equiv.swap_apply_left i o).symm))
        rw [show B (τ a) b = 0 from hoff (τ a) hτ b]
        simp [outer, e, stdBasisVec, h]
    refine ⟨?_, ?_, ?_⟩
    · intro b
      change outer e y i b = y b
      rw [← back, show τ i = o from Equiv.swap_apply_left _ _, show B o b = v b from hrow b]
      exact mul_div_cancel₀ _ hd
    · intro a b h
      change outer e y a b = 0
      have hτ : τ a ≠ o := fun he => h (τ.injective (he.trans (Equiv.swap_apply_left i o).symm))
      rw [← back, show B (τ a) b = 0 from hoff (τ a) hτ b, mul_zero]
    rintro S ⟨j,hj⟩
    let Ω : Set (Fin n × Fin n) := {p | (τ p.1,p.2) ∈ S}
    have hm : (o, j) ∉ Ω := by
      change (τ o, j) ∉ S
      rwa [show τ o = i from Equiv.swap_apply_right _ _]
    obtain ⟨M, hM, ha, hne⟩ := hmissing Ω ⟨j,hm⟩
    obtain ⟨z,w,hz,hw,hzw⟩ := factor_rank M hM
    let u : Fin n → ℝ := z ∘ τ
    let t : Fin n → ℝ := fun b => d * w b
    have target (a b) : outer u t a b = d * M (τ a) b := by
      rw [hzw]
      change z (τ a) * (d * w b) = d * (z (τ a) * w b)
      exact mul_left_comm _ _ _
    have inv (a) : τ (τ a) = a := Equiv.swap_apply_self _ _ _
    refine ⟨u, t, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hz
      funext a
      have q := congrFun h (τ a)
      change z (τ (τ a)) = 0 at q
      rwa [inv] at q
    · intro h
      exact hw (funext fun b => (mul_eq_zero.mp (congrFun h b)).resolve_left hd)
    · intro a b hab
      change outer u t a b = outer e y a b
      rw [target, ← back]
      apply congrArg (d * ·)
      apply ha (τ a, b)
      change (τ (τ a), b) ∈ S
      rwa [inv]
    · intro heq
      apply hne
      change M = B
      ext a b
      apply mul_left_cancel₀ hd
      have h : outer u t (τ a) b = outer e y (τ a) b :=
        congrArg (fun X : RMat n n => X (τ a) b) heq
      rwa [target, ← back, inv] at h

end Sub.S10736
