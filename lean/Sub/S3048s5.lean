import Mathlib
import Audit.A3048
import Audit.A3048s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3048s5

open Audit.A3048 Matrix
open scoped ComplexOrder

variable {p : ℕ} [NeZero p]

private theorem invertibleS (p : ℕ) [NeZero p] :
    shiftMatrix p * (shiftMatrix p)⁻¹ = 1 := by
  let b : Matrix (ZMod p) (ZMod p) ℂ := fun i j => if j = i + 1 then 1 else 0
  have hb : shiftMatrix p * b = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : ZMod p, (if i = k + 1 then (1:ℂ) else 0) *
      (if j = k + 1 then 1 else 0)) = _
    simp [← sub_eq_iff_eq_add,ite_mul,eq_comm]
  rw [Matrix.inv_eq_right_inv hb,hb]

private theorem stepShift (q : ZMod p → ℂ) :
    shiftMatrix p * diagonal q = diagonal (fun i => q (i-1)) * shiftMatrix p := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e : i = j+1
  · subst i
    simp [shiftMatrix]
  · simp [shiftMatrix,e]

private theorem shifted (q : ZMod p → ℂ) (k : ℕ) :
    shiftMatrix p ^ k * diagonal q * ((shiftMatrix p)⁻¹)^k =
      diagonal (fun i => q (i - (k : ZMod p))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = shiftMatrix p * (shiftMatrix p ^ k * diagonal q * ((shiftMatrix p)⁻¹)^k) *
            (shiftMatrix p)⁻¹ := by
            rw [pow_succ' (shiftMatrix p),pow_succ]
            simp only [mul_assoc]
      _ = _ := by
        rw [ih,stepShift,mul_assoc,invertibleS,mul_one]
        congr 1
        funext i
        rw [Nat.cast_succ,sub_sub,add_comm (1:ZMod p)]

private theorem spans (q : ZMod p → ℂ) :
    Submodule.span ℂ (Set.range (fun k : ZMod p => shiftMatrix p ^ k.val * diagonal q *
        ((shiftMatrix p)⁻¹) ^ k.val)) =
        LinearMap.range (diagonalLinearMap (ZMod p) ℂ ℂ) ↔
    Submodule.span ℂ {f : ZMod p → ℂ | ∃ k : ZMod p, f = fun g => q (g-k)} = ⊤ := by
  let d := diagonalLinearMap (ZMod p) ℂ ℂ
  let orbit : Set (ZMod p → ℂ) := {f | ∃ k, f = fun g => q (g-k)}
  have img : Set.range (fun k : ZMod p => shiftMatrix p ^ k.val * diagonal q *
      ((shiftMatrix p)⁻¹) ^ k.val) = d '' orbit := by
    ext X
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨_,⟨k,rfl⟩,?_⟩
      dsimp only
      rw [shifted,ZMod.natCast_zmod_val]
      rfl
    · rintro ⟨f,⟨k,rfl⟩,rfl⟩
      refine ⟨k,?_⟩
      dsimp only
      rw [shifted,ZMod.natCast_zmod_val]
      rfl
  have inj : Function.Injective d := Matrix.diagonal_injective
  rw [img,← Submodule.map_span,← Submodule.map_top d]
  exact (Submodule.map_injective_of_injective inj).eq_iff

private theorem projection (q : ZMod p → ℂ) (sq : ∀ i, q i * q i = q i) :
    (diagonal q).PosSemidef ∧ (1 - diagonal q).PosSemidef := by
  have z (i : ZMod p) : q i = 0 ∨ q i = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (sq i)
  constructor
  · apply PosSemidef.diagonal
    intro i
    change 0 ≤ q i
    rcases z i with e|e <;> simp [e]
  · rw [← diagonal_one,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ 1 - q i
    rcases z i with e|e <;> simp [e]

theorem solution : Audit.A3048.claim_5 ↔ Audit.A3048s5.claim_1 := by
  constructor
  · rintro h n _ hp rfl
    letI : NeZero (2*n-1) := ⟨hp.ne_zero⟩
    obtain ⟨c,d⟩ := h n hp
    constructor
    · intro X x y f hf norm
      have nz : f 0 ≠ 0 := fun eq => by simpa [eq] using norm 0
      have e : f 0 = 1 := by
        apply mul_left_cancel₀ nz
        rw [← hf,zero_add,mul_one]
      exact c X (Finset.nonempty_iff_ne_empty.mpr x) (fun eq => y (Finset.coe_eq_univ.mpr eq))
        (AddChar.mk f e hf)
    · intro q sq sa nz no
      apply (spans q).mp
      have pp := projection q sq
      apply d q _ _ pp.1 pp.2
      · obtain ⟨i,hi⟩ := nz
        exact fun e => hi (congrFun (diagonal_eq_zero.mp e) i)
      · obtain ⟨i,hi⟩ := no
        exact fun e => hi (congrFun (diagonal_eq_one.mp e) i)
      · ext i j
        by_cases eq : i = j
        · subst j
          simp [sa]
        · simp [diagonal_apply,eq,Ne.symm eq]
      · rw [diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext sq)
  · intro h n hp
    letI : NeZero (2*n-1) := ⟨hp.ne_zero⟩
    obtain ⟨c,d⟩ := h n _ hp rfl
    constructor
    · intro X x y f
      exact c X x.ne_empty (fun eq => y (Finset.coe_eq_univ.mp eq)) f f.map_add_eq_mul f.norm_apply
    · intro q sa sq _ _ nz no
      apply (spans q).mpr
      apply d
      · rw [diagonal_mul_diagonal] at sq
        exact fun i => congrFun (diagonal_injective sq) i
      · intro i
        have a := congrArg (fun M => M i i) sa
        simpa using a
      · by_contra! e
        exact nz (diagonal_eq_zero.mpr (funext e))
      · by_contra! e
        exact no (diagonal_eq_one.mpr (funext e))

end Sub.S3048s5
