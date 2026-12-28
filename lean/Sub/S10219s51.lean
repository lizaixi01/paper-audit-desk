import Mathlib
import Audit.A10219
import Audit.A10219s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s51

open Audit.A10219 Audit.A10219s51 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    isOrthonormalFamily n r u ↔ frame (mat u) := by
  unfold isOrthonormalFamily frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem bounds {n r : ℕ} (u : Fin r → Fin n → ℝ) (μ : ℝ) :
    obeysSizeBound n r μ u ↔ boundedEntries (mat u) μ := by
  unfold obeysSizeBound boundedEntries mat
  simp only [sq_abs,Matrix.of_apply]
  exact forall_comm

private theorem normEq {n r : ℕ} (hn : 0 < n) (u v : Fin r → Fin n → ℝ) (c : ℝ) :
    infinityNormEq (rankOneSum n r u v) c ↔ maxAbs (mat u * (mat v)ᵀ) = c := by
  let f : Fin n × Fin n → ℝ := fun p => |rankOneSum n r u v p.1 p.2|
  have H : maxAbs (mat u * (mat v)ᵀ) = sSup (Set.range f) := by
    unfold maxAbs
    apply congrArg sSup
    ext x
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  rw [H]
  let i0 : Fin n := ⟨0,hn⟩
  have ne : (Set.range f).Nonempty := ⟨_,(i0,i0),rfl⟩
  have bdd := (Set.finite_range f).bddAbove
  constructor
  · rintro ⟨hu,i,j,he⟩
    refine le_antisymm (csSup_le ne ?_) ?_
    · rintro x ⟨⟨k,l⟩,rfl⟩
      exact hu k l
    · rw [← he]
      exact le_csSup bdd (Set.mem_range_self (i,j))
  · rintro rfl
    obtain ⟨⟨i,j⟩,h⟩ := ne.csSup_mem (Set.finite_range f)
    exact ⟨fun k l => le_csSup bdd (Set.mem_range_self (k,l)), i,j,h⟩

theorem solution : Audit.A10219.claim_51 ↔ Audit.A10219s51.claim_1 := by
  constructor
  · rintro h n r b hn hr hnr hb u v hu hv bu bv ⟨i,j,hij⟩
    apply (normEq hn u v _).mpr
    exact h n r (mat u) (mat v) b hr hnr ((ortho u).mp hu) ((ortho v).mp hv) hb
      ((bounds u b).mp bu) ((bounds v b).mp bv) i j (fun k => (hij k).1) (fun k => (hij k).2)
  · intro h n r U V b hr hnr hu hv hb bu bv i j he he'
    let u := fun k i => U i k
    let v := fun k j => V j k
    have hn := hr.trans_le hnr
    exact (normEq hn u v _).mp (h n r b hn hr hnr hb u v ((ortho u).mpr hu) ((ortho v).mpr hv)
      ((bounds u b).mpr bu) ((bounds v b).mpr bv) ⟨i,j,fun k => ⟨he k, he' k⟩⟩)

end Sub.S10219s51
