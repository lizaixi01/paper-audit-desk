import Mathlib
import Audit.A10219
import Audit.A10219s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s52

open Audit.A10219 Audit.A10219s52 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    orthonormalFamily n r u ↔ frame (mat u) := by
  unfold orthonormalFamily frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem bounds {n r : ℕ} (u : Fin r → Fin n → ℝ) (μ : ℝ) :
    incoherentEntries n r μ u ↔ boundedEntries (mat u) μ := by
  unfold incoherentEntries boundedEntries mat
  simp only [sq_abs,Matrix.of_apply]
  exact forall_comm

private theorem event {n r : ℕ} (hn : 0 < n) (u v : Fin r → Fin n → ℝ) (c : ℝ) :
    uniformSignProb r (fun b => c ≤ signedEntryNorm n r u v b) =
    signPr (fun b => ∃ i j, c ≤ |Audit.A10219.signedEntry (mat u) (mat v) b i j|) := by
  change signPr _ = _
  apply congrArg signPr
  funext b
  apply propext
  have e : signValue = flipVal := by funext x; cases x <;> rfl
  let f : Fin n × Fin n → ℝ := fun p => |Audit.A10219.signedEntry (mat u) (mat v) b p.1 p.2|
  have norm : signedEntryNorm n r u v b = sSup (Set.range f) := by
    unfold signedEntryNorm entryMaxAbs Audit.A10219s52.signedEntry
    rw [e]
    apply congrArg sSup
    ext x
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  rw [norm]
  let i0 : Fin n := ⟨0,hn⟩
  have ne : (Set.range f).Nonempty := ⟨_,(i0,i0),rfl⟩
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hj⟩ := ne.csSup_mem (Set.finite_range f)
    exact ⟨i,j,h.trans_eq hj.symm⟩
  · rintro ⟨i,j,h⟩
    exact h.trans (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self (i,j)))

theorem solution : Audit.A10219.claim_52 ↔ Audit.A10219s52.claim_1 := by
  constructor
  · intro h n r hr hnr μ β hμ hβ u v hu hv bu bv
    rw [event (hr.trans_le hnr)]
    exact h n r (mat u) (mat v) μ β hr hnr ((ortho u).mp hu) ((ortho v).mp hv) hμ
      ((bounds u μ).mp bu) ((bounds v μ).mp bv) hβ
  · intro h n r U V μ β hr hnr hu hv hμ bu bv hβ
    let u := fun k i => U i k
    let v := fun k i => V i k
    have q := h n r hr hnr μ β hμ hβ u v ((ortho u).mpr hu) ((ortho v).mpr hv)
      ((bounds u μ).mpr bu) ((bounds v μ).mpr bv)
    rw [event (hr.trans_le hnr)] at q
    exact q

end Sub.S10219s52
