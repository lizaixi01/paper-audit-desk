import Mathlib
import Audit.A3065
import Audit.A3065s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3065s2

open Audit.A3065 (polySpan)
open Audit.A3065s2 (evalWord2 evalWord3)
open Matrix

private theorem words {n r : ℕ} (I : Matrix (Fin n) (Fin r) ℂ)
    (ops : Set (Module.End ℂ (Fin n → ℂ)))
    (word : List ℕ → Matrix (Fin n) (Fin n) ℂ)
    (B : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (range : ∀ f, f ∈ ops ↔ ∃ k, f = toLin' (B k))
    (nil : word [] = 1)
    (cons : ∀ k w, word (k :: w) = word w * B k) :
    polySpan ops (toLin' I) = Submodule.span ℂ
      {v | ∃ w : List ℕ, ∃ e : Fin r, v = (word w).mulVec (fun i => I i e)} := by
  let E := Module.End ℂ (Fin n → ℂ)
  have unit : toLin' (word []) = (1 : E) := by rw [nil,Matrix.toLin'_one]; rfl
  have step (k : ℕ) (w : List ℕ) :
      toLin' (word (k :: w)) = (toLin' (word w) : E) * (toLin' (B k) : E) := by
    rw [cons,Matrix.toLin'_mul]
    rfl
  have eq : (Submonoid.closure ops : Set E) = Set.range (fun w => (toLin' (word w) : E)) := by
    ext f
    constructor
    · intro hf
      change f ∈ Submonoid.closure ops at hf
      induction hf using Submonoid.closure_induction_right with
      | one => exact ⟨[],unit⟩
      | mul_right x _ y hy ih =>
        obtain ⟨k,rfl⟩ := (range _).mp hy
        obtain ⟨w,rfl⟩ := ih
        exact ⟨k::w,step k w⟩
    · rintro ⟨w,rfl⟩
      change (toLin' (word w) : E) ∈ Submonoid.closure ops
      induction w with
      | nil => rw [unit]; exact Submonoid.one_mem _
      | cons k w ih =>
        rw [step]
        exact Submonoid.mul_mem _ ih (Submonoid.subset_closure ((range _).mpr ⟨k,rfl⟩))
  let W := Submodule.span ℂ {v | ∃ w : List ℕ, ∃ e : Fin r,
    v = (word w).mulVec (fun i => I i e)}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨f,hf,e,rfl⟩
    change f ∈ (Algebra.adjoin ℂ ops).toSubmodule at hf
    rw [Algebra.adjoin_eq_span,eq] at hf
    change f (toLin' I e) ∈ W
    induction hf using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul a x _ hx => exact W.smul_mem a hx
    | mem g hg =>
      obtain ⟨w,rfl⟩ := hg
      have u : e = ∑ j : Fin r, e j • (Pi.single j 1 : Fin r → ℂ) := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      rw [u,map_sum,map_sum]
      apply W.sum_mem
      intro j _
      rw [map_smul,map_smul]
      apply W.smul_mem
      apply Submodule.subset_span
      exact ⟨w,j,by rw [toLin'_apply,toLin'_apply,Matrix.mulVec_single_one]; rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨w,j,rfl⟩
    apply Submodule.subset_span
    refine ⟨toLin' (word w),?_,Pi.single j 1,?_⟩
    · change toLin' (word w) ∈ (Algebra.adjoin ℂ ops).toSubmodule
      rw [Algebra.adjoin_eq_span,eq]
      exact Submodule.subset_span ⟨w,rfl⟩
    · rw [toLin'_apply,toLin'_apply,Matrix.mulVec_single_one]
      rfl

private theorem pair {n r : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (I : Matrix (Fin n) (Fin r) ℂ) :
    polySpan {toLin' A,toLin' B} (toLin' I) = Submodule.span ℂ
      {v | ∃ w : List ℕ, ∃ e : Fin r, v = (evalWord2 n w A B).mulVec (fun i => I i e)} := by
  apply words I _ _ (fun k => if k = 0 then A else B)
  · intro f
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨k,rfl⟩
      cases k <;> simp
  · rfl
  · intro k w
    cases k <;> rfl

private theorem triple {n r : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ)
    (I : Matrix (Fin n) (Fin r) ℂ) :
    polySpan {toLin' A,toLin' B,toLin' C} (toLin' I) = Submodule.span ℂ
      {v | ∃ w : List ℕ, ∃ e : Fin r, v = (evalWord3 n w A B C).mulVec (fun i => I i e)} := by
  apply words I _ _ (fun k => if k = 0 then A else if k = 1 then B else C)
  · intro f
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨k,rfl⟩
      rcases k with _|_|k <;> simp
  · rfl
  · intro k w
    rcases k with _|_|k <;> rfl

private def unpack {n r s t : ℕ} (x : Audit.A3065s2.FramedRep n r s t) :
    Audit.A3065.FramedRep n r s t :=
  ⟨x.B 0,x.B 1,x.B 2,x.I12,x.J12,x.I13,x.J13,x.I23,x.J23⟩

private theorem same {n r s t : ℕ} (x : Audit.A3065s2.FramedRep n r s t) :
    (Audit.A3065.SatisfiesADHM (unpack x) →
      (Audit.A3065.IsStable3 (unpack x) ↔ Audit.A3065.IsStable2 (unpack x))) ↔
    (Audit.A3065s2.critical x → (Audit.A3065s2.stableN x ↔ Audit.A3065s2.stableD x)) := by
  have c : Audit.A3065.SatisfiesADHM (unpack x) = Audit.A3065s2.critical x := rfl
  rw [c]
  simp only [Audit.A3065.IsStable3,Audit.A3065.IsStable2,unpack,triple,pair,
    sup_assoc,← Submodule.span_union]
  rfl

theorem solution : Audit.A3065.claim_2 ↔ Audit.A3065s2.claim_1 := by
  constructor
  · intro p n r s t x
    exact (same x).mp (p n r s t _)
  · intro p n r s t M
    let x : Audit.A3065s2.FramedRep n r s t :=
      ⟨![M.B₁,M.B₂,M.B₃],M.I₁₂,M.J₁₂,M.I₁₃,M.J₁₃,M.I₂₃,M.J₂₃⟩
    have hx : unpack x = M := rfl
    have q := (same x).mpr (p n r s t x)
    rw [hx] at q
    exact q

end Sub.S3065s2
