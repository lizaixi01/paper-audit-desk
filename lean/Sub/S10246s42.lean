import Mathlib
import Audit.A10246
import Audit.A10246s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s42

open Audit.A10246 Audit.A10246s42 Matrix

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem matrixOf {n : ℕ} (H : MetricH n) :
    ∃ A : Square n, A.transpose = A ∧ A.PosDef ∧
      ∀ x y, H.b x y = dotProduct x (A.mulVec y) := by
  let e := Pi.basisFun ℝ (Fin n)
  let A : Square n := Matrix.of (fun i j => H.b (e i) (e j))
  have sym : A.transpose = A := by
    ext i j
    exact H.sym _ _
  have expand (x y : Vec n) : H.b x y = ∑ i, y i * H.b x (e i) := by
    let p : Vec n →ₗ[ℝ] ℝ := {
      toFun := H.b x
      map_add' := by intro u v; simpa using H.linear x u v 1 1
      map_smul' := by intro t u; simpa using H.linear x u u t 0 }
    have hv : ∑ i, y i • e i = y := by
      simpa only [e, Pi.basisFun_repr] using e.sum_repr y
    calc
      H.b x y = p (∑ i, y i • e i) := congrArg p hv.symm
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul p (y i) (e i)
  have form (x y : Vec n) : H.b x y = dotProduct x (A.mulVec y) := by
    rw [H.sym,expand]
    refine Finset.sum_congr rfl ?_
    intro i _
    apply congrArg (fun z => x i * z)
    rw [H.sym,expand]
    exact Finset.sum_congr rfl fun j _ => mul_comm (y j) (H.b (e i) (e j))
  refine ⟨A,sym,PosDef.of_dotProduct_mulVec_pos ?_ ?_,form⟩
  · exact (conjTranspose_eq_transpose_of_trivial A).trans sym
  · intro x hx
    simpa only [star_trivial,← form] using H.definite x hx

private theorem metricOf {n : ℕ} (A : Square n) (ht : A.transpose = A) (hp : A.PosDef) :
    ∃ H : MetricH n, ∀ x y, H.b x y = dotProduct x (A.mulVec y) := by
  refine ⟨⟨fun x y => dotProduct x (A.mulVec y),?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  · intro x y z a d
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  · intro x hx
    simpa only [star_trivial] using hp.dotProduct_mulVec_pos hx

private theorem dualPair {n : ℕ} {A : Square n} (hp : A.PosDef) (ht : A.transpose = A)
    {H : MetricH n} (hf : ∀ x y, H.b x y = dotProduct x (A.mulVec y))
    {b v : Vec n} (hb : A.mulVec v = b) :
    (∀ x, H.b v x = dotProduct b x) ∧
    H.b v v = dotProduct b (A⁻¹.mulVec b) := by
  have pair (x) : H.b v x = dotProduct b x := by
    rw [hf,dotProduct_mulVec,← mulVec_transpose,ht,hb]
  have inv : IsUnit A.det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  refine ⟨pair,?_⟩
  rw [pair, ← hb, mulVec_mulVec, nonsing_inv_mul A inv, one_mulVec]

theorem solution : Audit.A10246.claim_42 ↔ Audit.A10246s42.claim_1 := by
  constructor
  · intro h n g b c d A hd ht hp
    let v := A⁻¹.mulVec b
    obtain ⟨H,hf⟩ := metricOf A ht hp
    have hb : A.mulVec v = b := by
      unfold v
      rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]
    obtain ⟨pair,s⟩ := dualPair hp ht hf hb
    have mono : 0 ≤ H.b v v := by
      by_cases hv : v = 0
      · simp [hf,hv]
      · exact (H.definite v hv).le
    have pos (u : 0 < c ^ 2 / H.b v v - d) : 0 < H.b v v := by
      apply mono.lt_of_ne
      intro he
      rw [← he, div_zero] at u
      linarith
    constructor
    · rintro ⟨htest,hc⟩
      rw [← s] at htest
      have sub : quadTrustRegion A d ⊆ linearHalfspace b c := by
        intro x hx
        have hu : inside H d x := by unfold inside; rw [hf]; exact hx
        change dotProduct b x + c ≤ 0
        rw [← pair]
        exact (h n H v c d hd (pos htest) htest).1 hc x hu
      have inter := Set.inter_eq_right.mpr sub
      exact ⟨sub,inter,congrArg (lqclpValue g) inter,congrArg (lqclpMinimizers g) inter⟩
    · rintro ⟨htest,hc⟩
      rw [← s] at htest
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hy⟩
      apply (h n H v c d hd (pos htest) htest).2 hc
      refine ⟨x,?_,?_⟩
      · unfold inside; rw [hf]; exact hx
      · rw [pair]; exact hy
  · intro h n H v c d hd hs htest
    obtain ⟨A,ht,hp,hf⟩ := matrixOf H
    let b := A.mulVec v
    obtain ⟨pair,s⟩ := dualPair hp ht hf (v:=v) (b:=b) rfl
    have z := h n 0 b c d A hd ht hp
    rw [s] at htest
    constructor
    · intro hc x hx
      rw [pair]
      apply (z.1 ⟨htest,hc⟩).1
      unfold inside at hx
      rw [hf] at hx
      exact hx
    · rintro hc ⟨x,hx,hz⟩
      have he := z.2 ⟨htest,hc⟩
      have mem : x ∈ quadTrustRegion A d ∩ linearHalfspace b c := by
        unfold inside at hx
        rw [hf] at hx
        rw [pair] at hz
        exact ⟨hx,hz⟩
      rw [he] at mem
      exact mem

end Sub.S10246s42
