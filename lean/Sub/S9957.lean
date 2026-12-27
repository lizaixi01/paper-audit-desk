import Mathlib
import Audit.A4250

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9957

-- 平面点的缩写（与模块里的 Plane 定义相同）
abbrev Pl := EuclideanSpace ℝ (Fin 2)

-- 以距离 d 为标签的有序点对集合
noncomputable def fib (P : Finset Pl) (d : ℝ) : Finset (Pl × Pl) := by
  classical
  exact P.offDiag.filter (fun pq => dist pq.1 pq.2 = d)

theorem mem_fib {P : Finset Pl} {d : ℝ} {pq : Pl × Pl} :
    pq ∈ fib P d ↔ pq ∈ P.offDiag ∧ dist pq.1 pq.2 = d := Finset.mem_filter

theorem mem_dset {P : Finset Pl} {d : ℝ} :
    d ∈ Audit.A4250.dset P ↔ ∃ pq : Pl × Pl, pq ∈ P.offDiag ∧ dist pq.1 pq.2 = d := by
  rw [Audit.A4250.dset, Finset.mem_image]

theorem mem_qset {P : Finset Pl} {q : (Pl × Pl) × (Pl × Pl)} :
    q ∈ Audit.A4250.qset P ↔
      q.1.1 ∈ P ∧ q.1.2 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P ∧
        dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0 := by
  simp [Audit.A4250.qset, and_assoc]

-- 距离类分割全部有序点对
theorem sum_fib_card (P : Finset Pl) :
    ∑ d ∈ Audit.A4250.dset P, (fib P d).card = P.offDiag.card := by
  classical
  refine (Finset.card_eq_sum_card_fiberwise (f := fun pq : Pl × Pl => dist pq.1 pq.2)
    (t := Audit.A4250.dset P) ?_).symm
  intro pq hpq
  exact Finset.mem_coe.mpr (mem_dset.mpr ⟨pq, Finset.mem_coe.mp hpq, rfl⟩)

-- 同距离点对组成的四元组恰是距离类的笛卡尔积
theorem qset_fiber (P : Finset Pl) (d : ℝ)
    [DecidablePred (fun q : (Pl × Pl) × (Pl × Pl) => dist q.1.1 q.1.2 = d)] :
    (Audit.A4250.qset P).filter (fun q => dist q.1.1 q.1.2 = d) = fib P d ×ˢ fib P d := by
  classical
  ext q
  simp only [Finset.mem_filter, Finset.mem_product, mem_qset, mem_fib, Finset.mem_offDiag,
    dist_ne_zero]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, heq, hd0⟩, hd⟩
    refine ⟨⟨⟨h1, h2, hd0⟩, hd⟩, ⟨⟨h3, h4, ?_⟩, heq.symm.trans hd⟩⟩
    intro h
    apply hd0
    have hz : dist q.1.1 q.1.2 = 0 := by rw [heq, h, dist_self]
    exact dist_eq_zero.mp hz
  · rintro ⟨⟨⟨h1, h2, hne1⟩, hd1⟩, ⟨⟨h3, h4, hne2⟩, hd2⟩⟩
    exact ⟨⟨h1, h2, h3, h4, hd1.trans hd2.symm, hne1⟩, hd1⟩

theorem qset_image (P : Finset Pl) :
    (Audit.A4250.qset P).image (fun q => dist q.1.1 q.1.2) = Audit.A4250.dset P := by
  apply Finset.ext
  intro d
  rw [Finset.mem_image, mem_dset]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, _, _, _, hd0⟩ := mem_qset.mp hq
    exact ⟨(q.1.1, q.1.2), Finset.mem_offDiag.mpr ⟨h1, h2, dist_ne_zero.mp hd0⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨ha, hb, hab0⟩ := Finset.mem_offDiag.mp hab
    exact ⟨((a, b), (a, b)), mem_qset.mpr ⟨ha, hb, ha, hb, rfl, dist_ne_zero.mpr hab0⟩, rfl⟩

/-- Lemma 2.1, with a safe generalization to the empty set and singletons.
The paper takes the reciprocal of |Q(P)|, which is positive exactly when N ≥ 2.
Indeed, any ordered pair of distinct points can be used twice in a quadruple.
For N = 0 or N = 1, both Q(P) and d(P) are empty. By `div_zero`, the quotient
is zero in these additional cases, so the bound reads 0 ≥ 0. -/
theorem prove_claim_1 : Audit.A4250.claim_1 := by
  classical
  intro P
  have h2 : (Audit.A4250.qset P).card =
      ∑ d ∈ Audit.A4250.dset P, (fib P d).card * (fib P d).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (Pl × Pl) × (Pl × Pl) => dist q.1.1 q.1.2)
      (t := Audit.A4250.dset P) ?_]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [qset_fiber, Finset.card_product]
    · intro q hq
      obtain ⟨h1, h2, _, _, _, hd0⟩ := mem_qset.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (mem_dset.mpr ⟨(q.1.1, q.1.2),
        Finset.mem_offDiag.mpr ⟨h1, h2, dist_ne_zero.mp hd0⟩, rfl⟩)
  -- 柯西不等式的自然数形式
  have hcs : (∑ d ∈ Audit.A4250.dset P, (fib P d).card) ^ 2 ≤
      (Audit.A4250.dset P).card * ∑ d ∈ Audit.A4250.dset P, (fib P d).card ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Audit.A4250.dset P) (fun _ => (1 : ℕ))
      (fun d => (fib P d).card)
    simpa [Finset.sum_const, nsmul_eq_mul, sq] using h
  have hcs' : ((∑ d ∈ Audit.A4250.dset P, ((fib P d).card : ℕ) : ℝ)) ^ 2 ≤
      ((Audit.A4250.dset P).card : ℝ) *
        ∑ d ∈ Audit.A4250.dset P, (((fib P d).card : ℕ) : ℝ) ^ 2 := by
    simp only [← Nat.cast_sum, ← Nat.cast_pow]
    exact_mod_cast hcs
  have h3 : ((P.offDiag.card : ℕ) : ℝ) ^ 2 ≤
      ((Audit.A4250.dset P).card : ℝ) * ((Audit.A4250.qset P).card : ℝ) := by
    rw [h2, Nat.cast_sum]
    have e1 : ((P.offDiag.card : ℕ) : ℝ) = ∑ d ∈ Audit.A4250.dset P, ((fib P d).card : ℝ) := by
      rw [← sum_fib_card]; exact Nat.cast_sum _ _
    rw [e1]
    have e2 : ∑ d ∈ Audit.A4250.dset P, (((fib P d).card * (fib P d).card : ℕ) : ℝ) =
        ∑ d ∈ Audit.A4250.dset P, ((fib P d).card : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun d _ => by rw [Nat.cast_mul, sq]
    rw [e2]
    exact hcs'
  have h6 : P.offDiag.card = P.card * P.card - P.card := by
    rw [Finset.offDiag_card]
  have hle : P.card ≤ P.card * P.card := by nlinarith
  have h5 : ((P.offDiag.card : ℕ) : ℝ) ^ 2 =
      (P.card : ℝ)^4 - 2 * (P.card : ℝ)^3 + (P.card : ℝ)^2 := by
    rw [h6, Nat.cast_sub hle]; push_cast; ring
  rw [h5] at h3
  -- The zero-denominator branch covers precisely the two extra cases N = 0 and N = 1.
  by_cases hq : ((Audit.A4250.qset P).card : ℝ) = 0
  · rw [hq, div_zero]
    exact Nat.cast_nonneg _
  · rw [ge_iff_le, div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (fun h => hq h.symm))]
    have hs : (P.card : ℝ)^2 ≥ 0 := sq_nonneg _
    linarith

end Sub.S9957
