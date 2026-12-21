import Mathlib
import Audit.A9106
import Audit.A9106s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9249

universe u v

-- ============================================================
-- 跨 universe 搬运工具
-- ============================================================

-- equivShrink 升级为 RingEquiv：Shrink 的域结构本就沿它拉回
noncomputable def shrinkRingEquiv (α : Type v) [Field α] [Fintype α] : α ≃+* Shrink.{u} α where
  toFun := equivShrink.{u} α
  invFun := (equivShrink.{u} α).symm
  left_inv := (equivShrink.{u} α).left_inv
  right_inv := (equivShrink.{u} α).right_inv
  map_mul' := by intro x y; simp
  map_add' := by intro x y; simp

lemma shrink_card (α : Type v) [Field α] [Fintype α] :
    Fintype.card (Shrink.{u} α) = Fintype.card α :=
  Fintype.card_congr (equivShrink.{u} α).symm

lemma shrink_ringChar (α : Type v) [Field α] [Fintype α] :
    ringChar (Shrink.{u} α) = ringChar α := by
  let e := shrinkRingEquiv.{u} α
  letI : CharP α (ringChar α) := ringChar.charP α
  have hcp : CharP (Shrink.{u} α) (ringChar α) :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective (ringChar α)
  exact ringChar.eq (Shrink.{u} α) (ringChar α)

-- 通用：生成矩阵行张成的子空间沿任意 RingEquiv 搬运
lemma span_map {α β : Type*} [Field α] [Field β]
    (e : α ≃+* β) {k n : ℕ} (G : Matrix (Fin k) (Fin n) α) :
    ∀ x : Fin n → α, x ∈ Submodule.span α (Set.range (fun i => G i)) →
      (fun j => e (x j)) ∈ Submodule.span β
        (Set.range (fun i => (fun j => e (G i j)))) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      apply Submodule.subset_span
      refine ⟨i, ?_⟩
      funext j
      simp
  | zero =>
      convert (Submodule.zero_mem (Submodule.span β (Set.range (fun i => (fun j => e (G i j)))))) using 1
      funext j
      simp
  | add y z hy hz ihy ihz =>
      convert Submodule.add_mem _ ihy ihz using 1
      funext j
      simp
  | smul a y hy ihy =>
      convert Submodule.smul_mem _ (e a) ihy using 1
      funext j
      simp

-- 通用：内积沿 RingEquiv 保持
lemma dot_map {α β : Type*} [Field α] [Field β]
    (e : α ≃+* β) {n : ℕ} (x y : Fin n → α) :
    (∑ i : Fin n, e (x i) * e (y i)) = e (∑ i : Fin n, x i * y i) := by
  rw [map_sum]
  congr 1
  funext i
  rw [map_mul]

-- alphaSum / uValue 沿 e 保持（作用于任意域）
lemma alphaSum_map {α β : Type*} [Field α] [Field β]
    (e : α ≃+* β) {n : ℕ} (alpha : Fin n → α) :
    e (∑ i, alpha i) = ∑ i, e (alpha i) := by
  exact map_sum e.toRingHom alpha Finset.univ

lemma uValue_map {α β : Type*} [Field α] [Field β]
    (e : α ≃+* β) {n : ℕ} (alpha : Fin n → α) (i : Fin n) :
    e (∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹) =
      ∏ j ∈ Finset.univ.erase i, (e (alpha i) - e (alpha j))⁻¹ := by
  simp

-- ============================================================
-- 主定理：两版 Theorem 4.1 等价（两个独立 universe）
-- ============================================================

theorem solution : Audit.A9106.claim_1.{u} ↔ Audit.A9106s1.claim_1.{v} := by
  constructor
  · -- 原版(universe u) → 第二版(universe v)
    intro H
    unfold Audit.A9106s1.claim_1
    intro p m hp hm F instF instFt instFD hcard n k alpha v eta0
      hk hnk hinj hv heta hcond
    let e := shrinkRingEquiv.{u} F
    letI : Field (Shrink.{u} F) := Shrink.instField
    letI : Fintype (Shrink.{u} F) := Shrink.instFintype
    letI : DecidableEq (Shrink.{u} F) := Classical.decEq _
    let alpha' : Fin n → Shrink.{u} F := fun i => e (alpha i)
    let v' : Fin n → Shrink.{u} F := fun i => e (v i)
    let eta0' : Shrink.{u} F := e eta0
    have hcard' : Fintype.card (Shrink.{u} F) = p ^ m := by rw [shrink_card, hcard]
    have hinj' : ∀ i j : Fin n, i ≠ j → alpha' i ≠ alpha' j := by
      intro i j hij hEq
      exact hinj i j hij (e.injective hEq)
    have hv' : ∀ i : Fin n, v' i ≠ 0 := by
      intro i
      exact e.map_ne_zero_iff.mpr (hv i)
    have heta' : eta0' ≠ 0 := e.map_ne_zero_iff.mpr heta
    have hsum : e (∑ i, alpha i) = ∑ i, e (alpha i) := alphaSum_map e alpha
    have huval : ∀ i, e (∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹) =
        ∏ j ∈ Finset.univ.erase i, (e (alpha i) - e (alpha j))⁻¹ := fun i => uValue_map e alpha i
    have hzeroeq : 1 + eta0' * (∑ i, e (alpha i)) = e (1 + eta0 * (∑ i, alpha i)) := by
      rw [map_add, map_one, map_mul, ← hsum]
    have hcond' :
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ (∑ i, e (alpha i)) ≠ 0 ∧
            1 + eta0' * (∑ i, e (alpha i)) = 0) ∨
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ (∑ i, e (alpha i)) ≠ 0 ∧
            1 + eta0' * (∑ i, e (alpha i)) ≠ 0 ∧ ringChar (Shrink.{u} F) = 2) ∨
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ (∑ i, e (alpha i)) = 0 ∧
          ringChar (Shrink.{u} F) ≠ 2) ∨
        (n = 2 * k + 1 ∧ ∃ lambda : Shrink.{u} F, lambda ≠ 0 ∧
          ∀ i : Fin n, (e (v i)) ^ 2 = lambda *
            (∏ j ∈ Finset.univ.erase i, (e (alpha i) - e (alpha j))⁻¹)) := by
      unfold Audit.A9106s1.CoordSum Audit.A9106s1.LagrangeU at hcond
      have hchar : ringChar (Shrink.{u} F) = ringChar F := shrink_ringChar F
      rcases hcond with h1 | h2 | h3 | h4
      · left
        refine ⟨h1.1, h1.2.1, ?_, ?_⟩
        · rw [← hsum]
          exact e.map_ne_zero_iff.mpr h1.2.2.1
        · rw [hzeroeq, map_eq_zero_iff e e.injective]
          exact h1.2.2.2
      · right; left
        refine ⟨h2.1, h2.2.1, ?_, ?_, ?_⟩
        · rw [← hsum]
          exact e.map_ne_zero_iff.mpr h2.2.2.1
        · rw [hzeroeq]
          exact e.map_ne_zero_iff.mpr h2.2.2.2.1
        · rw [hchar]; exact h2.2.2.2.2
      · right; right; left
        refine ⟨h3.1, h3.2.1, ?_, ?_⟩
        · rw [← hsum, map_eq_zero_iff e e.injective]
          exact h3.2.2.1
        · rw [hchar]; exact h3.2.2.2
      · right; right; right
        rcases h4.2 with ⟨lam, hlam, hlamprop⟩
        refine ⟨h4.1, e lam, e.map_ne_zero_iff.mpr hlam, ?_⟩
        · intro i
          rw [← map_pow, hlamprop i, map_mul, ← huval]
    -- 调用 H：原版在 Shrink 上非自正交
    have H' : ¬ Audit.A9106.IsEuclideanSO
        (Audit.A9106.twistedGenerator (n := n) (k := k) alpha' v' eta0') := by
      exact H p m hp hm (Shrink.{u} F) hcard' n k alpha' v' eta0'
        hk hnk hinj' hv' heta' (by
          simpa [Audit.A9106.alphaSum, Audit.A9106.uValue] using hcond')
    intro hso
    apply H'
    unfold Audit.A9106.IsEuclideanSO Audit.A9106.codeOfMatrix
    intro x hx y hy
    let e2 : Shrink.{u} F ≃+* F := e.symm
    let G' : Matrix (Fin k) (Fin n) (Shrink.{u} F) :=
      Audit.A9106.twistedGenerator (n := n) (k := k) alpha' v' eta0'
    let G : Matrix (Fin k) (Fin n) F :=
      Audit.A9106s1.TwistGen (n := n) (k := k) alpha v eta0
    have hG' : ∀ i j, e2 (G' i j) = G i j := by
      intro i j
      unfold G' G Audit.A9106.twistedGenerator Audit.A9106s1.TwistGen alpha' v' eta0' e2
      by_cases hi : i.val = k - 1
      · simp [hi]
      · simp [hi]
    have hrange : Set.range (fun i => (fun j => e2 (G' i j))) = Set.range (fun i => G i) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        funext j
        symm
        exact hG' i j
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        funext j
        exact hG' i j
    have hx_back : (fun j => e2 (x j)) ∈ Submodule.span F (Set.range (fun i => G i)) := by
      have hx' := span_map e2 G' x hx
      rwa [hrange] at hx'
    have hy_back : (fun j => e2 (y j)) ∈ Submodule.span F (Set.range (fun i => G i)) := by
      have hy' := span_map e2 G' y hy
      rwa [hrange] at hy'
    have hinnerF : (∑ i : Fin n, e2 (x i) * e2 (y i)) = 0 := by
      unfold Audit.A9106s1.SelfOrtho Audit.A9106s1.CodeSpan at hso
      exact hso (fun j => e2 (x j)) (by simpa [G] using hx_back)
        (fun j => e2 (y j)) (by simpa [G] using hy_back)
    have ht := dot_map e2 x y
    apply e2.injective
    rw [← ht, hinnerF]
    simp

  · -- 第二版(universe v) → 原版(universe u)
    intro H
    unfold Audit.A9106.claim_1
    intro p m hp hm F instF instFt instFD hcard n k alpha v eta0
      hk hnk hinj hv heta hcond
    let e := shrinkRingEquiv.{v} F
    letI : Field (Shrink.{v} F) := Shrink.instField
    letI : Fintype (Shrink.{v} F) := Shrink.instFintype
    letI : DecidableEq (Shrink.{v} F) := Classical.decEq _
    let alpha' : Fin n → Shrink.{v} F := fun i => e (alpha i)
    let v' : Fin n → Shrink.{v} F := fun i => e (v i)
    let eta0' : Shrink.{v} F := e eta0
    have hcard' : Fintype.card (Shrink.{v} F) = p ^ m := by rw [shrink_card, hcard]
    have hinj' : ∀ i j : Fin n, i ≠ j → alpha' i ≠ alpha' j := by
      intro i j hij hEq
      exact hinj i j hij (e.injective hEq)
    have hv' : ∀ i : Fin n, v' i ≠ 0 := by intro i; exact e.map_ne_zero_iff.mpr (hv i)
    have heta' : eta0' ≠ 0 := e.map_ne_zero_iff.mpr heta
    have hsum : e (∑ i, alpha i) = ∑ i, e (alpha i) := alphaSum_map e alpha
    have huval : ∀ i, e (∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹) =
        ∏ j ∈ Finset.univ.erase i, (e (alpha i) - e (alpha j))⁻¹ := fun i => uValue_map e alpha i
    have hzeroeq : 1 + eta0' * (∑ i, e (alpha i)) = e (1 + eta0 * (∑ i, alpha i)) := by
      rw [map_add, map_one, map_mul, ← hsum]
    have hcond' :
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ Audit.A9106s1.CoordSum alpha' ≠ 0 ∧
            1 + eta0' * Audit.A9106s1.CoordSum alpha' = 0) ∨
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ Audit.A9106s1.CoordSum alpha' ≠ 0 ∧
            1 + eta0' * Audit.A9106s1.CoordSum alpha' ≠ 0 ∧ ringChar (Shrink.{v} F) = 2) ∨
        (n = 2 * k ∧ 6 ≤ 2 * k ∧ Audit.A9106s1.CoordSum alpha' = 0 ∧
          ringChar (Shrink.{v} F) ≠ 2) ∨
        (n = 2 * k + 1 ∧ ∃ lambda : Shrink.{v} F, lambda ≠ 0 ∧
          ∀ i : Fin n, v' i ^ 2 = lambda * Audit.A9106s1.LagrangeU alpha' i) := by
      unfold Audit.A9106.alphaSum Audit.A9106.uValue at hcond
      have hchar : ringChar (Shrink.{v} F) = ringChar F := shrink_ringChar F
      rcases hcond with h1 | h2 | h3 | h4
      · left
        refine ⟨h1.1, h1.2.1, ?_, ?_⟩
        · rw [show Audit.A9106s1.CoordSum alpha' = ∑ i, e (alpha i) by rfl, ← hsum]
          exact e.map_ne_zero_iff.mpr h1.2.2.1
        · rw [show Audit.A9106s1.CoordSum alpha' = ∑ i, e (alpha i) by rfl, hzeroeq,
              map_eq_zero_iff e e.injective]
          exact h1.2.2.2
      · right; left
        refine ⟨h2.1, h2.2.1, ?_, ?_, ?_⟩
        · rw [show Audit.A9106s1.CoordSum alpha' = ∑ i, e (alpha i) by rfl, ← hsum]
          exact e.map_ne_zero_iff.mpr h2.2.2.1
        · rw [show Audit.A9106s1.CoordSum alpha' = ∑ i, e (alpha i) by rfl, hzeroeq]
          exact e.map_ne_zero_iff.mpr h2.2.2.2.1
        · rw [hchar]; exact h2.2.2.2.2
      · right; right; left
        refine ⟨h3.1, h3.2.1, ?_, ?_⟩
        · rw [show Audit.A9106s1.CoordSum alpha' = ∑ i, e (alpha i) by rfl, ← hsum,
              map_eq_zero_iff e e.injective]
          exact h3.2.2.1
        · rw [hchar]; exact h3.2.2.2
      · right; right; right
        rcases h4.2 with ⟨lam, hlam, hlamprop⟩
        refine ⟨h4.1, e lam, e.map_ne_zero_iff.mpr hlam, ?_⟩
        · intro i
          rw [show v' i = e (v i) by rfl, show Audit.A9106s1.LagrangeU alpha' i =
              ∏ j ∈ Finset.univ.erase i, (e (alpha i) - e (alpha j))⁻¹ by rfl]
          rw [← map_pow, hlamprop i, map_mul, ← huval]
    have H' : ¬ Audit.A9106s1.SelfOrtho
        (Audit.A9106s1.TwistGen (n := n) (k := k) alpha' v' eta0') := by
      exact H p m hp hm (Shrink.{v} F) hcard' n k alpha' v' eta0'
        hk hnk hinj' hv' heta' hcond'
    intro hso
    apply H'
    unfold Audit.A9106s1.SelfOrtho Audit.A9106s1.CodeSpan
    intro x hx y hy
    let e2 : Shrink.{v} F ≃+* F := e.symm
    let G' : Matrix (Fin k) (Fin n) (Shrink.{v} F) :=
      Audit.A9106s1.TwistGen (n := n) (k := k) alpha' v' eta0'
    let G : Matrix (Fin k) (Fin n) F :=
      Audit.A9106.twistedGenerator (n := n) (k := k) alpha v eta0
    have hG' : ∀ i j, e2 (G' i j) = G i j := by
      intro i j
      unfold G' G Audit.A9106s1.TwistGen Audit.A9106.twistedGenerator alpha' v' eta0' e2
      by_cases hi : i.val = k - 1
      · simp [hi]
      · simp [hi]
    have hrange : Set.range (fun i => (fun j => e2 (G' i j))) = Set.range (fun i => G i) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        funext j
        symm
        exact hG' i j
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        funext j
        exact hG' i j
    have hx_back : (fun j => e2 (x j)) ∈ Submodule.span F (Set.range (fun i => G i)) := by
      have hx' := span_map e2 G' x hx
      rwa [hrange] at hx'
    have hy_back : (fun j => e2 (y j)) ∈ Submodule.span F (Set.range (fun i => G i)) := by
      have hy' := span_map e2 G' y hy
      rwa [hrange] at hy'
    have hinnerF : (∑ i : Fin n, e2 (x i) * e2 (y i)) = 0 := by
      unfold Audit.A9106.IsEuclideanSO Audit.A9106.codeOfMatrix at hso
      exact hso (fun j => e2 (x j)) hx_back (fun j => e2 (y j)) hy_back
    have ht := dot_map e2 x y
    apply e2.injective
    rw [← ht, hinnerF]
    simp

end Sub.S9249
