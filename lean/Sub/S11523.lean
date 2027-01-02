import Audit.A10232
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11523

open Finset Matrix Filter Topology Audit.A10232

variable {n p : ℕ}

private lemma len_zero : len (0 : V p) = 0 := by
  unfold len e2
  simp

private lemma len_neg (x : V p) : len (-x) = len x := by
  unfold len e2
  simp

private lemma len_add_le (x y : V p) : len (x + y) ≤ len x + len y := by
  have h1 := lensq (x + y)
  have h2 := lensq x
  have h3 := lensq y
  have h4 := eplus x y
  have h5 := (abs_le.mp (cs x y)).2
  have h6 := lenn (x + y)
  have h7 := lenn x
  have h8 := lenn y
  nlinarith

private lemma len_sum_le {ι : Type*} (s : Finset ι) (f : ι → V p) :
    len (∑ k ∈ s, f k) ≤ ∑ k ∈ s, len (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (len_add_le _ _).trans (add_le_add le_rfl ih)

private lemma abs_coord_le_len (v : V p) (i : Fin p) : |v i| ≤ len v := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [e2sum]
  exact single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)

private lemma mass_zero : mass (0 : V p) = 0 := by
  simp [mass]

private lemma mass_add_le (x y : V p) : mass (x + y) ≤ mass x + mass y := by
  simp only [mass, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le (x i) (y i)

private lemma mass_sum_le {ι : Type*} (s : Finset ι) (f : ι → V p) :
    mass (∑ k ∈ s, f k) ≤ ∑ k ∈ s, mass (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (mass_add_le _ _).trans (add_le_add le_rfl ih)

private lemma len_continuous : Continuous (len : V p → ℝ) := by
  have h : (len : V p → ℝ) = fun v => Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    ext v; simp [len, e2sum]
  rw [h]
  fun_prop

private lemma mass_continuous : Continuous (mass : V p → ℝ) := by
  unfold mass
  fun_prop

private lemma mulVec_coord_continuous (M : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    Continuous (fun v : V p => (M *ᵥ v) j) := by
  simp only [mulVec, dotProduct]
  fun_prop

private lemma mulVec_sum {ι : Type*} (M : Matrix (Fin n) (Fin p) ℝ) (s : Finset ι) (f : ι → V p) :
    M *ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, M *ᵥ f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, mulVec_add, ih]

private lemma alternating_partial_sum_bound
    (a : ℕ → ℝ) (P : ℕ → Prop) (B M r : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hr0 : 0 ≤ r)
    (hno : ∀ k, P k → ¬ P (k + 1))
    (hcancel : ∀ k, P k → a (k + 1) = -a k)
    (hsmall : ∀ k, ¬ P k → (k = 0 ∨ ¬ P (k - 1)) → |a k| ≤ B * r ^ k)
    (htail : ∀ k, P k → |a k| ≤ M * r ^ (k + 1)) :
    ∀ N : ℕ, |∑ k ∈ range N, a k| ≤ (∑ k ∈ range N, B * r ^ k) + M * r ^ N := by
  classical
  have hmain : ∀ N : ℕ,
      (if 0 < N ∧ P (N - 1) then |(∑ k ∈ range N, a k) - a (N - 1)|
       else |∑ k ∈ range N, a k|) ≤ ∑ k ∈ range N, B * r ^ k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hBrN : 0 ≤ B * r ^ N := mul_nonneg hB (pow_nonneg hr0 N)
      by_cases hprev : 0 < N ∧ P (N - 1)
      · simp only [hprev, and_self, ↓reduceIte] at ih
        have hN : (N - 1) + 1 = N := Nat.sub_add_cancel hprev.1
        have hnotPN : ¬ P N := by
          rw [← hN]
          exact hno (N - 1) hprev.2
        have hif : ¬ (0 < N + 1 ∧ P N) := fun h => hnotPN h.2
        simp only [Nat.add_sub_cancel, hif, ↓reduceIte, sum_range_succ]
        have hca : a N = -a (N - 1) := by
          rw [← hN]
          exact hcancel (N - 1) hprev.2
        rw [hca, ← sub_eq_add_neg]
        linarith
      · simp only [hprev, ↓reduceIte] at ih
        by_cases hPN : P N
        · have hif : 0 < N + 1 ∧ P N := ⟨Nat.succ_pos N, hPN⟩
          simp only [Nat.add_sub_cancel, hif, and_self, ↓reduceIte, sum_range_succ,
            add_sub_cancel_right]
          linarith
        · have hif : ¬ (0 < N + 1 ∧ P N) := fun h => hPN h.2
          simp only [Nat.add_sub_cancel, hif, ↓reduceIte, sum_range_succ]
          have hprev' : N = 0 ∨ ¬ P (N - 1) := by
            by_cases hN0 : N = 0
            · exact Or.inl hN0
            · exact Or.inr fun hp => hprev ⟨Nat.pos_of_ne_zero hN0, hp⟩
          have haN : |a N| ≤ B * r ^ N := hsmall N hPN hprev'
          exact (abs_add_le _ _).trans (add_le_add ih haN)
  intro N
  have hN := hmain N
  have hMrN : 0 ≤ M * r ^ N := mul_nonneg hM (pow_nonneg hr0 N)
  by_cases hprev : 0 < N ∧ P (N - 1)
  · simp only [hprev, and_self, ↓reduceIte] at hN
    have hEq : ∑ k ∈ range N, a k = ((∑ k ∈ range N, a k) - a (N - 1)) + a (N - 1) := by ring
    have htailN : |a (N - 1)| ≤ M * r ^ N := by
      have h1 := htail (N - 1) hprev.2
      rwa [Nat.sub_add_cancel hprev.1] at h1
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add hN htailN)
  · simp only [hprev, ↓reduceIte] at hN
    linarith

private structure IterState (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c0 : V p) (k : ℕ) where
  v : V p
  E : Idx p
  prevE : Idx p
  prevV : V p
  hT_disj : Disjoint T E
  hprev_disj : Disjoint prevE E
  hE_card : E.card ≤ S
  hT_agree : if k = 0 then agreesDual X v c0 T else agreesDual X v 0 T
  hprev_cancel : ∀ j ∈ prevE, (Xᵀ *ᵥ X *ᵥ v) j = -(Xᵀ *ᵥ X *ᵥ prevV) j
  hoff : ∀ j ∉ T ∪ prevE ∪ E,
    |(Xᵀ *ᵥ X *ᵥ v) j| ≤ (q / ((1 - d) * Real.sqrt S)) * (q / (1 - d)) ^ k * len c0
  hE_len : len (cut (Xᵀ *ᵥ X *ᵥ v) E) ≤ (q / (1 - d)) ^ (k + 1) * len c0
  h_len : len v ≤ (1 / (1 - d)) * (q / (1 - d)) ^ k * len c0
  h_mass : mass v ≤ (Real.sqrt (2 * S) / (1 - d)) * (q / (1 - d)) ^ k * len c0

private noncomputable def buildStep0
    (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c0 : V p)
    (hx : design X S d q) (hdq : d + q < 1) (hT : T.card ≤ S) (hc0 : onSet c0 T) :
    IterState X S d q T c0 0 := by
  have hT2 : T.card ≤ 2 * S := by omega
  have hex := prove_claim_6 X S d q T c0 hx hdq hT2 hc0
  let v0 := Classical.choose hex
  let E0 := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  change onSet v0 T ∧ Disjoint T E0 ∧ E0.card ≤ S ∧
    agreesDual X v0 c0 T ∧
    (∀ j ∉ T ∪ E0, |(Xᵀ *ᵥ X *ᵥ v0) j| ≤ q / ((1 - d) * Real.sqrt S) * len c0) ∧
    len (cut (Xᵀ *ᵥ X *ᵥ v0) E0) ≤ q / (1 - d) * len c0 ∧
    len v0 ≤ 1 / (1 - d) * len c0 ∧
    mass v0 ≤ Real.sqrt (2 * S) / (1 - d) * len c0 at hspec
  refine
    { v := v0
      E := E0
      prevE := ∅
      prevV := 0
      hT_disj := hspec.2.1
      hprev_disj := disjoint_empty_left _
      hE_card := hspec.2.2.1
      hT_agree := by simp only [↓reduceIte]; exact hspec.2.2.2.1
      hprev_cancel := fun _ hj => False.elim (notMem_empty _ hj)
      hoff := ?_
      hE_len := by simpa [pow_one] using hspec.2.2.2.2.2.1
      h_len := by simpa [pow_zero, mul_one] using hspec.2.2.2.2.2.2.1
      h_mass := by simpa [pow_zero, mul_one] using hspec.2.2.2.2.2.2.2 }
  intro j hj
  have hj' : j ∉ T ∪ E0 := by simpa [union_empty] using hj
  simpa [pow_zero, mul_one] using hspec.2.2.2.2.1 j hj'

private noncomputable def buildStepSucc
    (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c0 : V p)
    (hx : design X S d q) (hdq : d + q < 1) (hT : T.card ≤ S)
    {k : ℕ} (prev : IterState X S d q T c0 k) :
    IterState X S d q T c0 (k + 1) := by
  have hq : 0 ≤ q := hx.2.2.2.2.2.1.1
  have hd : 0 < 1 - d := by linarith
  have hS : 0 < Real.sqrt S := by
    have hs : 0 < S := hx.2.1
    positivity
  let U : Idx p := T ∪ prev.E
  have hU_card : U.card ≤ 2 * S := by
    dsimp [U]
    have h1 := card_union_le T prev.E
    have h2 := prev.hE_card
    omega
  let cnext : V p := -cut (Xᵀ *ᵥ X *ᵥ prev.v) prev.E
  have hcnext_on : onSet cnext U := by
    intro i hi
    have hiE : i ∉ prev.E := fun h => hi (mem_union_right T h)
    simp [cnext, cut, hiE]
  have hcnext_len : len cnext ≤ (q / (1 - d)) ^ (k + 1) * len c0 := by
    simpa [cnext, len_neg] using prev.hE_len
  have hex := prove_claim_6 X S d q U cnext hx hdq hU_card hcnext_on
  let vnext := Classical.choose hex
  let Enext := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  change onSet vnext U ∧ Disjoint U Enext ∧ Enext.card ≤ S ∧
    agreesDual X vnext cnext U ∧
    (∀ j ∉ U ∪ Enext, |(Xᵀ *ᵥ X *ᵥ vnext) j| ≤ q / ((1 - d) * Real.sqrt S) * len cnext) ∧
    len (cut (Xᵀ *ᵥ X *ᵥ vnext) Enext) ≤ q / (1 - d) * len cnext ∧
    len vnext ≤ 1 / (1 - d) * len cnext ∧
    mass vnext ≤ Real.sqrt (2 * S) / (1 - d) * len cnext at hspec
  have hdisj : Disjoint T Enext ∧ Disjoint prev.E Enext := by
    simpa [U, disjoint_union_left] using hspec.2.1
  refine
    { v := vnext
      E := Enext
      prevE := prev.E
      prevV := prev.v
      hT_disj := hdisj.1
      hprev_disj := hdisj.2
      hE_card := hspec.2.2.1
      hT_agree := ?_
      hprev_cancel := ?_
      hoff := ?_
      hE_len := ?_
      h_len := ?_
      h_mass := ?_ }
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    intro j hj
    have hjU : j ∈ U := mem_union_left prev.E hj
    have hjE : j ∉ prev.E := disjoint_left.mp prev.hT_disj hj
    have h1 := hspec.2.2.2.1 j hjU
    simpa [cnext, cut, hjE] using h1
  · intro j hj
    have hjU : j ∈ U := mem_union_right T hj
    have h1 := hspec.2.2.2.1 j hjU
    simpa [cnext, cut, hj] using h1
  · intro j hj
    have h1 := hspec.2.2.2.2.1 j hj
    have hcoeff : 0 ≤ q / ((1 - d) * Real.sqrt S) := by positivity
    calc |(Xᵀ *ᵥ X *ᵥ vnext) j|
        ≤ q / ((1 - d) * Real.sqrt S) * len cnext := h1
      _ ≤ q / ((1 - d) * Real.sqrt S) * ((q / (1 - d)) ^ (k + 1) * len c0) :=
          mul_le_mul_of_nonneg_left hcnext_len hcoeff
      _ = q / ((1 - d) * Real.sqrt S) * (q / (1 - d)) ^ (k + 1) * len c0 := by ring
  · have hcoeff : 0 ≤ q / (1 - d) := by positivity
    calc len (cut (Xᵀ *ᵥ X *ᵥ vnext) Enext)
        ≤ q / (1 - d) * len cnext := hspec.2.2.2.2.2.1
      _ ≤ q / (1 - d) * ((q / (1 - d)) ^ (k + 1) * len c0) :=
          mul_le_mul_of_nonneg_left hcnext_len hcoeff
      _ = (q / (1 - d)) ^ (k + 2) * len c0 := by rw [pow_succ']; ring
  · have hcoeff : 0 ≤ 1 / (1 - d) := by positivity
    calc len vnext
        ≤ 1 / (1 - d) * len cnext := hspec.2.2.2.2.2.2.1
      _ ≤ 1 / (1 - d) * ((q / (1 - d)) ^ (k + 1) * len c0) :=
          mul_le_mul_of_nonneg_left hcnext_len hcoeff
      _ = 1 / (1 - d) * (q / (1 - d)) ^ (k + 1) * len c0 := by ring
  · have hcoeff : 0 ≤ Real.sqrt (2 * S) / (1 - d) := by positivity
    calc mass vnext
        ≤ Real.sqrt (2 * S) / (1 - d) * len cnext := hspec.2.2.2.2.2.2.2
      _ ≤ Real.sqrt (2 * S) / (1 - d) * ((q / (1 - d)) ^ (k + 1) * len c0) :=
          mul_le_mul_of_nonneg_left hcnext_len hcoeff
      _ = Real.sqrt (2 * S) / (1 - d) * (q / (1 - d)) ^ (k + 1) * len c0 := by ring

private noncomputable def buildSeq
    (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c0 : V p)
    (hx : design X S d q) (hdq : d + q < 1) (hT : T.card ≤ S) (hc0 : onSet c0 T) :
    (k : ℕ) → IterState X S d q T c0 k
  | 0 => buildStep0 X S d q T c0 hx hdq hT hc0
  | k + 1 => buildStepSucc X S d q T c0 hx hdq hT (buildSeq X S d q T c0 hx hdq hT hc0 k)

-- [REPAIR] IMPLICIT_GUARD (inherited from frozen Audit.A10232.design): `0 < S` excludes the degenerate `S = 0` division-by-zero case for `√S` in (6.8).
-- [REPAIR] IMPLICIT_GUARD (inherited from frozen Audit.A10232.design): `0 < n` excludes the degenerate `n = 0` matrix case (already entailed by `0 < S`, `3*S ≤ p`, and `unitCols X`).
-- [REPAIR] INHERITED_HYPOTHESIS (inherited from frozen Audit.A10232.claim_7): `d + q < 1` is inherited from Lemma A.1 (L1778) and ensures geometric series convergence (`θ/(1-δ) < 1`, clarifying the L1908 `≤ 1` typo).
theorem solution : Audit.A10232.claim_7 := by
  intro n p X S d q T c0 hx hdq hT hc0
  have hs : 0 < S := hx.2.1
  have hq : 0 ≤ q := hx.2.2.2.2.2.1.1
  have hd : 0 < 1 - d := by linarith
  have hdq' : 0 < 1 - d - q := by linarith
  have hS : 0 < Real.sqrt S := by positivity
  let r : ℝ := q / (1 - d)
  have hr0 : 0 ≤ r := div_nonneg hq hd.le
  have hr1 : r < 1 := (div_lt_one hd).mpr (by linarith)
  have h1r : 1 - r = (1 - d - q) / (1 - d) := by
    dsimp [r]
    field_simp
  let seq := buildSeq X S d q T c0 hx hdq hT hc0
  have hsum_geom : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hcoord_sum : ∀ i : Fin p, Summable (fun k : ℕ => (seq k).v i) := by
    intro i
    have hdom : Summable (fun k : ℕ => (1 / (1 - d) * len c0) * r ^ k) :=
      hsum_geom.summable.mul_left _
    refine Summable.of_norm_bounded hdom fun k => ?_
    rw [Real.norm_eq_abs]
    calc |(seq k).v i|
        ≤ len (seq k).v := abs_coord_le_len _ i
      _ ≤ 1 / (1 - d) * r ^ k * len c0 := (seq k).h_len
      _ = (1 / (1 - d) * len c0) * r ^ k := by ring
  let v : V p := fun i => ∑' k : ℕ, (seq k).v i
  let Vsum : ℕ → V p := fun N => ∑ k ∈ range N, (seq k).v
  have hV_tendsto : Tendsto Vsum atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    have hEq : (fun N => Vsum N i) = fun N => ∑ k ∈ range N, (seq k).v i := by
      ext N
      simp [Vsum]
    rw [hEq]
    exact (hcoord_sum i).hasSum.tendsto_sum_nat
  have hG_sum : ∀ (N : ℕ) (j : Fin p),
      (Xᵀ *ᵥ X *ᵥ Vsum N) j = ∑ k ∈ range N, (Xᵀ *ᵥ X *ᵥ (seq k).v) j := by
    intro N j
    simp [Vsum, mulVec_sum]
  have hG_tendsto : ∀ j : Fin p,
      Tendsto (fun N => (Xᵀ *ᵥ X *ᵥ Vsum N) j) atTop (𝓝 ((Xᵀ *ᵥ X *ᵥ v) j)) := by
    intro j
    have hcont : Continuous (fun w : V p => (Xᵀ *ᵥ X *ᵥ w) j) := by
      have hEq : (fun w : V p => (Xᵀ *ᵥ X *ᵥ w) j) = fun w => ((Xᵀ * X) *ᵥ w) j := by
        ext w
        simp [mulVec_mulVec]
      rw [hEq]
      exact mulVec_coord_continuous (Xᵀ * X) j
    exact (hcont.tendsto v).comp hV_tendsto
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · -- agreesDual X v c0 T
    intro j hj
    have hev : ∀ᶠ N in atTop, (Xᵀ *ᵥ X *ᵥ Vsum N) j = c0 j := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hG_sum N j]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [sum_range_succ']
      have h0 : (Xᵀ *ᵥ X *ᵥ (seq 0).v) j = c0 j := by
        have h := (seq 0).hT_agree
        simp only [↓reduceIte] at h
        exact h j hj
      have hrest : ∑ k ∈ range m, (Xᵀ *ᵥ X *ᵥ (seq (k + 1)).v) j = 0 := by
        apply sum_eq_zero
        intro k _
        have h := (seq (k + 1)).hT_agree
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
        simpa using h j hj
      rw [hrest, h0, zero_add]
    exact tendsto_nhds_unique (hG_tendsto j) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  · -- off-T infinity bound
    intro j hj
    let B : ℝ := q / ((1 - d) * Real.sqrt S) * len c0
    have hB : 0 ≤ B := mul_nonneg (by positivity) (lenn c0)
    have hbound : ∀ N : ℕ,
        |(Xᵀ *ᵥ X *ᵥ Vsum N) j| ≤ (∑ k ∈ range N, B * r ^ k) + len c0 * r ^ N := by
      intro N
      rw [hG_sum N j]
      refine alternating_partial_sum_bound
        (fun k => (Xᵀ *ᵥ X *ᵥ (seq k).v) j)
        (fun k => j ∈ (seq k).E)
        B (len c0) r hB (lenn c0) hr0 ?_ ?_ ?_ ?_ N
      · intro k hPk
        exact disjoint_left.mp (seq (k + 1)).hprev_disj hPk
      · intro k hPk
        exact (seq (k + 1)).hprev_cancel j hPk
      · intro k hnotPk hprev
        cases k with
        | zero =>
          have hnotU : j ∉ T ∪ (seq 0).prevE ∪ (seq 0).E := by
            simp only [mem_union, not_or]
            refine ⟨⟨hj, ?_⟩, hnotPk⟩
            exact notMem_empty j
          have h1 := (seq 0).hoff j hnotU
          calc |(Xᵀ *ᵥ X *ᵥ (seq 0).v) j|
              ≤ q / ((1 - d) * Real.sqrt S) * r ^ 0 * len c0 := h1
            _ = B * r ^ 0 := by dsimp [B]; ring
        | succ m =>
          have hnotPrev : j ∉ (seq m).E := by
            rcases hprev with h0 | h1
            · exact absurd h0 (Nat.succ_ne_zero m)
            · simpa using h1
          have hnotU : j ∉ T ∪ (seq (m + 1)).prevE ∪ (seq (m + 1)).E := by
            simp only [mem_union, not_or]
            exact ⟨⟨hj, hnotPrev⟩, hnotPk⟩
          have h1 := (seq (m + 1)).hoff j hnotU
          calc |(Xᵀ *ᵥ X *ᵥ (seq (m + 1)).v) j|
              ≤ q / ((1 - d) * Real.sqrt S) * r ^ (m + 1) * len c0 := h1
            _ = B * r ^ (m + 1) := by dsimp [B]; ring
      · intro k hPk
        have h1 : |(Xᵀ *ᵥ X *ᵥ (seq k).v) j| = |cut (Xᵀ *ᵥ X *ᵥ (seq k).v) (seq k).E j| := by
          simp [cut, hPk]
        rw [h1]
        exact (abs_coord_le_len _ j).trans (by
          simpa [mul_comm] using (seq k).hE_len)
    have hlhs : Tendsto (fun N => |(Xᵀ *ᵥ X *ᵥ Vsum N) j|) atTop (𝓝 |(Xᵀ *ᵥ X *ᵥ v) j|) :=
      (continuous_abs.tendsto _).comp (hG_tendsto j)
    have hrhs1 : Tendsto (fun N => ∑ k ∈ range N, B * r ^ k) atTop (𝓝 (B * (1 - r)⁻¹)) :=
      (hsum_geom.mul_left B).tendsto_sum_nat
    have hrhs2 : Tendsto (fun N => len c0 * r ^ N) atTop (𝓝 (len c0 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (len c0)
    have hrhs := hrhs1.add hrhs2
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    refine hle.trans_eq ?_
    rw [mul_zero, add_zero, h1r]
    dsimp [B]
    have hd_ne : 1 - d ≠ 0 := hd.ne'
    have hdq_ne : 1 - d - q ≠ 0 := hdq'.ne'
    have hS_ne : Real.sqrt S ≠ 0 := hS.ne'
    field_simp
  · -- len v bound
    let B : ℝ := 1 / (1 - d) * len c0
    have hbound : ∀ N : ℕ, len (Vsum N) ≤ ∑ k ∈ range N, B * r ^ k := by
      intro N
      refine (len_sum_le (range N) (fun k => (seq k).v)).trans ?_
      exact sum_le_sum fun k _ => (seq k).h_len.trans_eq (by dsimp [B]; ring)
    have hlhs : Tendsto (fun N => len (Vsum N)) atTop (𝓝 (len v)) :=
      (len_continuous.tendsto v).comp hV_tendsto
    have hrhs : Tendsto (fun N => ∑ k ∈ range N, B * r ^ k) atTop (𝓝 (B * (1 - r)⁻¹)) :=
      (hsum_geom.mul_left B).tendsto_sum_nat
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    refine hle.trans_eq ?_
    rw [h1r]
    dsimp [B]
    have hd_ne : 1 - d ≠ 0 := hd.ne'
    have hdq_ne : 1 - d - q ≠ 0 := hdq'.ne'
    field_simp
  · -- mass v bound
    let B : ℝ := Real.sqrt (2 * S) / (1 - d) * len c0
    have hbound : ∀ N : ℕ, mass (Vsum N) ≤ ∑ k ∈ range N, B * r ^ k := by
      intro N
      refine (mass_sum_le (range N) (fun k => (seq k).v)).trans ?_
      exact sum_le_sum fun k _ => (seq k).h_mass.trans_eq (by dsimp [B]; ring)
    have hlhs : Tendsto (fun N => mass (Vsum N)) atTop (𝓝 (mass v)) :=
      (mass_continuous.tendsto v).comp hV_tendsto
    have hrhs : Tendsto (fun N => ∑ k ∈ range N, B * r ^ k) atTop (𝓝 (B * (1 - r)⁻¹)) :=
      (hsum_geom.mul_left B).tendsto_sum_nat
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    refine hle.trans_eq ?_
    rw [h1r]
    dsimp [B]
    have hd_ne : 1 - d ≠ 0 := hd.ne'
    have hdq_ne : 1 - d - q ≠ 0 := hdq'.ne'
    field_simp

end Sub.S11523
