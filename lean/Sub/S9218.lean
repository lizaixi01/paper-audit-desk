import Mathlib
import Audit.A6050

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9218

open Audit.A6050

open scoped Pointwise

lemma w508_trace {K : Type} [Field K] (x : HelfSL K) :
    helfTrace x = x.val 0 0 + x.val 1 1 := by
  simp [helfTrace, Matrix.trace_fin_two]

lemma w508_det {K : Type} [Field K] (x : HelfSL K) :
    x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 = 1 := by
  have h := x.property
  rwa [Matrix.det_fin_two] at h

lemma w508_mul_entry {K : Type} [Field K] (x y : HelfSL K) (i j : Fin 2) :
    (x * y).val i j = x.val i 0 * y.val 0 j + x.val i 1 * y.val 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma w508_mem_S {G : Type} [Group G] [DecidableEq G] {A : Finset G} {x : G}
    (hx : x ∈ A) : x ∈ insert 1 (A ∪ A⁻¹) :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

lemma w508_inv_mem_S {G : Type} [Group G] [DecidableEq G] {A : Finset G} {x : G}
    (hx : x ∈ A) : x⁻¹ ∈ insert 1 (A ∪ A⁻¹) :=
  Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨x, hx, rfl⟩))

lemma w508_one_mem_S {G : Type} [Group G] [DecidableEq G] {A : Finset G} :
    (1 : G) ∈ insert 1 (A ∪ A⁻¹) :=
  Finset.mem_insert_self _ _

lemma w508_mul_mem_words {G : Type} [Group G] [DecidableEq G] {A : Finset G}
    {x y : G} (hx : x ∈ insert 1 (A ∪ A⁻¹)) (hy : y ∈ insert 1 (A ∪ A⁻¹)) :
    x * y ∈ helfWords A 2 := by
  show x * y ∈ (insert 1 (A ∪ A⁻¹)) ^ 2
  rw [pow_two]
  exact Finset.mul_mem_mul hx hy

lemma w508_mem_regular {K : Type} [Field K] [DecidableEq (HelfSL K)]
    {A : Finset (HelfSL K)}
    {w : HelfSL K} :
    w ∈ helfRegularTrace (helfWords A 2) ↔
      w ∈ helfWords A 2 ∧ helfTrace w ≠ 2 ∧ helfTrace w ≠ -2 := by
  classical
  simp [helfRegularTrace, Finset.mem_filter]

lemma w508_diag {K : Type} [Field K] (b : HelfSL K) (hb10 : b.val 1 0 = 0)
    (htr : helfTrace b = 2 ∨ helfTrace b = -2) :
    b.val 0 0 = b.val 1 1 ∧ (b.val 0 0) ^ 2 = 1 ∧
      (b.val 0 0 = 1 ∨ b.val 0 0 = -1) := by
  have hdet : b.val 0 0 * b.val 1 1 = 1 := by
    have h := w508_det b
    rw [hb10, mul_zero, sub_zero] at h
    exact h
  have htr' : b.val 0 0 + b.val 1 1 = 2 ∨ b.val 0 0 + b.val 1 1 = -2 := by
    rwa [w508_trace] at htr
  have hsq : (b.val 0 0 - b.val 1 1) ^ 2 = 0 := by
    rcases htr' with h | h
    · linear_combination (b.val 0 0 + b.val 1 1 + 2) * h - 4 * hdet
    · linear_combination (b.val 0 0 + b.val 1 1 - 2) * h - 4 * hdet
  have hdiag : b.val 0 0 = b.val 1 1 := by
    have h := (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq
    exact sub_eq_zero.mp h
  have hsq1 : (b.val 0 0) ^ 2 = 1 := by
    linear_combination b.val 0 0 * hdiag + hdet
  refine ⟨hdiag, hsq1, ?_⟩
  have h : (b.val 0 0 - 1) * (b.val 0 0 + 1) = 0 := by
    linear_combination hsq1
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linear_combination h)

lemma w508_trace_mul_upper {K : Type} [Field K] (x y : HelfSL K)
    (hx10 : x.val 1 0 = 0) (hdiag : x.val 0 0 = x.val 1 1) :
    helfTrace (x * y) = x.val 0 0 * helfTrace y + x.val 0 1 * y.val 1 0 := by
  simp only [w508_trace, w508_mul_entry, hx10, hdiag]
  ring

lemma w508_trace_inv_mul_upper {K : Type} [Field K] (g y : HelfSL K) (ε : K)
    (hg00 : g.val 0 0 = ε) (hg11 : g.val 1 1 = ε) (hg10 : g.val 1 0 = 0) :
    helfTrace (g⁻¹ * y) = ε * helfTrace y - g.val 0 1 * y.val 1 0 := by
  simp [helfTrace, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_fin_two,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    hg00, hg11, hg10, g.property]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma w508_core {K : Type} [Field K] [DecidableEq (HelfSL K)]
    (A : Finset (HelfSL K)) (g : HelfSL K) (ε : K)
    (hgA : g ∈ A) (hε : ε = 1 ∨ ε = -1)
    (hg00 : g.val 0 0 = ε) (hg11 : g.val 1 1 = ε)
    (hg10 : g.val 1 0 = 0) (hg01 : g.val 0 1 ≠ 0)
    (hex : ∃ h ∈ A, h.val 1 0 ≠ 0) :
    A.card ≤ 4 * (helfRegularTrace (helfWords A 2)).card + 4 := by
  classical
  set B := A.filter (fun b => (helfTrace b = 2 ∨ helfTrace b = -2) ∧
    b.val 1 0 = 0) with hBdef
  set W := helfRegularTrace (helfWords A 2) with hWdef
  have hBmem : ∀ b, b ∈ B ↔ b ∈ A ∧
      (helfTrace b = 2 ∨ helfTrace b = -2) ∧ b.val 1 0 = 0 := by
    intro b
    rw [hBdef]
    exact Finset.mem_filter
  have hBA : B ⊆ A := fun b hb => ((hBmem b).mp hb).1
  have hBcard : B.card ≤ A.card := Finset.card_le_card hBA
  have prod_mem_W : ∀ x y : HelfSL K,
      x ∈ insert 1 (A ∪ A⁻¹) → y ∈ insert 1 (A ∪ A⁻¹) →
      helfTrace (x * y) ≠ 2 → helfTrace (x * y) ≠ -2 → x * y ∈ W := by
    intro x y hx hy h2 h_2
    rw [hWdef]
    exact w508_mem_regular.mpr ⟨w508_mul_mem_words hx hy, h2, h_2⟩
  have self_mem_W : ∀ x : HelfSL K, x ∈ A →
      helfTrace x ≠ 2 → helfTrace x ≠ -2 → x ∈ W := by
    intro x hx h2 h_2
    have h := prod_mem_W x 1 (w508_mem_S hx) w508_one_mem_S
      (by simpa using h2) (by simpa using h_2)
    simpa using h
  by_cases hcase : 4 * B.card ≤ A.card + 12
  ·
    set D := A \ B with hDdef
    have hDcard : D.card = A.card - B.card := by
      rw [hDdef]
      exact Finset.card_sdiff_of_subset hBA
    have hexF : ∀ h : HelfSL K, ∃ w : HelfSL K, h ∈ D →
        w ∈ W ∧ (w = h ∨ w = g * h ∨ w = g⁻¹ * h) := by
      intro h
      by_cases hh : h ∈ D
      · rw [hDdef] at hh
        obtain ⟨hhA, hhB⟩ := Finset.mem_sdiff.mp hh
        by_cases hreg : helfTrace h ≠ 2 ∧ helfTrace h ≠ -2
        · exact ⟨h, fun _ => ⟨self_mem_W h hhA hreg.1 hreg.2, Or.inl rfl⟩⟩
        · have htr : helfTrace h = 2 ∨ helfTrace h = -2 := by
            by_cases h2 : helfTrace h = 2
            · exact Or.inl h2
            · refine Or.inr ?_
              by_contra h_2
              exact hreg ⟨h2, h_2⟩
          have h10 : h.val 1 0 ≠ 0 := by
            intro hz
            exact hhB ((hBmem h).mpr ⟨hhA, htr, hz⟩)
          have hform1 : helfTrace (g * h) =
              ε * helfTrace h + g.val 0 1 * h.val 1 0 := by
            rw [w508_trace_mul_upper g h hg10 (by rw [hg00, hg11]), hg00]
          have hform2 : helfTrace (g⁻¹ * h) =
              ε * helfTrace h - g.val 0 1 * h.val 1 0 :=
            w508_trace_inv_mul_upper g h ε hg00 hg11 hg10
          by_cases hgh : helfTrace (g * h) ≠ 2 ∧ helfTrace (g * h) ≠ -2
          · exact ⟨g * h, fun _ => ⟨prod_mem_W g h (w508_mem_S hgA)
              (w508_mem_S hhA) hgh.1 hgh.2, Or.inr (Or.inl rfl)⟩⟩
          · have hreg2 : helfTrace (g⁻¹ * h) ≠ 2 ∧
                helfTrace (g⁻¹ * h) ≠ -2 := by
              by_contra hnot
              have hpm1 : helfTrace (g * h) = 2 ∨ helfTrace (g * h) = -2 := by
                by_cases h2 : helfTrace (g * h) = 2
                · exact Or.inl h2
                · refine Or.inr ?_
                  by_contra h_2
                  exact hgh ⟨h2, h_2⟩
              have hpm2 : helfTrace (g⁻¹ * h) = 2 ∨
                  helfTrace (g⁻¹ * h) = -2 := by
                by_cases h2 : helfTrace (g⁻¹ * h) = 2
                · exact Or.inl h2
                · refine Or.inr ?_
                  by_contra h_2
                  exact hnot ⟨h2, h_2⟩
              have hu : g.val 0 1 * h.val 1 0 ≠ 0 := mul_ne_zero hg01 h10
              have hs : ε * helfTrace h = 2 ∨ ε * helfTrace h = -2 := by
                rcases hε with rfl | rfl <;> rcases htr with htr | htr <;>
                  rw [htr] <;> norm_num
              by_cases h2K : (2 : K) = 0
              · have htr0 : helfTrace h = 0 := by
                  rcases htr with htr | htr <;> rw [htr]
                  · exact h2K
                  · exact neg_eq_zero.mpr h2K
                have hgh0 : helfTrace (g * h) = 0 := by
                  rcases hpm1 with hpm | hpm <;> rw [hpm]
                  · exact h2K
                  · exact neg_eq_zero.mpr h2K
                rw [hform1, htr0, mul_zero, zero_add] at hgh0
                exact hu hgh0
              · have hsq1 : (ε * helfTrace h + g.val 0 1 * h.val 1 0) ^ 2 = 4 := by
                  rw [← hform1]
                  rcases hpm1 with hpm | hpm <;> rw [hpm] <;> norm_num
                have hsq2 : (ε * helfTrace h - g.val 0 1 * h.val 1 0) ^ 2 = 4 := by
                  rw [← hform2]
                  rcases hpm2 with hpm | hpm <;> rw [hpm] <;> norm_num
                have h4 : 4 * (ε * helfTrace h) * (g.val 0 1 * h.val 1 0) = 0 := by
                  linear_combination hsq1 - hsq2
                have hs_ne : ε * helfTrace h ≠ 0 := by
                  rcases hs with hs | hs <;> rw [hs]
                  · exact h2K
                  · exact neg_ne_zero.mpr h2K
                have h4ne : (4 : K) ≠ 0 := by
                  have : (4 : K) = 2 * 2 := by norm_num
                  rw [this]
                  exact mul_ne_zero h2K h2K
                rcases mul_eq_zero.mp h4 with h | h
                · rcases mul_eq_zero.mp h with h | h
                  · exact h4ne h
                  · exact hs_ne h
                · exact hu h
            exact ⟨g⁻¹ * h, fun _ => ⟨prod_mem_W g⁻¹ h (w508_inv_mem_S hgA)
              (w508_mem_S hhA) hreg2.1 hreg2.2, Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨h, fun hh' => absurd hh' hh⟩
    choose F hF using hexF
    have hmaps : ∀ h ∈ D, F h ∈ W := fun h hh => (hF h hh).1
    have hfiber : ∀ w : HelfSL K,
        (D.filter (fun h => F h = w)).card ≤ 3 := by
      intro w
      refine le_trans (Finset.card_le_card
        (t := ({w, g⁻¹ * w, g * w} : Finset (HelfSL K))) ?_) ?_
      · intro h hh
        obtain ⟨hhD, hhF⟩ := Finset.mem_filter.mp hh
        rcases (hF h hhD).2 with hEq | hEq | hEq
        · rw [hhF] at hEq
          simp [← hEq]
        · have : h = g⁻¹ * w := by
            rw [hhF] at hEq
            rw [hEq, ← mul_assoc, inv_mul_cancel, one_mul]
          simp [this]
        · have : h = g * w := by
            rw [hhF] at hEq
            rw [hEq, ← mul_assoc, mul_inv_cancel, one_mul]
          simp [this]
      · refine le_trans (Finset.card_insert_le _ _) ?_
        have : ({g⁻¹ * w, g * w} : Finset (HelfSL K)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        omega
    have hDle : D.card ≤ 3 * W.card := by
      calc D.card = ∑ w ∈ W, (D.filter (fun h => F h = w)).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _w ∈ W, 3 := Finset.sum_le_sum (fun w _ => hfiber w)
        _ = 3 * W.card := by simp [Finset.sum_const, mul_comm]
    omega
  ·
    push_neg at hcase
    obtain ⟨h0, hh0A, hh0⟩ := hex
    set Good := B.filter (fun b => helfTrace (b * h0) ≠ 2 ∧
      helfTrace (b * h0) ≠ -2) with hGooddef
    set Bad := B.filter (fun b => ¬ (helfTrace (b * h0) ≠ 2 ∧
      helfTrace (b * h0) ≠ -2)) with hBaddef
    have hsplit : Good.card + Bad.card = B.card := by
      rw [hGooddef, hBaddef]
      exact Finset.card_filter_add_card_filter_not _
    have hGood : Good.card ≤ W.card := by
      apply Finset.card_le_card_of_injOn (fun b => b * h0)
      · intro b hb
        rw [hGooddef] at hb
        obtain ⟨hbB, hbreg⟩ := Finset.mem_filter.mp hb
        exact prod_mem_W b h0 (w508_mem_S (hBA hbB)) (w508_mem_S hh0A)
          hbreg.1 hbreg.2
      · intro x _ y _ hxy
        exact mul_right_cancel hxy
    have hBad : Bad.card ≤ 4 := by
      refine le_trans (Finset.card_le_card_of_injOn
        (t := ({1, -1} : Finset K) ×ˢ ({2, -2} : Finset K))
        (fun b => (b.val 0 0, helfTrace (b * h0))) ?_ ?_) ?_
      · intro b hb
        rw [hBaddef] at hb
        obtain ⟨hbB, hbbad⟩ := Finset.mem_filter.mp hb
        obtain ⟨-, hbtr, hb10⟩ := (hBmem b).mp hbB
        have hb00 := (w508_diag b hb10 hbtr).2.2
        have htr : helfTrace (b * h0) = 2 ∨ helfTrace (b * h0) = -2 := by
          by_cases h2 : helfTrace (b * h0) = 2
          · exact Or.inl h2
          · refine Or.inr ?_
            by_contra h_2
            exact hbbad ⟨h2, h_2⟩
        apply Finset.mem_product.mpr
        constructor
        · rcases hb00 with h | h <;> simp [h]
        · rcases htr with h | h <;> simp [h]
      · intro x hx y hy hxy
        rw [hBaddef] at hx hy
        obtain ⟨hxB, -⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyB, -⟩ := Finset.mem_filter.mp hy
        obtain ⟨-, hxtr, hx10⟩ := (hBmem x).mp hxB
        obtain ⟨-, hytr, hy10⟩ := (hBmem y).mp hyB
        have hxdiag := (w508_diag x hx10 hxtr).1
        have hydiag := (w508_diag y hy10 hytr).1
        have h00 : x.val 0 0 = y.val 0 0 := congrArg Prod.fst hxy
        have htrEq : helfTrace (x * h0) = helfTrace (y * h0) :=
          congrArg Prod.snd hxy
        rw [w508_trace_mul_upper x h0 hx10 hxdiag,
          w508_trace_mul_upper y h0 hy10 hydiag, h00] at htrEq
        have h01 : x.val 0 1 = y.val 0 1 := by
          have h : x.val 0 1 * h0.val 1 0 = y.val 0 1 * h0.val 1 0 := by
            linear_combination htrEq
          exact mul_right_cancel₀ hh0 h
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · exact h00
        · exact h01
        · exact hx10.trans hy10.symm
        · exact hxdiag.symm.trans (h00.trans hydiag)
      · rw [Finset.card_product]
        have h1 : ({1, -1} : Finset K).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have h2 : ({2, -2} : Finset K).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        calc ({1, -1} : Finset K).card * ({2, -2} : Finset K).card
            ≤ 2 * 2 := Nat.mul_le_mul h1 h2
          _ = 4 := rfl
    omega

def w508_upperSubgroup {K : Type} [Field K] : Subgroup (HelfSL K) where
  carrier := {z | z.val 1 0 = 0}
  mul_mem' := by
    intro x y hx hy
    have hx' : x.val 1 0 = 0 := hx
    have hy' : y.val 1 0 = 0 := hy
    show (x * y).val 1 0 = 0
    simp [w508_mul_entry, hx', hy']
  one_mem' := by
    show (1 : HelfSL K).val 1 0 = 0
    simp
  inv_mem' := by
    intro x hx
    have hx' : x.val 1 0 = 0 := hx
    show (x⁻¹).val 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx',
      x.property]

lemma w508_exists_lower {K : Type} [Field K] (A : Finset (HelfSL K))
    (hclosure : Subgroup.closure (A : Set (HelfSL K)) = ⊤) :
    ∃ h ∈ A, h.val 1 0 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hle : Subgroup.closure (A : Set (HelfSL K)) ≤ w508_upperSubgroup :=
    (Subgroup.closure_le _).mpr (fun a ha => hcon a (Finset.mem_coe.mp ha))
  let s : HelfSL K := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  have hs : s ∈ Subgroup.closure (A : Set (HelfSL K)) := by
    rw [hclosure]
    exact Subgroup.mem_top s
  have hmem := hle hs
  change s.val 1 0 = 0 at hmem
  simp [s] at hmem

lemma w508_trace_conj {K : Type} [Field K] (P x : HelfSL K) :
    helfTrace ((MulAut.conj P⁻¹) x) = helfTrace x := by
  have hmat : ((MulAut.conj P⁻¹) x).val = P⁻¹.val * x.val * P.val := by
    change ((MulAut.conj P⁻¹) x).val = _
    rw [MulAut.conj_apply, inv_inv]
    rfl
  unfold helfTrace
  rw [hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change Matrix.trace ((P * P⁻¹).val * x.val) = _
  rw [mul_inv_cancel]
  change Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) K) * x.val) = _
  rw [one_mul]

lemma w508_conj_closure {K : Type} [Field K] [DecidableEq (HelfSL K)]
    (A : Finset (HelfSL K)) (P : HelfSL K)
    (hclosure : Subgroup.closure (A : Set (HelfSL K)) = ⊤) :
    Subgroup.closure ((A.image (MulAut.conj P⁻¹) : Finset (HelfSL K)) :
      Set (HelfSL K)) = ⊤ := by
  classical
  rw [Finset.coe_image]
  change Subgroup.closure ((MulAut.conj P⁻¹).toMonoidHom ''
    (A : Set (HelfSL K))) = ⊤
  rw [← MonoidHom.map_closure, hclosure]
  exact Subgroup.map_top_of_surjective _ (MulAut.conj P⁻¹).surjective

lemma w508_conj_card {K : Type} [Field K] [DecidableEq (HelfSL K)]
    (A : Finset (HelfSL K)) (P : HelfSL K) :
    (A.image (MulAut.conj P⁻¹)).card = A.card ∧
    (helfRegularTrace (helfWords (A.image (MulAut.conj P⁻¹)) 2)).card =
      (helfRegularTrace (helfWords A 2)).card := by
  classical
  refine ⟨Finset.card_image_of_injective _ (MulAut.conj P⁻¹).injective, ?_⟩
  have hwords : (helfWords A 2).image (MulAut.conj P⁻¹).toMonoidHom =
      helfWords (A.image (MulAut.conj P⁻¹).toMonoidHom) 2 := by
    simp [helfWords, Finset.image_pow, Finset.image_union, Finset.image_inv]
  have hreg : helfRegularTrace (helfWords (A.image (MulAut.conj P⁻¹)) 2) =
      (helfRegularTrace (helfWords A 2)).image (MulAut.conj P⁻¹) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxw, hx2, hx_2⟩ := w508_mem_regular.mp hx
      change x ∈ helfWords (A.image (MulAut.conj P⁻¹).toMonoidHom) 2 at hxw
      rw [← hwords] at hxw
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxw
      change helfTrace ((MulAut.conj P⁻¹) w) ≠ 2 at hx2
      change helfTrace ((MulAut.conj P⁻¹) w) ≠ -2 at hx_2
      rw [w508_trace_conj] at hx2 hx_2
      exact Finset.mem_image.mpr
        ⟨w, w508_mem_regular.mpr ⟨hw, hx2, hx_2⟩, rfl⟩
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hwW, hw2, hw_2⟩ := w508_mem_regular.mp hw
      refine w508_mem_regular.mpr ⟨?_, ?_, ?_⟩
      · change (MulAut.conj P⁻¹) w ∈
          helfWords (A.image (MulAut.conj P⁻¹).toMonoidHom) 2
        rw [← hwords]
        exact Finset.mem_image.mpr ⟨w, hwW, rfl⟩
      · rwa [w508_trace_conj]
      · rwa [w508_trace_conj]
  rw [hreg, Finset.card_image_of_injective _ (MulAut.conj P⁻¹).injective]

lemma w508_eigenvector {K : Type} [Field K] (g : HelfSL K) (ε : K)
    (hε : ε = 1 ∨ ε = -1) (htr : helfTrace g = 2 * ε) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ g.val.mulVec v = ε • v := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have htr' : g.val 0 0 + g.val 1 1 = 2 * ε := by
    rwa [w508_trace] at htr
  have hdet := w508_det g
  have hrel : (g.val 0 0 - ε) ^ 2 + g.val 0 1 * g.val 1 0 = 0 := by
    linear_combination -hdet + g.val 0 0 * htr' + hε2
  by_cases hv : (![g.val 0 1, ε - g.val 0 0] : Fin 2 → K) = 0
  · have h01 : g.val 0 1 = 0 := by
      have h := congrFun hv 0
      simpa using h
    have h00 : g.val 0 0 = ε := by
      have h := congrFun hv 1
      simp at h
      linear_combination -h
    have h11 : g.val 1 1 = ε := by linear_combination htr' - h00
    refine ⟨![0, 1], by
      intro h
      have h1 := congrFun h 1
      simp at h1, ?_⟩
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11]
  · refine ⟨![g.val 0 1, ε - g.val 0 0], hv, ?_⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hrel + (ε - g.val 0 0) * htr'

lemma w508_move_first_vector {K : Type} [Field K] (v : Fin 2 → K)
    (hv : v ≠ 0) : ∃ P : HelfSL K, P.val.mulVec (Pi.single 0 1) = v := by
  by_cases ha : v 0 = 0
  · have hc : v 1 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i
      · exact ha
      · exact h
    let P : HelfSL K := ⟨!![v 0, -(v 1)⁻¹; v 1, 0], by
      rw [Matrix.det_fin_two_of]
      simp [ha, hc]⟩
    refine ⟨P, ?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> rfl
  · let P : HelfSL K := ⟨!![v 0, 0; v 1, (v 0)⁻¹], by
      rw [Matrix.det_fin_two_of]
      simp [ha]⟩
    refine ⟨P, ?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> rfl

lemma w508_conj_entry10 {K : Type} [Field K] (P g : HelfSL K)
    (v : Fin 2 → K) (hP : P.val.mulVec (Pi.single 0 1) = v) (ε : K)
    (hg : g.val.mulVec v = ε • v) :
    ((MulAut.conj P⁻¹) g).val 1 0 = 0 := by
  have hmat : ((MulAut.conj P⁻¹) g).val = P⁻¹.val * g.val * P.val := by
    change ((MulAut.conj P⁻¹) g).val = _
    rw [MulAut.conj_apply, inv_inv]
    rfl
  have hInv : P⁻¹.val.mulVec v = Pi.single 0 1 := by
    rw [← hP, Matrix.mulVec_mulVec]
    change (P⁻¹ * P).val.mulVec (Pi.single 0 1) = Pi.single 0 1
    rw [inv_mul_cancel]
    change (1 : Matrix (Fin 2) (Fin 2) K).mulVec (Pi.single 0 1) =
      Pi.single 0 1
    exact Matrix.one_mulVec _
  have hvec : ((MulAut.conj P⁻¹) g).val.mulVec (Pi.single 0 1) =
      ε • Pi.single 0 1 := by
    rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hg,
      Matrix.mulVec_smul, hInv]
  have hz := congrFun hvec 1
  simpa [Matrix.mulVec_single_one] using hz

theorem prove_claim_25 : claim_25 := by
  classical
  intro K _ _ A hclosure
  suffices hnat : A.card ≤
      4 * (helfRegularTrace (helfWords A 2)).card + 4 by
    have h : (A.card : ℝ) ≤
        4 * (helfRegularTrace (helfWords A 2)).card + 4 := by
      exact_mod_cast hnat
    linarith
  by_cases hg_exists : ∃ g ∈ A, (helfTrace g = 2 ∨ helfTrace g = -2) ∧
      g ≠ 1 ∧ g ≠ -1
  · obtain ⟨g, hgA, hgtr, hg_ne1, hg_ne_neg⟩ := hg_exists

    obtain ⟨ε, hε, htrε⟩ : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        helfTrace g = 2 * ε := by
      rcases hgtr with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
    obtain ⟨v, hv, hgv⟩ := w508_eigenvector g ε hε htrε
    obtain ⟨P, hP⟩ := w508_move_first_vector v hv
    set A' := A.image (MulAut.conj P⁻¹) with hA'def
    set g' := (MulAut.conj P⁻¹) g with hg'def
    have hg'A : g' ∈ A' := by
      rw [hA'def, hg'def]
      exact Finset.mem_image.mpr ⟨g, hgA, rfl⟩
    have hg'10 : g'.val 1 0 = 0 := by
      rw [hg'def]
      exact w508_conj_entry10 P g v hP ε hgv
    have hg'trace : helfTrace g' = 2 * ε := by
      rw [hg'def, w508_trace_conj]
      exact htrε
    have hg'ne : g' ≠ 1 ∧ g' ≠ -1 := by
      constructor
      · intro h
        apply hg_ne1
        apply (MulAut.conj P⁻¹).injective
        rw [← hg'def, h]
        exact (map_one _).symm
      · intro h
        apply hg_ne_neg
        have h2 := congrArg (MulAut.conj P⁻¹).symm h
        have hgg : (MulAut.conj P⁻¹).symm g' = g := by
          rw [hg'def]
          exact MulEquiv.symm_apply_apply _ _
        rw [hgg] at h2
        have hsymm : (MulAut.conj P⁻¹).symm (-1 : HelfSL K) = -1 := by
          rw [MulEquiv.symm_apply_eq, MulAut.conj_apply]
          simp [mul_neg, neg_mul]
        rw [hsymm] at h2
        exact h2

    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hdet' : g'.val 0 0 * g'.val 1 1 = 1 := by
      have h := w508_det g'
      rw [hg'10, mul_zero, sub_zero] at h
      exact h
    have htr' : g'.val 0 0 + g'.val 1 1 = 2 * ε := by
      rwa [w508_trace] at hg'trace
    have hdiag' : g'.val 0 0 = g'.val 1 1 := by
      have hsq : (g'.val 0 0 - g'.val 1 1) ^ 2 = 0 := by
        linear_combination (g'.val 0 0 + g'.val 1 1 + 2 * ε) * htr' -
          4 * hdet' + 4 * hε2
      have h := (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq
      exact sub_eq_zero.mp h
    have hg'00 : g'.val 0 0 = ε := by
      by_cases h2K : (2 : K) = 0
      · have hε1 : ε = 1 := by
          rcases hε with h | h
          · exact h
          · rw [h]; linear_combination -h2K
        have hsq1 : (g'.val 0 0) ^ 2 = 1 := by
          linear_combination g'.val 0 0 * hdiag' + hdet'
        have h : (g'.val 0 0 - 1) * (g'.val 0 0 + 1) = 0 := by
          linear_combination hsq1
        rw [hε1]
        rcases mul_eq_zero.mp h with h | h
        · exact sub_eq_zero.mp h
        · have : g'.val 0 0 = -1 := by linear_combination h
          rw [this]; linear_combination -h2K
      · have h : 2 * g'.val 0 0 = 2 * ε := by
          linear_combination htr' + hdiag'
        exact mul_left_cancel₀ h2K h
    have hg'11 : g'.val 1 1 = ε := hdiag'.symm.trans hg'00
    have hg'01 : g'.val 0 1 ≠ 0 := by
      intro hz
      rcases hε with rfl | rfl
      · apply hg'ne.1
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hg'00, hg'11, hg'10, hz]
      · apply hg'ne.2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hg'00, hg'11, hg'10, hz]
    have hex' : ∃ h ∈ A', h.val 1 0 ≠ 0 := by
      rw [hA'def]
      exact w508_exists_lower _ (w508_conj_closure A P hclosure)
    have hcore := w508_core A' g' ε hg'A hε hg'00 hg'11 hg'10 hg'01 hex'
    obtain ⟨hcardA, hcardW⟩ := w508_conj_card A P
    rw [hA'def] at hcore
    rw [hcardA, hcardW] at hcore
    exact hcore
  ·
    have hno : ∀ a ∈ A, (helfTrace a = 2 ∨ helfTrace a = -2) →
        a = 1 ∨ a = -1 := by
      intro a ha htr
      by_contra hcon
      push_neg at hcon
      exact hg_exists ⟨a, ha, htr, hcon.1, hcon.2⟩
    set R := A.filter (fun a => helfTrace a ≠ 2 ∧ helfTrace a ≠ -2) with hRdef
    set N := A.filter (fun a => ¬ (helfTrace a ≠ 2 ∧ helfTrace a ≠ -2))
      with hNdef
    have hsplit : R.card + N.card = A.card := by
      rw [hRdef, hNdef]
      exact Finset.card_filter_add_card_filter_not _
    have hR : R.card ≤ (helfRegularTrace (helfWords A 2)).card := by
      apply Finset.card_le_card
      intro a ha
      rw [hRdef] at ha
      obtain ⟨haA, hareg⟩ := Finset.mem_filter.mp ha
      refine w508_mem_regular.mpr ⟨?_, hareg.1, hareg.2⟩
      have h := w508_mul_mem_words (w508_mem_S haA) w508_one_mem_S
      simpa using h
    have hN : N.card ≤ 2 := by
      refine le_trans (Finset.card_le_card
        (t := ({1, -1} : Finset (HelfSL K))) ?_) ?_
      · intro a ha
        rw [hNdef] at ha
        obtain ⟨haA, hanot⟩ := Finset.mem_filter.mp ha
        have htr : helfTrace a = 2 ∨ helfTrace a = -2 := by
          by_cases h2 : helfTrace a = 2
          · exact Or.inl h2
          · refine Or.inr ?_
            by_contra h_2
            exact hanot ⟨h2, h_2⟩
        rcases hno a haA htr with h | h <;> simp [h]
      · exact le_trans (Finset.card_insert_le _ _) (by simp)
    omega

end Sub.S9218
