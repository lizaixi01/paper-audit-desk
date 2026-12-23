import Mathlib
import Audit.A6050

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9494

open Audit.A6050

def auxMat {p : ℕ} (a b c d : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![a, b], ![c, d]]

lemma auxMat_apply {p : ℕ} (a b c d : ZMod p) (i j : Fin 2) :
    auxMat a b c d i j = ![![a, b], ![c, d]] i j := rfl

def auxSL {p : ℕ} (a b c d : ZMod p) (h : a * d - b * c = 1) : HelfGroup p :=
  ⟨auxMat a b c d, by
    simp [auxMat, Matrix.det_fin_two, h]⟩

lemma auxSL_coe {p : ℕ} (a b c d : ZMod p) (h : a * d - b * c = 1) :
    (auxSL a b c d h : Matrix (Fin 2) (Fin 2) (ZMod p)) = auxMat a b c d := rfl

lemma aux_center {p : ℕ} [Fact p.Prime] (z : HelfGroup p)
    (hz : z ∈ Subgroup.center (HelfGroup p)) : z = 1 ∨ z = -1 := by
  have hcomm : ∀ g : HelfGroup p, g * z = z * g :=
    Subgroup.mem_center_iff.mp hz
  set a := z.1 0 0 with ha
  set b := z.1 0 1 with hb
  set c := z.1 1 0 with hc
  set d := z.1 1 1 with hd
  have entry : ∀ (g : HelfGroup p) (i j : Fin 2),
      (g.1 * z.1) i j = (z.1 * g.1) i j := by
    intro g i j
    have h := congrArg (fun M : HelfGroup p => M.1 i j) (hcomm g)
    simpa [Matrix.SpecialLinearGroup.coe_mul] using h
  have hT01 := entry (auxSL 1 1 0 1 (by simp)) 0 1
  have hT00 := entry (auxSL 1 1 0 1 (by simp)) 0 0
  have hL00 := entry (auxSL 1 0 1 1 (by simp)) 0 0
  simp [auxSL_coe, auxMat, Matrix.mul_apply, Fin.sum_univ_two] at hT01 hT00 hL00
  have hc0 : c = 0 := hT00
  have hb0 : b = 0 := hL00
  have hda : d = a := by
    have h := hT01
    rw [← hb, ← hd, ← ha, hb0] at h
    simpa using h
  have hdet : a * a = 1 := by
    have h := z.2
    rw [Matrix.det_fin_two] at h
    simp only [← ha, ← hb, ← hc, ← hd, hb0, hc0, hda] at h
    simpa using h
  have haa : a = 1 ∨ a = -1 := by
    have h : a ^ 2 = 1 := by rw [sq]; exact hdet
    exact sq_eq_one_iff.mp h
  rcases haa with ha1 | ha1
  · left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [← ha, ← hb, ← hc, ← hd, ha1, hb0, hc0, hda]
  · right
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [← ha, ← hb, ← hc, ← hd, ha1, hb0, hc0, hda]

abbrev auxPi (p : ℕ) : HelfGroup p →* HelfProjective p :=
  QuotientGroup.mk' (Subgroup.center (HelfGroup p))

lemma aux_pi_eq {p : ℕ} [Fact p.Prime] {x y : HelfGroup p}
    (h : auxPi p x = auxPi p y) : x = y ∨ x = -y := by
  have hmem : x⁻¹ * y ∈ Subgroup.center (HelfGroup p) := by
    have h' : (QuotientGroup.mk x : HelfProjective p) = QuotientGroup.mk y := h
    exact QuotientGroup.eq.mp h'
  rcases aux_center _ hmem with h1 | h1
  · left
    exact inv_mul_eq_one.mp h1
  · right
    have hy : y = -x := by
      calc y = x * (x⁻¹ * y) := by group
        _ = x * (-1) := by rw [h1]
        _ = -x := by simp
    rw [hy, neg_neg]

lemma aux_entry01 {p : ℕ} {a b c d a' b' c' d' : ZMod p}
    {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1}
    (heq : auxSL a b c d h = auxSL a' b' c' d' h') : b = b' := by
  have := congrArg (fun M : HelfGroup p => M.1 0 1) heq
  simpa [auxSL_coe, auxMat] using this

lemma aux_entry01_neg {p : ℕ} {a b c d a' b' c' d' : ZMod p}
    {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1}
    (heq : auxSL a b c d h = -auxSL a' b' c' d' h') : b = -b' := by
  have := congrArg (fun M : HelfGroup p => M.1 0 1) heq
  simpa [auxSL_coe, auxMat] using this

lemma aux_card_bounds {p : ℕ} [Fact p.Prime] :
    3 ≤ Nat.card (HelfProjective p) ∧
    Nat.card (HelfProjective p) ≤ Nat.card (HelfGroup p) ∧
    Nat.card (HelfGroup p) ≤ 2 * Nat.card (HelfProjective p) := by
  have hp1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · -- three distinct elements in PSL
    set t : HelfGroup p := auxSL 1 1 0 1 (by simp) with ht
    set l : HelfGroup p := auxSL 1 0 1 1 (by simp) with hl
    have h1t : auxPi p 1 ≠ auxPi p t := by
      intro h
      rcases aux_pi_eq h with h' | h'
      · have h01 := congrArg (fun M : HelfGroup p => M.1 0 1) h'
        simp [ht, auxSL_coe, auxMat] at h01

      · have h01 := congrArg (fun M : HelfGroup p => M.1 0 1) h'
        simp [ht, auxSL_coe, auxMat] at h01

    have h1l : auxPi p 1 ≠ auxPi p l := by
      intro h
      rcases aux_pi_eq h with h' | h'
      · have h10 := congrArg (fun M : HelfGroup p => M.1 1 0) h'
        simp [hl, auxSL_coe, auxMat] at h10

      · have h10 := congrArg (fun M : HelfGroup p => M.1 1 0) h'
        simp [hl, auxSL_coe, auxMat] at h10

    have htl : auxPi p t ≠ auxPi p l := by
      intro h
      rcases aux_pi_eq h with h' | h'
      · have h01 := congrArg (fun M : HelfGroup p => M.1 0 1) h'
        simp [ht, hl, auxSL_coe, auxMat] at h01
      · have h01 := congrArg (fun M : HelfGroup p => M.1 0 1) h'
        simp [ht, hl, auxSL_coe, auxMat] at h01
    have hset : ({auxPi p 1, auxPi p t, auxPi p l} :
        Finset (HelfProjective p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h1t, h1l⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]
          exact htl), Finset.card_singleton]
    have hle := Finset.card_le_univ ({auxPi p 1, auxPi p t, auxPi p l} :
      Finset (HelfProjective p))
    rw [hset] at hle
    simpa [Nat.card_eq_fintype_card] using hle
  · exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  · have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (HelfGroup p))
    have hcenter : Nat.card (Subgroup.center (HelfGroup p)) ≤ 2 := by
      have hinj : Function.Injective
          (fun z : Subgroup.center (HelfGroup p) =>
            if (z : HelfGroup p) = 1 then (0 : Fin 2) else 1) := by
        intro z w hzw
        by_cases hz : (z : HelfGroup p) = 1 <;> by_cases hw : (w : HelfGroup p) = 1
        · apply Subtype.ext
          rw [hz, hw]
        · simp [hz, hw] at hzw
        · simp [hz, hw] at hzw
        · apply Subtype.ext
          rcases aux_center (z : HelfGroup p) z.2 with h | h
          · exact absurd h hz
          · rcases aux_center (w : HelfGroup p) w.2 with h' | h'
            · exact absurd h' hw
            · rw [h, h']
      have hcard := Fintype.card_le_of_injective _ hinj
      simpa [Nat.card_eq_fintype_card] using hcard
    rw [hcard]
    have hpos : 0 < Nat.card (HelfProjective p) := Nat.card_pos
    nlinarith [hcenter, hpos]


lemma aux_pi_neg_one {p : ℕ} : auxPi p (-1) = 1 := by
  have hmem : (-1 : HelfGroup p) ∈ Subgroup.center (HelfGroup p) := by
    rw [Subgroup.mem_center_iff]
    intro g
    simp [mul_neg, neg_mul]
  have h : (QuotientGroup.mk (-1 : HelfGroup p) : HelfProjective p) = 1 :=
    (QuotientGroup.eq_one_iff (-1 : HelfGroup p)).mpr hmem
  exact h

lemma aux_lift_word {p : ℕ} (A : Set (HelfGroup p))
    (w' : List (HelfProjective p))
    (hw' : ∀ y ∈ w', y ∈ auxPi p '' A ∨ y⁻¹ ∈ auxPi p '' A) :
    ∃ w : List (HelfGroup p), (∀ x ∈ w, x ∈ A ∨ x⁻¹ ∈ A) ∧
      w.length = w'.length ∧ auxPi p w.prod = w'.prod := by
  induction w' with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨w, hw, hlen, hprod⟩ := ih (fun z hz => hw' z (List.mem_cons_of_mem y hz))
    rcases hw' y List.mem_cons_self with ⟨x, hxA, hxy⟩ | ⟨x, hxA, hxy⟩
    · refine ⟨x :: w, ?_, by simp [hlen], ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl hxA
        · exact hw z hz
      · simp [List.prod_cons, map_mul, hprod, hxy]
    · refine ⟨x⁻¹ :: w, ?_, by simp [hlen], ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr (by simpa using hxA)
        · exact hw z hz
      · have : auxPi p x⁻¹ = y := by
          rw [map_inv, hxy, inv_inv]
        simp [List.prod_cons, map_mul, hprod, this]

lemma aux_project_word {p : ℕ} (A : Set (HelfProjective p))
    (w : List (HelfGroup p))
    (hw : ∀ x ∈ w, x ∈ {g | auxPi p g ∈ A} ∪ {1, -1} ∨
      x⁻¹ ∈ {g | auxPi p g ∈ A} ∪ {1, -1}) :
    ∃ w' : List (HelfProjective p), (∀ y ∈ w', y ∈ A ∨ y⁻¹ ∈ A) ∧
      w'.length ≤ w.length ∧ w'.prod = auxPi p w.prod := by
  induction w with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨w', hw', hlen, hprod⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem x hz))
    have hx := hw x List.mem_cons_self
    -- decide whether to keep π x
    by_cases hkeep : auxPi p x ∈ A ∨ (auxPi p x)⁻¹ ∈ A
    · refine ⟨auxPi p x :: w', ?_, by simp [hlen], ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hkeep
        · exact hw' z hz
      · simp [List.prod_cons, map_mul, hprod]
    · have hx1 : auxPi p x = 1 := by
        rcases hx with hx | hx <;>
          simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
        · rcases hx with hx | rfl | rfl
          · exact absurd (Or.inl hx) hkeep
          · simp
          · exact aux_pi_neg_one
        · rcases hx with hx | hx | hx
          · exfalso
            apply hkeep
            right
            have : (auxPi p x)⁻¹ = auxPi p x⁻¹ := by rw [map_inv]
            rw [this]; exact hx
          · have : x = 1 := inv_eq_one.mp hx
            rw [this]; simp
          · have : x = -1 := by
              have h := congrArg Inv.inv hx
              simpa using h
            rw [this]; exact aux_pi_neg_one
      refine ⟨w', hw', by simp only [List.length_cons]; omega, ?_⟩
      simp [List.prod_cons, map_mul, hprod, hx1]

lemma aux_closure_pi {p : ℕ} {A : Set (HelfGroup p)}
    (hA : Subgroup.closure A = ⊤) :
    Subgroup.closure (auxPi p '' A) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (HelfGroup p)) y
  have hx : x ∈ Subgroup.closure A := by rw [hA]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [map_mul]; exact Subgroup.mul_mem _ (ihx trivial) (ihy trivial)
  | inv x _ ih =>
    rw [map_inv]; exact Subgroup.inv_mem _ (ih trivial)

lemma aux_closure_preimage {p : ℕ} [Fact p.Prime] {A : Set (HelfProjective p)}
    (hA : Subgroup.closure A = ⊤) :
    Subgroup.closure ({g | auxPi p g ∈ A} ∪ {1, -1}) = ⊤ := by
  set S : Set (HelfGroup p) := {g | auxPi p g ∈ A} ∪ {1, -1} with hS
  apply eq_top_iff.mpr
  intro g _
  have hmap : Subgroup.closure A ≤ (Subgroup.closure S).map (auxPi p) := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective
        (Subgroup.center (HelfGroup p)) a
      refine ⟨x, ?_, hx⟩
      apply Subgroup.subset_closure
      left
      show auxPi p x ∈ A
      rw [hx]; exact ha
    | one => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨x, hx, rfl⟩ := iha
      obtain ⟨y, hy, rfl⟩ := ihb
      exact ⟨x * y, Subgroup.mul_mem _ hx hy, by rw [map_mul]⟩
    | inv a _ iha =>
      obtain ⟨x, hx, rfl⟩ := iha
      exact ⟨x⁻¹, Subgroup.inv_mem _ hx, by rw [map_inv]⟩
  have hg : auxPi p g ∈ (Subgroup.closure S).map (auxPi p) := by
    apply hmap
    rw [hA]; trivial
  obtain ⟨h, hh, hhg⟩ := hg
  rcases aux_pi_eq hhg with rfl | h'
  · exact hh
  · have hg_eq : g = (-1) * h := by
      rw [h']; simp
    rw [hg_eq]
    apply Subgroup.mul_mem _ _ hh
    apply Subgroup.subset_closure
    right
    simp


noncomputable def auxR : ℝ := 1 + Real.log 2 / Real.log 3

lemma auxR_ge_one : 1 ≤ auxR := by
  unfold auxR
  have h : 0 ≤ Real.log 2 / Real.log 3 := by
    apply div_nonneg
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  linarith

lemma aux_rpow_bound {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ auxR * x) :
    y ^ c ≤ auxR ^ |c| * x ^ c ∧ x ^ c ≤ auxR ^ |c| * y ^ c := by
  have hR : 1 ≤ auxR := auxR_ge_one
  have hR0 : 0 < auxR := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hK : 1 ≤ auxR ^ |c| := by
    apply Real.one_le_rpow hR (abs_nonneg c)
  constructor
  · by_cases hc : 0 ≤ c
    · calc y ^ c ≤ (auxR * x) ^ c := Real.rpow_le_rpow hy0.le hy hc
        _ = auxR ^ c * x ^ c := Real.mul_rpow hR0.le hx.le
        _ ≤ auxR ^ |c| * x ^ c := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hx c).le
          exact Real.rpow_le_rpow_of_exponent_le hR (le_abs_self c)
    · have hc' : c ≤ 0 := le_of_not_ge hc
      calc y ^ c ≤ x ^ c := Real.rpow_le_rpow_of_nonpos hx hxy hc'
        _ ≤ auxR ^ |c| * x ^ c := by
          have := Real.rpow_pos_of_pos hx c
          nlinarith [hK, this]
  · by_cases hc : 0 ≤ c
    · calc x ^ c ≤ y ^ c := Real.rpow_le_rpow hx.le hxy hc
        _ ≤ auxR ^ |c| * y ^ c := by
          have := Real.rpow_pos_of_pos hy0 c
          nlinarith [hK, this]
    · have hc' : c ≤ 0 := le_of_not_ge hc
      have hxy' : y / auxR ≤ x := by
        rw [div_le_iff₀ hR0]
        linarith [hy]
      calc x ^ c ≤ (y / auxR) ^ c :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hxy' hc'
        _ = auxR ^ |c| * y ^ c := by
          rw [Real.div_rpow hy0.le hR0.le, abs_of_neg (lt_of_not_ge hc),
            Real.rpow_neg hR0.le, div_eq_mul_inv, mul_comm]

lemma aux_log_bounds {p : ℕ} [Fact p.Prime] :
    0 < Real.log (Nat.card (HelfProjective p) : ℝ) ∧
    Real.log (Nat.card (HelfProjective p) : ℝ) ≤
      Real.log (Nat.card (HelfGroup p) : ℝ) ∧
    Real.log (Nat.card (HelfGroup p) : ℝ) ≤
      auxR * Real.log (Nat.card (HelfProjective p) : ℝ) := by
  obtain ⟨h3, hle, hle2⟩ := aux_card_bounds (p := p)
  have hcard_pos : (0 : ℝ) < Nat.card (HelfProjective p) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) h3
  have hlog3 : Real.log 3 ≤ Real.log (Nat.card (HelfProjective p) : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast h3
  have hlog_pos : 0 < Real.log (Nat.card (HelfProjective p) : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog3
  refine ⟨hlog_pos, ?_, ?_⟩
  · apply Real.log_le_log hcard_pos
    exact_mod_cast hle
  · have h1 : Real.log (Nat.card (HelfGroup p) : ℝ) ≤
        Real.log (2 * Nat.card (HelfProjective p) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast Nat.card_pos (α := HelfGroup p))
      exact_mod_cast hle2
    have h2 : Real.log (2 * Nat.card (HelfProjective p) : ℝ) =
        Real.log 2 + Real.log (Nat.card (HelfProjective p) : ℝ) := by
      rw [show (2 * Nat.card (HelfProjective p) : ℝ) =
          2 * (Nat.card (HelfProjective p) : ℝ) by push_cast; ring,
        Real.log_mul (by norm_num) (ne_of_gt hcard_pos)]
    have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h3' : Real.log 2 ≤ (Real.log 2 / Real.log 3) *
        Real.log (Nat.card (HelfProjective p) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3pos]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [hlog3, hlog2]
    unfold auxR
    linarith [h1, h2.le, h3']


theorem prove_claim_2 : claim_2 := by
  unfold claim_2
  dsimp only []
  constructor
  · rintro ⟨C, c, hC, hbound⟩
    have hR0 : 0 < auxR := by linarith [auxR_ge_one]
    refine ⟨C * auxR ^ |c|, c,
      mul_pos hC (Real.rpow_pos_of_pos hR0 _), ?_⟩
    intro p A hAgen g
    haveI : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨g0, hg0⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (HelfGroup p.val)) g
    obtain ⟨w, hw, hwprod, hwlen⟩ := hbound p
      ({g | auxPi p.val g ∈ A} ∪ {1, -1}) (aux_closure_preimage hAgen) g0
    obtain ⟨w', hw', hlen', hprod'⟩ := aux_project_word A w hw
    refine ⟨w', hw', ?_, ?_⟩
    · rw [hprod', hwprod]
      exact hg0
    · have hlog := aux_log_bounds (p := p.val)
      have hrpow := (aux_rpow_bound (c := c) hlog.1 hlog.2.1 hlog.2.2).1
      calc (w'.length : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hlen'
        _ ≤ C * (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c := hwlen
        _ ≤ C * (auxR ^ |c| *
            (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
        _ = (C * auxR ^ |c|) *
            (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c := by ring
  · rintro ⟨C, c, hC, hbound⟩
    have hR0 : 0 < auxR := by linarith [auxR_ge_one]
    refine ⟨3 * C * auxR ^ |c|, c,
      mul_pos (mul_pos (by norm_num) hC) (Real.rpow_pos_of_pos hR0 _), ?_⟩
    intro p A hAgen g
    haveI : Fact p.val.Prime := ⟨p.property⟩
    have hlog := aux_log_bounds (p := p.val)
    have hrpow := (aux_rpow_bound (c := c) hlog.1 hlog.2.1 hlog.2.2).2
    have hboundC : 3 * (C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c) ≤
        (3 * C * auxR ^ |c|) *
          (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c := by
      have h1 : C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c ≤
          C * (auxR ^ |c| *
            (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c) :=
        mul_le_mul_of_nonneg_left hrpow hC.le
      have hpos : 0 < C * (auxR ^ |c| *
          (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c) := by
        apply mul_pos hC
        apply mul_pos (Real.rpow_pos_of_pos hR0 _)
        exact Real.rpow_pos_of_pos (lt_of_lt_of_le hlog.1 hlog.2.1) _
      have heq : (3 * C * auxR ^ |c|) *
            (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c =
          3 * (C * (auxR ^ |c| *
            (Real.log (Nat.card (HelfGroup p.val) : ℝ)) ^ c)) := by ring
      linarith [h1, hpos, heq.le]
    obtain ⟨w', hw', hw'prod, hw'len⟩ := hbound p (auxPi p.val '' A)
      (aux_closure_pi hAgen) (auxPi p.val g)
    obtain ⟨w, hw, hwlen_eq, hwprod⟩ := aux_lift_word A w' hw'
    rw [hw'prod] at hwprod
    have hwlen : (w.length : ℝ) ≤
        C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c := by
      rw [hwlen_eq]; exact hw'len
    rcases aux_pi_eq hwprod with hcase | hcase
    · refine ⟨w, hw, hcase, ?_⟩
      have hpos : 0 < C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c :=
        mul_pos hC (Real.rpow_pos_of_pos hlog.1 _)
      linarith [hwlen, hboundC, hpos]
    · -- multiply by -1 = (lift of s)^2 where s^2 = -1
      set s : HelfGroup p.val := auxSL 0 (-1) 1 0 (by simp) with hs
      have hss : s * s = -1 := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hs, auxSL_coe, auxMat, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      obtain ⟨w2', hw2', hw2'prod, hw2'len⟩ := hbound p (auxPi p.val '' A)
        (aux_closure_pi hAgen) (auxPi p.val s)
      obtain ⟨w2, hw2, hw2len_eq, hw2prod⟩ := aux_lift_word A w2' hw2'
      rw [hw2'prod] at hw2prod
      have hw2len : (w2.length : ℝ) ≤
          C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c := by
        rw [hw2len_eq]; exact hw2'len
      have hw2sq : w2.prod * w2.prod = -1 := by
        rcases aux_pi_eq hw2prod with h | h
        · rw [h]; exact hss
        · rw [h, neg_mul_neg]; exact hss
      refine ⟨w ++ w2 ++ w2, ?_, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · exact hw z hz
        · exact hw2 z hz
        · exact hw2 z hz
      · simp only [List.prod_append]
        rw [mul_assoc, hcase, hw2sq]
        simp
      · have hlen3 : ((w ++ w2 ++ w2).length : ℝ) ≤
            3 * (C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c) := by
          simp only [List.length_append]
          push_cast
          linarith [hwlen, hw2len]
        have hpos : 0 < C * (Real.log (Nat.card (HelfProjective p.val) : ℝ)) ^ c :=
          mul_pos hC (Real.rpow_pos_of_pos hlog.1 _)
        linarith [hlen3, hboundC, hpos]

end Sub.S9494
