import Mathlib
import Audit.A3374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9376

open Audit.A3374
open Matrix Finset

theorem entry_abs_le {x : ℝ} (h : sgEntry x) : |x| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem entry_abs_eq {x : ℝ} (h : sgEntry x) : |x| = 0 ∨ |x| = 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem comp_eq_of_mem {V : Type} {A : SgM V} (hA : sgGraph A)
    {s t : Set V} (hs : sgComp A s) (ht : sgComp A t)
    {x : V} (hxs : x ∈ s) (hxt : x ∈ t) : s = t := by
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  have hsymm : ∀ u v : V, Relation.ReflTransGen (fun p q => A p q ≠ 0) u v →
      Relation.ReflTransGen (fun p q => A p q ≠ 0) v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (by
        intro hzero
        apply hstep
        rw [hA.2.1]
        exact hzero) ih
  ext y
  constructor
  · intro hy
    exact (hxt.trans (hsymm i x hxs)).trans hy
  · intro hy
    exact (hxs.trans (hsymm j x hxt)).trans hy

theorem sgB_le_card {V : Type} [Fintype V] {A : SgM V} (hA : sgGraph A) :
    sgB A ≤ Fintype.card V := by
  classical
  let rep : {s : Set V // sgComp A s ∧
      sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)} → V :=
    fun s => Classical.choose s.2.1
  have hrep : ∀ s, rep s ∈ s.1 := by
    intro s
    have h := Classical.choose_spec s.2.1
    rw [h]
    exact Relation.ReflTransGen.refl
  have hinj : Function.Injective rep := by
    intro s t h
    apply Subtype.ext
    exact comp_eq_of_mem hA s.2.1 t.2.1 (hrep s) (h ▸ hrep t)
  calc sgB A = Nat.card {s : Set V // sgComp A s ∧
          sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)} := rfl
    _ ≤ Nat.card V := Nat.card_le_card_of_injective rep hinj
    _ = Fintype.card V := Nat.card_eq_fintype_card

theorem first_card {n b : ℕ} (hb : b ≤ n) : (sgFirst (n := n) b).card = n - b := by
  classical
  unfold sgFirst
  have h := Finset.card_bij' (s := Finset.univ.filter (fun i : Fin n => i.val < n - b))
    (t := (Finset.univ : Finset (Fin (n - b))))
    (fun i _ => ⟨i.val, by
      have hi := Finset.mem_filter.mp (by assumption : i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - b))
      exact hi.2⟩)
    (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le n b)⟩)
    (by intro i hi; simp)
    (by intro j hj; simp [Finset.mem_filter, j.isLt])
    (by intro i hi; ext; simp)
    (by intro j hj; ext; simp)
  simpa using h

theorem split_values {n b : ℕ} (hb : b ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, n - b ≤ i.val → f i = 0) :
    Finset.univ.val.map f = (sgFirst b).val.map f + Multiset.replicate b 0 := by
  classical
  have hcomp_card : (Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b)).card = b := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.val < n - b)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hf1 : (Finset.univ.filter (fun i : Fin n => i.val < n - b)).card = n - b :=
      first_card hb
    omega
  have hunion : (Finset.univ : Finset (Fin n)) =
      sgFirst b ∪ Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b) := by
    ext i
    simp [sgFirst]
    omega
  have hdisj : Disjoint (sgFirst b)
      (Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [sgFirst, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hj hi
  have hsplit : Finset.univ.val =
      (sgFirst b).val +
        (Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b)).val := by
    have h := Multiset.filter_add_not (fun i : Fin n => i.val < n - b)
      Finset.univ.val
    rw [← Finset.filter_val, ← Finset.filter_val] at h
    exact h.symm
  rw [hsplit, Multiset.map_add]
  congr 1
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b), f i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hf i hi
  apply Multiset.eq_replicate.mpr
  constructor
  · rw [Multiset.card_map]
    exact hcomp_card
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact hconst i (Finset.mem_coe.mp hi)

theorem line_hermitian {V E : Type} [Fintype V] [DecidableEq E]
    (H : Matrix V E ℝ) : (sgLine H).IsHermitian := by
  ext e f
  by_cases h : e = f
  · subst f
    simp [sgLine]
  · simp only [sgLine, Matrix.of_apply, if_neg h, if_neg (Ne.symm h),
      Matrix.conjTranspose_apply, star_trivial]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem inc_deg {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) (i : V) :
    ∑ e, |H i e| = sgDeg A i := by
  classical
  have hdeg : sgDeg A i = ∑ j ∈ Finset.univ.erase i, |A i j| := by
    unfold sgDeg
    rw [← Finset.add_sum_erase Finset.univ (fun j => |A i j|) (Finset.mem_univ i),
      hinc.1.1 i]
    simp
  rw [hdeg]
  have hterm : ∀ j ∈ Finset.univ.erase i, |A i j| = ∑ e, |H i e| * |H j e| := by
    intro j hj
    have hij : i ≠ j := by
      have := Finset.mem_erase.mp hj
      exact Ne.symm this.1
    exact ((hinc.2.2.2 i j hij).1).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  have hcol : (∑ j ∈ Finset.univ.erase i, |H j e|) = 2 - |H i e| := by
    have h := Finset.add_sum_erase Finset.univ (fun j => |H j e|) (Finset.mem_univ i)
    rw [hinc.2.2.1 e] at h
    linarith
  rw [hcol]
  rcases entry_abs_eq (hinc.2.1 i e) with h | h <;> simp [h] <;> norm_num

theorem abs_one {x : ℝ} (h : sgEntry x) (hx : x ≠ 0) : |x| = 1 := by
  rcases entry_abs_eq h with h | h
  · exact absurd (abs_eq_zero.mp h) hx
  · exact h

theorem common_abs {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) {e g : E} (heg : e ≠ g) :
    |∑ i, H i e * H i g| = ∑ i, |H i e| * |H i g| := by
  classical
  by_cases hex : ∃ i, H i e ≠ 0 ∧ H i g ≠ 0
  · obtain ⟨i0, he0, hg0⟩ := hex
    have huniq : ∀ i, i ≠ i0 → H i e = 0 ∨ H i g = 0 := by
      intro i hi
      by_contra hcon
      push_neg at hcon
      have hsum := (hinc.2.2.2 i i0 hi).1
      have hle : |A i i0| ≤ 1 := entry_abs_le (hinc.1.2.2 i i0)
      have ht : ∀ x : E, x = e ∨ x = g → |H i x| * |H i0 x| = 1 := by
        intro x hx
        rcases hx with rfl | rfl
        · rw [abs_one (hinc.2.1 i x) hcon.1, abs_one (hinc.2.1 i0 x) he0, mul_one]
        · rw [abs_one (hinc.2.1 i x) hcon.2, abs_one (hinc.2.1 i0 x) hg0, mul_one]
      have hge : (2 : ℝ) ≤ ∑ x, |H i x| * |H i0 x| := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun x => |H i x| * |H i0 x|) (Finset.mem_univ e)
        have h2 : |H i g| * |H i0 g| ≤
            ∑ x ∈ Finset.univ.erase e, |H i x| * |H i0 x| :=
          Finset.single_le_sum (f := fun x => |H i x| * |H i0 x|)
            (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_erase.mpr ⟨Ne.symm heg, Finset.mem_univ g⟩)
        rw [ht e (Or.inl rfl)] at h1
        rw [ht g (Or.inr rfl)] at h2
        linarith
      rw [hsum] at hge
      linarith
    have hL : (∑ i, H i e * H i g) = H i0 e * H i0 g :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    have hR : (∑ i, |H i e| * |H i g|) = |H i0 e| * |H i0 g| :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    rw [hL, hR, abs_mul]
  · push_neg at hex
    have hz : ∀ i : V, H i e * H i g = 0 ∧ |H i e| * |H i g| = 0 := by
      intro i
      by_cases h : H i e = 0
      · simp [h]
      · have hg : H i g = 0 := hex i h
        simp [hg]
    rw [Finset.sum_eq_zero (fun i _ => (hz i).1),
      Finset.sum_eq_zero (fun i _ => (hz i).2)]
    simp

theorem line_deg {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (hinc : sgInc A H) (K : ℝ)
    (hreg : sgRegular A K) (e : E) : sgDeg (sgLine H) e = 2 * K - 2 := by
  classical
  have hsum : sgDeg (sgLine H) e =
      ∑ g ∈ Finset.univ.erase e, ∑ i, |H i e| * |H i g| := by
    unfold sgDeg
    rw [← Finset.add_sum_erase Finset.univ (fun g => |sgLine H e g|)
      (Finset.mem_univ e)]
    have hee : |sgLine H e e| = 0 := by simp [sgLine]
    rw [hee, zero_add]
    apply Finset.sum_congr rfl
    intro g hg
    have heg : e ≠ g := Ne.symm (Finset.mem_erase.mp hg).1
    have hline : sgLine H e g = -(∑ i, H i e * H i g) := by
      simp [sgLine, heg]
    rw [hline, abs_neg, common_abs hinc heg]
  rw [hsum, Finset.sum_comm]
  have hterm : ∀ i ∈ Finset.univ,
      (∑ g ∈ Finset.univ.erase e, |H i e| * |H i g|) = (K - 1) * |H i e| := by
    intro i _
    rw [← Finset.mul_sum]
    have htot : (∑ g, |H i g|) = K := by
      rw [inc_deg hinc i]
      exact hreg i
    have herase : (∑ g ∈ Finset.univ.erase e, |H i g|) = K - |H i e| := by
      have h := Finset.add_sum_erase Finset.univ (fun g => |H i g|)
        (Finset.mem_univ e)
      rw [htot] at h
      linarith
    rw [herase]
    rcases entry_abs_eq (hinc.2.1 i e) with h | h <;> simp [h] <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hinc.2.2.1 e]
  ring

theorem comp_zero {V : Type} {s : Set V} (h : sgComp (0 : SgM V) s) :
    ∃ i, s = {i} := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  rw [hi]
  ext j
  constructor
  · intro hj
    induction hj with
    | refl => rfl
    | tail _ hstep _ => simp at hstep
  · intro hj
    have hji : j = i := hj
    subst hji
    exact Relation.ReflTransGen.refl

theorem comp_zero_singleton {V : Type} (i : V) :
    sgComp (0 : SgM V) {i} := by
  refine ⟨i, ?_⟩
  ext j
  constructor
  · intro hj
    have hji : j = i := hj
    subst hji
    exact Relation.ReflTransGen.refl
  · intro hj
    induction hj with
    | refl => rfl
    | tail _ hstep _ => simp at hstep

theorem balanced_zero_singleton {V : Type} (i : V) :
    sgBalanced ((0 : SgM V).submatrix (Subtype.val : ({i} : Set V) → V)
      Subtype.val) := by
  intro n v hc
  have h := hc.2.2.2 0 (by have := hc.1; omega)
  simp at h

noncomputable def zeroComp {V : Type} (i : V) :
    {s : Set V // sgComp (0 : SgM V) s ∧
      sgBalanced ((0 : SgM V).submatrix (Subtype.val : s → V) Subtype.val)} :=
  ⟨{i}, comp_zero_singleton i, balanced_zero_singleton i⟩

theorem sgB_zero {V : Type} [Fintype V] :
    sgB (0 : SgM V) = Fintype.card V := by
  classical
  let e : V ≃ {s : Set V // sgComp (0 : SgM V) s ∧
      sgBalanced ((0 : SgM V).submatrix (Subtype.val : s → V) Subtype.val)} :=
    { toFun := zeroComp
      invFun := fun s => Classical.choose (comp_zero s.2.1)
      left_inv := fun i => by
        have h := Classical.choose_spec (comp_zero (zeroComp i).2.1)
        simp only [zeroComp] at h
        exact (Set.singleton_eq_singleton_iff.mp h).symm
      right_inv := fun s => by
        apply Subtype.ext
        have h := Classical.choose_spec (comp_zero s.2.1)
        show ({Classical.choose (comp_zero s.2.1)} : Set V) = s.1
        exact h.symm }
  calc sgB (0 : SgM V) = Nat.card {s : Set V // sgComp (0 : SgM V) s ∧
          sgBalanced ((0 : SgM V).submatrix (Subtype.val : s → V)
            Subtype.val)} := rfl
    _ = Nat.card V := Nat.card_congr e.symm
    _ = Fintype.card V := Nat.card_eq_fintype_card

theorem spec_empty {E : Type} [Fintype E] [DecidableEq E]
    (h : Fintype.card E = 0) (M : SgM E) : sgSpec M = 0 := by
  haveI : IsEmpty E := Fintype.card_eq_zero_iff.mp h
  simp [sgSpec]

theorem prove_claim_19 : Audit.A3374.claim_19 := by
  intro V E _ _ _ _ A H k hinc hreg f hr
  classical
  set b := sgB A with hb_def
  set a := sgB (-A) with ha_def
  set K : ℝ := (k : ℝ) with hK_def
  have hb : b ≤ (Fintype.card V) := sgB_le_card hinc.1
  have hyz : ∀ i : Fin (Fintype.card V), i.val < a →
      f i - K + 2 = -(2 * K - 2) ∧ 3 * K - 4 - f i = 4 * K - 4 := by
    intro i hi
    have hfi : f i = -K := (hr.2 i).1 hi
    constructor <;> linarith
  have hmid : ∀ i ∈ sgMiddle a b,
      -(2 * K - 2) < f i - K + 2 ∧ f i - K + 2 < 2 ∧
      2 * K - 4 < 3 * K - 4 - f i ∧ 3 * K - 4 - f i < 4 * K - 4 := by
    intro i hi
    have hi' : i.val < (Fintype.card V) - b ∧ a ≤ i.val := by
      simpa [sgMiddle, sgFirst] using hi
    have hfi := (hr.2 i).2.1 hi'.2 hi'.1
    refine ⟨by linarith [hfi.1], by linarith [hfi.2],
      by linarith [hfi.2], by linarith [hfi.1]⟩
  by_cases hk : k = 0
  · subst hk
    have hA : A = 0 := by
      ext i j
      have hd : sgDeg A i = 0 := by
        have h := hreg i
        simpa [K] using h
      unfold sgDeg at hd
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => abs_nonneg (A i j))).mp hd j (Finset.mem_univ j)
      simpa using hterm
    have hE : Fintype.card E = 0 := by
      by_contra hne
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have hex : ∃ i, H i e ≠ 0 := by
        by_contra hc
        push_neg at hc
        have hcol := hinc.2.2.1 e
        simp [hc] at hcol
      obtain ⟨i, hi⟩ := hex
      have hex2 : ∃ j, j ≠ i ∧ H j e ≠ 0 := by
        by_contra hc
        push_neg at hc
        have hsum : (∑ j, |H j e|) = |H i e| :=
          Finset.sum_eq_single i
            (fun j _ hj => by simp [hc j hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [hinc.2.2.1 e] at hsum
        have hle := entry_abs_le (hinc.2.1 i e)
        linarith
      obtain ⟨j, hji, hj⟩ := hex2
      have hsum := (hinc.2.2.2 j i hji).1
      rw [hA] at hsum
      simp only [Matrix.zero_apply, abs_zero] at hsum
      have hge : |H j e| * |H i e| ≤ ∑ x, |H j x| * |H i x| :=
        Finset.single_le_sum (f := fun x => |H j x| * |H i x|)
          (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ e)
      rw [hsum, abs_one (hinc.2.1 j e) hj, abs_one (hinc.2.1 i e) hi] at hge
      norm_num at hge
    have hb_eq : b = (Fintype.card V) := by
      rw [hb_def, hA]
      exact sgB_zero
    have hfirst : sgFirst (n := Fintype.card V) b = ∅ := by
      rw [hb_eq]
      ext i
      simp [sgFirst]
    unfold sgRegRes
    dsimp only
    refine ⟨by omega, ?_, ?_, hyz, hmid, ?_, ?_⟩
    · rw [hfirst]
      simp [spec_empty hE (sgLine H), hE, hb_eq]
    · rw [hfirst]
      simp [spec_empty hE (sgL (sgLine H)), hE, hb_eq]
    · unfold sgEnergy sgLE
      rw [spec_empty hE (sgLine H), spec_empty hE (sgL (sgLine H))]
      simp
    · unfold sgLE
      rw [spec_empty hE (sgL (sgLine H)), hfirst]
      simp [hE, hb_eq]
  · have hK : 0 < K := by
      rw [hK_def]
      exact_mod_cast Nat.pos_of_ne_zero hk
    set p := (sgFirst b).val.map (fun i => K - f i) with hp_def
    have hLA : sgL A = K • (1 : SgM V) - A := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [sgL, sgD, hreg i]
      · simp [sgL, sgD, Matrix.diagonal_apply, h]
    have hspecL : sgSpec (sgL A) = p + Multiset.replicate b 0 := by
      rw [hLA, sgRef A (sgHerm hinc.1) K, hr.1]
      unfold sgValues
      rw [Multiset.map_map]
      have hcomp : ((fun x : ℝ => K - x) ∘ f) = fun i => K - f i := rfl
      rw [hcomp]
      exact split_values hb (fun i => K - f i) (fun i hi => by
        have hfi : f i = K := (hr.2 i).2.2 hi
        simp [hfi])
    have hp_pos : ∀ x ∈ p, 0 < x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
      have hi' : i.val < (Fintype.card V) - b := by
        have := Finset.mem_val.mp hi
        simpa [sgFirst] using this
      by_cases hia : i.val < a
      · have hfi : f i = -K := (hr.2 i).1 hia
        linarith
      · have hfi := ((hr.2 i).2.1 (Nat.le_of_not_lt hia) hi').2
        linarith
    obtain ⟨hle, hspecG, -, henergy⟩ :=
      sgLineSpectrum hinc (⟨hspecL, hp_pos⟩ : sgLData A b p)
    have hspecG' : sgSpec (sgLine H) =
        (sgFirst b).val.map (fun i => f i - K + 2) +
          Multiset.replicate (Fintype.card E + b - (Fintype.card V)) 2 := by
      rw [hspecG]
      congr 1
      rw [hp_def, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro i _
      simp only [Function.comp_apply]
      ring
    have hspecLG : sgSpec (sgL (sgLine H)) =
        (sgFirst b).val.map (fun i => 3 * K - 4 - f i) +
          Multiset.replicate (Fintype.card E + b - (Fintype.card V)) (2 * K - 4) := by
      by_cases hE : Fintype.card E = 0
      · have hb_eq : b = (Fintype.card V) := by omega
        have hfirst : sgFirst (n := Fintype.card V) b = ∅ := by
          rw [hb_eq]
          ext i
          simp [sgFirst]
        rw [hfirst]
        simp [spec_empty hE (sgL (sgLine H)), hE, hb_eq]
      · have hLG : sgL (sgLine H) = (2 * K - 2) • (1 : SgM E) - sgLine H := by
          ext e g
          by_cases h : e = g
          · subst h
            simp [sgL, sgD, line_deg hinc K hreg e]
          · simp [sgL, sgD, Matrix.diagonal_apply, h]
        rw [hLG, sgRef (sgLine H) (line_hermitian H) (2 * K - 2), hspecG',
          Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
        congr 1
        · apply Multiset.map_congr rfl
          intro i _
          simp only [Function.comp_apply]
          ring
        · have hval : (2 * K - 2) - 2 = 2 * K - 4 := by ring
          rw [hval]
    have hLE : sgLE (sgLine H) =
        (∑ i ∈ sgFirst b, |f i - (K - 2)|) +
          2 * ((Fintype.card E + b - (Fintype.card V) : ℕ) : ℝ) := by
      by_cases hE : Fintype.card E = 0
      · have hb_eq : b = (Fintype.card V) := by omega
        have hfirst : sgFirst (n := Fintype.card V) b = ∅ := by
          rw [hb_eq]
          ext i
          simp [sgFirst]
        unfold sgLE
        rw [spec_empty hE (sgL (sgLine H)), hfirst]
        simp [hE, hb_eq]
      · have havg : sgAvg (sgLine H) = 2 * K - 2 := by
          unfold sgAvg
          rw [Finset.sum_congr rfl (fun e _ => line_deg hinc K hreg e),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
        unfold sgLE
        rw [hspecLG, havg, Multiset.map_add, Multiset.map_map,
          Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
        congr 1
        · unfold Finset.sum
          congr 1
          apply Multiset.map_congr rfl
          intro i _
          simp only [Function.comp_apply]
          rw [← abs_neg]
          congr 1
          ring
        · have habs : |(2 * K - 4) - (2 * K - 2)| = 2 := by norm_num
          rw [habs]
          push_cast
          ring
    have hEnergyEq : sgEnergy (sgLine H) = sgLE (sgLine H) := by
      rw [hLE, henergy]
      congr 1
      rw [hp_def, Multiset.map_map]
      unfold Finset.sum
      congr 1
      apply Multiset.map_congr rfl
      intro i _
      simp only [Function.comp_apply]
      rw [← abs_neg]
      congr 1
      ring
    unfold sgRegRes
    dsimp only
    exact ⟨hle, hspecG', hspecLG, hyz, hmid, hEnergyEq, hLE⟩

end Sub.S9376
