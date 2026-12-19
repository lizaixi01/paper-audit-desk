import Mathlib
import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7994

open Audit.A7068

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {σ : Finset G} {hs : ∀ s ∈ σ, s⁻¹ ∈ σ} {e : ℝ}

private noncomputable def positivePart (f : G → ℝ) : Finset G := univ.filter (fun x => 0 < f x)

omit [Group G] [DecidableEq G] in
private lemma mem_positivePart {f : G → ℝ} {x : G} : x ∈ positivePart f ↔ 0 < f x :=
  by simp [positivePart]

private lemma clip_bound (a b t : ℝ) :
    |max 0 (a - t) - max 0 (b - t)| ≤ |a - b| := by
  rw [abs_le]
  have := le_abs_self (a - b)
  have := neg_le_abs (a - b)
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

private lemma sweep (h : egExpander (egCayley σ hs) e) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hn : 2 * (positivePart f).card ≤ Fintype.card G) :
    e * ∑ x, f x ≤ ∑ x, ∑ s ∈ σ, |f (s * x) - f x| := by
  suffices haux : ∀ n : ℕ, ∀ u : G → ℝ, (∀ x, 0 ≤ u x) → (positivePart u).card ≤ n →
      2 * (positivePart u).card ≤ Fintype.card G →
      e * ∑ x, u x ≤ ∑ x, ∑ s ∈ σ, |u (s * x) - u x| from
    haux _ f hf le_rfl hn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hcard hsmall
    let S := positivePart u
    rcases S.eq_empty_or_nonempty with hz|hne
    · have h0 : u = 0 := by
        ext x
        have : x ∉ positivePart u := by rw [show positivePart u = ∅ from hz]; simp
        exact le_antisymm (not_lt.mp (mt mem_positivePart.mpr this)) (hu x)
      simp [h0]
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image u hne
    let t := u a
    have ht : 0 < t := mem_positivePart.mp ha
    let r (x : G) := max 0 (u x - t)
    have hcut : (positivePart r).card < S.card := by
      apply card_lt_card
      refine ⟨fun x hx => mem_positivePart.mpr ?_, fun hsub => ?_⟩
      · have : 0 < r x := mem_positivePart.mp hx
        simp [r] at this
        linarith
      · have : 0 < r a := mem_positivePart.mp (hsub ha)
        simp [r, t] at this
    have hir := ih (positivePart r).card (lt_of_lt_of_le hcut hcard) r
      (fun _ => le_max_left _ _) le_rfl ((Nat.mul_le_mul_left 2 hcut.le).trans hsmall)
    have hsums : ∑ x, u x = (∑ x, r x) + (S.card : ℝ) * t := by
      rw [show (S.card : ℝ) * t = ∑ _x ∈ S, t by simp]
      change _ = _ + ∑ _x ∈ univ.filter (fun x => 0 < u x), t
      rw [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      dsimp [r]
      split
      · rename_i hx
        rw [max_eq_right (sub_nonneg.mpr (hmin x (mem_positivePart.mpr hx)))]
        ring
      · rename_i hx
        rw [max_eq_left (by linarith : u x - t ≤ 0)]
        linarith [hu x]
    let B := egBoundary (egCayley σ hs) S
    let d (x s : G) := |u (s * x) - u x| - |r (s * x) - r x|
    have hd (x s : G) : 0 ≤ d x s := sub_nonneg.mpr (clip_bound _ _ _)
    have hg (x : G) (hx : x ∈ B) : t ≤ ∑ s ∈ σ, d x s := by
      obtain ⟨hx', y, hy, hxy⟩ := (mem_filter.mp hx).2
      have hxy' : y * x⁻¹ ∈ σ := by simpa [egCayley] using hxy
      refine le_trans ?_ (single_le_sum (f := d x) (fun s _ => hd x s) hxy')
      have ux : u x = 0 := le_antisymm (not_lt.mp (mt mem_positivePart.mpr hx')) (hu x)
      have hyt : t ≤ u y := hmin y hy
      simp [d, r, ux, max_eq_left (by linarith : -t ≤ 0), max_eq_right (sub_nonneg.mpr hyt),
        abs_of_nonneg (hu y), abs_of_nonneg (sub_nonneg.mpr hyt)]
    have hadd : (B.card : ℝ) * t ≤ ∑ x, ∑ s ∈ σ, d x s := by
      calc
        _ = ∑ _x ∈ B, t := by simp
        _ ≤ ∑ x ∈ B, ∑ s ∈ σ, d x s := sum_le_sum hg
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          sum_nonneg fun s _ => hd x s
    simp only [d, sum_sub_distrib] at hadd
    have hbt : e * S.card * t ≤ (B.card : ℝ) * t :=
      mul_le_mul_of_nonneg_right (h S hsmall) ht.le
    rw [hsums]
    linarith

omit [DecidableEq G] in
private lemma pick_median (f : G → ℝ) : ∃ m : ℝ,
    2 * (univ.filter (fun x => m < f x)).card ≤ Fintype.card G ∧
    2 * (univ.filter (fun x => f x < m)).card ≤ Fintype.card G := by
  classical
  let B (t : ℝ) := univ.filter (fun x => f x ≤ t)
  let T := univ.filter (fun x => Fintype.card G < 2 * (B (f x)).card)
  have hT : T.Nonempty := by
    obtain ⟨x, _, hx⟩ := univ.exists_max_image f univ_nonempty
    have hBx : B (f x) = univ := filter_true_of_mem hx
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hBx, card_univ]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨a, ha, hma⟩ := T.exists_min_image f hT
  refine ⟨f a, ?_, ?_⟩
  · have hA : univ.filter (fun x => f a < f x) = (B (f a))ᶜ := by
      ext x
      simp [B]
    have hl := (mem_filter.mp ha).2
    rw [hA, card_compl]
    omega
  · by_contra! hh
    obtain ⟨x, hx, hmax⟩ := (univ.filter (fun x => f x < f a)).exists_max_image f
      (card_pos.mp (by omega))
    have hx' : x ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, hh.trans_le (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩
      exact fun y hy => mem_filter.mpr ⟨mem_univ _, hmax y hy⟩
    exact (not_lt.mpr (hma x hx')) (mem_filter.mp hx).2

private lemma square_difference (a b d e : ℝ) :
    4 * d * e * |a ^ 2 - b ^ 2| ≤
      e ^ 2 * (a ^ 2 + b ^ 2) + 8 * d ^ 2 * (a - b) ^ 2 := by
  rcases le_total 0 (a ^ 2 - b ^ 2) with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (e * (a + b) - 4 * d * (a - b)), sq_nonneg (e * (a - b))]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (e * (a + b) + 4 * d * (a - b)), sq_nonneg (e * (a - b))]

omit [DecidableEq G] in
private lemma sum_shift (σ : Finset G) (p : G → ℝ) :
    (∑ x, ∑ s ∈ σ, (p (s * x) ^ 2 + p x ^ 2)) =
      2 * σ.card * ∑ x, p x ^ 2 := by
  rw [sum_comm]
  have he (s : G) : (∑ x, (p (s * x) ^ 2 + p x ^ 2)) = 2 * ∑ x, p x ^ 2 := by
    rw [sum_add_distrib, two_mul]
    exact congrArg (· + ∑ x, p x ^ 2) (Equiv.sum_comp (Equiv.mulLeft s) (fun x => p x ^ 2))
  simp only [he, sum_const, nsmul_eq_mul]
  ring

private lemma sweep_squared (h : egExpander (egCayley σ hs) e) (he : 0 < e)
    (d : ℝ) (hd : (σ.card : ℝ) < d)
    (f p : G → ℝ) (hp : ∀ x y, |p x - p y| ≤ |f x - f y|)
    (hn : 2 * (positivePart (fun x => p x ^ 2)).card ≤ Fintype.card G) :
    e ^ 2 * ∑ x, p x ^ 2 ≤ 4 * d * ∑ x, ∑ s ∈ σ, (f (s * x) - f x) ^ 2 := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have h0 := sweep h (fun x => p x ^ 2) (fun _ => sq_nonneg _) hn
  have h1 :
      4 * d * e * ∑ x, ∑ s ∈ σ, |p (s * x) ^ 2 - p x ^ 2| ≤
        e ^ 2 * (∑ x, ∑ s ∈ σ, (p (s * x) ^ 2 + p x ^ 2)) +
        8 * d ^ 2 * ∑ x, ∑ s ∈ σ, (f (s * x) - f x) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
    exact (square_difference _ _ _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hp (s * x) x)) (by positivity)) _)
  rw [sum_shift] at h1
  have h2 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 4 * d * e)
  have h3 := mul_le_mul_of_nonneg_right hd.le
    (by positivity : 0 ≤ e ^ 2 * ∑ x, p x ^ 2)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * d)
  linarith only [h1, h2, h3]

private lemma scalar_gap (h : egExpander (egCayley σ hs) e) (he : 0 < e)
    (d : ℝ) (hd : (σ.card : ℝ) < d)
    (f : G → ℝ) (hf : ∑ x, f x = 0) :
    e ^ 2 * ∑ x, f x ^ 2 ≤ 8 * d * ∑ x, ∑ s ∈ σ, (f (s * x) - f x) ^ 2 := by
  obtain ⟨m, hm, hm'⟩ := pick_median f
  let p (x : G) := max 0 (f x - m)
  let q (x : G) := max 0 (m - f x)
  have hp : 2 * (positivePart (fun x => p x ^ 2)).card ≤ Fintype.card G := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hm
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hle => ?_⟩
    have := mem_positivePart.mp hx
    simp [p, max_eq_left (sub_nonpos.mpr hle)] at this
  have hq : 2 * (positivePart (fun x => q x ^ 2)).card ≤ Fintype.card G := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hm'
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hle => ?_⟩
    have := mem_positivePart.mp hx
    simp [q, max_eq_left (sub_nonpos.mpr hle)] at this
  have hclip (x y : G) : |q x - q y| ≤ |f x - f y| := by
    have hh := clip_bound (-f x) (-f y) (-m)
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg,
      show -f x - -m = m - f x by ring, show -f y - -m = m - f y by ring] at hh
    exact hh
  have hsum : (∑ x, f x ^ 2) ≤ (∑ x, p x ^ 2) + ∑ x, q x ^ 2 := by
    have hsq (x : G) : p x ^ 2 + q x ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := by
      dsimp [p, q]
      rcases le_total (f x) m with ha|ha
      · rw [max_eq_left (sub_nonpos.mpr ha), max_eq_right (sub_nonneg.mpr ha)]
        ring
      · rw [max_eq_right (sub_nonneg.mpr ha), max_eq_left (sub_nonpos.mpr ha)]
        ring
    rw [← sum_add_distrib]
    simp only [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := sweep_squared h he d hd f p (fun _ _ => clip_bound _ _ _) hp
  have h2 := sweep_squared h he d hd f q hclip hq
  linarith only [h1, h2, mul_le_mul_of_nonneg_left hsum (sq_nonneg e)]

private lemma vector_gap (h : egExpander (egCayley σ hs) e) (he : 0 < e)
    (d : ℝ) (hd : (σ.card : ℝ) < d)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : G → H) (hf : ∑ x, f x = 0) :
    e ^ 2 * ∑ x, ‖f x‖ ^ 2 ≤ 8 * d * ∑ x, ∑ s ∈ σ, ‖f (s * x) - f x‖ ^ 2 := by
  let W := Submodule.span ℝ (Set.range f)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let u (x : G) : W := ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
  have hu : ∑ x, u x = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hf
  let b := stdOrthonormalBasis ℝ W
  have hv (w : W) : (∑ i, (inner ℝ (b i) w) ^ 2) = ‖w‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right w
  have hcoord (i : Fin (Module.finrank ℝ W)) :
      e ^ 2 * ∑ x, inner ℝ (b i) (u x) ^ 2 ≤
        8 * d * ∑ x, ∑ s ∈ σ, inner ℝ (b i) (u (s * x) - u x) ^ 2 := by
    simp only [inner_sub_right]
    apply scalar_gap h he d hd (fun x => inner ℝ (b i) (u x))
    rw [← inner_sum, hu, inner_zero_right]
  have ht := sum_le_sum (s := univ) (fun i _ => hcoord i)
  rw [← mul_sum, ← mul_sum, sum_comm, sum_comm (f := fun i x =>
    ∑ s ∈ σ, inner ℝ (b i) (u (s * x) - u x) ^ 2)] at ht
  have hss (x : G) :
      (∑ i, ∑ s ∈ σ, inner ℝ (b i) (u (s * x) - u x) ^ 2) =
        ∑ s ∈ σ, ‖u (s * x) - u x‖ ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => hv _
  simp only [hss, hv] at ht
  exact ht

private lemma expansion_to_kazhdan (h : egExpander (egCayley σ hs) e) (he : 0 < e)
    (d : ℝ) (hd : (σ.card : ℝ) < d) :
    egKazhdanConst G σ (e / (4 * d)) := by
  intro H nH iH cH ρ hfix v hv
  let f : G → H := fun x => ρ x⁻¹ v
  have hf : ∑ x, f x = 0 := by
    apply hfix
    intro g
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g⁻¹) f)
    refine sum_congr rfl fun x _ => ?_
    change ρ g (ρ x⁻¹ v) = ρ (x * g⁻¹)⁻¹ v
    rw [mul_inv_rev, inv_inv, map_mul]
    rfl
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have hgap := by
    letI := InnerProductSpace.rclikeToReal ℂ H
    exact vector_gap h he d hd f hf
  have hn : (∑ x, ‖f x‖ ^ 2) = (Fintype.card G : ℝ) * ‖v‖ ^ 2 := by
    simp [f]
  rw [hn] at hgap
  by_contra! hsmall
  let c := e / (4 * d) * ‖v‖
  have hsq (x s : G) (hs' : s ∈ σ) : ‖f (s * x) - f x‖ ^ 2 ≤ c ^ 2 := by
    have hw : f (s * x) - f x = ρ x⁻¹ (ρ s⁻¹ v - v) := by
      rw [map_sub]
      dsimp [f]
      rw [mul_inv_rev, map_mul]
      rfl
    rw [hw, LinearIsometryEquiv.norm_map]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsmall s⁻¹ (hs _ hs')).le _
  have hbound :
      (∑ x, ∑ s ∈ σ, ‖f (s * x) - f x‖ ^ 2) ≤
        (Fintype.card G : ℝ) * (d * c ^ 2) := calc
      _ ≤ ∑ _x : G, ∑ _s ∈ σ, c ^ 2 := sum_le_sum fun x _ => sum_le_sum fun s hs' => hsq x s hs'
      _ = (Fintype.card G : ℝ) * (σ.card * c ^ 2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.le
        (sq_nonneg _)) (Nat.cast_nonneg _)
  have htotal := hgap.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
  have heq : 8 * d * ((Fintype.card G : ℝ) * (d * c ^ 2)) =
      e ^ 2 * ((Fintype.card G : ℝ) * ‖v‖ ^ 2) / 2 := by
    dsimp [c]
    field_simp
    ring
  rw [heq] at htotal
  have hp : 0 < e ^ 2 * ((Fintype.card G : ℝ) * ‖v‖ ^ 2) := by positivity
  linarith

private def zeroMean (A : Type) [Fintype A] : Submodule ℂ (EuclideanSpace ℂ A) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ i, v i = 0 at hv
    change ∑ i, w i = 0 at hw
    change ∑ i, (v + w) i = 0
    simp only [PiLp.add_apply, sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro c v hv
    change ∑ i, v i = 0 at hv
    change ∑ i, (c • v) i = 0
    simp only [PiLp.smul_apply, ← smul_sum, hv, smul_zero]

private noncomputable def actOnZeroMean (g : G) (v : zeroMean G) : zeroMean G :=
  ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g) v.val, by
    change (∑ i, v.val (g⁻¹ * i)) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) v.val.ofLp).trans v.property⟩

private noncomputable def shiftUnitary (g : G) : zeroMean G ≃ₗᵢ[ℂ] zeroMean G where
  toFun := actOnZeroMean g
  invFun := actOnZeroMean g⁻¹
  left_inv := by
    intro v
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change v.val (g⁻¹ * ((g⁻¹)⁻¹ * i)) = v.val i
    simp
  right_inv := by
    intro v
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change v.val ((g⁻¹)⁻¹ * (g⁻¹ * i)) = v.val i
    simp
  map_add' := by intro v w; rfl
  map_smul' := by intro c v; rfl
  norm_map' := by
    intro v
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)).norm_map v.val

private noncomputable def regAction (A : Type) [Group A] [Fintype A] :
    A →* (zeroMean A ≃ₗᵢ[ℂ] zeroMean A) where
  toFun := shiftUnitary
  map_one' := by
    refine LinearIsometryEquiv.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
    change v.val ((1 : A)⁻¹ * i) = v.val i
    simp
  map_mul' := by
    intro g h
    refine LinearIsometryEquiv.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
    change v.val ((g * h)⁻¹ * i) = v.val (h⁻¹ * (g⁻¹ * i))
    simp [mul_assoc]

omit [DecidableEq G] in
private lemma no_reg_fixed (v : zeroMean G) (hf : egFixed (regAction G) v) : v = 0 := by
  have hc (i : G) : v.val i = v.val 1 := by
    have hw := congrArg (fun w : zeroMean G => w.val i) (hf i)
    change v.val (i⁻¹ * i) = v.val i at hw
    simpa using hw.symm
  have h0 : ∑ i, v.val i = 0 := v.property
  have hz : v.val 1 = 0 := by
    have heq : (Fintype.card G : ℂ) * v.val 1 = 0 := by
      simpa only [hc, sum_const, card_univ, nsmul_eq_mul] using h0
    exact (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  exact Subtype.ext (PiLp.ext fun i => (hc i).trans hz)

private noncomputable def centered (S : Finset G) : zeroMean G :=
  ⟨WithLp.toLp 2 (fun i => (if i ∈ S then (Fintype.card G : ℂ) else 0) - S.card), by
    change (∑ i, ((if i ∈ S then (Fintype.card G : ℂ) else 0) - S.card)) = 0
    rw [sum_sub_distrib, ← sum_filter]
    simp [mul_comm]⟩

omit [Group G] in
private lemma centered_lower (S : Finset G) (h : 2 * S.card ≤ Fintype.card G) :
    (S.card : ℝ) * (Fintype.card G : ℝ) ^ 2 ≤ 4 * ‖centered S‖ ^ 2 := by
  have h0 : (2 : ℝ) * S.card ≤ Fintype.card G := by exact_mod_cast h
  rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ _i ∈ S, (Fintype.card G : ℝ) ^ 2 := by simp
    _ ≤ ∑ i ∈ S, 4 * ‖(centered S).val i‖ ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      change _ ≤ 4 * ‖(if i ∈ S then (Fintype.card G : ℂ) else 0) - S.card‖ ^ 2
      rw [ite_eq_left hi, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hl : 0 ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_nonneg (sub_nonneg.mpr h0) hl, sq_nonneg ((Fintype.card G : ℝ) - 2 * S.card)]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private lemma centered_upper (S : Finset G) (s : G) (hs' : s ∈ σ) :
    ‖regAction G s (centered S) - centered S‖ ^ 2 ≤
      2 * ((egBoundary (egCayley σ hs) S).card : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
  let B := egBoundary (egCayley σ hs) S
  let c (i : G) := if i ∈ B then (Fintype.card G : ℝ) ^ 2 else 0
  have hcn (i : G) : 0 ≤ c i := by dsimp [c]; split <;> positivity
  have hc : ∑ i, c i = (B.card : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
    dsimp [c]
    rw [← sum_filter]
    simp
  have hi (i : G) (hi' : i ∉ S) (hsi : s⁻¹ * i ∈ S) : i ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _, hi', s⁻¹ * i, hsi, ?_⟩
    simpa [egCayley, mul_assoc] using hs s hs'
  have hj (i : G) (hi' : i ∈ S) (hsi : s⁻¹ * i ∉ S) : s⁻¹ * i ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _, hsi, i, hi', ?_⟩
    simpa [egCayley, ← mul_assoc] using hs'
  rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (c i + c (s⁻¹ * i)) := by
      refine sum_le_sum fun i _ => ?_
      change ‖((if s⁻¹ * i ∈ S then (Fintype.card G : ℂ) else 0) - S.card) -
        ((if i ∈ S then (Fintype.card G : ℂ) else 0) - S.card)‖ ^ 2 ≤ _
      rw [sub_sub_sub_cancel_right]
      by_cases h1 : i ∈ S <;> by_cases h2 : s⁻¹ * i ∈ S
      · simpa [h1, h2] using add_nonneg (hcn i) (hcn (s⁻¹ * i))
      · apply le_add_of_nonneg_of_le (hcn i)
        simp [c, h1, h2, hj i h1 h2]
      · apply le_add_of_le_of_nonneg _ (hcn (s⁻¹ * i))
        simp [c, h1, h2, hi i h1 h2]
      · simpa [h1, h2] using add_nonneg (hcn i) (hcn (s⁻¹ * i))
    _ = _ := by
      rw [sum_add_distrib, show ∑ i, c (s⁻¹ * i) = ∑ i, c i from
        Equiv.sum_comp (Equiv.mulLeft s⁻¹) c, hc]
      dsimp [B]
      ring

private lemma kazhdan_to_expansion (he : 0 < e) (h : egKazhdanConst G σ e)
    (hs : ∀ s ∈ σ, s⁻¹ ∈ σ) : egExpander (egCayley σ hs) (e ^ 2 / 8) := by
  intro S hc
  rcases S.eq_empty_or_nonempty with rfl|hS
  · simp
  have hl := centered_lower S hc
  have hv : centered S ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hl
    exact not_lt.mpr hl (mul_pos (by exact_mod_cast hS.card_pos) (by positivity))
  obtain ⟨s, hs', hmove⟩ :=
    h (zeroMean G) (regAction G) no_reg_fixed (centered S) hv
  have hu := centered_upper (hs := hs) S s hs'
  have hk := (pow_le_pow_left₀ (by positivity) hmove 2).trans hu
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card G : ℝ) ^ 2)
  linarith only [hk, mul_le_mul_of_nonneg_left hl (sq_nonneg e)]

theorem prove_claim_6 : Audit.A7068.claim_6 := by
  constructor
  · intro u hu
    refine ⟨u ^ 2 / 8, by positivity, ?_⟩
    intro A aG aF ad L hL _ h
    exact kazhdan_to_expansion hu h hL
  · intro k u hu
    refine ⟨u / (4 * ((k : ℝ) + 1)), by positivity, ?_⟩
    intro A aG aF ad L hL hcard _ h
    exact expansion_to_kazhdan h hu _ (by rw [hcard]; linarith)

private lemma inv_pull {X Y : EgGraph G} (ha : ∀ x y : G, X.adj x y ≠ 0 ↔ Y.adj x⁻¹ y⁻¹ ≠ 0)
    (h : egExpander Y e) : egExpander X e := by
  intro S hS
  let u := (Equiv.inv G).toEmbedding
  have hmem (T : Finset G) (x : G) : x⁻¹ ∈ T.map u ↔ x ∈ T := mem_map' u
  have hb : egBoundary Y (S.map u) ⊆ (egBoundary X S).map u := by
    intro j hj
    obtain ⟨x, rfl⟩ := inv_surjective j
    obtain ⟨hx, i, hi, hji⟩ := (mem_filter.mp hj).2
    obtain ⟨y, rfl⟩ := inv_surjective i
    exact (hmem _ x).mpr (mem_filter.mpr ⟨mem_univ _, mt (hmem S x).mpr hx, y,
      (hmem S y).mp hi, (ha x y).mpr hji⟩)
  have hh := h (S.map u) (by rwa [card_map])
  have hc := card_le_card hb
  rw [card_map] at hh hc
  exact hh.trans (by exact_mod_cast hc)

private lemma image_closed {A B : Type} [Group A] [Group B] [DecidableEq B] (π : A →* B)
    {L : Finset A} (hL : ∀ s ∈ L, s⁻¹ ∈ L) : ∀ s ∈ L.image π, s⁻¹ ∈ L.image π := by
  intro s hs'
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hs'
  exact mem_image.mpr ⟨g⁻¹, hL _ hg, map_inv π g⟩

private lemma one_if_true (p : Prop) [Decidable p] :
    (if p then (1 : ℕ) else 0) ≠ 0 ↔ p := by simp

private lemma quotient_expansion {A : Type} [Group A] (N : Subgroup A) [N.Normal]
    [Fintype (A ⧸ N)] [DecidableEq (A ⧸ N)] (L : Finset A) (hL : ∀ s ∈ L, s⁻¹ ∈ L)
    (u : ℝ) :
    egExpander (egQuotCayley N L hL) u ↔
      egExpander (egCayley (L.image (QuotientGroup.mk' N))
        (image_closed (QuotientGroup.mk' N) hL)) u := by
  let π := QuotientGroup.mk' N
  let X := egQuotCayley N L hL
  let Y := egCayley (L.image π) (image_closed π hL)
  have ha (x y : A ⧸ N) : X.adj x y ≠ 0 ↔ Y.adj x⁻¹ y⁻¹ ≠ 0 := by
    rw [Y.symm]
    have h1 : X.adj x y ≠ 0 ↔ ∃ s ∈ L, y = x * π s := by
      simp only [X, egQuotCayley, one_if_true, π]
    have h2 : Y.adj y⁻¹ x⁻¹ ≠ 0 ↔ x⁻¹ * y ∈ L.image π := by
      simp [Y, egCayley]
    rw [h1, h2, mem_image]
    constructor
    · rintro ⟨s, hs', rfl⟩
      exact ⟨s, hs', by simp⟩
    · rintro ⟨s, hs', hs''⟩
      exact ⟨s, hs', by rw [hs'']; simp⟩
  refine ⟨inv_pull (X := Y) (Y := X) ?_, inv_pull ha⟩
  intro x y
  simpa using (ha x⁻¹ y⁻¹).symm

theorem prove_claim_8 : Audit.A7068.claim_8 := by
  intro A aG I N hN hfin
  constructor
  · rintro ⟨L, hL, u, hu, h⟩
    refine ⟨L, hL, u ^ 2 / 8, by positivity, ?_⟩
    intro i
    let : Fintype (A ⧸ N i) := Fintype.ofFinite _
    let : DecidableEq (A ⧸ N i) := Classical.decEq _
    let π := QuotientGroup.mk' (N i)
    apply (quotient_expansion (N i) L hL _).mpr
    apply kazhdan_to_expansion hu
    intro H nH iH cH ρ hfix v hv
    have hn : ∀ w : H, (∀ g, (ρ.comp π) g w = w) → w = 0 := by
      intro w hw
      apply hfix
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N i) q
      exact hw g
    have hk (g : A) (hg : g ∈ N i) : (ρ.comp π) g = 1 := by
      have hm : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      rw [MonoidHom.comp_apply, hm, map_one]
    obtain ⟨s, hs', hmove⟩ := h i H (ρ.comp π) hn hk v hv
    exact ⟨π s, mem_image_of_mem π hs', hmove⟩
  · rintro ⟨L, hL, u, hu, h⟩
    let d : ℝ := (L.card : ℝ) + 1
    refine ⟨L, hL, u / (4 * d), by dsimp [d]; positivity, ?_⟩
    intro i H nH iH cH ρ hfix hk v hv
    let : Fintype (A ⧸ N i) := Fintype.ofFinite _
    let : DecidableEq (A ⧸ N i) := Classical.decEq _
    let π := QuotientGroup.mk' (N i)
    have hker : N i ≤ ρ.ker := fun g hg => hk g hg
    let φ := QuotientGroup.lift (N i) ρ hker
    have hm (g : A) : φ (π g) = ρ g := QuotientGroup.lift_mk (N i) hker g
    have hn : ∀ w : H, egFixed φ w → w = 0 := by
      intro w hw
      exact hfix w fun g => by rw [← hm]; exact hw (π g)
    have hd : ((L.image π).card : ℝ) < d := by
      have hle : ((L.image π).card : ℝ) ≤ L.card := by exact_mod_cast card_image_le
      exact lt_of_le_of_lt hle (by dsimp [d]; linarith)
    have hh := (quotient_expansion (N i) L hL u).mp (h i)
    obtain ⟨q, hq, hmove⟩ := expansion_to_kazhdan hh hu d hd H φ hn v hv
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hq
    refine ⟨s, hs', ?_⟩
    rw [← hm]
    exact hmove

end Sub.S7994
