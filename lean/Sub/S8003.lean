import Mathlib
import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8003

open Audit.A7068

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {X : EgGraph V} {k : ℕ}

private lemma lambda_nonneg (G : EgGraph V) (d : ℕ) : 0 ≤ egLambda G d := by
  apply Real.sSup_nonneg
  rintro _ ⟨i, rfl, _⟩
  exact abs_nonneg _

private lemma lambda_contains (G : EgGraph V) (d : ℕ) (i : V)
    (hi : |(egAdjR_herm G).eigenvalues i| ≠ (d : ℝ)) :
    (egAdjR_herm G).eigenvalues i ≤ egLambda G d := by
  let a := (Fintype.equivOfCardEq (α := Fin (Fintype.card V)) (β := V) (Fintype.card_fin _)).symm i
  refine (le_abs_self _).trans (le_csSup ?_ ⟨a, rfl, hi⟩)
  refine ((Set.finite_range (fun j => |egEig G j|)).bddAbove).mono ?_
  rintro _ ⟨j, rfl, _⟩
  exact Set.mem_range_self j

omit [DecidableEq V] in
private lemma row_total (hr : egRegular X k) (x : V) : ∑ y, egAdjR X x y = (k : ℝ) := by
  simpa only [egAdjR, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) (hr x)

omit [DecidableEq V] in
private lemma max_eigen_constant [Nonempty V] (hr : egRegular X k) (hc : egConnected X)
    (v : V → ℝ) (hv : ∀ i, (∑ j, egAdjR X i j * v j) = (k : ℝ) * v i) :
    ∃ t : ℝ, ∀ i, v i = t := by
  obtain ⟨a, _, ha⟩ := univ.exists_max_image v univ_nonempty
  refine ⟨v a, fun i => ?_⟩
  have hp := hc a i
  induction hp with
  | refl => rfl
  | @tail x y _ hxy ih =>
    have hsum : ∑ j, egAdjR X x j * (v a - v j) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, row_total hr, hv, ih, sub_self]
    have hn (j : V) (hj : j ∈ univ) : 0 ≤ egAdjR X x j * (v a - v j) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (ha _ hj))
    have he := (sum_eq_zero_iff_of_nonneg hn).mp hsum y (mem_univ _)
    have hne : egAdjR X x y ≠ 0 := by simpa [egAdjR] using hxy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)).symm

omit [DecidableEq V] in
private lemma transfer_adj (X : EgGraph V) (f g : V → ℝ) :
    (∑ i, f i * ∑ j, egAdjR X i j * g j) = ∑ i, (∑ j, egAdjR X i j * f j) * g i := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp [egAdjR]
  rw [X.symm j i]
  ring

private lemma rayleigh_zero [Nonempty V] (hr : egRegular X k) (hc : egConnected X)
    (f : V → ℝ) (hf : ∑ i, f i = 0) :
    (∑ i, f i * ∑ j, egAdjR X i j * f j) ≤ egLambda X k * ∑ i, f i ^ 2 := by
  let b := (egAdjR_herm X).eigenvectorBasis
  let t := (egAdjR_herm X).eigenvalues
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 f
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i => ∑ j, egAdjR X i j * f j)
  have hv (s i : V) : (∑ j, egAdjR X i j * b s j) = t s * b s i :=
    congrFun ((egAdjR_herm X).mulVec_eigenvectorBasis s) i
  have he (s : V) : inner ℝ (b s) w = t s * inner ℝ (b s) u := by
    simp only [PiLp.inner_apply, Real.inner_apply, u, w]
    rw [transfer_adj X (b s).ofLp f]
    simp only [hv, mul_assoc, mul_sum]
  have hg (s : V) : inner ℝ u (b s) * inner ℝ (b s) w ≤
      egLambda X k * (inner ℝ u (b s) * inner ℝ (b s) u) := by
    rw [he, real_inner_comm (b s) u]
    rcases eq_or_ne (t s) (k : ℝ) with ht|ht
    · obtain ⟨c, hconst⟩ := max_eigen_constant hr hc (b s).ofLp (fun i => by rw [hv, ht])
      have hzero : inner ℝ (b s) u = 0 := by
        simp only [PiLp.inner_apply, Real.inner_apply, hconst, u, ← mul_sum, hf,
          mul_zero]
      simp [hzero]
    have hle : t s ≤ egLambda X k := by
      rcases le_total (t s) 0 with hn|hn
      · exact hn.trans (lambda_nonneg X k)
      exact lambda_contains X k s (by rw [abs_of_nonneg hn]; exact ht)
    rw [← mul_assoc, mul_comm (inner ℝ (b s) u), mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (mul_self_nonneg _)
  have hh := sum_le_sum (s := univ) (fun s _ => hg s)
  rw [← mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner] at hh
  simpa only [PiLp.inner_apply, Real.inner_apply, u, w, sq] using hh

private lemma rayleigh_general [Nonempty V] (hr : egRegular X k) (hc : egConnected X)
    (f : V → ℝ) :
    (∑ i, f i * ∑ j, egAdjR X i j * f j) ≤
      egLambda X k * (∑ i, f i ^ 2) + (k : ℝ) / Fintype.card V * (∑ i, f i) ^ 2 := by
  let m : ℝ := (∑ i, f i) / Fintype.card V
  let g (i : V) := f i - m
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hm : (Fintype.card V : ℝ) * m = ∑ i, f i := mul_div_cancel₀ _ hn
  have hg : ∑ i, g i = 0 := by
    simp [g, sum_sub_distrib, hm]
  have hs : (∑ i, g i ^ 2) ≤ ∑ i, f i ^ 2 := by
    have he : (∑ i, f i ^ 2) = (∑ i, g i ^ 2) + (Fintype.card V : ℝ) * m ^ 2 := by
      have ht (i : V) : f i ^ 2 = g i ^ 2 + 2 * m * g i + m ^ 2 := by dsimp [g]; ring
      simp only [ht, sum_add_distrib, ← mul_sum, hg, mul_zero, add_zero, sum_const,
        nsmul_eq_mul, card_univ]
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hA (i : V) : (∑ j, egAdjR X i j * g j) =
      (∑ j, egAdjR X i j * f j) - k * m := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, row_total hr]
  have hid : (∑ i, f i * ∑ j, egAdjR X i j * f j) =
      (∑ i, g i * ∑ j, egAdjR X i j * g j) +
        (k : ℝ) / Fintype.card V * (∑ i, f i) ^ 2 := by
    have hgf : (∑ i, g i * ∑ j, egAdjR X i j * g j) =
        ∑ i, g i * ∑ j, egAdjR X i j * f j := by
      simp only [hA, mul_sub, sum_sub_distrib, ← sum_mul, hg, zero_mul, sub_zero]
    rw [hgf, transfer_adj X g f]
    simp only [hA, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [transfer_adj X f f]
    dsimp [m]
    ring
  rw [hid]
  exact add_le_add_left ((rayleigh_zero hr hc g hg).trans
    (mul_le_mul_of_nonneg_left hs (lambda_nonneg X k))) _

private def nearSet (G : EgGraph V) (a : V) : ℕ → Finset V
  | 0 => {a}
  | r + 1 => nearSet G a r ∪
      (nearSet G a r).biUnion (fun x => univ.filter (fun y => G.adj x y ≠ 0))

private lemma near_step (G : EgGraph V) (a x : V) (r : ℕ) :
    x ∈ nearSet G a (r + 1) ↔
      x ∈ nearSet G a r ∨ ∃ y ∈ nearSet G a r, G.adj y x ≠ 0 := by
  simp [nearSet]

private lemma near_size (hr : egRegular X k) (a : V) (r : ℕ) :
    (nearSet X a r).card ≤ (k + 1) ^ r := by
  induction r with
  | zero => simp [nearSet]
  | succ r ih =>
    let S := nearSet X a r
    let nb (x : V) := univ.filter (fun y => X.adj x y ≠ 0)
    have hnb (x : V) : (nb x).card ≤ k := by
      rw [← hr x]
      calc
        _ = ∑ _y ∈ nb x, 1 := by simp
        _ ≤ ∑ y ∈ nb x, X.adj x y := sum_le_sum fun y hy =>
          Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hy).2
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    calc
      _ ≤ S.card + (S.biUnion nb).card := card_union_le _ _
      _ ≤ S.card + ∑ x ∈ S, (nb x).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ S.card + ∑ _x ∈ S, k := Nat.add_le_add_left (sum_le_sum fun x _ => hnb x) _
      _ = S.card * (k + 1) := by simp [mul_add, add_comm]
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

private lemma near_eventually (hc : egConnected X) (a x : V) :
    ∃ r : ℕ, x ∈ nearSet X a r := by
  have hp := hc a x
  induction hp with
  | refl => exact ⟨0, by simp [nearSet]⟩
  | @tail y z _ hyz ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, (near_step X a z r).mpr (.inr ⟨y, hr, hyz⟩)⟩

private noncomputable def depthFrom (hc : egConnected X) (a x : V) : ℕ :=
  Nat.find (near_eventually hc a x)

private lemma depth_spec (hc : egConnected X) (a x : V) :
    x ∈ nearSet X a (depthFrom hc a x) := Nat.find_spec (near_eventually hc a x)

private lemma depth_le (hc : egConnected X) (a x : V) (r : ℕ) :
    depthFrom hc a x ≤ r ↔ x ∈ nearSet X a r := by
  constructor
  · intro h
    induction r, h using Nat.le_induction with
    | base => exact depth_spec hc a x
    | succ r _ ih => exact (near_step X a x r).mpr (.inl ih)
  exact Nat.find_min' (near_eventually hc a x)

private lemma depth_root (hc : egConnected X) (a : V) : depthFrom hc a a = 0 :=
  Nat.eq_zero_of_le_zero ((depth_le hc a a 0).mpr (by simp [nearSet]))

private lemma depth_neighbor (hc : egConnected X) (a x y : V) (hxy : X.adj x y ≠ 0) :
    depthFrom hc a y ≤ depthFrom hc a x + 1 :=
  (depth_le hc a y _).mpr ((near_step X a y _).mpr (.inr ⟨x, depth_spec hc a x, hxy⟩))

private lemma depth_parent (hc : egConnected X) (a x : V) (r : ℕ)
    (hx : depthFrom hc a x = r + 1) : ∃ y, X.adj x y ≠ 0 ∧ depthFrom hc a y ≤ r := by
  have hmem := depth_spec hc a x
  rw [hx, near_step] at hmem
  have hnot : x ∉ nearSet X a r := by rw [← depth_le hc, hx]; omega
  obtain ⟨y, hy, hyx⟩ := hmem.resolve_left hnot
  exact ⟨y, by rwa [X.symm x y], (depth_le hc _ _ _).mpr hy⟩

private def radialCoeff (d : ℝ) (i : ℕ) : ℝ := d + (d - 2) * i

private noncomputable def radial (d q : ℝ) (r i : ℕ) : ℝ :=
  radialCoeff d i * max 0 ((r : ℝ) + 1 - i) / q ^ i

private noncomputable def target (q : ℝ) (r : ℕ) : ℝ :=
  2 * q - 2 * q / ((r : ℝ) + 1)

variable {d q : ℝ}

private lemma coeff_lower (hd : 2 ≤ d) (i : ℕ) : d ≤ radialCoeff d i :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _))

private lemma radial_nonneg (hd : 2 ≤ d) (hq : 1 ≤ q) (r i : ℕ) :
    0 ≤ radial d q r i := by
  have hc := (show (0 : ℝ) ≤ d by linarith).trans (coeff_lower hd i)
  have : 0 < q := by linarith
  unfold radial
  positivity

private lemma radial_zero (d q : ℝ) (r : ℕ) :
    radial d q r 0 = d * ((r : ℝ) + 1) := by
  simp [radial, radialCoeff, max_eq_right (by positivity : (0 : ℝ) ≤ r + 1)]

private lemma radial_outside (d q : ℝ) (r i : ℕ) (hi : r < i) :
    radial d q r i = 0 := by
  have hle : (r : ℝ) + 1 ≤ i := by exact_mod_cast hi
  simp [radial, max_eq_left (sub_nonpos.mpr hle)]

private lemma radial_mono (hd : 2 ≤ d) (hq : 1 ≤ q) (hq2 : q ^ 2 = d - 1) (r : ℕ) :
    Antitone (radial d q r) := by
  have hpos : 0 < q := by linarith
  apply antitone_nat_of_succ_le
  intro i
  have hl : d - 2 ≤ (q - 1) * d := by
    have he : (q - 1) * d - (d - 2) = q * (q - 1) ^ 2 := by
      rw [show d = q ^ 2 + 1 by linarith]
      ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ q * (q - 1) ^ 2))
  have hb : radialCoeff d (i + 1) ≤ q * radialCoeff d i := by
    have hp := hl.trans (mul_le_mul_of_nonneg_left (coeff_lower hd i) (sub_nonneg.mpr hq))
    have hstep : radialCoeff d (i + 1) = radialCoeff d i + (d - 2) := by
      simp only [radialCoeff, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep]
    linarith
  unfold radial
  rw [pow_succ, ← div_div, div_le_iff₀ hpos, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_right_comm, mul_comm (radialCoeff d i)]
  refine mul_le_mul hb (max_le_max le_rfl ?_) (le_max_left _ _) (mul_nonneg hpos.le ?_)
  · exact sub_le_sub_left (by exact_mod_cast Nat.le_succ i) _
  · linarith [coeff_lower hd i]

private lemma radial_inside (d q : ℝ) (r i : ℕ) (hi : i ≤ r + 1) :
    radial d q r i = radialCoeff d i * ((r : ℝ) + 1 - i) / q ^ i := by
  have hle : (i : ℝ) ≤ r + 1 := by exact_mod_cast hi
  rw [radial, max_eq_right (sub_nonneg.mpr hle)]

private lemma start_bound (d : ℝ) (hq : 1 ≤ q) (hq2 : q ^ 2 = d - 1) (r : ℕ) :
    target q r * radial d q r 0 = d * radial d q r 1 := by
  have hpos : 0 < q := by linarith
  rw [radial_zero, radial_inside _ _ _ _ (by omega), target, radialCoeff]
  simp only [pow_one, Nat.cast_one]
  rw [show d = q ^ 2 + 1 by linarith]
  field_simp
  ring

private lemma radial_recurrence (hd : 2 ≤ d) (hq : 1 ≤ q) (hq2 : q ^ 2 = d - 1)
    (r i : ℕ) (hi : i + 1 ≤ r) :
    target q r * radial d q r (i + 1) ≤
      radial d q r i + (d - 1) * radial d q r (i + 2) := by
  have hpos : 0 < q := by linarith
  have hs : (i : ℝ) + 1 ≤ r := by exact_mod_cast hi
  have hrec : radial d q r i + (d - 1) * radial d q r (i + 2) =
      2 * q * radial d q r (i + 1) - 2 * q * (d - 2) / q ^ (i + 1) := by
    rw [radial_inside _ _ _ _ (by omega), radial_inside _ _ _ _ (by omega),
      radial_inside _ _ _ _ (by omega), ← hq2]
    simp only [radialCoeff, pow_add, pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  have hpoly : (d - 2) * ((r : ℝ) + 1) ≤ radialCoeff d (i + 1) *
      ((r : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) := by
    simp only [radialCoeff, Nat.cast_add, Nat.cast_one]
    have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd)
      (by positivity : 0 ≤ (i : ℝ) + 1)) (sub_nonneg.mpr hs)
    linarith only [ha, hs]
  rw [hrec, target, sub_mul]
  apply sub_le_sub_left
  rw [radial_inside _ _ _ _ (by omega)]
  have hp := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 2 * q)
  field_simp
  linarith only [hp, hpoly]

omit [Fintype V] [DecidableEq V] in
private lemma gain_nonneg (x : V) (f : V → ℝ) (b : ℝ)
    (hl : ∀ y, X.adj x y ≠ 0 → b ≤ f y) (y : V) : 0 ≤ egAdjR X x y * (f y - b) := by
  by_cases hy : X.adj x y = 0
  · simp [egAdjR, hy]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hl _ hy))

omit [DecidableEq V] in
private lemma baseline (hr : egRegular X k) (x : V) (f : V → ℝ) (b : ℝ)
    (hl : ∀ y, X.adj x y ≠ 0 → b ≤ f y) :
    k * b ≤ ∑ y, egAdjR X x y * f y := by
  have h := sum_nonneg (s := univ) (fun y _ => gain_nonneg x f b hl y)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, row_total hr] at h
  exact sub_nonneg.mp h

omit [DecidableEq V] in
private lemma gain_one_edge (hr : egRegular X k) (x : V) (f : V → ℝ) (b : ℝ)
    (hl : ∀ y, X.adj x y ≠ 0 → b ≤ f y) (y : V) (hy : X.adj x y ≠ 0) :
    f y + ((k : ℝ) - 1) * b ≤ ∑ z, egAdjR X x z * f z := by
  have h1 : (1 : ℝ) ≤ egAdjR X x y := by
    change (1 : ℝ) ≤ (X.adj x y : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
  have h2 : f y - b ≤ egAdjR X x y * (f y - b) :=
    le_mul_of_one_le_left (sub_nonneg.mpr (hl y hy)) h1
  have h := h2.trans (single_le_sum (f := fun z => egAdjR X x z * (f z - b))
    (fun z _ => gain_nonneg x f b hl z) (mem_univ y))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, row_total hr] at h
  linarith

private lemma radial_subsolution (hr : egRegular X k) (hc : egConnected X)
    (hk : (2 : ℝ) ≤ k) (hq : 1 ≤ q) (hq2 : q ^ 2 = (k : ℝ) - 1)
    (r : ℕ) (a x : V) :
    target q r * radial k q r (depthFrom hc a x) ≤
      ∑ y, egAdjR X x y * radial k q r (depthFrom hc a y) := by
  let f (y : V) := radial k q r (depthFrom hc a y)
  have hl : ∀ y, X.adj x y ≠ 0 → radial k q r (depthFrom hc a x + 1) ≤ f y :=
    fun y hy => radial_mono hk hq hq2 r (depth_neighbor hc a x y hy)
  rcases le_or_gt (depthFrom hc a x) r with hle|hgt
  · cases hi : depthFrom hc a x with
    | zero =>
      rw [hi] at hl
      rw [start_bound _ hq hq2]
      exact baseline hr x f _ hl
    | succ i =>
      obtain ⟨y, hy, hp⟩ := depth_parent hc a x i hi
      rw [hi] at hle hl
      have hg := gain_one_edge hr x f _ hl y hy
      exact (radial_recurrence hk hq hq2 r i hle).trans
        ((add_le_add_left (radial_mono hk hq hq2 r hp) _).trans hg)
  · rw [radial_outside _ _ _ _ hgt, mul_zero]
    exact sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (radial_nonneg hk hq _ _)

omit [DecidableEq V] in
private lemma local_mass (f : V → ℝ) (S : Finset V) (hS : ∀ i, i ∉ S → f i = 0) :
    (∑ i, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i, f i ^ 2 := by
  have hs : ∑ i ∈ S, f i = ∑ i, f i :=
    sum_subset (subset_univ _) (fun i _ hi => hS i hi)
  have hsq : (∑ i ∈ S, f i ^ 2) ≤ ∑ i, f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

private lemma finite_alon_bound [Nonempty V] (hr : egRegular X k) (hc : egConnected X)
    (hk : (2 : ℝ) ≤ k) (hq : 1 ≤ q) (hq2 : q ^ 2 = (k : ℝ) - 1) (r : ℕ) :
    target q r ≤ egLambda X k + ((k : ℝ) / Fintype.card V) * ((k : ℝ) + 1) ^ r := by
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  let f (i : V) := radial k q r (depthFrom hc a i)
  have hf (i : V) : 0 ≤ f i := radial_nonneg hk hq _ _
  have hpa : 0 < f a := by
    dsimp [f]
    rw [depth_root, radial_zero]
    have : (0 : ℝ) < k := by linarith
    positivity
  have hpos : 0 < ∑ i, f i ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨a, mem_univ _, pow_pos hpa 2⟩
  have hlow : target q r * ∑ i, f i ^ 2 ≤ ∑ i, f i * ∑ j, egAdjR X i j * f j := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq, ← mul_assoc, mul_comm (target q r), mul_assoc]
    exact mul_le_mul_of_nonneg_left (radial_subsolution hr hc hk hq hq2 r a i) (hf i)
  have hmass : (∑ i, f i) ^ 2 ≤ ((k : ℝ) + 1) ^ r * ∑ i, f i ^ 2 := by
    have hs (i : V) (hi : i ∉ nearSet X a r) : f i = 0 :=
      radial_outside _ _ _ _ (lt_of_not_ge (mt (depth_le hc a i r).mp hi))
    exact (local_mass f (nearSet X a r) hs).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast near_size hr a r) hpos.le)
  apply le_of_mul_le_mul_right _ hpos
  rw [add_mul, mul_assoc ((k : ℝ) / Fintype.card V)]
  exact (hlow.trans (rayleigh_general hr hc f)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hmass (by positivity)) _)

theorem prove_claim_5 : Audit.A7068.claim_5 := by
  intro k n G hr hc eps he
  rcases lt_or_ge k 2 with hk|hk
  · have hle : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    refine ⟨0, fun i _ => ?_⟩
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hle)]
    linarith [lambda_nonneg (G i) k]
  have hd : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let q := Real.sqrt ((k : ℝ) - 1)
  have hq2 : q ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hq : 1 ≤ q := Real.le_sqrt_of_sq_le (by linarith)
  have hhalf : 0 < eps / 2 := by positivity
  obtain ⟨r, hr'⟩ := exists_nat_gt (2 * q / (eps / 2))
  have hsmall : 2 * q / ((r : ℝ) + 1) ≤ eps / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)).mpr
    linarith [(div_lt_iff₀ hhalf).mp hr']
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) * ((k : ℝ) + 1) ^ r / (eps / 2))
  refine ⟨N, fun i hi => ?_⟩
  have hlarge := hN.trans_le (show (N : ℝ) ≤ n i by exact_mod_cast hi)
  have hn : (0 : ℝ) < n i := lt_of_le_of_lt (by positivity) hlarge
  have hn' : 0 < n i := by exact_mod_cast hn
  have : Nonempty (Fin (n i)) := ⟨⟨0, hn'⟩⟩
  have hsmall' : ((k : ℝ) / n i) * ((k : ℝ) + 1) ^ r ≤ eps / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith [(div_lt_iff₀ hhalf).mp hlarge]
  have hmain := finite_alon_bound (hr i) (hc i) hd hq hq2 r
  rw [Fintype.card_fin, target] at hmain
  change 2 * q - eps ≤ egLambda (G i) k
  linarith only [hmain, hsmall, hsmall']

end Sub.S8003
