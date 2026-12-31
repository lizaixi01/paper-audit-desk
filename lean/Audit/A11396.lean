import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11396

-- [REPAIR] Linear pieces are affine, biases included. Lines 1177–1185
-- explicitly identify the linear map on a region with an affine formula,
-- in agreement with the matrix-plus-bias convention of lines 371–384.
def foldVecAffineOn {n d : ℕ} (F : (Fin n → ℝ) → Fin d → ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (W : Fin d → Fin n → ℝ) (b : Fin d → ℝ),
    ∀ x ∈ S, ∀ j, F x j = (∑ i, W j i * x i) + b j

-- The maximal connected sets of lines 415–417, with interior as at lines 623–625.
def foldVecRegion {n d : ℕ} (F : (Fin n → ℝ) → Fin d → ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  IsConnected S ∧ (interior S).Nonempty ∧ foldVecAffineOn F S ∧
    ∀ T : Set (Fin n → ℝ), S ⊆ T → IsConnected T → foldVecAffineOn F T → T ⊆ S

-- [REPAIR] Line 368 leaves f_out implicit. Lines 616–625 count regions
-- of the last hidden output. We allow any affine readout, including the
-- identity, as for f at lines 371–384. No extra nonlinear layer is counted,
-- consistent with the activation-pattern upper bound at lines 684–690.
-- Widths are listed in input-to-output order. The empty list leaves just
-- the readout. Each nonempty list adds one rectifier layer to its tail.
def foldNet (d : ℕ) : List ℕ → (n : ℕ) → ((Fin n → ℝ) → Fin d → ℝ) → Prop
  | [], n, F => ∃ (W : Fin d → Fin n → ℝ) (b : Fin d → ℝ),
      F = fun x j => (∑ i, W j i * x i) + b j
  | m :: ms, n, F => ∃ (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
      (G : (Fin m → ℝ) → Fin d → ℝ),
      foldNet d ms m G ∧ F = fun x => G (fun j => max 0 ((∑ i, W j i * x i) + b j))

def foldBound (n : ℕ) (ws : List ℕ) (m : ℕ) : ℕ :=
  (ws.map (fun w => (w / n) ^ n)).prod *
    ∑ j ∈ Finset.range (n + 1), Nat.choose m j

-- Theorem 4, lines 769–779. ws contains the first L-1 widths, m the last.
-- [REPAIR] The denominator requires n > 0 and the last hidden width
-- requires L ≥ 1, encoded as L = ws.length + 1. The theorem does not
-- fix the readout dimension. Allowing a choice of any d > 0 weakens
-- the existence assertion, so refuting it also rules out each fixed d.
-- An injection from Fin B expresses the existence of at least B regions.
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (ws : List ℕ) (m : ℕ), (∀ w ∈ ws ++ [m], n ≤ w) →
    ∃ d : ℕ, 0 < d ∧ ∃ F : (Fin n → ℝ) → Fin d → ℝ,
      foldNet d (ws ++ [m]) n F ∧
      ∃ R : Fin (foldBound n ws m) → Set (Fin n → ℝ),
        Function.Injective R ∧ ∀ i, foldVecRegion F (R i)

-- We now specialize the same region definition to the real line.
-- In one input dimension the affine formula is coordinatewise a_j x + b_j.
def foldAffineOn {d : ℕ} (F : ℝ → Fin d → ℝ) (S : Set ℝ) : Prop :=
  ∃ a b : Fin d → ℝ, ∀ x ∈ S, ∀ j, F x j = a j * x + b j

-- Lines 415–417 and 623–625 require a maximal connected set with interior.
def foldRegion {d : ℕ} (F : ℝ → Fin d → ℝ) (S : Set ℝ) : Prop :=
  IsConnected S ∧ (interior S).Nonempty ∧ foldAffineOn F S ∧
    ∀ T : Set ℝ, S ⊆ T → IsConnected T → foldAffineOn F T → T ⊆ S

-- Two common points determine the same formula in each output coordinate.
theorem fold_extend {d : ℕ} {F : ℝ → Fin d → ℝ} {S T : Set ℝ} {u v : ℝ}
    (hs : foldRegion F S) (ht : IsConnected T) (ha : foldAffineOn F T)
    (hu : u ∈ S) (hv : v ∈ S) (hu' : u ∈ T) (hv' : v ∈ T) (hne : u ≠ v) :
    T ⊆ S := by
  obtain ⟨hsc, _, ⟨a, b, hab⟩, hmax⟩ := hs
  obtain ⟨c, e, hce⟩ := ha
  have hun : foldAffineOn F (S ∪ T) := by
    refine ⟨a, b, ?_⟩
    intro x hx j
    rcases hx with hx | hx
    · exact hab x hx j
    have h₁ := (hab u hu j).symm.trans (hce u hu' j)
    have h₂ := (hab v hv j).symm.trans (hce v hv' j)
    have heq := congrArg₂ (fun p q : ℝ => p - q) h₁ h₂
    simp only [add_sub_add_right_eq_sub, ← mul_sub] at heq
    have hac : a j = c j := mul_right_cancel₀ (sub_ne_zero.mpr hne) heq
    rw [hac] at h₁
    have hbe : b j = e j := add_left_cancel h₁
    rw [hce x hx j, hac, hbe]
  exact Set.Subset.trans Set.subset_union_right
    (hmax _ Set.subset_union_left (IsConnected.union ⟨u, hu, hu'⟩ hsc ht) hun)

theorem region_bridge {d : ℕ} {F : ℝ → Fin d → ℝ} {S T : Set ℝ} {x y : ℝ}
    (hS : foldRegion F S) (hT : foldRegion F T) (hx : x ∈ interior S)
    (hy : y ∈ interior T) (hxy : x ≤ y) (hb : foldAffineOn F (Set.Icc x y)) : S = T := by
  have hxS : x ∈ S := interior_subset hx
  have hyT : y ∈ T := interior_subset hy
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨p, q, ⟨hp, hq⟩, tsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
  suffices ∃ u, u < y ∧ u ∈ S ∧ u ∈ T ∧ y ∈ S by
    obtain ⟨u, huy, huS, huT, hyS⟩ := this
    exact Set.Subset.antisymm
      (fold_extend hT hS.1 hS.2.2.1 huT hyT huS hyS huy.ne)
      (fold_extend hS hT.1 hT.2.2.1 huS hyS huT hyT huy.ne)
  rcases hxy.eq_or_lt with h | h
  · subst x
    obtain ⟨u, hu, huy⟩ := exists_between (max_lt hl hp)
    exact ⟨u, huy, hsub ⟨(max_lt_iff.mp hu).1, huy.trans hr⟩,
      tsub ⟨(max_lt_iff.mp hu).2, huy.trans hq⟩, hxS⟩
  obtain ⟨v, hxv, hv⟩ := exists_between (lt_min hr h)
  have hvS : v ∈ S := hsub ⟨hl.trans hxv, (lt_min_iff.mp hv).1⟩
  have hseg : Set.Icc x y ⊆ S :=
    fold_extend hS (isConnected_Icc hxy) hb hxS hvS ⟨le_rfl, hxy⟩
      ⟨hxv.le, (lt_min_iff.mp hv).2.le⟩ hxv.ne
  obtain ⟨u, hu, huy⟩ := exists_between (max_lt h hp)
  exact ⟨u, huy, hseg ⟨(max_lt_iff.mp hu).1.le, huy.le⟩,
    tsub ⟨(max_lt_iff.mp hu).2, huy.trans hq⟩, hseg ⟨hxy, le_rfl⟩⟩

-- The inverse coordinate maps preserve distinctness, interior and maximality.
theorem vec_transfer {d r : ℕ} {F : (Fin 1 → ℝ) → Fin d → ℝ}
    {R : Fin r → Set (Fin 1 → ℝ)} (hi : Function.Injective R)
    (hr : ∀ i, foldVecRegion F (R i)) :
    ∃ S : Fin r → Set ℝ, Function.Injective S ∧
      ∀ i, foldRegion (fun x : ℝ => F (fun _ => x)) (S i) := by
  let e : ℝ → Fin 1 → ℝ := fun x _ => x
  let p : (Fin 1 → ℝ) → ℝ := fun x => x 0
  have he : Continuous e := continuous_pi fun _ => continuous_id
  have hp : Continuous p := continuous_apply 0
  have hep (x : Fin 1 → ℝ) : e (p x) = x :=
    funext fun i => congrArg x (Subsingleton.elim 0 i)
  let S : Fin r → Set ℝ := fun i => e ⁻¹' R i
  have hs (i : Fin r) (x : Fin 1 → ℝ) : p x ∈ S i ↔ x ∈ R i := by
    change e (p x) ∈ R i ↔ x ∈ R i
    rw [hep]
  refine ⟨S, ?_, fun i => ?_⟩
  · intro i j hij
    apply hi
    ext x
    rw [← hs i x, ← hs j x, hij]
  obtain ⟨hc, ⟨x, hx⟩, ⟨W, b, hw⟩, hm⟩ := hr i
  refine ⟨?_, ?_, ?_, ?_⟩
  · have him : S i = p '' R i := by
      ext y
      exact ⟨fun hy => ⟨e y, hy, rfl⟩, by
        rintro ⟨z, hz, rfl⟩
        exact (hs i z).mpr hz⟩
    rw [him]
    exact hc.image p hp.continuousOn
  · refine ⟨p x, interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage he) ?_⟩
    change e (p x) ∈ interior (R i)
    rwa [hep]
  · refine ⟨fun j => W j 0, b, fun y hy j => ?_⟩
    simpa only [Fin.sum_univ_one, e] using hw (e y) hy j
  · rintro T hsub htc ⟨a, c, ha⟩ y hy
    apply hm (e '' T) _ (htc.image e he.continuousOn) _ ⟨y, hy, rfl⟩
    · intro z hz
      exact ⟨p z, hsub ((hs i z).mpr hz), hep z⟩
    · refine ⟨fun j _ => a j, c, ?_⟩
      rintro _ ⟨z, hz, rfl⟩ j
      simpa only [Fin.sum_univ_one, e] using ha z hz j

-- Scalar pre-activation of the second layer, with arbitrary weights and biases.
noncomputable def foldPre {n : ℕ} (w b v : Fin n → ℝ) (c x : ℝ) : ℝ :=
  (∑ i, v i * max 0 (w i * x + b i)) + c

theorem fold_unit_piece (w b v x y : ℝ) (hk : x < -b / w → -b / w < y → False) :
    ∃ a d : ℝ, ∀ z ∈ Set.Icc x y, v * max 0 (w * z + b) = a * z + d := by
  have hs : (∀ z ∈ Set.Icc x y, 0 ≤ w * z + b) ∨
      (∀ z ∈ Set.Icc x y, w * z + b ≤ 0) := by
    by_cases hw : w = 0
    · rcases le_total 0 b with hb | hb
      · left
        intro z _
        simpa [hw] using hb
      · right
        intro z _
        simpa [hw] using hb
    have hr : (-b / w) * w = -b := div_mul_cancel₀ _ hw
    rcases le_or_gt (-b / w) x with hx | hx
    · rcases le_total 0 w with hp | hn
      · left
        intro z hz
        linarith only [hr, mul_le_mul_of_nonneg_right (hx.trans hz.1) hp]
      · right
        intro z hz
        linarith only [hr, mul_le_mul_of_nonpos_right (hx.trans hz.1) hn]
    · have hy : y ≤ -b / w := le_of_not_gt (hk hx)
      rcases le_total 0 w with hp | hn
      · right
        intro z hz
        linarith only [hr, mul_le_mul_of_nonneg_right (hz.2.trans hy) hp]
      · left
        intro z hz
        linarith only [hr, mul_le_mul_of_nonpos_right (hz.2.trans hy) hn]
  rcases hs with h | h
  · refine ⟨v * w, v * b, ?_⟩
    intro z hz
    rw [max_eq_right (h z hz), mul_add, mul_assoc]
  · refine ⟨0, 0, ?_⟩
    intro z hz
    simp [max_eq_left (h z hz)]

-- Coincident roots count once. A zero weight may contribute a redundant point.
theorem pre_knots {n : ℕ} (w b v : Fin n → ℝ) (c : ℝ) :
    ∃ K : Finset ℝ, K.card ≤ n ∧
      (∀ x y : ℝ, x ≤ y → (∀ k ∈ K, x < k → k < y → False) →
        ∃ a b' : ℝ, ∀ z ∈ Set.Icc x y, foldPre w b v c z = a * z + b') := by
  classical
  let K := Finset.univ.image (fun i => -b i / w i)
  refine ⟨K, Finset.card_image_le.trans ?_, ?_⟩
  · simp
  intro x y _ hk
  have h (i : Fin n) : ∃ a d : ℝ, ∀ z ∈ Set.Icc x y,
      v i * max 0 (w i * z + b i) = a * z + d :=
    fold_unit_piece (w i) (b i) (v i) x y
      (hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  choose a d had using h
  refine ⟨∑ i, a i, (∑ i, d i) + c, ?_⟩
  intro z hz
  unfold foldPre
  simp only [fun i => had i z hz, Finset.sum_add_distrib, Finset.sum_mul, add_assoc]

noncomputable def foldOutput {d : ℕ} (u t : Fin d → ℝ) (g : ℝ → ℝ)
    (x : ℝ) (j : Fin d) : ℝ := u j * max 0 (g x) + t j

theorem net_specialize {n d : ℕ} {F : (Fin 1 → ℝ) → Fin d → ℝ}
    (h : foldNet d [n, 1] 1 F) :
    ∃ (w b v : Fin n → ℝ) (c : ℝ) (u t : Fin d → ℝ),
      (fun x : ℝ => F (fun _ => x)) = foldOutput u t (foldPre w b v c) := by
  rw [foldNet] at h
  obtain ⟨W, b, G, hg, rfl⟩ := h
  rw [foldNet] at hg
  obtain ⟨V, c, H, hh, rfl⟩ := hg
  rw [foldNet] at hh
  obtain ⟨U, t, rfl⟩ := hh
  refine ⟨fun i => W i 0, b, V 0, c 0, fun j => U j 0, t, ?_⟩
  funext x j
  simp [foldOutput, foldPre]

theorem fold_bound_six : foldBound 1 [6] 1 = 12 := by decide

def foldPieces (K : Finset ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → (∀ k ∈ K, x < k → k < y → False) →
    ∃ a b' : ℝ, ∀ z ∈ Set.Icc x y, g z = a * z + b'

-- A value between the two endpoint values of a segment has the same
-- one-sided bound as both endpoints. The left endpoint can be z itself.
theorem fold_bound_between {K : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {x y z : ℝ} (hxz : x < z) (hzy : z < y) (P : ℝ → Prop)
    (closed : ∀ u v w, u ≤ w → w ≤ v → P u → P v → P w)
    (hx : P (g x)) (hy : P (g y))
    (hK : ∀ k ∈ K, x < k → k < y → P (g k)) : P (g z) := by
  let L := insert x (K.filter fun k => k ≤ z)
  let R := insert y (K.filter fun k => z < k)
  have hL : x ∈ L := Finset.mem_insert_self _ _
  have hR : y ∈ R := Finset.mem_insert_self _ _
  let p := L.max' ⟨x, hL⟩
  let q := R.min' ⟨y, hR⟩
  have hxp : x ≤ p := Finset.le_max' _ _ hL
  have hqy : q ≤ y := Finset.min'_le _ _ hR
  have hp : p = x ∨ p ∈ K ∧ p ≤ z := by
    simpa only [L, Finset.mem_insert, Finset.mem_filter] using
      (show p ∈ L from Finset.max'_mem _ _)
  have hq : q = y ∨ q ∈ K ∧ z < q := by
    simpa only [R, Finset.mem_insert, Finset.mem_filter] using
      (show q ∈ R from Finset.min'_mem _ _)
  have hpz : p ≤ z := hp.elim (fun e => e.symm ▸ hxz.le) And.right
  have hzq : z < q := hq.elim (fun e => e.symm ▸ hzy) And.right
  have hPp : P (g p) := by
    rcases hxp.eq_or_lt with e | h
    · exact e ▸ hx
    · exact hK p (hp.resolve_left h.ne').1 h (hpz.trans_lt hzy)
  have hPq : P (g q) := by
    rcases hqy.eq_or_lt with e | h
    · exact e.symm ▸ hy
    · exact hK q (hq.resolve_left h.ne).1 (hxz.trans hzq) h
  have hpq := hpz.trans hzq.le
  have gap : ∀ k ∈ K, p < k → k < q → False := by
    intro k hk hpk hkq
    rcases le_or_gt k z with h | h
    · have hkL : k ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, h⟩)
      exact hpk.not_ge (Finset.le_max' _ _ hkL)
    · have hkR : k ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, h⟩)
      exact hkq.not_ge (Finset.min'_le _ _ hkR)
  obtain ⟨a, b, hab⟩ := hg p q hpq gap
  rw [hab p ⟨le_rfl, hpq⟩] at hPp
  rw [hab q ⟨hpq, le_rfl⟩] at hPq
  rw [hab z ⟨hpz, hzq.le⟩]
  rcases le_total 0 a with ha | ha
  · exact closed _ _ _ (add_le_add_left (mul_le_mul_of_nonneg_left hpz ha) _)
      (add_le_add_left (mul_le_mul_of_nonneg_left hzq.le ha) _) hPp hPq
  · exact closed _ _ _ (add_le_add_left (mul_le_mul_of_nonpos_left hzq.le ha) _)
      (add_le_add_left (mul_le_mul_of_nonpos_left hpz ha) _) hPq hPp

theorem peak_knot {K : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {x y z : ℝ} (hx : g x ≤ 0) (hy : g y ≤ 0) (hxz : x < z) (hzy : z < y)
    (hz : 0 < g z) : ∃ k ∈ K, x < k ∧ k < y ∧ 0 < g k := by
  by_contra h
  apply hz.not_ge
  refine fold_bound_between hg hxz hzy (fun t => t ≤ 0)
    (fun _ _ _ _ h₂ _ hv => h₂.trans hv) hx hy ?_
  intro k hk hxk hky
  exact le_of_not_gt (fun e => h ⟨k, hk, hxk, hky, e⟩)

theorem dip_knot {K : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {x y z : ℝ} (hx : 0 < g x) (hy : 0 < g y) (hxz : x < z) (hzy : z < y)
    (hz : g z ≤ 0) : ∃ k ∈ K, x < k ∧ k < y ∧ g k ≤ 0 := by
  by_contra h
  apply hz.not_gt
  refine fold_bound_between hg hxz hzy (fun t => 0 < t)
    (fun _ _ _ h₁ _ hu _ => hu.trans_le h₁) hx hy ?_
  intro k hk hxk hky
  exact lt_of_not_ge (fun e => h ⟨k, hk, hxk, hky, e⟩)

-- Five ordered nonpositive representatives force four positive peaks and
-- three intervening nonpositive dips, all at distinct first-layer knots.
theorem inactive_count {K X : Finset ℝ} {g : ℝ → ℝ} (hk : K.card ≤ 6)
    (hx : ∀ x ∈ X, g x ≤ 0)
    (hp : ∀ x ∈ X, ∀ y ∈ X, x < y → ∃ k ∈ K, x < k ∧ k < y ∧ 0 < g k)
    (hd : ∀ {x y z : ℝ}, 0 < g x → 0 < g y → x < z → z < y → g z ≤ 0 →
      ∃ k ∈ K, x < k ∧ k < y ∧ g k ≤ 0) : X.card ≤ 4 := by
  by_contra h
  have hsize : 5 ≤ X.card := Nat.lt_of_not_ge h
  let x := X.orderEmbOfCardLe hsize
  have hm : ∀ i, x i ∈ X := X.orderEmbOfCardLe_mem hsize
  obtain ⟨p, mp, _, px, gp⟩ := hp _ (hm 0) _ (hm 1) (x.strictMono (by decide))
  obtain ⟨q, mq, xq, qx, gq⟩ := hp _ (hm 1) _ (hm 2) (x.strictMono (by decide))
  obtain ⟨r, mr, xr, rx, gr⟩ := hp _ (hm 2) _ (hm 3) (x.strictMono (by decide))
  obtain ⟨s, ms, xs, sx, gs⟩ := hp _ (hm 3) _ (hm 4) (x.strictMono (by decide))
  obtain ⟨a, ma, pa, aq, _⟩ := hd gp gq px xq (hx _ (hm 1))
  obtain ⟨b, mb, qb, br, _⟩ := hd gq gr qx xr (hx _ (hm 2))
  obtain ⟨c, mc, rc, cs, _⟩ := hd gr gs rx xs (hx _ (hm 3))
  let rank := fun t : ℝ => (K.filter (· < t)).card
  have step : ∀ {u v : ℝ}, u ∈ K → u < v → rank u < rank v := by
    intro u v hu huv
    apply Finset.card_lt_card
    constructor
    · intro t ht
      obtain ⟨htK, htu⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htK, htu.trans huv⟩
    · intro hsub
      exact lt_irrefl u (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hu, huv⟩))).2
  have h1 := step mp pa
  have h2 := step ma aq
  have h3 := step mq qb
  have h4 := step mb br
  have h5 := step mr rc
  have h6 := step mc cs
  have h7 := step ms sx
  have hmax : rank (x 4) ≤ K.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

-- If two interior representatives can be joined by an affine interval, they
-- belong to the same region. We retain only this separation property.
def foldSeparated {d : ℕ} (F : ℝ → Fin d → ℝ) (X : Finset ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → ¬ foldAffineOn F (Set.Icc x y)

theorem fold_samples {d r : ℕ} {F : ℝ → Fin d → ℝ} {S : Fin r → Set ℝ}
    (hi : Function.Injective S) (hr : ∀ i, foldRegion F (S i)) :
    ∃ X : Finset ℝ, X.card = r ∧ foldSeparated F X := by
  classical
  choose x hx using fun i => (hr i).2.1
  have hxi : Function.Injective x := by
    intro i j e
    apply hi
    apply region_bridge (hr i) (hr j) (hx i) (hx j) e.le
    rw [e, Set.Icc_self]
    refine ⟨fun _ => 0, F (x j), ?_⟩
    rintro z hz l
    rw [Set.mem_singleton_iff.mp hz, zero_mul, zero_add]
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hxi, Finset.card_univ, Fintype.card_fin]
  intro a ha b hb hab haf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact hab.ne (congrArg x (hi (region_bridge (hr i) (hr j) (hx i) (hx j) hab.le haf)))

theorem fold_gap_active {K : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {d : ℕ} (u t : Fin d → ℝ) {x y : ℝ} (hxy : x < y)
    (hx : 0 < g x) (hy : 0 < g y) (hgap : ∀ k ∈ K, x < k → k < y → False) :
    foldAffineOn (foldOutput u t g) (Set.Icc x y) := by
  obtain ⟨a, b, hab⟩ := hg x y hxy.le hgap
  refine ⟨fun j => u j * a, fun j => u j * b + t j, ?_⟩
  intro z hz j
  have hpos : 0 < g z := by
    rcases hz.1.eq_or_lt with e | h₁
    · exact e ▸ hx
    rcases hz.2.eq_or_lt with e | h₂
    · exact e.symm ▸ hy
    exact fold_bound_between hg h₁ h₂ (fun w => 0 < w)
      (fun _ _ _ h _ h' _ => h'.trans_le h) hx hy
      (fun k hk h h' => False.elim (hgap k hk h h'))
  rw [foldOutput, max_eq_right hpos.le, hab z hz]
  ring

-- Positive representatives have distinct ranks among the first-layer knots.
theorem fold_active_count {K X : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {d : ℕ} {u t : Fin d → ℝ} (hs : foldSeparated (foldOutput u t g) X) :
    (X.filter (fun x => 0 < g x)).card ≤ K.card + 1 := by
  let rank := fun x : ℝ => (K.filter (· < x)).card
  have step : ∀ x ∈ X, ∀ y ∈ X, 0 < g x → 0 < g y → x < y → rank x < rank y := by
    intro x hx y hy gx gy hxy
    apply Finset.card_lt_card
    constructor
    · intro k hk
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨h, h'.trans hxy⟩
    intro hsub
    apply hs x hx y hy hxy
    apply fold_gap_active hg u t hxy gx gy
    intro k hk hxk hky
    exact hxk.asymm (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hk, hky⟩))).2
  rw [← Finset.card_range (K.card + 1)]
  apply Finset.card_le_card_of_injOn rank
  · intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  intro x hx y hy he
  obtain ⟨mx, gx⟩ := Finset.mem_filter.mp hx
  obtain ⟨my, gy⟩ := Finset.mem_filter.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact ((step x mx y my gx gy h).ne he).elim
  · exact h
  · exact ((step y my x mx gy gx h).ne he.symm).elim

-- A bridge with no positive point is constant after the last rectifier.
theorem fold_peak_between {K X : Finset ℝ} {g : ℝ → ℝ} (hg : foldPieces K g)
    {d : ℕ} {u t : Fin d → ℝ} (hs : foldSeparated (foldOutput u t g) X)
    {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (gx : g x ≤ 0) (gy : g y ≤ 0) (hxy : x < y) :
    ∃ k ∈ K, x < k ∧ k < y ∧ 0 < g k := by
  by_contra h
  apply hs x hx y hy hxy
  refine ⟨fun _ => 0, t, ?_⟩
  intro z hz j
  have hz' : g z ≤ 0 := by
    rcases hz.1.eq_or_lt with e | h₁
    · exact e ▸ gx
    rcases hz.2.eq_or_lt with e | h₂
    · exact e.symm ▸ gy
    exact le_of_not_gt (fun hp => h (peak_knot hg gx gy h₁ h₂ hp))
  simp [foldOutput, max_eq_left hz']

theorem scalar_region_bound {K : Finset ℝ} {g : ℝ → ℝ} (hk : K.card ≤ 6)
    (hg : foldPieces K g) {d r : ℕ} {u t : Fin d → ℝ} {S : Fin r → Set ℝ}
    (hi : Function.Injective S) (hr : ∀ i, foldRegion (foldOutput u t g) (S i)) : r ≤ 11 := by
  obtain ⟨X, hX, hs⟩ := fold_samples hi hr
  have ha := fold_active_count hg hs
  have hb : (X.filter (fun x => ¬ 0 < g x)).card ≤ 4 := by
    apply inactive_count (g := g) hk _ _ (dip_knot hg)
    · intro x hx
      exact le_of_not_gt (Finset.mem_filter.mp hx).2
    intro x hx y hy hxy
    obtain ⟨mx, gx⟩ := Finset.mem_filter.mp hx
    obtain ⟨my, gy⟩ := Finset.mem_filter.mp hy
    exact fold_peak_between hg hs mx my (le_of_not_gt gx) (le_of_not_gt gy) hxy
  have hcard := Finset.card_filter_add_card_filter_not (s := X) (fun x => 0 < g x)
  omega

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨d, _, F, hF, R, hi, hr⟩ := h 1 Nat.one_pos [6] 1 (by simp)
  obtain ⟨S, hs, hsr⟩ := vec_transfer hi hr
  obtain ⟨w, b, v, c, u, t, he⟩ := net_specialize (n := 6) hF
  rw [he] at hsr
  obtain ⟨K, hk, hg⟩ := pre_knots w b v c
  have hle := scalar_region_bound (g := foldPre w b v c) hk hg hs hsr
  rw [fold_bound_six] at hle
  exact (by decide : ¬ 12 ≤ 11) hle

end Audit.A11396
