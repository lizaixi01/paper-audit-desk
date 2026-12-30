import Audit.A3818
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11048

open Audit.A3818 Filter
open scoped Classical
variable {D m r t L : ℕ} [NeZero L]
private abbrev Site (D : ℕ) := Fin D → ℤ
private abbrev Tor (D L : ℕ) := Fin D → ZMod L
private def red (L : ℕ) (v : Site D) : Tor D L := fun a => (v a : ZMod L)

private def shiftR (i : Fin D → Fin r) : Site D := fun a => (i a).val

private theorem red_shift (L : ℕ) (u : Site D) (i : Fin D → Fin r) :
    red L (u + shiftR i) = red L u + (fun a => ((i a : ℕ) : ZMod L)) := by
  ext a
  simp [red,shiftR]

private def periodize (L : ℕ) (S : Finset (Site D))
    (P : HaahConfiguration D m ℤ) : HaahConfiguration D m (ZMod L) :=
  fun y b q => ∑ v ∈ S, if red L v = y then P v b q else 0

private theorem period_gen (L : ℕ) (g : HaahSeed D m r) (u : Site D) :
    ∀ᶠ S : Finset (Site D) in atTop, periodize L S (haahTranslatedSeed g u) =
      haahTranslatedSeed g (red L u) := by
  let face (i : Fin D → Fin r) := u + shiftR i
  filter_upwards [eventually_ge_atTop (Finset.univ.image face)] with S hS
  funext y b q
  change (∑ v ∈ S, if red L v = y then
      ∑ i, (if v = face i then g i b q else 0) else 0) = _
  have h (v : Site D) :
      (if red L v = y then ∑ i, (if v = face i then g i b q else 0) else 0) =
        ∑ i, (if red L v = y then (if v = face i then g i b q else 0) else 0) := by
    by_cases hv : red L v = y <;> simp [hv]
  simp_rw [h]
  rw [Finset.sum_comm]
  unfold haahTranslatedSeed
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (face i) (hS (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  · simp [face, red_shift, eq_comm]
  · intro w _ hw
    simp [hw]

private theorem period_span (G : Fin t → HaahSeed D m r) (P : HaahConfiguration D m ℤ)
    (hp : P ∈ haahStabilizer G) (L : ℕ) :
    ∀ᶠ S : Finset (Site D) in atTop, periodize L S P ∈ haahStabilizer G := by
  unfold haahStabilizer at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,u,rfl⟩ := hx
    filter_upwards [period_gen L (G g) u] with S hS
    rw [hS]
    exact Submodule.subset_span ⟨g,red L u,rfl⟩
  | zero =>
    exact Eventually.of_forall fun S => by
      have hz : periodize L S (0 : HaahConfiguration D m ℤ) = 0 := by
        funext y b q
        simp [periodize]
      rw [hz]
      exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with S hu hv
    have ha : periodize L S (x+y) = periodize L S x + periodize L S y := by
      funext z b q
      simp only [periodize,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split <;> simp
    rw [ha]
    exact Submodule.add_mem _ hu hv
  | smul a x _ hx =>
    filter_upwards [hx] with S hu
    have ha : periodize L S (a • x) = a • periodize L S x := by
      funext z b q
      simp only [periodize,Pi.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro w _
      split <;> simp
    rw [ha]
    exact Submodule.smul_mem _ _ hu

private def chart (h z : Tor D L) : Site D :=
  fun a => ((h a).val : ℤ) + ((z a - h a).val : ℤ)

private theorem red_chart (h z : Tor D L) : red L (chart h z) = z := by
  funext a
  simp [red,chart]

private def sectionOp (h : Tor D L) (O : HaahConfiguration D m (ZMod L)) :
    HaahConfiguration D m ℤ :=
  fun v => if chart h (red L v) = v then O (red L v) else 0

private theorem section_at (h y : Tor D L) (O : HaahConfiguration D m (ZMod L)) :
    sectionOp h O (chart h y) = O y := by
  simp [sectionOp,red_chart]

private theorem finite_section (h : Tor D L) (O : HaahConfiguration D m (ZMod L)) :
    haahFiniteSupport (sectionOp h O) := by
  apply (Set.finite_range (chart h)).subset
  intro v hv
  by_cases e : chart h (red L v) = v
  · exact ⟨_,e⟩
  · exact (hv (by simp [sectionOp,e])).elim

private theorem recover (h : Tor D L) (O : HaahConfiguration D m (ZMod L)) :
    ∀ᶠ S : Finset (Site D) in atTop, periodize L S (sectionOp h O) = O := by
  filter_upwards [eventually_ge_atTop (Finset.univ.image (chart h))] with S hS
  funext y b q
  unfold periodize
  rw [Finset.sum_eq_single_of_mem (chart h y) (hS (Finset.mem_image_of_mem _ (Finset.mem_univ y)))]
  · rw [red_chart,if_pos rfl,section_at]
  · intro v _ hv
    by_cases e : red L v = y
    · simp [sectionOp,e,Ne.symm hv]
    · simp [e]

private theorem chooseGap {r : ℕ} (O : HaahConfiguration D m (ZMod L))
    (hw : haahWeight O * (r-1) < L) :
    ∃ h : Tor D L, ∀ z, O z ≠ 0 → ∀ a, r-1 ≤ (z a - h a).val := by
  let supp := Finset.univ.filter fun z => O z ≠ 0
  let K := supp ×ˢ Finset.range (r-1)
  have hK : K.card < L := by simpa [K,supp,haahWeight] using hw
  have he (a : Fin D) : ∃ b : ZMod L, ∀ z, O z ≠ 0 → r-1 ≤ (z a - b).val := by
    let F := fun w : Tor D L × ℕ => w.1 a - (w.2 : ZMod L)
    have ht : (K.image F).card < (Finset.univ : Finset (ZMod L)).card := by
      rw [Finset.card_univ,ZMod.card]
      exact lt_of_le_of_lt Finset.card_image_le hK
    obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
    refine ⟨b, fun z hz => le_of_not_gt fun hc => hb ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(z,(z a - b).val), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,Finset.mem_range.mpr hc⟩,?_⟩
    simp [F]
  choose h hh using he
  exact ⟨h,fun z hz a => hh a z hz⟩

private theorem small_dvd {u v : ℤ} (h : (u : ZMod L) = (v : ZMod L))
    (h₁ : -(L:ℤ) < v-u) (h₂ : v-u < L) : v = u := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hp : 0 < (L:ℤ) := by exact_mod_cast NeZero.pos L
  rcases lt_trichotomy k 0 with hn|hz|hp'
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp.le
    rw [mul_neg_one] at this
    omega
  · rw [hz, mul_zero] at hk
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hp.le
    rw [mul_one] at this
    omega

private theorem sameBox {h : Tor D L} {O : HaahConfiguration D m (ZMod L)}
    (hg : ∀ z, O z ≠ 0 → ∀ a, r-1 ≤ (z a - h a).val)
    (u : Site D) (i : Fin D → Fin r) (hi : sectionOp h O (u + shiftR i) ≠ 0)
    (j : Fin D → Fin r) :
    sectionOp h O (u + shiftR j) = O (red L (u + shiftR j)) := by
  let p := u + shiftR i
  let q := u + shiftR j
  have hi' : chart h (red L p) = p ∧ O (red L p) ≠ 0 := by
    change sectionOp h O p ≠ 0 at hi
    unfold sectionOp at hi
    split at hi
    · exact ⟨by assumption,hi⟩
    · contradiction
  change sectionOp h O q = O (red L q)
  unfold sectionOp
  by_cases hq : O (red L q) = 0
  · simp [hq]
  apply if_pos
  funext a
  apply small_dvd (L := L)
  · exact (congrFun (red_chart h (red L q)) a).symm
  all_goals
    have h₁ := hg _ hi'.2 a
    have h₂ := hg _ hq a
    have h₃ := ZMod.val_lt (red L p a - h a)
    have h₄ := ZMod.val_lt (red L q a - h a)
    have h₅ : ((h a).val : ℤ) + ((red L p a - h a).val : ℤ) =
        u a + (i a).val := congrFun hi'.1 a
    have h₆ : q a = u a + (j a).val := rfl
    have hi₂ := (i a).isLt
    have hj₂ := (j a).isLt
    unfold chart
    omega

private theorem liftLogical {G : Fin t → HaahSeed D m r} {h : Tor D L}
    {O : HaahConfiguration D m (ZMod L)} (ho : haahIsLogical G O)
    (hg : ∀ z, O z ≠ 0 → ∀ a, r-1 ≤ (z a - h a).val) :
    haahIsLogical G (sectionOp h O) := by
  intro g u
  unfold haahSyndromeAt
  by_cases hit : ∃ i : Fin D → Fin r, sectionOp h O (u + shiftR i) ≠ 0
  · obtain ⟨i,hi⟩ := hit
    refine Eq.trans ?_ (ho g (red L u))
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (haahVectorPairing (G g j)) ((sameBox hg u i hi j).trans
      (congrArg O (red_shift L u j)))
  · have hit := not_exists.mp hit
    apply Finset.sum_eq_zero
    intro j _
    change haahVectorPairing (G g j) (sectionOp h O (u + shiftR j)) = 0
    rw [not_not.mp (hit j)]
    simp [haahVectorPairing]

theorem solution : Audit.A3818.claim_3 := by
  intro D m t r _ G _ ex
  obtain ⟨L,hL,O,ho,hn,hw⟩ := ex
  letI : NeZero L := hL
  obtain ⟨h,hg⟩ := chooseGap O hw
  refine ⟨sectionOp h O, finite_section h O, liftLogical ho hg,fun hs => hn ?_⟩
  obtain ⟨S,hS,he⟩ := ((period_span G _ hs L).and (recover h O)).exists
  exact he ▸ hS

end Sub.S11048
