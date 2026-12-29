import Mathlib
import Audit.A2924

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11037

open Audit.A2924 Finset Filter Topology
open scoped Classical
noncomputable def jsD {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X) (v : V) : ℝ :=
  (H.filter (fun e => v ∈ F e)).card

noncomputable def jsB {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X) (e : X) :=
  ∑ v ∈ F e, jsD F H v

def jsDrop {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X) (e : X) :=
  H.filter (fun w => Disjoint (F w) (F e))

def jsReg {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X) (N C : ℝ) : Prop :=
  (∀ e ∈ H, (F e).card = 3) ∧ (∀ v, jsD F H v ≤ N) ∧
  ∀ u v : V, u ≠ v → ((H.filter (fun e => u ∈ F e ∧ v ∈ F e)).card : ℝ) ≤ C

noncomputable def jsA {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X) (S : Finset V) :=
  ∑ v ∈ S, jsD F H v ^ 2

noncomputable def jsVar {X V : Type} [DecidableEq V] (F : X → Finset V) (H : Finset X)
    (S : Finset V) (D : ℝ) := ∑ v ∈ S, (jsD F H v - D)^2
theorem jsCCover {X V : Type} [DecidableEq X] {L : Finset X} (s : Finset V)
    (g : V → Finset X) {b : ℝ} (hs : s.card = 3)
    (hcover : ∀ e ∈ L, ∃ a ∈ s, e ∈ g a)
    (hg : ∀ a ∈ s, ((g a).card : ℝ) ≤ b) :
    (L.card : ℝ) ≤ 3*b := by
  have hsub : L ⊆ s.biUnion g := fun e he => Finset.mem_biUnion.mpr (hcover e he)
  calc
    _ ≤ ((∑ a ∈ s, (g a).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ a ∈ s, ((g a).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _a ∈ s, b := Finset.sum_le_sum hg
    _ = 3 * b := by rw [Finset.sum_const, hs, nsmul_eq_mul]; norm_num

theorem jsLoss {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V}
    {H : Finset X} {N C : ℝ} (hr : jsReg F H N C) (v : V) {e : X}
    (he : e ∈ H) (hv : v ∉ F e) :
    ((H.filter (fun w => v ∈ F w ∧ ¬ Disjoint (F w) (F e))).card : ℝ) ≤ 3*C := by
  apply jsCCover (F e) (fun a => H.filter fun w => v ∈ F w ∧ a ∈ F w) (hr.1 e he)
  · intro w hw
    obtain ⟨hw, hwv, hd⟩ := Finset.mem_filter.mp hw
    obtain ⟨a, haw, hae⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨a, hae, Finset.mem_filter.mpr ⟨hw, hwv, haw⟩⟩
  · exact fun a ha => hr.2.2 v a (fun h => hv (h ▸ ha))

theorem jsCUnion {X : Type} [DecidableEq X] (A B D : Finset X) (C : NNReal)
    (hab : ((A ∩ B).card : ℝ) ≤ C) (had : ((A ∩ D).card : ℝ) ≤ C)
    (hbd : ((B ∩ D).card : ℝ) ≤ C) :
    (A.card : ℝ) + B.card - 3*C ≤ (((A ∪ B) \ D).card : ℝ) := by
  have h : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  have k := Finset.card_sdiff_add_card_inter (A ∪ B) D
  have l : ((A ∪ B) ∩ D).card ≤ (A ∩ D).card + (B ∩ D).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  rify at h k l
  linarith

theorem jsLocal {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V}
    {H : Finset X} {N C : ℝ} (hr : jsReg F H N C) (hp : 0 ≤ C) (v : V) {w : X}
    (hw : w ∈ H) (hv : v ∈ F w) :
    jsB F H w - jsD F H v - 3*C ≤
      ((H.filter (fun e => v ∉ F e ∧ ¬ Disjoint (F w) (F e))).card : ℝ) ∧
    ((H.filter (fun e => v ∉ F e ∧ ¬ Disjoint (F w) (F e))).card : ℝ) ≤ 3*N := by
  let g := fun a : V => H.filter fun e => a ∈ F e
  constructor
  · have hcard : ((F w).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hr.1 w hw]
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
    have hnv : v ∉ ({a,b} : Finset V) := hs ▸ Finset.notMem_erase _ _
    obtain ⟨hva, hvb⟩ : v ≠ a ∧ v ≠ b := by simpa using hnv
    have hw' : F w = {v,a,b} := by rw [← hs, Finset.insert_erase hv]
    have hcap (u t : V) (hut : u ≠ t) : ((g u ∩ g t).card : ℝ) ≤ C := by
      simpa only [Finset.filter_and, g] using hr.2.2 u t hut
    have hsub : (g a ∪ g b) \ g v ⊆
        H.filter (fun e => v ∉ F e ∧ ¬ Disjoint (F w) (F e)) := by
      intro e he
      simp only [g, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        hw', Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at he ⊢
      tauto
    have hsum : jsB F H w = jsD F H v + ((g a).card : ℝ) + ((g b).card : ℝ) := by
      rw [jsB, hw', Finset.sum_insert hnv, Finset.sum_pair hab, ← add_assoc]
      rfl
    have hlow := jsCUnion (g a) (g b) (g v) ⟨C, hp⟩ (hcap a b hab)
      (hcap a v hva.symm) (hcap b v hvb.symm)
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
    rw [hsum, add_assoc, add_sub_cancel_left]
    exact hlow
  · apply jsCCover (F w) g (hr.1 w hw) _ (fun a _ => hr.2.1 a)
    intro e he
    obtain ⟨he, _, hd⟩ := Finset.mem_filter.mp he
    obtain ⟨a, haw, hae⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨a, haw, Finset.mem_filter.mpr ⟨he, hae⟩⟩

theorem jsScalar (N C t E A V D U : ℝ) (hn : 1 ≤ N) (hc : 1 ≤ C) (ht : 1 ≤ t)
    (htn : t ≤ N) (he : 0 ≤ E) (ha : 0 ≤ A) (hv : 0 ≤ V) (hd : D = t^2/N)
    (hu : U = (t-1)^2/N) (heq : V = A - 6*D*E + 3*t*D^2)
    (hvar : (E-t*D)^2 ≤ N*V) :
    E*A + N*V + 15*D^2*E - 10*D*A + 45*C*N*E - 6*U*(E^2-A) + 3*(t-1)*U^2*E ≤
      (E+16*N)*V + 100*C*N*E := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hD : 0 ≤ D := hd.symm ▸ div_nonneg (sq_nonneg _) hN.le
  have hud : U ≤ D := by
    rw [hu, hd]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hdu : D - U ≤ 2 * (t / N) := by
    rw [hd, hu]
    field_simp
    linarith
  have hpoly : 15*D^2 + 3*(t-1)*U^2 - 3*t*D^2 ≤ 30*N := by
    rw [hd, hu]
    field_simp
    linarith only [pow_le_pow_left₀ ht0 htn 3, sq_nonneg (t - 1/4)]
  -- Complete the square before applying the variance bound.
  have hs : 12*(t/N)*E^2 - 4*D*A = 12*(t/N)*(E-t*D)^2 - 4*D*V := by
    rw [heq, hd]
    ring
  have hsq : 12*(t/N)*(E-t*D)^2 ≤ 12*(N*V) := by
    have ht1 : t/N ≤ 1 := (div_le_one hN).mpr htn
    exact (mul_le_mul_of_nonneg_right (show 12*(t/N) ≤ 12 by linarith) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hvar (by norm_num))
  have hne : 0 ≤ N * E := mul_nonneg hN.le he
  linarith only [congrArg (E * ·) heq, mul_le_mul_of_nonneg_right hud ha,
    mul_le_mul_of_nonneg_right hdu (sq_nonneg E), mul_le_mul_of_nonneg_right hpoly he,
    hs, hsq, mul_nonneg hD hv, mul_nonneg hN.le hv, hne, mul_le_mul_of_nonneg_right hc hne]

theorem jsCtrlStep (N K Z k : ℝ) (hN : 0 < N) (hK : 1 ≤ K) (hZ : 0 ≤ Z) (hk : 0 ≤ k) :
    (1 + (K-1)/N) * (Z * (Real.exp (K*k/N) - 1)) + Z/N ≤
      Z * (Real.exp (K*(k+1)/N) - 1) := by
  have hw : 1 ≤ Real.exp (K*k/N) := Real.one_le_exp (by positivity)
  have hex : 1 + K/N ≤ Real.exp (K/N) := by rw [add_comm]; exact Real.add_one_le_exp _
  rw [show K*(k+1)/N = K*k/N + K/N by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hex (Real.exp_pos (K*k/N)).le) le_rfl) hZ)
  have hpos := mul_nonneg hZ
    (div_nonneg (add_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hK)) hN.le)
  simp only [div_eq_mul_inv] at hpos ⊢
  linarith only [hpos]

theorem jsControl (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℝ, 1 ≤ N → ∃ B : ℝ → ℝ, 0 ≤ B 0 ∧
      ∀ k E V : ℝ, 0 ≤ k → k ≤ N → ε*N ≤ N-k → 0 ≤ V → V ≤ B k →
        (E - (N-k) * ((N-k)^2/N))^2 ≤ N*V →
        0 < E ∧ (E+16*N)*V + 100*(δ*N)*N*E ≤ E * B (k+1) := by
  let c := ε^3 / 2
  have hc : 0 < c := by unfold c; positivity
  let K := 1 + 16/c
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  let δ := c^2 / (100 * Real.exp K)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro N hn
  have hN : 0 < N := zero_lt_one.trans_le hn
  let Z := 100*δ*N^3
  have hZ : 0 ≤ Z := by unfold Z; positivity
  let B := fun k : ℝ => Z * (Real.exp (K*k/N) - 1)
  refine ⟨B, by simp [B], ?_⟩
  intro k E V hk hkn ht hv hb hvar
  have hB : B k ≤ c^2*N^3 := by
    have harg : K*k/N ≤ K := (div_le_iff₀ hN).mpr (mul_le_mul_of_nonneg_left hkn (by positivity))
    calc
      _ ≤ Z * Real.exp K := mul_le_mul_of_nonneg_left
        ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr harg)) hZ
      _ = _ := by unfold Z δ; field_simp
  have herr : (E - (N-k) * ((N-k)^2/N))^2 ≤ (c*N^2)^2 := by
    refine hvar.trans ((mul_le_mul_of_nonneg_left (hb.trans hB) hN.le).trans ?_)
    exact le_of_eq (by ring)
  have hmain : 2*c*N^2 ≤ (N-k) * ((N-k)^2/N) := by
    have hp := pow_le_pow_left₀ (mul_pos he hN).le ht 3
    unfold c
    field_simp
    linarith only [hp]
  have hmin : 0 < c*N^2 := by positivity
  have hE : c*N^2 ≤ E := by
    have hlo := (abs_le.mp ((sq_le_sq.mp herr).trans_eq (abs_of_pos hmin))).1
    linarith only [hlo, hmain]
  have hEpos := hmin.trans_le hE
  have hcoef : E + 16*N ≤ E * (1 + (K-1)/N) := by
    have hfactor : 0 ≤ (K-1)/N := div_nonneg (sub_nonneg.mpr hK) hN.le
    rw [mul_add, mul_one]
    exact add_le_add_right (le_trans (le_of_eq (by unfold K; field_simp; ring))
      (mul_le_mul_of_nonneg_right hE hfactor)) _
  refine ⟨hEpos, ?_⟩
  calc
    _ ≤ E * (1 + (K-1)/N) * B k + 100*(δ*N)*N*E :=
        add_le_add_left (mul_le_mul hcoef hb hv (by positivity)) _
    _ = E * ((1 + (K-1)/N) * B k + Z/N) := by unfold Z; field_simp
    _ ≤ E * B (k+1) := mul_le_mul_of_nonneg_left (jsCtrlStep N K Z k hN hK hZ hk) hEpos.le

theorem jsSwap {X V : Type} [DecidableEq V] {F : X → Finset V}
    {H : Finset X} {S : Finset V} (hs : ∀ w ∈ H, F w ⊆ S) (f : V → X → ℝ) :
    (∑ v ∈ S, ∑ w ∈ H with v ∈ F w, f v w) = ∑ w ∈ H, ∑ v ∈ F w, f v w := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [← Finset.sum_filter, show S.filter (fun v => v ∈ F w) = F w from
    Finset.ext fun v => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs w hw h,h⟩⟩]

theorem jsRow {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} (hr : jsReg F H N C) (hc : 0 ≤ C) (v : V) :
    (∑ e ∈ H, if v ∈ F e then (0:ℝ) else jsD F (jsDrop F H e) v ^ 2) ≤
    H.card * jsD F H v ^ 2 +
      ∑ w ∈ H with v ∈ F w, (jsD F H v ^ 2 - 2*jsD F H v * jsB F H w + 15*C*N) := by
  let d := jsD F H v
  let R := H.filter fun w => v ∈ F w
  let L (e : X) := ((H.filter fun w => v ∈ F w ∧ ¬ Disjoint (F w) (F e)).card : ℝ)
  let A (e w : X) := if v ∉ F e ∧ ¬ Disjoint (F w) (F e) then (1:ℝ) else 0
  have hstep (e) (he : e ∈ H) :
      (if v ∈ F e then (0:ℝ) else jsD F (jsDrop F H e) v ^ 2) ≤
      d^2 + (if v ∈ F e then -d^2 else 0) + ∑ w ∈ R, (-2*d+3*C)*A e w := by
    by_cases h : v ∈ F e
    · simp [h,A]
    have hL := jsLoss hr v he h
    have hl : ∑ w ∈ R, A e w = L e := by
      simp only [R,A,h,not_false_eq_true,true_and, ← sum_filter,filter_filter,L, sum_const,nsmul_eq_mul,mul_one]
    have heq : jsD F (jsDrop F H e) v + L e = d := by
      have hh := card_filter_add_card_filter_not (s := R) (fun w => Disjoint (F w) (F e))
      simp only [R,filter_filter] at hh
      unfold d jsD jsDrop L
      rw [filter_filter]
      norm_cast
      simpa only [and_comm] using hh
    have haux : L e ≤ 3*C := hL
    have h0 : 0 ≤ L e := by unfold L; positivity
    rw [← mul_sum,hl,ite_eq_right h,ite_eq_right h]
    rw [show jsD F (jsDrop F H e) v = d - L e by linarith only [heq]]
    nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
    add_assoc, Finset.sum_comm (s := H) (t := R), ← sum_add_distrib]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro w hw
  have dh : 0 ≤ d := by unfold d jsD; positivity
  have dn : d ≤ N := hr.2.1 v
  obtain ⟨h1,h2⟩ := jsLocal hr hc v (mem_filter.mp hw).1 (mem_filter.mp hw).2
  rw [← mul_sum]
  have eq : ∑ e ∈ H, A e w =
      ((H.filter fun e => v ∉ F e ∧ ¬ Disjoint (F w) (F e)).card : ℝ) := by
    simp [A]
  rw [eq]
  dsimp only [d] at *
  nlinarith only [mul_le_mul_of_nonneg_left h1 dh, mul_le_mul_of_nonneg_left h2 hc,
    mul_le_mul_of_nonneg_left dn hc]
theorem jsOneDrop {X V : Type} [DecidableEq X] [DecidableEq V] (F : X → Finset V)
    (H : Finset X) (e : X) :
    (H.card : ℝ) - jsB F H e ≤ ((jsDrop F H e).card : ℝ) := by
  let g := fun v : V => H.filter (fun w => v ∈ F w)
  have hsub : H.filter (fun w => ¬ Disjoint (F w) (F e)) ⊆ (F e).biUnion g := by
    intro w hw
    obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, hvw, hve⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.mem_biUnion.mpr ⟨v, hve, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpart := Finset.card_filter_add_card_filter_not (s := H)
    (fun w => Disjoint (F w) (F e))
  rify at hle hpart
  change (H.card : ℝ) - (∑ v ∈ F e, ((g v).card : ℝ)) ≤
    ((H.filter (fun w => Disjoint (F w) (F e))).card : ℝ)
  linarith

theorem jsTotals {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) : (∑ v ∈ S, jsD F H v) = 3*H.card ∧
      (∑ w ∈ H, jsB F H w) = jsA F H S ∧
      (H.card:ℝ)^2 - jsA F H S ≤ ∑ e ∈ H, ((jsDrop F H e).card:ℝ) := by
  have hb : (∑ w ∈ H, jsB F H w) = jsA F H S := by
    unfold jsB jsA
    rw [← jsSwap hs (fun v _ => jsD F H v)]
    simp only [Finset.sum_const, nsmul_eq_mul, jsD, sq]
  refine ⟨?_, hb, ?_⟩
  · have hd := jsSwap hs (fun _ _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hd
    unfold jsD
    rw [hd]
    calc
      _ = ∑ _w ∈ H, (3 : ℝ) := by
          exact Finset.sum_congr rfl fun w hw => by rw [hr.1 w hw]; norm_num
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hle := Finset.sum_le_sum (s := H) (fun e _ => jsOneDrop F H e)
    rwa [Finset.sum_sub_distrib, hb, Finset.sum_const, nsmul_eq_mul, ← sq] at hle

theorem jsExpand {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) (t D : ℝ) (hts : (S.card : ℝ) = 3*t) :
    jsVar F H S D = jsA F H S - 6*D*H.card + 3*t*D^2 := by
  have hd := (jsTotals hr hs).1
  simp only [jsVar, jsA, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hd, hts]
  ring

theorem jsCauchy {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) (t D : ℝ) (htn : t ≤ N)
    (hts : (S.card : ℝ) = 3*t) :
    ((H.card:ℝ)-t*D)^2 ≤ N*jsVar F H S D := by
  have hd := (jsTotals hr hs).1
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun v => jsD F H v - D)
  simp only [one_mul, one_pow, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, hd, hts] at hc
  have hv : 0 ≤ jsVar F H S D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hle := mul_le_mul_of_nonneg_right htn hv
  have hpos := mul_nonneg ht hv
  unfold jsVar at hle hpos ⊢
  linarith


theorem jsTangent {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} (hr : jsReg F H N C)
    (D : ℝ) (w : X) (hw : w ∈ H) :
    (∑ v ∈ F w, (jsD F H v ^ 2 - 2*jsD F H v * jsB F H w + 15*C*N)) ≤
      (∑ v ∈ F w, (jsD F H v-D)^2) + 15*D^2 - 10*D*jsB F H w + 45*C*N := by
  have h1 : (∑ v ∈ F w, (jsD F H v - D)^2) = (∑ v ∈ F w, jsD F H v^2) -
      2*D*jsB F H w + 3*D^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← Finset.mul_sum,
      sum_const, nsmul_eq_mul,hr.1 w hw,jsB]
    push_cast
    ring
  rw [h1, sum_add_distrib,sum_sub_distrib,← sum_mul, ← Finset.mul_sum,sum_const,
    nsmul_eq_mul,hr.1 w hw]
  push_cast
  unfold jsB
  linarith only [sq_nonneg ((∑ v ∈ F w, jsD F H v) - 3*D)]

theorem jsCharge {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) (D : ℝ) :
    (∑ w ∈ H, ∑ v ∈ F w, (jsD F H v-D)^2) ≤ N * jsVar F H S D := by
  rw [← jsSwap hs (fun v _ => (jsD F H v-D)^2)]
  unfold jsVar
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hr.2.1 v) (sq_nonneg _)

theorem jsAggregate {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) (hc : 0 ≤ C) (D : ℝ) :
    (∑ e ∈ H, jsA F (jsDrop F H e) (S \ F e)) ≤
      H.card * jsA F H S + N * jsVar F H S D + 15*D^2*H.card -
        10*D*jsA F H S + 45*C*N*H.card := by
  have he (e : X) : jsA F (jsDrop F H e) (S \ F e) =
      ∑ v ∈ S, if v ∈ F e then (0:ℝ) else jsD F (jsDrop F H e) v ^ 2 := by
    rw [jsA, show S \ F e = S.filter (fun v => v ∉ F e) by ext; simp, sum_filter]
    simp
  simp only [he]
  rw [Finset.sum_comm]
  refine (sum_le_sum (s := S) (fun v _ => jsRow hr hc v)).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, jsSwap hs (fun v w =>
    jsD F H v ^ 2 - 2*jsD F H v * jsB F H w + 15*C*N)]
  refine (add_le_add le_rfl (sum_le_sum (fun w hw => jsTangent hr D w hw))).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,← Finset.mul_sum,
    (jsTotals hr hs).2.1,nsmul_eq_mul,nsmul_eq_mul]
  change H.card * jsA F H S + _ ≤ _
  linarith only [jsCharge hr hs D]
theorem jsSub {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} (hr : jsReg F H N C)
    {H' : Finset X} (hs : H' ⊆ H) : jsReg F H' N C := by
  exact ⟨fun i hi => hr.1 i (hs hi),
    fun v => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (hr.2.1 v),
    fun u v h => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (hr.2.2 u v h)⟩

theorem jsStep {X V : Type} [DecidableEq X] [DecidableEq V] {F : X → Finset V} {H : Finset X} {N C : ℝ} {S : Finset V} (hr : jsReg F H N C)
    (hs : ∀ e ∈ H, F e ⊆ S) (hn : 1 ≤ N) (hc : 1 ≤ C)
    (t : ℝ) (ht : 1 ≤ t) (htn : t ≤ N) (hts : (S.card : ℝ) = 3*t)
    (b : ℝ) (hb : 0 < (H.card:ℝ) ∧
      (H.card + 16*N)*jsVar F H S (t^2/N) + 100*C*N*H.card ≤ H.card*b) :
    ∃ e ∈ H, jsVar F (jsDrop F H e) (S \ F e) ((t-1)^2/N) ≤ b := by
  let D := t^2/N
  let U := (t-1)^2/N
  have hU : 0 ≤ U := div_nonneg (sq_nonneg _) (by linarith)
  have hV : 0 ≤ jsVar F H S D := sum_nonneg (fun _ _ => sq_nonneg _)
  have hA : 0 ≤ jsA F H S := sum_nonneg (fun _ _ => sq_nonneg _)
  have he (e) (he : e ∈ H) : jsVar F (jsDrop F H e) (S \ F e) U =
      jsA F (jsDrop F H e) (S \ F e) - 6*U*(jsDrop F H e).card + 3*(t-1)*U^2 := by
    have hs' : ∀ i ∈ jsDrop F H e, F i ⊆ S \ F e := by
      intro i hi v hv
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨hs i hi hv,disjoint_left.mp hi' hv⟩
    apply jsExpand (jsSub hr (show jsDrop F H e ⊆ H from filter_subset _ _)) hs'
    rw [card_sdiff_of_subset (hs e he),Nat.cast_sub (card_le_card (hs e he)),hr.1 e he,hts]
    push_cast
    ring
  have htot := jsScalar N C t H.card (jsA F H S) (jsVar F H S D) D U hn hc ht htn
    hb.1.le hA hV rfl rfl (jsExpand hr hs t D hts) (jsCauchy hr hs t D htn hts)
  have hsum : (∑ e ∈ H, jsVar F (jsDrop F H e) (S \ F e) U) ≤ H.card*b := by
    rw [sum_congr rfl he, sum_add_distrib,sum_sub_distrib,← mul_sum, sum_const,nsmul_eq_mul]
    refine le_trans ?_ (htot.trans hb.2)
    have h1 := jsAggregate hr hs (by linarith) D
    have h2 := mul_le_mul_of_nonneg_left (jsTotals hr hs).2.2 (show 0 ≤ 6*U by positivity)
    linarith only [h1,h2]
  by_contra! h
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hb.1)
  have hg := sum_lt_sum_of_nonempty hne h
  rw [sum_const,nsmul_eq_mul] at hg
  exact (not_lt_of_ge hsum) hg
theorem jsMInsert {X V : Type} [DecidableEq X] [DecidableEq V]
    {F : X → Finset V} {H T : Finset X} {e : X} (he : e ∈ H) (h3 : (F e).card = 3)
    (ht : T ⊆ jsDrop F H e)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i) (F j)) :
    insert e T ⊆ H ∧
    (∀ i ∈ insert e T, ∀ j ∈ insert e T, i ≠ j → Disjoint (F i) (F j)) ∧
    (insert e T).card = T.card + 1 := by
  have hdis (i : X) (hi : i ∈ T) := (Finset.mem_filter.mp (ht hi)).2
  have hne : e ∉ T := by
    intro h
    have hempty : F e = ∅ := disjoint_self.mp (hdis e h)
    simp [hempty] at h3
  refine ⟨Finset.insert_subset he (ht.trans (Finset.filter_subset _ _)), ?_,
    Finset.card_insert_of_notMem hne⟩
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with rfl | hiT <;>
    rcases Finset.mem_insert.mp hj with rfl | hjT
  · exact False.elim (hij rfl)
  · exact (hdis j hjT).symm
  · exact hdis i hiT
  · exact hd i hiT j hjT hij

theorem jsMatch (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {X V : Type} [DecidableEq X] [DecidableEq V] (F : X → Finset V) (H : Finset X) (S : Finset V),
      S.card = 3*n → (∀ e ∈ H, F e ⊆ S) → jsReg F H n (δ*n) →
      (∀ v ∈ S, jsD F H v = n) →
      ∃ T ⊆ H, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i) (F j)) ∧
        (1-ε)*n ≤ (T.card : ℝ) := by
  obtain ⟨δ, hd, hbound⟩ := jsControl ε he
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / δ)
  refine ⟨δ, hd, max 1 K, ?_⟩
  intro n hn X V _ _ F H S hcard hs hr hdeg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 K).trans hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hc : 1 ≤ δ * n := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hK.trans (Nat.cast_le.mpr ((le_max_right 1 K).trans hn)))
  obtain ⟨B, hB0, hB⟩ := hbound n hn1
  suffices aux : ∀ t : ℕ, t ≤ n → ∀ G : Finset X, ∀ U : Finset V,
      U.card = 3*t → (∀ e ∈ G, F e ⊆ U) → jsReg F G n (δ*n) →
      jsVar F G U ((t:ℝ)^2/n) ≤ B ((n:ℝ) - t) →
      ∃ T ⊆ G, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i) (F j)) ∧
        (t:ℝ) - ε*n ≤ (T.card : ℝ) by
    have hD : (n:ℝ)^2/n = n := by field_simp
    have hv : jsVar F H S ((n:ℝ)^2/n) ≤ B ((n:ℝ) - n) := by
      rw [hD, sub_self]
      have hv0 : jsVar F H S n = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hdeg v hv, sub_self]
        norm_num
      rwa [hv0]
    rw [sub_mul, one_mul]
    exact aux n le_rfl H S hcard hs hr hv
  intro t
  induction t with
  | zero =>
    intro _ G U _ _ _ _
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simpa using mul_nonneg he.le hn0.le
  | succ t ih =>
    intro htn G U hU hF hreg hvar
    by_cases stop : (t.succ : ℝ) ≤ ε*n
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      simpa using sub_nonpos.mpr stop
    have hle : (t.succ : ℝ) ≤ n := Nat.cast_le.mpr htn
    have ht1 : (1 : ℝ) ≤ t.succ := by exact_mod_cast Nat.succ_pos t
    have hsize : (U.card : ℝ) = 3*(t.succ : ℝ) := by exact_mod_cast hU
    have hsq := jsCauchy hreg hF t.succ ((t.succ:ℝ)^2/n) hle hsize
    have hv0 : 0 ≤ jsVar F G U ((t.succ:ℝ)^2/n) :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hb := hB ((n:ℝ) - t.succ) G.card _ (sub_nonneg.mpr hle)
      (sub_le_self _ (Nat.cast_nonneg _)) (by rw [sub_sub_cancel]; exact (lt_of_not_ge stop).le)
      hv0 hvar (by rw [sub_sub_cancel]; exact hsq)
    obtain ⟨e, heG, hnext⟩ := jsStep hreg hF hn1 hc t.succ ht1 hle hsize _ hb
    have he3 := hreg.1 e heG
    have hU' : (U \ F e).card = 3*t := by
      rw [Finset.card_sdiff_of_subset (hF e heG), he3, hU]
      omega
    have hF' (i : X) (hi : i ∈ jsDrop F G e) : F i ⊆ U \ F e := by
      obtain ⟨hiG, hiD⟩ := Finset.mem_filter.mp hi
      exact Finset.subset_sdiff.mpr ⟨hF i hiG, hiD⟩
    have hreg' : jsReg F (jsDrop F G e) n (δ*n) := jsSub hreg (Finset.filter_subset _ _)
    rw [Nat.cast_succ, add_sub_cancel_right, sub_add_eq_sub_sub, sub_add_cancel] at hnext
    obtain ⟨T, ht, hdis, hlarge⟩ :=
      ih (Nat.le_of_succ_le htn) (jsDrop F G e) (U \ F e) hU' hF' hreg' hnext
    obtain ⟨hsub, hpair, hsizeT⟩ := jsMInsert heG he3 ht hdis
    refine ⟨insert e T, hsub, hpair, ?_⟩
    rw [hsizeT, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    linarith

abbrev jsApV (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def jsApF {n : ℕ} (f : Fin n × Fin n → Fin n) (e : Fin n × Fin n) : Finset (jsApV n) :=
  {.inl e.1, .inr (.inl e.2), .inr (.inr (f e))}

theorem jsApRow {n : ℕ} (x : Fin n) (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun e : Fin n × Fin n => x = e.1 ∧ P e)).card =
    (Finset.univ.filter (fun j => P (x,j))).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [true_and, Finset.card_filter]
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem jsApCol {n : ℕ} (x : Fin n) (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun e : Fin n × Fin n => x = e.2 ∧ P e)).card =
    (Finset.univ.filter (fun j => P (j,x))).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_eq_single x]
  · simp only [true_and, Finset.card_filter]
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem jsApDegree {n : ℕ} (f : Fin n × Fin n → Fin n)
    (hf : ∀ a, (Finset.univ.filter (fun x => f x = a)).card = n) (v : jsApV n) :
    jsD (jsApF f) Finset.univ v = n := by
  rcases v with x | y | z
  · simpa [jsD, jsApF] using congrArg (Nat.cast (R := ℝ)) (jsApRow x (fun _ => True))
  · simpa [jsD, jsApF] using congrArg (Nat.cast (R := ℝ)) (jsApCol y (fun _ => True))
  · simpa [jsD, jsApF, eq_comm] using congrArg (Nat.cast (R := ℝ)) (hf z)

theorem jsApReg {n : ℕ} (f : Fin n × Fin n → Fin n) (δ : ℝ)
    (hδ : 1 ≤ δ * n) (hf : ∀ a, (Finset.univ.filter (fun x => f x = a)).card = n)
    (hl : stAsymLine f δ) : jsReg (jsApF f) Finset.univ n (δ*n) := by
  refine ⟨fun e _ => ?_, fun v => (jsApDegree f hf v).le, ?_⟩
  · simp [jsApF]
  have same (g : Fin n × Fin n → Fin n) (x y : Fin n) (hne : x ≠ y) :
      ((Finset.univ.filter (fun e => x = g e ∧ y = g e)).card : ℝ) ≤ δ * n := by
    rw [Finset.filter_eq_empty_iff.mpr (fun _ _ h => hne (h.1.trans h.2.symm))]
    simpa using (zero_le_one.trans hδ)
  have rc (x y : Fin n) :
      ((Finset.univ.filter (fun e : Fin n × Fin n => x = e.1 ∧ y = e.2)).card : ℝ) ≤ δ*n := by
    rw [jsApRow x (fun e => y = e.2), Finset.card_filter, Finset.sum_ite_eq]
    simpa using hδ
  have rf (x y : Fin n) :
      ((Finset.univ.filter (fun e => x = e.1 ∧ y = f e)).card : ℝ) ≤ δ*n := by
    rw [jsApRow x (fun e => y = f e)]
    simpa [eq_comm] using (hl x y).1
  have cf (x y : Fin n) :
      ((Finset.univ.filter (fun e => x = e.2 ∧ y = f e)).card : ℝ) ≤ δ*n := by
    rw [jsApCol x (fun e => y = f e)]
    simpa [eq_comm] using (hl x y).2
  intro u v huv
  rcases u with x | x | x <;> rcases v with y | y | y <;> simp [jsApF] at huv ⊢
  · exact same Prod.fst x y huv
  · exact rc x y
  · exact rf x y
  · simpa [and_comm] using rc y x
  · exact same Prod.snd x y huv
  · exact cf x y
  · simpa [and_comm] using rf y x
  · simpa [and_comm] using cf y x
  · exact same f x y huv

-- [NOTE] L179-L180: a uniform delta and cutoff for each epsilon express the little-o hypothesis. Size means at least the displayed real threshold, including the case of a nonintegral threshold.
-- The proof is direct for regular triples on 3n vertices of degree n. It does not assume the general cited result.
theorem prove_claim_11 : claim_11 := by
  intro ε he
  obtain ⟨δ, hd, N, hmatch⟩ := jsMatch ε he
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / δ)
  refine ⟨δ, hd, max N K, ?_⟩
  intro n hn f hf hl
  have hnN := (le_max_left N K).trans hn
  have hnK := (le_max_right N K).trans hn
  have hδ : 1 ≤ δ * n := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hK.trans (Nat.cast_le.mpr hnK))
  have hcard : (Finset.univ : Finset (jsApV n)).card = 3 * n := by
    simp [jsApV]
    omega
  obtain ⟨T, _, hT, hsize⟩ := hmatch n hnN (jsApF f) Finset.univ Finset.univ hcard
    (fun _ _ => Finset.subset_univ _) (jsApReg f δ hδ hf hl)
    (fun v _ => jsApDegree f hf v)
  refine ⟨T, ?_, ?_, ?_, hsize⟩
  · intro i hi j hj hij
    by_contra hne
    exact Finset.disjoint_left.mp (hT i hi j hj hne)
 
      (show Sum.inl i.1 ∈ jsApF f i by simp [jsApF]) (by simp [jsApF, hij])
  · intro i hi j hj hij
    by_contra hne
    exact Finset.disjoint_left.mp (hT i hi j hj hne)
 
      (show Sum.inr (Sum.inl i.2) ∈ jsApF f i by simp [jsApF]) (by simp [jsApF, hij])
  · intro i hi j hj hij
    by_contra hne
    exact Finset.disjoint_left.mp (hT i hi j hj hne)
 
      (show Sum.inr (Sum.inr (f i)) ∈ jsApF f i by simp [jsApF]) (by simp [jsApF, hij])

end Sub.S11037
