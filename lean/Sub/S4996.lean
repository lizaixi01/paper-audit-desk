import Audit.A3957

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4996

open Audit.A3957

lemma mot_dist (g : Mot) (x y : ℂ) : dist (g.1 x) (g.1 y) = dist x y := by
  obtain ⟨a, b, ha, hg⟩ := g.2
  simp only [dist_eq_norm, hg]
  rw [show a * x + b - (a * y + b) = a * (x - y) by ring, norm_mul, ha, one_mul]

lemma motionOf_mot (g : Mot) (p1 p2 : ℂ) (hne : p1 ≠ p2) :
    motionOf p1 p2 (g.1 p1) (g.1 p2) = g := by
  obtain ⟨a, b, ha, hg⟩ := g.2
  have hdist : ‖p2 - p1‖ = ‖g.1 p2 - g.1 p1‖ := by
    simp only [dist_eq_norm, hg]
    rw [show a * p2 + b - (a * p1 + b) = a * (p2 - p1) by ring, norm_mul, ha, one_mul]
  have hcond : p2 ≠ p1 ∧ ‖p2 - p1‖ = ‖g.1 p2 - g.1 p1‖ :=
    ⟨hne.symm, hdist⟩
  rw [motionOf, dif_pos hcond]
  apply Subtype.ext
  funext z
  have hratio : (g.1 p2 - g.1 p1) / (p2 - p1) = a := by
    rw [hg p2, hg p1]
    field_simp [sub_ne_zero.mpr hne]
    ring
  change (g.1 p2 - g.1 p1) / (p2 - p1) * z +
    (g.1 p1 - (g.1 p2 - g.1 p1) / (p2 - p1) * p1) = g.1 z
  rw [hratio, hg p1, hg z]
  ring

lemma motionOf_apply_of_eq {p1 p2 p3 p4 : ℂ} {g : Mot}
    (hne : p1 ≠ p2) (hd : ‖p2 - p1‖ = ‖p4 - p3‖)
    (h : motionOf p1 p2 p3 p4 = g) : g.1 p1 = p3 ∧ g.1 p2 = p4 := by
  have hcond : p2 ≠ p1 ∧ ‖p2 - p1‖ = ‖p4 - p3‖ := ⟨hne.symm, hd⟩
  rw [motionOf, dif_pos hcond] at h
  constructor
  · have he := congrArg (fun m : Mot => m.1 p1) h
    change ((p4 - p3) / (p2 - p1)) * p1 +
      (p3 - ((p4 - p3) / (p2 - p1)) * p1) = g.1 p1 at he
    rw [show ((p4 - p3) / (p2 - p1)) * p1 +
      (p3 - ((p4 - p3) / (p2 - p1)) * p1) = p3 by ring] at he
    exact he.symm
  · have he := congrArg (fun m : Mot => m.1 p2) h
    change ((p4 - p3) / (p2 - p1)) * p2 +
      (p3 - ((p4 - p3) / (p2 - p1)) * p1) = g.1 p2 at he
    have hcalc : ((p4 - p3) / (p2 - p1)) * p2 +
        (p3 - ((p4 - p3) / (p2 - p1)) * p1) = p4 := by
      field_simp [sub_ne_zero.mpr hne]
      ring
    rw [hcalc] at he
    exact he.symm

theorem prove_claim_5 : Audit.A3957.claim_5 := by
  intro P g
  classical
  let S := P.filter (fun y => g.1 y ∈ P)
  let T := (qsetC P).filter
    (fun q : (ℂ × ℂ) × (ℂ × ℂ) => motionOf q.1.1 q.1.2 q.2.1 q.2.2 = g)
  have hcard : T.card = S.offDiag.card := by
    apply Finset.card_bij (fun q _ => (q.1.1, q.1.2))
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hqC := hq.1
      erw [Finset.mem_filter] at hqC
      have hprod := Finset.mem_product.mp hqC.1
      have hP := Finset.mem_product.mp hprod.1
      have hQ := Finset.mem_product.mp hprod.2
      have hne : q.1.1 ≠ q.1.2 := dist_ne_zero.mp hqC.2.2
      have hd : ‖q.1.2 - q.1.1‖ = ‖q.2.2 - q.2.1‖ := by
        simpa [dist_eq_norm, norm_sub_rev] using hqC.2.1
      have hmap := motionOf_apply_of_eq hne hd hq.2
      rw [Finset.mem_offDiag]
      have hp1 : q.1.1 ∈ S := Finset.mem_filter.mpr ⟨hP.1, by rw [hmap.1]; exact hQ.1⟩
      have hp2 : q.1.2 ∈ S := Finset.mem_filter.mpr ⟨hP.2, by rw [hmap.2]; exact hQ.2⟩
      exact ⟨hp1, hp2, hne⟩
    · intro q hq r hr heq
      have hq' := Finset.mem_filter.mp hq
      have hr' := Finset.mem_filter.mp hr
      have hqC := Finset.mem_filter.mp hq'.1
      have hrC := Finset.mem_filter.mp hr'.1
      have hqne : q.1.1 ≠ q.1.2 := dist_ne_zero.mp hqC.2.2
      have hrne : r.1.1 ≠ r.1.2 := dist_ne_zero.mp hrC.2.2
      have hqd : ‖q.1.2 - q.1.1‖ = ‖q.2.2 - q.2.1‖ := by
        simpa [dist_eq_norm, norm_sub_rev] using hqC.2.1
      have hrd : ‖r.1.2 - r.1.1‖ = ‖r.2.2 - r.2.1‖ := by
        simpa [dist_eq_norm, norm_sub_rev] using hrC.2.1
      have hmapq := motionOf_apply_of_eq hqne hqd hq'.2
      have hmapr := motionOf_apply_of_eq hrne hrd hr'.2
      have h12 : q.1.1 = r.1.1 ∧ q.1.2 = r.1.2 :=
        ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have h34 : q.2.1 = r.2.1 := by rw [← hmapq.1, ← hmapr.1, h12.1]
      have h34' : q.2.2 = r.2.2 := by rw [← hmapq.2, ← hmapr.2, h12.2]
      exact Prod.ext (Prod.ext h12.1 h12.2) (Prod.ext h34 h34')
    · intro pq hpq
      rw [Finset.mem_offDiag] at hpq
      have hp1S := hpq.1
      have hp2S := hpq.2.1
      have hne := hpq.2.2
      have hp1 := (Finset.mem_filter.mp hp1S).1
      have hg1 := (Finset.mem_filter.mp hp1S).2
      have hp2 := (Finset.mem_filter.mp hp2S).1
      have hg2 := (Finset.mem_filter.mp hp2S).2
      let q : (ℂ × ℂ) × (ℂ × ℂ) := ((pq.1, pq.2), (g.1 pq.1, g.1 pq.2))
      refine ⟨q, ?_, rfl⟩
      rw [Finset.mem_filter]
      constructor
      · erw [Finset.mem_filter]
        constructor
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩,
             Finset.mem_product.mpr ⟨hg1, hg2⟩⟩
        · exact ⟨(mot_dist g pq.1 pq.2).symm, dist_ne_zero.mpr hne⟩
      · exact motionOf_mot g pq.1 pq.2 hne
  change T.card = 2 * Nat.choose S.card 2
  rw [hcard, Finset.offDiag_card, Nat.choose_two_right]
  calc
    S.card * S.card - S.card = S.card * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib]
      simp
    _ = 2 * (S.card * (S.card - 1) / 2) :=
      (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self S.card)).symm

end Sub.S4996
