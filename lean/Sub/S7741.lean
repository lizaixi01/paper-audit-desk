import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7741

open Audit.A3749

open Finset

def collisionSum {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S, if f q = f p then 1 else 0

theorem collisionsLower {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) : S.card^2 ≤ T.card * collisionSum S f := by
  let R (y : β) := S.filter fun x => f x = y
  have hc : S.card = ∑ y ∈ T, (R y).card := card_eq_sum_card_fiberwise (f := f) (fun _ => hf _)
  have he : collisionSum S f = ∑ y ∈ T, (R y).card ^ 2 := by
    unfold collisionSum
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _p ∈ R y, (R y).card := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_const, smul_eq_mul, sq]
  rw [hc, he]
  exact sq_sum_le_card_mul_sum_sq

def sumProjection {F : Type} [Field F] (x : F) (p : F × F) := p.1 + x*p.2

theorem chargePair {F : Type} [Field F] [DecidableEq F] (U : Finset F) (p q : F × F) :
    (∑ x ∈ U, if sumProjection x q = sumProjection x p then 1 else 0) ≤
      (if q = p then U.card else 0) + 1 := by
  by_cases he : q = p
  · simp [he]
  rw [ite_eq_right he, zero_add, sum_boole, Nat.cast_id]
  apply card_le_one_iff.mpr
  intro x y hx hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  unfold sumProjection at h1 h2
  have hne : q.2 - p.2 ≠ 0 := by
    intro h
    have hq := sub_eq_zero.mp h
    rw [hq] at h1
    exact he (Prod.ext (add_right_cancel h1) hq)
  apply mul_right_cancel₀ hne
  linear_combination h1 - h2

theorem collisionsUpper {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) :
    (∑ x ∈ U, collisionSum S (sumProjection x)) ≤ S.card * (U.card + S.card) := by
  unfold collisionSum
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ S, (U.card + S.card) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      apply (sum_le_sum (fun q _ => chargePair U p q)).trans
      simp [sum_add_distrib, hp]
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem projectBound {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) (T : F → Finset F) (hu : U.Nonempty) (hs : S.Nonempty)
    (ht : ∀ x : F, ∀ p ∈ S, sumProjection x p ∈ T x) :
    ∃ x ∈ U, U.card * S.card ≤ (T x).card * (U.card + S.card) := by
  have hsum : (∑ x ∈ U, U.card * collisionSum S (sumProjection x)) ≤
      ∑ _x ∈ U, S.card * (U.card + S.card) := by
    rw [← mul_sum, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (collisionsUpper U S)
  obtain ⟨x,hx,he⟩ := exists_le_of_sum_le hu hsum
  refine ⟨x,hx, Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hs)⟩
  calc
    S.card * (U.card * S.card) = U.card * S.card ^ 2 := by ring
    _ ≤ U.card * ((T x).card * collisionSum S (sumProjection x)) :=
      Nat.mul_le_mul_left _ (collisionsLower _ _ _ (ht x))
    _ = (T x).card * (U.card * collisionSum S (sumProjection x)) := by ring
    _ ≤ (T x).card * (S.card * (U.card + S.card)) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

theorem projectReal {m n q t : ℝ} (hm : 0 < m) (hn : 0 < n) (hq : q ≤ 2*m)
    (h : m*n ≤ t*(m+n)) : min (n/2) (q/10) ≤ t := by
  by_contra! hbad
  have ht : t < m/2 := by linarith [lt_min_iff.mp hbad |>.2]
  have htm : t*m < n/2*m := mul_lt_mul_of_pos_right (lt_min_iff.mp hbad).1 hm
  have htn : t*n < m/2*n := mul_lt_mul_of_pos_right ht hn
  linarith

theorem prove_claim_4 : Audit.A3749.claim_4 := by
  intro F _ _ _ A B ha hb
  let U := (univ : Finset F).erase 0
  have hu : U.Nonempty := ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  have hs : (A ×ˢ B).Nonempty := ha.product hb
  let T (x : F) := auditAdd A (auditDilate B x)
  have ht (x : F) (p : F × F) (hp : p ∈ A ×ˢ B) : sumProjection x p ∈ T x := by
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(p.1,x*p.2),mem_product.mpr
      ⟨h1,mem_image.mpr ⟨p.2,h2,rfl⟩⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := projectBound U (A ×ˢ B) T hu hs ht
  refine ⟨x,(mem_erase.mp hx).1,?_⟩
  have hq : Fintype.card F ≤ 2*U.card := by
    rw [show U.card = Fintype.card F - 1 by
      unfold U
      rw [card_erase_of_mem (mem_univ _), card_univ]]
    have h := Fintype.one_lt_card (α := F)
    omega
  have hp := projectReal (m := U.card) (n := (A ×ˢ B).card)
    (q := Fintype.card F) (t := (T x).card)
    (by exact_mod_cast card_pos.mpr hu) (by exact_mod_cast card_pos.mpr hs)
    (by exact_mod_cast hq) (by exact_mod_cast he)
  rw [card_product, Nat.cast_mul] at hp
  exact hp

open Finset

def coordPair {F : Type} (p : F × F) : Fin 2 → F := ![p.1, p.2]

theorem coordPairInj {F : Type} : Function.Injective (coordPair (F := F)) := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

noncomputable def graphLine {F : Type} [Field F] (b d : F) :
    AffineSubspace F (Fin 2 → F) :=
  AffineSubspace.mk' ![0, d] (Submodule.span F {![1, b]})

theorem graphDim {F : Type} [Field F] (b d : F) :
    Module.finrank F (graphLine b d).direction = 1 := by
  rw [graphLine, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  exact one_ne_zero (congrFun h 0)

theorem graphMem {F : Type} [Field F] (b d x y : F) :
    coordPair (x, y) ∈ graphLine b d ↔ y = x*b + d := by
  rw [graphLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hx : r = x := by simpa [coordPair] using congrFun hr 0
    have hy : r * b = y - d := by simpa [coordPair] using congrFun hr 1
    rw [← hx, hy, sub_add_cancel]
  · intro h
    refine ⟨x, ?_⟩
    funext i
    fin_cases i <;> simp [coordPair, h]

theorem graphEq {F : Type} [Field F] {b d b' d' : F}
    (he : graphLine b d = graphLine b' d') : b = b' ∧ d = d' := by
  have h (x : F) : x*b + d = x*b' + d' := by
    rw [← graphMem, ← he, graphMem]
  have h0 : d = d' := by simpa using h 0
  exact ⟨by simpa [h0] using h 1, h0⟩

-- All parameters with b = 0 would give the same line y = 0 in the usual
-- construction. Instead use distinct horizontal lines with heights in A*A.
noncomputable def intercept {F : Type} [Field F] [DecidableEq F] (r a b : F) : F :=
  if b = 0 then a*r else -(a*b)

theorem lineParamInj {F : Type} [Field F] [DecidableEq F] {r : F} (hr : r ≠ 0) :
    Function.Injective (fun p : F × F => graphLine p.2 (intercept r p.1 p.2)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ he
  obtain ⟨hb, hd⟩ := graphEq he
  change b = b' at hb
  subst b'
  change intercept r a b = intercept r a' b at hd
  have ha : a = a' := by
    by_cases h : b = 0
    · exact mul_right_cancel₀ hr (by simpa [intercept, h] using hd)
    · exact mul_right_cancel₀ h (by simpa [intercept, h] using hd)
  rw [ha]

theorem prove_claim_14 : Audit.A3749.claim_14 := by
  intro F _ _ _ A
  classical
  have hscale : ∃ r : F, r ≠ 0 ∧ ∀ a ∈ A, a*r ∈ auditMul A A := by
    by_cases h : ∃ r ∈ A, r ≠ 0
    · obtain ⟨r, hr, hr0⟩ := h
      exact ⟨r, hr0, fun a ha => mem_image.mpr ⟨(a,r), mem_product.mpr ⟨ha,hr⟩, rfl⟩⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      intro a ha
      have haz : a = 0 := by_contra fun hn => h ⟨a,ha,hn⟩
      exact mem_image.mpr ⟨(a,a), mem_product.mpr ⟨ha,ha⟩, by simp [haz]⟩
  obtain ⟨r, hr, hrA⟩ := hscale
  let P := (auditAdd A A ×ˢ auditMul A A).image coordPair
  let line (p : F × F) := graphLine p.2 (intercept r p.1 p.2)
  let L := (A ×ˢ A).image line
  have hi : Function.Injective line := lineParamInj hr
  refine ⟨P, L, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨p, _, rfl⟩ := mem_image.mp hl
    exact graphDim _ _
  · unfold P
    rw [card_image_of_injective _ coordPairInj, card_product]
  · unfold L
    rw [card_image_of_injective _ hi, card_product, sq]
  · let point (p : F × F) (c : F) :=
      coordPair (p.1+c, (p.1+c)*p.2 + intercept r p.1 p.2)
    let f (u : (F × F) × F) := (point u.1 u.2, line u.1)
    have inj : Function.Injective f := by
      rintro ⟨p,c⟩ ⟨q,d⟩ he
      have hp : p = q := hi (congrArg Prod.snd he)
      subst q
      have hc : p.1+c = p.1+d := congrFun (congrArg Prod.fst he) 0
      rw [add_left_cancel hc]
    rw [show A.card^3 = ((A ×ˢ A) ×ˢ A).card by rw [card_product, card_product]; ring]
    unfold auditIncidences
    refine card_le_card_of_injOn f ?_ (inj.injOn)
    rintro ⟨⟨a,b⟩,c⟩ hu
    obtain ⟨hab,hc⟩ := mem_product.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hadd : a+c ∈ auditAdd A A :=
      mem_image.mpr ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, rfl⟩
    have hmul : (a+c)*b + intercept r a b ∈ auditMul A A := by
      by_cases h : b = 0
      · simpa [intercept,h] using hrA a ha
      · rw [intercept, ite_eq_right h, add_mul, add_comm (a*b), add_assoc, add_neg_cancel, add_zero]
        exact mem_image.mpr ⟨(c,b), mem_product.mpr ⟨hc,hb⟩, rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, mem_image_of_mem line hab⟩, ?_⟩
    · exact mem_image_of_mem coordPair (mem_product.mpr ⟨hadd, hmul⟩)
    · exact (graphMem b (intercept r a b) (a+c) _).mpr rfl



theorem throughTwo {F : Type} [Field F] {l : AffineSubspace F (Fin 2 → F)}
    {p q : Fin 2 → F} (hl : Module.finrank F l.direction = 1)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) :
    l = AffineSubspace.mk' p (Submodule.span F {p -ᵥ q}) := by
  have hv : p -ᵥ q ≠ (0 : Fin 2 → F) := vsub_ne_zero.mpr hne
  have he : Submodule.span F {p -ᵥ q} = l.direction :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hp hq))
      ((finrank_span_singleton hv).trans hl.symm)
  rw [he, AffineSubspace.mk'_eq hp]

noncomputable def hit {F : Type} [Field F] (p : Fin 2 → F)
    (l : AffineSubspace F (Fin 2 → F)) : ℕ := by
  classical
  exact if p ∈ l then 1 else 0

theorem chargeLines {F : Type} [Field F] (P : Finset (Fin 2 → F))
    (l k : AffineSubspace F (Fin 2 → F)) (hl : Module.finrank F l.direction = 1)
    (hk : Module.finrank F k.direction = 1) [Decidable (l = k)] :
    (∑ p ∈ P, hit p l * hit p k) ≤ (if l = k then ∑ p ∈ P, hit p l else 0) + 1 := by
  classical
  by_cases he : l = k
  · rw [ite_eq_left he, ← he]
    have hd (p : Fin 2 → F) : hit p l * hit p l = hit p l := by
      unfold hit
      split <;> simp
    simp_rw [hd]
    omega
  rw [ite_eq_right he, zero_add]
  have hf (p : Fin 2 → F) : hit p l * hit p k = if p ∈ l ∧ p ∈ k then 1 else 0 := by
    unfold hit
    split_ifs <;> simp_all
  simp_rw [hf]
  rw [sum_boole, Nat.cast_id]
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨hpl,hpk⟩ := (mem_filter.mp hp).2
  obtain ⟨hql,hqk⟩ := (mem_filter.mp hq).2
  by_contra hne
  exact he ((throughTwo hl hpl hql hne).trans (throughTwo hk hpk hqk hne).symm)

theorem incidenceMoment {F : Type} [Field F] (P : Finset (Fin 2 → F))
    (L : Finset (AffineSubspace F (Fin 2 → F))) (hd : ∀ l ∈ L, Module.finrank F l.direction = 1) :
    (auditIncidences P L)^2 ≤ P.card * (auditIncidences P L + L.card^2) := by
  classical
  have hcount : auditIncidences P L = ∑ p ∈ P, ∑ l ∈ L, hit p l := by
    change ((P ×ˢ L).filter (fun z => z.1 ∈ z.2)).card = _
    rw [card_filter, sum_product]
    rfl
  rw [hcount]
  refine (sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => ∑ l ∈ L, hit p l)).trans ?_
  rw [Nat.cast_id]
  apply Nat.mul_le_mul_left
  calc
    _ = ∑ l ∈ L, ∑ k ∈ L, ∑ p ∈ P, hit p l * hit p k := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ l ∈ L, ∑ k ∈ L, ((if l = k then ∑ p ∈ P, hit p l else 0) + 1) := by
      exact sum_le_sum fun l hl => sum_le_sum fun k hk => chargeLines P l k (hd _ hl) (hd _ hk)
    _ = _ := by
      rw [sum_comm (s := P) (t := L)]
      simp_rw [sum_add_distrib]
      simp [sum_ite_eq, sq]

theorem incidenceEstimate {x p l : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : x^2 ≤ p * (x + l^2)) : x ≤ Real.sqrt p * l + p := by
  have he : (Real.sqrt p * l)^2 = p * l^2 := by rw [mul_pow, Real.sq_sqrt hp]
  have hn : 0 ≤ Real.sqrt p * l := mul_nonneg (Real.sqrt_nonneg p) hl
  by_contra! hx
  have h1 : Real.sqrt p * l < x - p := by linarith
  have h2 := pow_lt_pow_left₀ h1 hn (show (2:ℕ) ≠ 0 by decide)
  have h3 := mul_nonneg hp (hn.trans h1.le)
  linarith

theorem prove_claim_13 : Audit.A3749.claim_13 := by
  refine ⟨1, one_pos, ?_⟩
  intro F _ _ P L hd
  rw [one_mul]
  apply incidenceEstimate (by positivity) (by positivity)
  exact_mod_cast incidenceMoment P L hd

end Sub.S7741
