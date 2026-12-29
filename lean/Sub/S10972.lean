import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10972

open Audit.A4247 Finset
open scoped Pointwise

theorem rzSmall {F : Type} [Field F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (ha : 1 ∈ A) (_hk : 1 ≤ K)
    (h : ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ Z : Finset F, (Z.card : ℝ) ≤ K^5 ∧ (A-A)+(A-A) ⊆ Z+(A-A) := by
  have hA : A.Nonempty := ⟨1, ha⟩
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hmul (x : F) (hx : x ∈ A) : x ∈ auditMul A A :=
    Finset.mem_image.mpr ⟨(x, 1), Finset.mem_product.mpr ⟨hx, ha⟩, mul_one x⟩
  have hsub : A-A ⊆ auditSub (auditMul A A) (auditMul A A) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
    exact Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_product.mpr ⟨hmul x hx, hmul y hy⟩, rfl⟩
  have hrat : ((A-A).card : ℝ) / A.card ≤ K :=
    (div_le_iff₀ hpos).mpr (le_trans (by exact_mod_cast Finset.card_le_card hsub) h)
  have hpl := NNRat.cast_mono (K := ℝ)
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A 3 2)
  simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow,
    show (3 : ℕ) + 2 = 5 from rfl] at hpl
  have hin : (A-A)+(A-A)+A ⊆ (3 : ℕ) • A - (2 : ℕ) • A := by
    rw [show (3 : ℕ) = 2+1 by rfl, succ_nsmul, two_nsmul]
    intro z hz
    obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨a, ha', b, hb, rfl⟩ := Finset.mem_sub.mp hv
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_sub.mp hw
    exact Finset.mem_sub.mpr ⟨a+c+e,
      Finset.mem_add.mpr ⟨a+c, Finset.mem_add.mpr ⟨a, ha', c, hc, rfl⟩, e, he, rfl⟩,
      b+d, Finset.mem_add.mpr ⟨b, hb, d, hd, rfl⟩, by ring⟩
  have hbound : (((A-A)+(A-A)+A).card : ℝ) ≤ K^5 * A.card :=
    (show (((A-A)+(A-A)+A).card : ℝ) ≤ (((3 : ℕ) • A - (2 : ℕ) • A).card : ℝ)
      by exact_mod_cast Finset.card_le_card hin).trans
      (hpl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrat 5) hpos.le))
  obtain ⟨Z, _, hZ, hz⟩ := Finset.ruzsa_covering_add hA hbound
  exact ⟨Z, hZ, hz⟩

theorem rzSets {F : Type} [Field F] [DecidableEq F] (A X Y Z : Finset F) (x y : F)
    (hx : auditDilate A x ⊆ X+(A-A)) (hy : auditDilate A y ⊆ Y+(A-A))
    (hz : (A-A)+(A-A) ⊆ Z+(A-A)) :
    auditDilate A (x+y) ⊆ X+Y+Z+(A-A) ∧
    auditDilate A (x-y) ⊆ X-Y+Z+(A-A) ∧
    auditDilate A (x*y) ⊆ auditDilate Y x+(X-X)+Z+(A-A) := by
  have hsum {D : Finset F} {u v w : F} (hu : u ∈ D) (hv : v ∈ A-A)
      (hw : w ∈ A-A) : u + (v+w) ∈ D+Z+(A-A) := by
    obtain ⟨z, hZ, c, hc, h⟩ := Finset.mem_add.mp (hz (Finset.add_mem_add hv hw))
    rw [← h, ← add_assoc]
    exact Finset.add_mem_add (Finset.add_mem_add hu hZ) hc
  have hneg {v : F} (h : v ∈ A-A) : -v ∈ A-A := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp h
    rw [neg_sub]
    exact Finset.sub_mem_sub hb ha
  have cx (a : F) (ha : a ∈ A) := Finset.mem_add.mp
    (hx (Finset.mem_image_of_mem (fun u => x*u) ha))
  have cy (a : F) (ha : a ∈ A) := Finset.mem_add.mp
    (hy (Finset.mem_image_of_mem (fun u => y*u) ha))
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p, hp, q, hq, ep⟩ := cx a ha
    obtain ⟨s, hs, t, ht, es⟩ := cy a ha
    rw [add_mul, ← ep, ← es, add_add_add_comm]
    exact hsum (Finset.add_mem_add hp hs) hq ht
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p, hp, q, hq, ep⟩ := cx a ha
    obtain ⟨s, hs, t, ht, es⟩ := cy a ha
    rw [sub_mul, ← ep, ← es, show p+q-(s+t) = (p-s)+(q+ -t) by ring]
    exact hsum (Finset.sub_mem_sub hp hs) hq (hneg ht)
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs, t, ht, es⟩ := cy a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sub.mp ht
    obtain ⟨p, hp, q, hq, ep⟩ := cx b hb
    obtain ⟨i, hi, j, hj, ei⟩ := cx c hc
    rw [mul_assoc, ← es, mul_add, mul_sub, ← ep, ← ei,
      show x*s+(p+q-(i+j)) = x*s+(p-i)+(q+ -j) by ring]
    have hs' : x*s ∈ auditDilate Y x := Finset.mem_image_of_mem (fun u => x*u) hs
    exact hsum (Finset.add_mem_add hs' (Finset.sub_mem_sub hp hi)) hq (hneg hj)

theorem rzInit {F : Type} [Field F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (ha : 1 ∈ A)
    (h : ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ))
    (x : F) (hx : x ∈ A) : auditCovered K 1 (auditDilate A x) (auditSub A A) := by
  have hs : auditDilate A x + -A ⊆ auditSub (auditMul A A) (auditMul A A) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a,ha0,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_neg.mp hv
    apply Finset.mem_sub.mpr
    exact ⟨x*a,Finset.mem_mul.mpr ⟨x,hx,a,ha0,rfl⟩,
      b,Finset.mem_mul.mpr ⟨1,ha,b,hb,one_mul _⟩,sub_eq_add_neg _ _⟩
  have hK : ((auditDilate A x + -A).card : ℝ) ≤ K * ((-A).card : ℝ) := by
    rw [Finset.card_neg]
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans h
  obtain ⟨X,_,hX,he⟩ := Finset.ruzsa_covering_add
    (show (-A).Nonempty from ⟨-1,Finset.mem_neg.mpr ⟨1,ha,rfl⟩⟩) hK
  refine ⟨X,by simpa using hX,?_⟩
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (he hz)
  obtain ⟨a,ha0,b,hb,rfl⟩ := Finset.mem_sub.mp hv
  obtain ⟨r,hr,rfl⟩ := Finset.mem_neg.mp ha0
  obtain ⟨s,hs0,rfl⟩ := Finset.mem_neg.mp hb
  exact Finset.mem_add.mpr ⟨u,hu,_,Finset.mem_sub.mpr ⟨s,hs0,r,hr,rfl⟩,by rw [neg_sub_neg]⟩

theorem prove_claim_9 : claim_9 := by
  refine ⟨1,by norm_num,?_⟩
  intro c e hc he
  let T := 5+c+e
  have hT : 5 ≤ T := by unfold T; linarith
  have ht : 0 < T := by linarith
  let d := T^4+4*T
  refine ⟨d,by unfold d; positivity,?_⟩
  intro F _ _ _ A K ha hk h
  refine ⟨rzInit A K ha h,?_⟩
  rintro x y ⟨X,hxc,hx⟩ ⟨Y,hyc,hy⟩
  obtain ⟨Z,hzc,hz⟩ := rzSmall A K ha hk h
  obtain ⟨hp,hm,hmul⟩ := rzSets A X Y Z x y hx hy hz
  let B := T*K^T
  have hK : 0 < K := by linarith
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hk ht.le)
  have hB0 : 0 < B := by linarith
  have bx : (X.card : ℝ) ≤ B := by
    apply hxc.trans
    exact mul_le_mul (by unfold T; linarith)
      (Real.rpow_le_rpow_of_exponent_le hk (by unfold T; linarith)) (by positivity) ht.le
  have byy : (Y.card : ℝ) ≤ B := by
    apply hyc.trans
    exact mul_le_mul (by unfold T; linarith)
      (Real.rpow_le_rpow_of_exponent_le hk (by unfold T; linarith)) (by positivity) ht.le
  have bz : (Z.card : ℝ) ≤ B := by
    refine hzc.trans ?_
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hk (by norm_num; exact hT)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have h4 : B^4 ≤ d*K^d := by
    unfold B
    rw [mul_pow,← Real.rpow_mul_natCast hK.le]
    exact mul_le_mul (by unfold d; linarith)
      (Real.rpow_le_rpow_of_exponent_le hk (by unfold d; norm_num; nlinarith [sq_nonneg (T^2)]))
      (by positivity) (by unfold d; positivity)
  have h3 : ((X.card : ℝ)*Y.card)*Z.card ≤ d*K^d :=
    calc
      _ ≤ (B*B)*B := by gcongr
      _ = B^3 := by ring
      _ ≤ B^4 := pow_le_pow_right₀ hB (by decide)
      _ ≤ _ := h4
  refine ⟨⟨_,?_,hp⟩,⟨_,?_,hm⟩,⟨_,?_,hmul⟩⟩
  · apply le_trans _ h3
    exact_mod_cast (Finset.card_add_le.trans (Nat.mul_le_mul_right Z.card
      (Finset.card_add_le (s := X) (t := Y))))
  · apply le_trans _ h3
    exact_mod_cast (Finset.card_add_le.trans (Nat.mul_le_mul_right Z.card
      (Finset.card_sub_le (s := X) (t := Y))))
  · have hY : ((auditDilate Y x).card : ℝ) ≤ B :=
      (Nat.cast_le.mpr Finset.card_image_le).trans byy
    have hX : ((X-X).card : ℝ) ≤ B*B :=
      (show ((X-X).card : ℝ) ≤ (X.card:ℝ)*X.card by exact_mod_cast Finset.card_sub_le).trans
        (by gcongr)
    refine le_trans ?_ h4
    calc
      _ ≤ ((auditDilate Y x).card:ℝ)*(X-X).card*Z.card := by
        exact_mod_cast (Finset.card_add_le.trans (Nat.mul_le_mul_right Z.card
          (Finset.card_add_le (s := auditDilate Y x) (t := X-X))))
      _ ≤ B*(B*B)*B := by gcongr
      _ = _ := by ring

theorem rzProd {F : Type} [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (ha : 1 ∈ A) (hk : 1 ≤ K)
    (h : ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ Z : Finset F, (Z.card : ℝ) ≤ K^4 ∧ (A*A)-(A*A) ⊆ Z+(A-A) := by
  let B := A * A
  have hA : A.Nonempty := ⟨1, ha⟩
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hab : A ⊆ B := fun x hx => Finset.mem_mul.mpr ⟨x, hx, 1, ha, mul_one x⟩
  have hmul (x : F) (hx : x ∈ B) : x ∈ auditMul A A := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
    exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hsub : A-B ⊆ auditSub (auditMul A A) (auditMul A A) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
    exact Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_product.mpr ⟨hmul x (hab hx), hmul y hy⟩, rfl⟩
  have hrat : ((A-B).card : ℝ) / A.card ≤ K :=
    (div_le_iff₀ hpos).mpr (le_trans (by exact_mod_cast Finset.card_le_card hsub) h)
  have hpl := NNRat.cast_mono (K := ℝ)
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA B 2 1)
  simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow,
    show (2 : ℕ) + 1 = 3 from rfl, two_nsmul, one_nsmul] at hpl
  have hin : B-B+A ⊆ B+B-B := by
    intro z hz
    obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_sub.mp hu
    exact Finset.mem_sub.mpr ⟨v+e, Finset.mem_add.mpr ⟨v, hv, e, hab he, rfl⟩,
      w, hw, by ring⟩
  have hbound : ((B-B+A).card : ℝ) ≤ K^3 * A.card :=
    (show ((B-B+A).card : ℝ) ≤ ((B+B-B).card : ℝ) by exact_mod_cast Finset.card_le_card hin).trans
      (hpl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrat 3) hpos.le))
  obtain ⟨Z, _, hZ, hz⟩ := Finset.ruzsa_covering_add hA hbound
  exact ⟨Z, hZ.trans (pow_le_pow_right₀ hk (by decide : 3 ≤ 4)), hz⟩

theorem rzCent (u : ℝ) (hu : 0 < u) :
    ∃ d : ℝ, 0 < d ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ), 1 ∈ A → 1 ≤ K →
    ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
    ∀ S X : Finset F, (∀ s ∈ S, auditCovered K u (auditDilate A s) (auditSub A A)) →
      S ⊆ X+(A-A) → ∃ Y : Finset F, (Y.card : ℝ) ≤ X.card * (d*K^d) ∧
        S*A ⊆ Y+(A-A)+((A*A)-(A*A)) := by
  obtain ⟨c, hc, comb⟩ := prove_claim_9
  obtain ⟨v, hv, hdiff⟩ := comb c c hc hc
  obtain ⟨d, hd, hcent⟩ := comb u v hu hv
  refine ⟨d, hd, ?_⟩
  intro F _ _ _ A K h1 hk hsmall S X hS hX
  obtain ⟨base, ops⟩ := hdiff F A K h1 hk hsmall
  have negDiff (a : F) (ha : a ∈ A-A) :
      auditCovered K v (auditDilate A a) (auditSub A A) := by
    obtain ⟨b, hb, e, he, rfl⟩ := Finset.mem_sub.mp ha
    exact (ops b e (base b hb) (base e he)).2.1
  let T := X ∩ (S-(A-A))
  have cov (x : F) (hx : x ∈ T) :
      ∃ Y : Finset F, (Y.card : ℝ) ≤ d * K^d ∧ auditDilate A x ⊆ Y+(A-A) := by
    obtain ⟨s, hs, a, ha, rfl⟩ := Finset.mem_sub.mp (Finset.mem_inter.mp hx).2
    exact ((hcent F A K h1 hk hsmall).2 s a (hS s hs) (negDiff a ha)).2.1
  choose! Y hY hcover using cov
  refine ⟨T.biUnion Y, ?_, ?_⟩
  · calc
      ((T.biUnion Y).card : ℝ) ≤ ∑ x ∈ T, ((Y x).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := T) (t := Y))
      _ ≤ ∑ _x ∈ T, d * K^d := Finset.sum_le_sum hY
      _ = T.card * (d * K^d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X.card * (d * K^d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card (show T ⊆ X from Finset.inter_subset_left))
  · intro z hz
    obtain ⟨s, hs, a, ha, rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨x, hx, b, hb, hxb⟩ := Finset.mem_add.mp (hX hs)
    have hxt : x ∈ T := Finset.mem_inter.mpr ⟨hx,
      Finset.mem_sub.mpr ⟨s, hs, b, hb, by rw [← hxb, add_sub_cancel_right]⟩⟩
    have hxa : x*a ∈ Y x + (A-A) :=
      hcover x hxt (Finset.mem_image_of_mem (fun w => x*w) ha)
    have hwide : x*a ∈ T.biUnion Y + (A-A) := by
      obtain ⟨r, hr, t, ht, ert⟩ := Finset.mem_add.mp hxa
      exact Finset.mem_add.mpr ⟨r, Finset.mem_biUnion.mpr ⟨x, hxt, hr⟩, t, ht, ert⟩
    rw [← hxb, add_mul]
    apply Finset.add_mem_add hwide
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_sub.mp hb
    rw [sub_mul]
    exact Finset.sub_mem_sub (Finset.mul_mem_mul hi ha) (Finset.mul_mem_mul hj ha)

theorem rzPoint (m : ℕ) (P : MvPolynomial (Fin m) ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (A : Finset F) (K : ℝ), 1 ∈ A → 1 ≤ K →
      ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ x ∈ auditPolynomialImage P A,
        auditCovered K c (auditDilate A x) (auditSub A A) := by
  obtain ⟨c₀, hc₀, h⟩ := prove_claim_9
  let good (Q : MvPolynomial (Fin m) ℤ) := ∃ c : ℝ, 0 < c ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
      1 ∈ A → 1 ≤ K →
      ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ a : Fin m → A, auditCovered K c
        (auditDilate A (MvPolynomial.eval₂ (Int.castRingHom F) (fun i => (a i).val) Q))
        (auditSub A A)
  obtain ⟨_, _, base⟩ := h c₀ c₀ hc₀ hc₀
  have one : good (MvPolynomial.C 1) := by
    refine ⟨c₀, hc₀, ?_⟩
    intro F _ _ _ A K ha hk hd a
    rw [MvPolynomial.eval₂_C, map_one]
    exact (base F A K ha hk hd).1 1 ha
  have var (j : Fin m) : good (MvPolynomial.X j) := by
    refine ⟨c₀, hc₀, ?_⟩
    intro F _ _ _ A K ha hk hd a
    rw [MvPolynomial.eval₂_X]
    exact (base F A K ha hk hd).1 _ (a j).property
  have combine {Q R : MvPolynomial (Fin m) ℤ} (hq : good Q) (hr : good R) :
      good (Q + R) ∧ good (Q - R) ∧ good (Q * R) := by
    obtain ⟨u, hu, hq⟩ := hq
    obtain ⟨v, hv, hr⟩ := hr
    obtain ⟨w, hw, hop⟩ := h u v hu hv
    refine ⟨⟨w, hw, ?_⟩, ⟨w, hw, ?_⟩, ⟨w, hw, ?_⟩⟩
    all_goals
      intro F _ _ _ A K ha hk hd a
      have eqs := (hop F A K ha hk hd).2 _ _
        (hq F A K ha hk hd a) (hr F A K ha hk hd a)
    · rw [MvPolynomial.eval₂_add]
      exact eqs.1
    · rw [MvPolynomial.eval₂_sub]
      exact eqs.2.1
    · rw [MvPolynomial.eval₂_mul]
      exact eqs.2.2
  have gp : good P := by
    induction P using MvPolynomial.induction_on with
    | C n =>
      induction n using Int.induction_on with
      | zero => simpa using (combine one one).2.1
      | succ n ih =>
        rw [map_add]
        exact (combine ih one).1
      | pred n ih =>
        rw [map_sub]
        exact (combine ih one).2.1
    | add Q R hq hr => exact (combine hq hr).1
    | mul_X Q j hq => exact (combine hq (var j)).2.2
  obtain ⟨c, hc, hp⟩ := gp
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ A K ha hk hd x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact hp F A K ha hk hd a

theorem rzMerge (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [DecidableEq F] (A : Finset F) (K : ℝ),
      1 ∈ A → 1 ≤ K →
      ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ S R X Y : Finset F, (X.card:ℝ)*Y.card ≤ a*K^b →
        S ⊆ X+(A-A)+R → R ⊆ Y+(A-A) → auditCovered K C S (auditSub A A) := by
  refine ⟨a+b+5,by positivity,?_⟩
  intro F _ _ A K hA hk h S R X Y hcard hs hr
  have hK : 0 < K := by linarith
  obtain ⟨Z,hz,hzd⟩ := rzSmall A K hA hk h
  refine ⟨X+Y+Z,?_,?_⟩
  · calc
      _ ≤ (X.card:ℝ)*Y.card*Z.card := by
        exact_mod_cast (Finset.card_add_le.trans (Nat.mul_le_mul_right Z.card
          (Finset.card_add_le (s := X) (t := Y))))
      _ ≤ (a*K^b)*K^5 := mul_le_mul hcard hz (by positivity) (by positivity)
      _ = a*K^(b+5:ℝ) := by rw [Real.rpow_add hK,Real.rpow_ofNat,mul_assoc]
      _ ≤ _ := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
        (by positivity) (by positivity)
  · intro z hz'
    obtain ⟨w,hw,r,hr',rfl⟩ := Finset.mem_add.mp (hs hz')
    obtain ⟨x,hx,u,hu,rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨y,hy,v,hv,rfl⟩ := Finset.mem_add.mp (hr hr')
    obtain ⟨p,hp,q,hq,he⟩ := Finset.mem_add.mp (hzd (Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩))
    exact Finset.mem_add.mpr ⟨x+y+p,Finset.mem_add.mpr
      ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,p,hp,rfl⟩,q,hq,by rw [add_assoc (x+y), he];ring⟩

theorem rzPoly (m : ℕ) (P : MvPolynomial (Fin m) ℤ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
        1 ∈ A → 1 ≤ K →
        ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
          auditCovered K C (auditPolynomialImage P A) (auditSub A A) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨1,by norm_num,?_⟩
    intro F _ _ _ A K ha hk _
    refine ⟨{(z:F)},by simpa using hk,?_⟩
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_add.mpr ⟨z,Finset.mem_singleton_self _,0,
      Finset.mem_sub.mpr ⟨1,ha,1,ha,sub_self _⟩,by rw [MvPolynomial.eval₂_C,add_zero]; rfl⟩
  | add P Q hp hq =>
    obtain ⟨c,hc,pc⟩ := hp
    obtain ⟨d,hd,pd⟩ := hq
    obtain ⟨e,he,pe⟩ := rzMerge (c*d) (c+d) (by positivity) (by positivity)
    refine ⟨e,he,?_⟩
    intro F _ _ _ A K ha hk h
    have hK : 0 < K := by linarith
    obtain ⟨X,bx,hx⟩ := pc F A K ha hk h
    obtain ⟨Y,byy,hy⟩ := pd F A K ha hk h
    refine pe F A K ha hk h _ (auditPolynomialImage Q A) X Y ?_ ?_ hy
    · rw [Real.rpow_add hK,mul_mul_mul_comm]
      exact mul_le_mul bx byy (by positivity) (by positivity)
    · intro y hy'
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy'
      exact Finset.mem_add.mpr ⟨_,hx (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
        _,Finset.mem_image_of_mem _ (Finset.mem_univ a),by rw [MvPolynomial.eval₂_add]⟩
  | mul_X P j hp =>
    obtain ⟨c,hc,pc⟩ := hp
    obtain ⟨u,hu,pu⟩ := rzPoint m P
    obtain ⟨d,hd,pd⟩ := rzCent u hu
    obtain ⟨e,he,pe⟩ := rzMerge (c*d) (c+d+4) (by positivity) (by positivity)
    refine ⟨e,he,?_⟩
    intro F _ _ _ A K ha hk h
    have hK : 0 < K := by linarith
    obtain ⟨X,bx,hx⟩ := pc F A K ha hk h
    obtain ⟨Y,byy,hy⟩ := pd F A K ha hk h _ X (pu F A K ha hk h) hx
    obtain ⟨Z,bz,hz⟩ := rzProd A K ha hk h
    refine pe F A K ha hk h _ ((A*A)-(A*A)) Y Z ?_ ?_ hz
    · calc
        _ ≤ c*K^c*(d*K^d)*K^4 := mul_le_mul
          (byy.trans (mul_le_mul_of_nonneg_right bx (by positivity))) bz (by positivity) (by positivity)
        _ = _ := by rw [Real.rpow_add hK,Real.rpow_add hK,Real.rpow_ofNat];ring
    · intro y hy'
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy'
      exact hy (Finset.mem_mul.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ a),
        _,(a j).property,by rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]⟩)

theorem prove_claim_8 : claim_8 := by
  intro m P
  obtain ⟨c,hc,pc⟩ := rzPoly m P
  refine ⟨c+1,by positivity,?_⟩
  intro F _ _ _ A K _ ha hk h
  have hK : 0 < K := by linarith
  obtain ⟨X,hx,hs⟩ := pc F A K ha hk h
  have hsub : A-A ⊆ auditSub (auditMul A A) (auditMul A A) := by
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hy
    exact Finset.mem_sub.mpr ⟨u,Finset.mem_mul.mpr ⟨1,ha,u,hu,one_mul _⟩,
      v,Finset.mem_mul.mpr ⟨1,ha,v,hv,one_mul _⟩,rfl⟩
  have hb := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans h
  calc
    _ ≤ (X.card:ℝ)*(A-A).card := by
      exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_add_le (s := X) (t := A-A))
    _ ≤ c*K^c*(K*A.card) := mul_le_mul hx hb (by positivity) (by positivity)
    _ = c*K^(c+1)*(A.card:ℝ) := by rw [Real.rpow_add hK,Real.rpow_one];ring
    _ ≤ _ := by gcongr; linarith

theorem rzDot {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (A : Finset F) (x y : Fin h → A) (hne : x ≠ y) :
    (Finset.univ.filter (fun z : Fin h → F =>
      (∑ i, (x i).val * z i) = ∑ i, (y i).val * z i)).card * Fintype.card F ≤
        Fintype.card (Fin h → F) := by
  obtain ⟨i, hi⟩ : ∃ i, (x i).val ≠ (y i).val := by
    by_contra! he
    exact hne (funext fun j => Subtype.ext (he j))
  let S := Finset.univ.filter (fun z : Fin h → F =>
    (∑ j, (x j).val * z j) = ∑ j, (y j).val * z j)
  let f : ↥S × F → Fin h → F := fun p j => if j = i then p.2 else p.1.val j
  have hz (z : ↥S) : (∑ j, ((x j).val - (y j).val) * z.val j) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp z.property).2
  have inj : Function.Injective f := by
    rintro ⟨z, a⟩ ⟨w, b⟩ he
    have rest (j : Fin h) (hj : j ≠ i) : z.val j = w.val j := by
      simpa [f, hj] using congrFun he j
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        have hsum := (hz z).trans (hz w).symm
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hsum
        · exact mul_left_cancel₀ (sub_ne_zero.mpr hi) (sub_eq_zero.mp hsum)
        · intro j _ hji
          rw [rest j hji, sub_self]
        · simp
      · exact rest j hj
    · simpa [f] using congrFun he i
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem rzAvg {T Z F : Type} [Fintype T] [Fintype Z] [Fintype F] [Nonempty Z]
    [DecidableEq F] (L : Z → T → F) (hcard : Fintype.card F < Fintype.card T)
    (hc : ∀ x y : T, x ≠ y →
      (Finset.univ.filter (fun z => L z x = L z y)).card * Fintype.card F ≤ Fintype.card Z) :
    ∃ z : Z, Fintype.card F < 2 * (Finset.univ.image (L z)).card := by
  classical
  let N := Fintype.card T
  let M := Fintype.card Z
  let q := Fintype.card F
  let fib (z : Z) (a : F) := (univ.filter (fun y => L z y = a)).card
  let E (z : Z) := ∑ x, fib z (L z x)
  have cs (z : Z) : N^2 ≤ (univ.image (L z)).card * E z := by
    have he : (∑ a ∈ univ.image (L z), (fib z a)^2) = E z := by
      have h := Finset.sum_fiberwise_of_maps_to' (s := univ) (t := univ.image (L z))
        (g := L z) (fun x hx => mem_image_of_mem (L z) hx) (fib z)
      simpa only [sum_const, smul_eq_mul, sq, E, fib] using h
    have hh : N = ∑ a ∈ univ.image (L z), fib z a := by
      simpa only [card_univ] using card_eq_sum_card_image (L z) univ
    rw [hh, ← he]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ.image (L z)) (fun _ => (1:ℕ)) (fib z)
  have row (x : T) : (∑ z, fib z (L z x)) * q ≤ N*M + M*q := by
    have h (y : T) : (∑ z, if L z y = L z x then 1 else 0) * q ≤
        M + if y = x then M*q else 0 := by
      by_cases hy : y = x
      · subst y
        simp [M]
      · simpa only [hy, ite_false, add_zero, ← Finset.sum_filter, sum_const,
          smul_eq_mul, mul_one] using hc y x hy
    unfold fib
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_mul]
    exact (Finset.sum_le_sum fun y _ => h y).trans (by simp [sum_add_distrib, N])
  by_contra! h
  have low (z : Z) : 2 * N^2 ≤ E z * q := by
    calc
      _ ≤ 2 * ((univ.image (L z)).card * E z) := Nat.mul_le_mul_left _ (cs z)
      _ = E z * (2 * (univ.image (L z)).card) := by ring
      _ ≤ E z * q := Nat.mul_le_mul_left _ (h z)
  have hN : 0 < N := Nat.zero_lt_of_lt hcard
  have hM : 0 < M := Fintype.card_pos
  apply (lt_irrefl (M * (2 * N^2)))
  calc
    M * (2 * N^2) = ∑ _ : Z, 2 * N^2 := by simp [M]
    _ ≤ ∑ z, E z * q := Finset.sum_le_sum (fun z _ => low z)
    _ = ∑ x, (∑ z, fib z (L z x)) * q := by
      unfold E
      rw [← Finset.sum_mul, Finset.sum_comm, Finset.sum_mul]
    _ ≤ ∑ _ : T, (N*M + M*q) := Finset.sum_le_sum (fun x _ => row x)
    _ = N * (N*M + M*q) := by simp [N]
    _ < N * (N*M + M*N) := Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcard hM) _) hN
    _ = M * (2 * N^2) := by ring

theorem rzFill {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (A : Finset F) (ha : A.Nonempty) (z : Fin h → F)
    (hz : Fintype.card F < 2 * (Finset.univ.image
      (fun a : Fin h → A => ∑ i, (a i).val * z i)).card) :
    ∃ ξ : Fin (h+h) → F, (∀ i, ξ i ≠ 0) ∧
      ∀ y : F, ∃ a : Fin (h+h) → A, (∑ i, (a i).val * ξ i) = y := by
  obtain ⟨x, hx⟩ := ha
  let w (i : Fin h) := if z i = 0 then 1 else z i
  let put (a : Fin h → A) (i : Fin h) : A := if z i = 0 then ⟨x, hx⟩ else a i
  let t : F := ∑ i, if z i = 0 then x else 0
  let L (a : Fin h → A) := ∑ i, (a i).val * z i
  have hput (a : Fin h → A) : (∑ i, (put a i).val * w i) = L a + t := by
    unfold L t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z i = 0 <;> simp [put, w, hi]
  have hw (i : Fin h) : w i ≠ 0 := by
    by_cases hi : z i = 0 <;> simp [w, hi]
  refine ⟨Fin.append w w, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hw j
    | right j => simpa only [Fin.append_right] using hw j
  intro y
  let S := Finset.univ.image L
  let T := S.image (fun v => y - t - t - v)
  have hT : T.card = S.card := Finset.card_image_of_injective S sub_right_injective
  have hinter : (S ∩ T).Nonempty := by
    apply Finset.card_pos.mp
    have hu := Finset.card_union_add_card_inter S T
    have hl := Finset.card_le_univ (S ∪ T)
    change Fintype.card F < 2 * S.card at hz
    omega
  obtain ⟨u, hu⟩ := hinter
  obtain ⟨hus, hut⟩ := Finset.mem_inter.mp hu
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hut
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hus
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hv
  refine ⟨Fin.append (put a) (put b), ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hput, ha, hb, ← hvu]
  ring

-- [REPAIR] L404-L420: an independent double count gives constants 2 and 4 under the size hypotheses alone. No additional small-sum or small-product premise is needed.
theorem prove_claim_10 : claim_10 := by
  refine ⟨2,4,by norm_num,by norm_num,?_⟩
  intro δ q hq A hd hA hA'
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast hq.out.one_lt
  have hq0 : 0 < (q:ℝ) := by linarith
  have hδ : δ < 1 := by
    by_contra! hd'
    have := Real.rpow_le_rpow_of_exponent_le hq1.le
      (by linarith : 1-δ ≤ δ)
    exact (not_lt.mpr this) (hA.trans hA')
  have ha : A.Nonempty := by
    have hp := (show 0 < (q:ℝ)^δ by positivity).trans hA
    exact Finset.card_pos.mp (by exact_mod_cast hp)
  let h := ⌈1/δ⌉₊
  have h1 : 1/δ ≤ (h:ℝ) := Nat.le_ceil _
  have h2 : (h:ℝ) < 1/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h0 : 0 < h := by
    have hr : 0 < (h:ℝ) := (by positivity : (0:ℝ) < 1/δ).trans_le h1
    exact_mod_cast hr
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin h → A) := by
    rw [ZMod.card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    have hlt : (q:ℝ) < (A.card:ℝ)^h := by
      calc
        (q:ℝ) = (q:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ ≤ (q:ℝ)^(δ*(h:ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1.le
          (by rw [mul_comm]; exact (div_le_iff₀ hd).mp h1)
        _ = ((q:ℝ)^δ)^h := Real.rpow_mul_natCast hq0.le _ _
        _ < _ := pow_lt_pow_left₀ hA (by positivity) h0.ne'
    exact_mod_cast hlt
  obtain ⟨z,hz⟩ := rzAvg
    (fun (z : Fin h → ZMod q) (a : Fin h → A) => ∑ i, (a i).val * z i)
    hcard (rzDot A)
  refine ⟨h+h,by omega,?_,?_,rzFill A ha z hz⟩
  · push_cast
    rw [show (2:ℝ)/δ = 1/δ + 1/δ by ring]
    exact add_le_add h1 h1
  · have h3 : 1 ≤ (1:ℝ)/δ := (le_div_iff₀ hd).mpr (by linarith)
    push_cast
    rw [show (4:ℝ)/δ = 4*(1/δ) by ring]
    linarith

end Sub.S10972
