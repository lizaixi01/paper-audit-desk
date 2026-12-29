import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10984

open Audit.A4247 Finset
open scoped Pointwise

def spLin {F : Type} [Field F] (B : Finset F) (z : F) (p : ↥B × ↥B) : F :=
  p.1.val + z * p.2.val

def spIm {F : Type} [Field F] [DecidableEq F] (B : Finset F) (z : F) : Finset F :=
  Finset.univ.image (spLin B z)

theorem ktOverlap {ι α : Type} [DecidableEq α] (S : Finset ι) (U : Finset α)
    (D : ι → Finset α) (sub : ∀ a ∈ S, D a ⊆ U) :
    (∑ a ∈ S, ((D a).card : ℝ))^2 ≤
      U.card * ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
  let f (a : ι) (x : α) : ℝ := if x ∈ D a then 1 else 0
  let g (x : α) : ℝ := ∑ a ∈ S, f a x
  have mass : ∑ x ∈ U, g x = ∑ a ∈ S, ((D a).card : ℝ) := by
    unfold g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a ha
    unfold f
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub a ha)]
  have energy : ∑ x ∈ U, g x ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
    unfold g
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro b _
    have prod (x : α) : f a x * f b x = if x ∈ D a ∩ D b then 1 else 0 := by
      unfold f
      by_cases h : x ∈ D a <;> simp [h]
    simp_rw [prod]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (sub a ha))]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mass, energy] at cs
  exact cs

theorem ktAnchor {F : Type} [Field F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (hn : 2 ≤ A.card) (hk : 1 ≤ K) (hp : ((A*A).card : ℝ) ≤ K*A.card) :
    ∃ a ∈ A, a ≠ 0 ∧ ∃ B ⊆ A, (A.card : ℝ) ≤ 8*K*B.card ∧
      ∀ b ∈ B, b ≠ 0 ∧ (A.card:ℝ) ≤ 8*K*((auditDilate A a ∩ auditDilate A b).card:ℝ) := by
  let S := A.erase 0
  have hs : A.card ≤ 2 * S.card := by
    unfold S
    by_cases h : 0 ∈ A
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  have hs₀ : 0 < S.card := by omega
  have ps : (0:ℝ) < S.card := by exact_mod_cast hs₀
  have pn : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have pk : 0 < K := by linarith
  have sub (a) (ha : a ∈ S) : auditDilate A a ⊆ A*A := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mul_mem_mul (Finset.mem_erase.mp ha).2 hb
  have card (a) (ha : a ∈ S) : (auditDilate A a).card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (Finset.mem_erase.mp ha).1 h)
  let d (a b : F) : ℝ := (auditDilate A a ∩ auditDilate A b).card
  let row (a : F) : ℝ := ∑ b ∈ S, d a b
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S row (Finset.card_pos.mp hs₀)
  have row₀ (b : F) : 0 ≤ row b := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have total : (S.card : ℝ) * A.card ≤ K * row a := by
    have mass : (∑ b ∈ S, ((auditDilate A b).card : ℝ)) = (S.card:ℝ)*A.card := by
      rw [Finset.sum_congr rfl (fun b hb => congrArg Nat.cast (card b hb)),
        Finset.sum_const, nsmul_eq_mul]
    have cs := ktOverlap S (A*A) (auditDilate A) sub
    rw [mass] at cs
    have mx : (∑ b ∈ S, row b) ≤ S.card * row a := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmax
    apply le_of_mul_le_mul_left _ (mul_pos ps pn)
    calc
      _ = ((S.card:ℝ)*A.card)^2 := by ring
      _ ≤ ((A*A).card : ℝ) * ∑ b ∈ S, row b := cs
      _ ≤ (K*A.card)*(S.card * row a) :=
        mul_le_mul hp mx (Finset.sum_nonneg fun b _ => row₀ b) (by positivity)
      _ = _ := by ring
  let B := S.filter (fun b => (A.card:ℝ) ≤ 8*K*d a b)
  refine ⟨a, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1, B,
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
  · have point (b) (_ : b ∈ S) : 8*K*d a b ≤ (A.card:ℝ) +
        (if (A.card:ℝ) ≤ 8*K*d a b then 8*K*A.card else 0) := by
      split
      · have hb : d a b ≤ (A.card : ℝ) := by
          unfold d
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq (card a ha)
        exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*K)).trans
          (le_add_of_nonneg_left pn.le)
      · linarith
    have cut : 8*K*row a ≤ (S.card:ℝ)*A.card + B.card*(8*K*A.card) := by
      unfold row
      rw [Finset.mul_sum]
      have bound := Finset.sum_le_sum point
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at bound
      exact bound
    have hs' : (A.card:ℝ) ≤ 2 * S.card := by exact_mod_cast hs
    apply le_of_mul_le_mul_right _ pn
    linarith only [mul_le_mul_of_nonneg_right hs' pn.le, total, cut, mul_pos ps pn]
  · intro b hb
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1,
      (Finset.mem_filter.mp hb).2⟩

theorem ktPack {F : Type} [Field F] [DecidableEq F] (X T : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K) (hd : ((T+T).card:ℝ) ≤ K*T.card)
    (hx : (X.card:ℝ) ≤ 1024*K^6) :
    let L := X+(T-T)
    (((L+L-L)-(L+L-L)).card:ℝ) ≤ (2:ℝ)^60 * K^48 * T.card := by
  intro L
  have three (U : Finset F) : (3:ℕ) • U = U+U+U := by
    rw [show (3:ℕ) = 2+1 by rfl,succ_nsmul,two_nsmul]
  have he : (L+L-L)-(L+L-L) =
      ((3:ℕ) • X - (3:ℕ) • X) + ((6:ℕ) • T - (6:ℕ) • T) := by
    rw [show (6:ℕ) = 3+3 by rfl,add_nsmul]
    simp only [three,L,sub_eq_add_neg,neg_add,neg_neg]
    ac_rfl
  have hX : ((((3:ℕ) • X) - (3:ℕ) • X).card:ℝ) ≤ (X.card:ℝ)^3 * X.card^3 := by
    exact_mod_cast Finset.card_sub_le.trans
      (Nat.mul_le_mul (Finset.card_nsmul_le (n := 3) (s := X))
        (Finset.card_nsmul_le (n := 3) (s := X)))
  have hT := NNRat.cast_mono (K := ℝ)
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ht T 6 6)
  simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow,
    show (6:ℕ)+6=12 from rfl] at hT
  have hpos : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hratio := (div_le_iff₀ hpos).mpr hd
  have hK : 0 < K := by linarith
  rw [he]
  refine (show ((((3:ℕ) • X - (3:ℕ) • X) + ((6:ℕ) • T - (6:ℕ) • T)).card:ℝ) ≤
      (((3:ℕ) • X - (3:ℕ) • X).card:ℝ) * (((6:ℕ) • T - (6:ℕ) • T).card:ℝ) by
      exact_mod_cast Finset.card_add_le).trans ?_
  calc
    _ ≤ ((X.card:ℝ)^3 * X.card^3) * ((((T+T).card:ℝ) / T.card)^12 * T.card) :=
      mul_le_mul hX hT (by positivity) (by positivity)
    _ ≤ ((1024*K^6)^3 * (1024*K^6)^3) * (K^12 * T.card) := by gcongr
    _ = _ := by ring

theorem ktScale {F : Type} [Field F] [DecidableEq F] (A : Finset F) (x : F)
    (hx : x ≠ 0) (K : ℝ) (ha : ((A+A).card:ℝ) ≤ K*A.card) :
    (auditDilate A x).card = A.card ∧
      ((auditDilate A x + auditDilate A x).card:ℝ) ≤ K*A.card := by
  have hs : auditDilate A x + auditDilate A x ⊆ auditDilate (A+A) x := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨p+q,Finset.mem_add.mpr ⟨p,hp,q,hq,rfl⟩,mul_add x p q⟩
  exact ⟨Finset.card_image_of_injective A (mul_right_injective₀ hx),
    (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)).trans ha⟩

theorem ktCompare {F : Type} [Field F] [DecidableEq F] (T W : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K)
    (hd : ((T+T).card:ℝ) ≤ K*T.card) (hw : ((W+W).card:ℝ) ≤ K*T.card)
    (hi : (T.card:ℝ) ≤ 8*K*((T ∩ W).card:ℝ)) :
    ((W-T).card:ℝ) ≤ 8*K^3*T.card := by
  have hK : 0 < K := by linarith
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have htri := Finset.ruzsa_triangle_inequality_sub_add_add W (T ∩ W) T
  have h1 := htri.trans (Nat.mul_le_mul
    (Finset.card_le_card (Finset.add_subset_add_left (Finset.inter_subset_right : T ∩ W ⊆ W)))
    (Finset.card_le_card (Finset.add_subset_add_left (Finset.inter_subset_left : T ∩ W ⊆ T))))
  have h2 : ((W-T).card:ℝ)*(T ∩ W).card ≤ ((W+W).card:ℝ)*(T+T).card := by exact_mod_cast h1
  apply le_of_mul_le_mul_right _ ht'
  calc
    _ ≤ ((W-T).card:ℝ)*(8*K*(T ∩ W).card) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 8*K*(((W-T).card:ℝ)*(T ∩ W).card) := by ring
    _ ≤ 8*K*((K*T.card)*(K*T.card)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul hw hd (by positivity) (by positivity))) (by positivity)
    _ = _ := by ring

theorem spNext {F : Type} [Field F] [DecidableEq F] (A B T : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K) (hd : ((T+T).card:ℝ) ≤ K*T.card)
    (hBA : B ⊆ A)
    (hcov : ∀ b ∈ B, ∃ X : Finset F, (X.card:ℝ) ≤ 8*K^3 ∧ auditDilate A b ⊆ X+(T-T))
    (z : F) (hz : ¬ Function.Injective (spLin B z)) :
    ((spIm B (z+1)).card:ℝ) ≤ (2:ℝ)^60*K^48*T.card := by
  obtain ⟨⟨b,c⟩,⟨a,d⟩,he,hn⟩ := Function.not_injective_iff.mp hz
  change (b:F) + z * c = (a:F) + z * d at he
  have hcd : (c:F) - d ≠ 0 := by
    intro h
    have : c = d := Subtype.ext (sub_eq_zero.mp h)
    subst d
    exact hn (Prod.ext (Subtype.ext (add_right_cancel he)) rfl)
  choose U hU hsub using fun b : ↥B => hcov b b.property
  let S : Finset ↥B := {a,b,c,d}
  let X := S.biUnion U
  have hK : 0 < K := by linarith
  have hx : (X.card:ℝ) ≤ 1024*K^6 := by
    have hs : (S.card:ℝ) ≤ 4 := by exact_mod_cast (show S.card ≤ 4 from card_le_four)
    calc
      _ ≤ ((∑ i ∈ S, (U i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ i ∈ S, ((U i).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _i ∈ S, 8*K^3 := sum_le_sum (fun i _ => hU i)
      _ = S.card * (8*K^3) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (8*K^6) := by
        exact mul_le_mul hs
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : 3 ≤ 6)) (by norm_num))
          (by positivity) (by norm_num)
      _ ≤ _ := by linarith [show 0 ≤ K^6 by positivity]
  let L := X+(T-T)
  have mem (i : ↥B) (hi : i ∈ S) (x : ↥B) : (i:F) * x ∈ L := by
    have hu : U i ⊆ X := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    exact add_subset_add hu (Subset.refl _) (hsub i (mem_image.mpr ⟨x,hBA x.property,rfl⟩))
  refine le_trans ?_ (ktPack X T K ht hk hd hx)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun u : F => ((c:F)-d) * u) ?_
    (mul_right_injective₀ hcd).injOn
  intro u hu
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hu
  change ((c:F)-d) * ((x:F)+(z+1)*y) ∈ (L+L-L)-(L+L-L)
  have hxy : ((c:F)-d) * ((x:F)+(z+1)*y) =
      ((c:F)*x + (a:F)*y - (b:F)*y) - ((d:F)*x + (d:F)*y - (c:F)*y) := by
    linear_combination (y:F) * he
  rw [hxy]
  have ma := mem a (by simp [S])
  have mb := mem b (by simp [S])
  have mc := mem c (by simp [S])
  have md := mem d (by simp [S])
  exact sub_mem_sub (sub_mem_sub (add_mem_add (mc x) (ma y)) (mb y))
    (sub_mem_sub (add_mem_add (md x) (md y)) (mc y))

theorem gfSpIm {F : Type} [Field F] [DecidableEq F] (B : Finset F) (z : F) :
    spIm B z = B + auditDilate B z := by
  ext t
  constructor
  · intro ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.add_mem_add p.1.property
      (Finset.mem_image_of_mem (fun x => z*x) p.2.property)
  · intro ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(⟨x,hx⟩,⟨v,hv⟩), Finset.mem_univ _, rfl⟩

theorem gfRatio {F : Type} [Field F] (B : Finset F) (z : F) :
    ¬ Function.Injective (spLin B z) ↔
      ∃ x ∈ B, ∃ y ∈ B, ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ z * (u-v) = x-y := by
  rw [Function.not_injective_iff]
  constructor
  · rintro ⟨⟨y,u⟩, ⟨x,v⟩, he, hn⟩
    change y.val + z*u.val = x.val + z*v.val at he
    refine ⟨x, x.property, y, y.property, u, u.property, v, v.property, ?_, ?_⟩
    · intro e
      rw [e] at he
      exact hn (Prod.ext (Subtype.ext (add_right_cancel he)) (Subtype.ext e))
    · linear_combination he
  · rintro ⟨x,hx,y,hy,u,hu,v,hv,hn,he⟩
    refine ⟨(⟨y,hy⟩,⟨u,hu⟩), (⟨x,hx⟩,⟨v,hv⟩), ?_, ?_⟩
    · change y + z*u = x + z*v
      linear_combination he
    · intro e
      exact hn (congrArg (fun p : ↥B × ↥B => p.2.val) e)

theorem gfProd {F : Type} [Field F] [DecidableEq F] (B : Finset F) (x y : F)
    (hx : x ≠ 0) :
    (spIm B (x*y)).card * B.card ≤ (spIm B x).card * (spIm B (-y)).card := by
  have sub : -auditDilate B (x*y) + auditDilate B x ⊆ auditDilate (spIm B (-y)) x := by
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨r,hr,rfl⟩ := Finset.mem_neg.mp hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨b + -y*a, ?_, by ring⟩
    rw [gfSpIm]
    exact Finset.add_mem_add hb (Finset.mem_image_of_mem (fun t => -y*t) ha)
  have ho : (-auditDilate B (x*y) + auditDilate B x).card ≤ (spIm B (-y)).card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  have ht := Finset.ruzsa_triangle_inequality_sub_add_add B
    (auditDilate B x) (-auditDilate B (x*y))
  have hs : (auditDilate B x).card = B.card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ hx)
  rw [sub_neg_eq_add, hs, ← gfSpIm, ← gfSpIm] at ht
  exact ht.trans (Nat.mul_le_mul_left _ ho)

theorem gfSub {F : Type} [Field F] [DecidableEq F] (B : Finset F) (H : ℝ)
    (hb : 2 ≤ B.card) (hp : 0 ≤ H) (h1 : 2*H < (B.card:ℝ)^2)
    (h2 : H^2 < (B.card:ℝ)^3)
    (hstep : ∀ z, ¬ Function.Injective (spLin B z) → ((spIm B (z+1)).card:ℝ) ≤ H) :
    ∃ G : Subfield F, (∀ z, z ∈ G ↔ ¬ Function.Injective (spLin B z)) ∧
      (∀ z ∈ G, ((spIm B z).card:ℝ) ≤ H) := by
  let R : Set F := {z | ¬ Function.Injective (spLin B z)}
  have eq (z : F) (hz : Function.Injective (spLin B z)) :
      ((spIm B z).card:ℝ) = (B.card:ℝ)^2 := by
    rw [spIm, Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Nat.cast_mul, sq]
  have zero : (0:F) ∈ R := by
    obtain ⟨u, hu, v, hv, hn⟩ := Finset.one_lt_card.mp hb
    exact (gfRatio B 0).mpr ⟨u, hu, u, hu, u, hu, v, hv, hn, by simp⟩
  have next (x : F) (hx : x ∈ R) : x+1 ∈ R := by
    intro hi
    have hs := hstep x hx
    rw [eq _ hi] at hs
    linarith only [hs, hp, h1]
  have neg (x : F) (hx : x ∈ R) : -x ∈ R := by
    obtain ⟨a,ha,b,hb,u,hu,v,hv,hn,he⟩ := (gfRatio B x).mp hx
    exact (gfRatio B (-x)).mpr
      ⟨b,hb,a,ha,u,hu,v,hv,hn,by rw [neg_mul, he, neg_sub]⟩
  have inv (x : F) (hx : x ∈ R) : x⁻¹ ∈ R := by
    by_cases h : x = 0
    · simpa [h] using zero
    obtain ⟨a,ha,b,hb,u,hu,v,hv,hn,he⟩ := (gfRatio B x).mp hx
    apply (gfRatio B x⁻¹).mpr
    refine ⟨u,hu,v,hv,a,ha,b,hb,?_,?_⟩
    · exact sub_ne_zero.mp (he ▸ mul_ne_zero h (sub_ne_zero.mpr hn))
    · rw [← he, inv_mul_cancel_left₀ h]
  have bound (x : F) (hx : x ∈ R) : ((spIm B x).card:ℝ) ≤ H := by
    have hs := hstep _ (neg _ (next _ (neg x hx)))
    rwa [show -(-x+1)+1 = x by ring] at hs
  have mul (x y : F) (hx : x ∈ R) (hy : y ∈ R) : x*y ∈ R := by
    by_cases h : x = 0
    · simpa [h] using zero
    intro hi
    have hle : ((spIm B (x*y)).card:ℝ) * B.card ≤
        ((spIm B x).card:ℝ) * (spIm B (-y)).card := by exact_mod_cast gfProd B x y h
    rw [eq _ hi] at hle
    apply h2.not_ge
    rw [show (B.card:ℝ)^3 = (B.card:ℝ)^2 * B.card by ring, sq H]
    exact hle.trans (mul_le_mul (bound x hx) (bound _ (neg y hy)) (Nat.cast_nonneg _) hp)
  have add (x y : F) (hx : x ∈ R) (hy : y ∈ R) : x+y ∈ R := by
    by_cases h : y = 0
    · simpa [h] using hx
    have hs := mul _ y (next _ (mul x _ hx (inv y hy))) hy
    rwa [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h, mul_one] at hs
  let G : Subfield F := {
    carrier := R
    zero_mem' := zero
    one_mem' := by simpa using next 0 zero
    neg_mem' := fun {x} => neg x
    inv_mem' := inv
    mul_mem' := fun {x y} => mul x y
    add_mem' := fun {x y} => add x y
  }
  exact ⟨G, fun _ => Iff.rfl, bound⟩

theorem gfEx {F : Type} [Field F] [DecidableEq F] (A B : Finset F) (K : ℝ)
    (G : Subfield F) (ξ : F) (hξ : ξ ≠ 0) (hBA : B ⊆ A)
    (hb : B.Nonempty) (hne : ∀ b ∈ B, b ≠ 0) (hBG : ∀ b ∈ B, b / ξ ∈ G)
    (hk : 1 ≤ K) (hN : (A.card:ℝ) ≤ 8*K*B.card)
    (ha : ((A+A).card:ℝ) ≤ K*A.card) (hm : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ X : Finset F, (X.card:ℝ) ≤ 64*K^4 ∧
      ∀ a ∈ A, (∃ g : F, g ∈ G ∧ ξ * g = a) ∨ a ∈ X := by
  classical
  have hK : 0 < K := by linarith
  have hbound : K*A.card ≤ 8*K^2*B.card := by
    calc
      _ ≤ K * (8*K*B.card) := mul_le_mul_of_nonneg_left hN hK.le
      _ = _ := by ring
  have hab : ((A+B).card:ℝ) ≤ 8*K^2*B.card :=
    (Nat.cast_le.mpr (card_le_card (add_subset_add_left hBA))).trans (ha.trans hbound)
  obtain ⟨Y,_,hY,hcover⟩ := ruzsa_covering_add hb hab
  let S (i : F) := A.filter fun a => (a-i)/ξ ∈ G ∧ a/ξ ∉ G
  have hprod (i : F) : (S i).card * B.card ≤ (A*A).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p : F × F => p.1 * p.2) ?_ ?_
    · rintro ⟨x,b⟩ hp
      obtain ⟨hx,hb'⟩ := mem_product.mp hp
      exact mul_mem_mul (mem_filter.mp hx).1 (hBA hb')
    · rintro ⟨x,b⟩ hp ⟨y,c⟩ hq he
      obtain ⟨hx,hb'⟩ := mem_product.mp hp
      obtain ⟨hy,hc⟩ := mem_product.mp hq
      obtain ⟨_,hxg,hxout⟩ := mem_filter.mp hx
      obtain ⟨_,hyg,_⟩ := mem_filter.mp hy
      change x*b = y*c at he
      by_cases hbc : b = c
      · subst c
        exact Prod.ext (mul_right_cancel₀ (hne b hb') he) rfl
      exfalso
      apply hxout
      have hg := G.mul_mem (G.sub_mem hyg hxg)
        (G.div_mem (hBG c hc) (G.sub_mem (hBG b hb') (hBG c hc)))
      rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hξ] at hg
      have heq : ((y-i) - (x-i))/ξ * (c/(b-c)) = x/ξ := by
        have hdiff : b-c ≠ 0 := sub_ne_zero.mpr hbc
        field_simp
        linear_combination -he
      rwa [heq] at hg
  have hS (i : F) : ((S i).card:ℝ) ≤ 8*K^2 := by
    have bp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
    apply le_of_mul_le_mul_right _ bp
    exact (show ((S i).card:ℝ) * B.card ≤ (↑(A*A).card:ℝ) by
      exact_mod_cast hprod i).trans (hm.trans hbound)
  refine ⟨Y.biUnion S, ?_, ?_⟩
  · calc
      _ ≤ ((∑ i ∈ Y, (S i).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ i ∈ Y, ((S i).card:ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _i ∈ Y, 8*K^2 := sum_le_sum (fun i _ => hS i)
      _ = Y.card * (8*K^2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 8*K^2 * (8*K^2) := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = _ := by ring
  · intro a ha'
    by_cases h : a/ξ ∈ G
    · exact Or.inl ⟨a/ξ,h,mul_div_cancel₀ a hξ⟩
    right
    obtain ⟨i,hi,d,hd,hid⟩ := mem_add.mp (hcover ha')
    obtain ⟨b,hb',c,hc,hbc⟩ := mem_sub.mp hd
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha',?_,h⟩⟩
    rw [← hid, add_sub_cancel_left, ← hbc, sub_div]
    exact G.sub_mem (hBG b hb') (hBG c hc)

theorem gfReal (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K N Q B : ℝ, 2 ≤ K → 1 ≤ N → 1 ≤ Q → Q^δ < N →
      0 ≤ B → N ≤ 8*K*B → (Q ≤ K^C*N ∨
        (let H := (2:ℝ)^60*K^48*N
         2*H < B^2 ∧ H^2 < B^3 ∧ 2*H ≤ K^C*N ∧ 64*K^4 ≤ K^C ∧ 8*K^3*N ≤ H)) := by
  obtain ⟨t, ht0⟩ : ∃ t : ℕ, 228 ≤ t := ⟨300, by decide⟩
  have ht1 : 0 < t := by omega
  let C := (t:ℝ)/δ + t
  have ht : 0 < (t:ℝ)/δ := by positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro K N Q B hk hn hq hqn _hb hbig
  have hk1 : 1 ≤ K := by linarith only [hk]
  have hK : 0 < K := zero_lt_one.trans_le hk1
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hQ : 0 < Q := zero_lt_one.trans_le hq
  have hpow : K^t ≤ K^C := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk1
    unfold C
    linarith only [ht]
  rcases le_or_gt N (K^t) with hsmall | hlarge
  · left
    have hsmall' : Q < K^((t:ℝ)/δ) := by
      apply (Real.rpow_lt_rpow_iff hQ.le (by positivity) hδ).mp
      rw [← Real.rpow_mul hK.le, div_mul_cancel₀ _ hδ.ne', Real.rpow_natCast]
      exact hqn.trans_le hsmall
    exact hsmall'.le.trans ((Real.rpow_le_rpow_of_exponent_le hk1
      (show (t:ℝ)/δ ≤ C by unfold C; exact le_add_of_nonneg_right (by positivity))).trans (le_mul_of_one_le_right (by positivity) hn))
  right

  have coeff (i j : ℕ) (hij : i+j ≤ 228) : (2:ℝ)^i * K^j ≤ K^t := by
    calc
      _ ≤ K^i * K^j := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hk i) (by positivity)
      _ = K^(i+j) := (pow_add K i j).symm
      _ ≤ _ := pow_le_pow_right₀ hk1 (hij.trans ht0)
  have step (m : ℕ) (U : ℝ) (hm : (8*K)^m*U < N^m) : U < B^m := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (8*K)^m by positivity)
    rw [← mul_pow]
    exact hm.trans_le (pow_le_pow_left₀ hN.le hbig m)
  dsimp only
  generalize hX : (2:ℝ)^60*K^48*N = X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine step 2 (2*X) ?_
    calc
      _ = ((2:ℝ)^67*K^50)*N := by rw [← hX]; ring
      _ ≤ K^t*N := mul_le_mul_of_nonneg_right (coeff 67 50 (by decide)) hN.le
      _ < N*N := mul_lt_mul_of_pos_right hlarge hN
      _ = N^2 := (sq N).symm
  · refine step 3 (X^2) ?_
    calc
      _ = ((2:ℝ)^129*K^99)*N^2 := by rw [← hX]; ring
      _ ≤ K^t*N^2 := mul_le_mul_of_nonneg_right (coeff 129 99 (by decide)) (sq_nonneg _)
      _ < N*N^2 := mul_lt_mul_of_pos_right hlarge (by positivity)
      _ = N^3 := by ring
  · calc
      _ = ((2:ℝ)^61*K^48)*N := by rw [← hX]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((coeff 61 48 (by decide)).trans hpow) hN.le
  · rw [show (64:ℝ) = 2^6 by norm_num]
    exact (coeff 6 4 (by decide)).trans hpow
  · rw [← hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (pow_le_pow_right₀ hk1 (by decide))
      (by positivity) (by positivity)) hN.le

theorem gfEnergy {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (G : Subfield F) [Fintype ↥G] (B : Finset F) (H : ℝ) (hH : 0 ≤ H) (hi : ∀ z ∈ G, ((spIm B z).card:ℝ) ≤ H) :
    min ((B.card:ℝ)^2) (Fintype.card ↥G:ℝ) ≤ 2*H := by
  classical
  let N := Fintype.card (↥B × ↥B)
  let Q := Fintype.card ↥G
  let L (z : ↥G) := spLin B (z:F)
  have unique (x y : ↥B × ↥B) (hxy : x ≠ y) :
      (univ.filter (fun z => L z x = L z y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro z hz w hw
    have ez := (Finset.mem_filter.mp hz).2
    have ew := (Finset.mem_filter.mp hw).2
    unfold L spLin at ez ew
    have ne : x.2.val ≠ y.2.val := by
      intro e
      rw [e] at ez
      exact hxy (Prod.ext (Subtype.ext (add_right_cancel ez)) (Subtype.ext e))
    apply Subtype.ext
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination ez - ew
  let fib (z : ↥G) (a : F) := (univ.filter (fun y => L z y = a)).card
  let E (z : ↥G) := ∑ x, fib z (L z x)
  have cs (z : ↥G) : N^2 ≤ (spIm B (z:F)).card * E z := by
    have he : (∑ a ∈ univ.image (L z), (fib z a)^2) = E z := by
      have h := Finset.sum_fiberwise_of_maps_to' (s := univ) (t := univ.image (L z))
        (g := L z) (fun x hx => mem_image_of_mem (L z) hx) (fib z)
      simpa only [sum_const, smul_eq_mul, sq, E, fib] using h
    have hh : N = ∑ a ∈ univ.image (L z), fib z a := by
      simpa only [card_univ] using card_eq_sum_card_image (L z) univ
    rw [hh, ← he]
    simpa [spIm, L] using Finset.sum_mul_sq_le_sq_mul_sq (univ.image (L z))
      (fun _ => (1:ℕ)) (fib z)
  have row (x : ↥B × ↥B) : (∑ z, fib z (L z x)) ≤ N+Q := by
    have h (y : ↥B × ↥B) : (∑ z, if L z y = L z x then 1 else 0) ≤
        1 + if y = x then Q else 0 := by
      by_cases hy : y = x
      · subst y
        simp [Q]
      · simpa only [hy, ite_false, add_zero, ← Finset.sum_filter, sum_const,
          smul_eq_mul, mul_one] using unique y x hy
    unfold fib
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun y _ => h y).trans (by simp [sum_add_distrib, N])
  have total : (∑ z, E z) ≤ N * (N+Q) := by
    unfold E
    rw [Finset.sum_comm]
    simpa only [sum_const, smul_eq_mul, card_univ] using Finset.sum_le_sum
      (s := univ) (fun x _ => row x)
  have bound : (Q:ℝ) * N^2 ≤ H * (N * ((N:ℝ)+Q)) := by
    calc
      _ = ∑ _z : ↥G, (N:ℝ)^2 := by simp [Q]
      _ ≤ ∑ z, H * (E z : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        exact (show (N:ℝ)^2 ≤ (spIm B (z:F)).card * (E z : ℝ) by exact_mod_cast cs z).trans
          (mul_le_mul_of_nonneg_right (hi z z.property) (Nat.cast_nonneg (E z)))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hH
        rw [← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_mul]
        exact Nat.cast_le.mpr total
  have eq : (B.card:ℝ)^2 = N := by simp [N, Fintype.card_prod, sq]
  rw [eq]
  change min (N:ℝ) Q ≤ 2*H
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (Fintype.card_pos (α := ↥G))
  rcases eq_or_ne N 0 with hz | hn
  · exact (min_le_left _ _).trans (by rw [hz,Nat.cast_zero]; linarith only [hH])
  have hN : 0 < (N:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have key : (N:ℝ) * Q ≤ H * (N + (Q:ℝ)) := by
    apply le_of_mul_le_mul_left _ hN
    linarith only [bound]
  rcases le_total (N:ℝ) Q with h | h
  · apply (min_le_left _ _).trans
    apply le_of_mul_le_mul_right _ hQ
    linarith only [key, mul_le_mul_of_nonneg_left h hH]
  · apply (min_le_right _ _).trans
    apply le_of_mul_le_mul_right _ hN
    linarith only [key, mul_le_mul_of_nonneg_left h hH]

theorem spCover {F : Type} [Field F] [DecidableEq F] (T W : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hd : ((W-T).card:ℝ) ≤ 8*K^3*T.card) :
    ∃ X : Finset F, (X.card:ℝ) ≤ 8*K^3 ∧ W ⊆ X+(T-T) := by
  have hi : ((W + -T).card:ℝ) ≤ 8*K^3*(-T).card := by
    rw [← sub_eq_add_neg, Finset.card_neg]
    exact hd
  obtain ⟨X,_,hc,hs⟩ := Finset.ruzsa_covering_add (show (-T).Nonempty by simpa) hi
  refine ⟨X,hc,hs.trans (Finset.add_subset_add (Finset.Subset.refl _) ?_)⟩
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_neg.mp hu
  obtain ⟨w,hw,rfl⟩ := Finset.mem_neg.mp hv
  exact Finset.mem_sub.mpr ⟨w,hw,y,hy,by ring⟩

theorem gfLine {F : Type} [Field F] [DecidableEq F] (A B : Finset F)
    (ξ b : F) (hξ : ξ ≠ 0) (hBA : B ⊆ A)
    (h : ((auditDilate A b - auditDilate A ξ).card:ℝ) < (B.card:ℝ)^2) :
    ¬ Function.Injective (spLin B (-(b / ξ))) := by
  intro hinj
  have hi : (spIm B (-(b / ξ))).card ≤ (auditDilate A b - auditDilate A ξ).card := by
    refine card_le_card_of_injOn (fun u => (-ξ) * u) ?_
      (mul_right_injective₀ (neg_ne_zero.mpr hξ)).injOn
    intro x hx
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_sub.mpr ⟨b * v.val,mem_image.mpr ⟨v.val,hBA v.property,rfl⟩,
      ξ * u.val,mem_image.mpr ⟨u.val,hBA u.property,rfl⟩,by
        simp only [spLin]; field_simp; ring⟩
  rw [spIm,card_image_of_injective _ hinj] at hi
  simp [Fintype.card_prod] at hi
  exact not_le.mpr h (by rw [pow_two]; exact_mod_cast hi)

theorem gfSize {F : Type} [Field F] [Fintype F] [DecidableEq F] (G : Subfield F)
    (B : Finset F) (H : ℝ) (hp : 0 ≤ H) (hb : 2*H < (B.card:ℝ)^2)
    (hi : ∀ z ∈ G, ((spIm B z).card:ℝ) ≤ H) : (Nat.card G:ℝ) ≤ 2*H := by
  classical
  let _ : Fintype ↥G := Fintype.ofFinite _
  have h := gfEnergy G B H hp hi
  rw [Nat.card_eq_fintype_card]
  exact (min_le_iff.mp h).resolve_left (not_le.mpr hb)

theorem gfAll {F : Type} [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K C : ℝ) (hk : 0 ≤ K)
    (h : (Fintype.card F:ℝ) ≤ K^C*A.card) :
    ∃ (G : Subfield F) (ξ : F) (X : Finset F),
      (Nat.card G:ℝ) ≤ K^C*A.card ∧ ξ ≠ 0 ∧ (X.card:ℝ) ≤ K^C ∧
      ∀ a ∈ A, (∃ g : F, g ∈ G ∧ ξ*g = a) ∨ a ∈ X := by
  refine ⟨⊤,1,∅,?_,one_ne_zero,?_,fun a _ => Or.inl ⟨a,by simp,one_mul a⟩⟩
  · have hle := Nat.card_le_card_of_injective (fun x : ↥(⊤ : Subfield F) => (x:F))
      Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := F)] at hle
    exact le_trans (Nat.cast_le.mpr hle) h
  · simpa using Real.rpow_nonneg (show 0 ≤ K by positivity) C

theorem prove_claim_11 : claim_11 := by
  intro δ hδ _
  obtain ⟨C,hC,hr⟩ := gfReal δ hδ
  refine ⟨C,2,hC,by norm_num,?_⟩
  intro F _ _ _ A K hk2 hN ha hm
  change ((A+A).card:ℝ) ≤ K*A.card at ha
  change ((A*A).card:ℝ) ≤ K*A.card at hm
  have hk : 1 ≤ K := by linarith
  have hq : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hn : (1:ℝ) < A.card := (Real.one_lt_rpow hq hδ).trans hN
  have h2 : 2 ≤ A.card := by exact_mod_cast (show 1 < A.card by exact_mod_cast hn)
  obtain ⟨a,_,ha0,B,hBA,hB,hinter⟩ := ktAnchor A K h2 hk hm
  rcases hr K A.card (Fintype.card F) B.card hk2 hn.le hq.le hN (by positivity) hB with h | h
  · exact gfAll A K C (by linarith) h
  obtain ⟨H,hH,hleH,hs,htwo,hsize,hx,hl⟩ :
      ∃ H : ℝ, 1 ≤ H ∧ (2:ℝ)^60*K^48*A.card ≤ H ∧
        2*H < (B.card:ℝ)^2 ∧ H^2 < (B.card:ℝ)^3 ∧ 2*H ≤ K^C*A.card ∧
        64*K^4 ≤ K^C ∧ 8*K^3*A.card ≤ H := by
    refine ⟨(2:ℝ)^60*K^48*A.card,?_,le_rfl,h⟩
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)) hn.le
  have htwoB : 2 ≤ B.card := by
    by_contra! h0
    have h1 : (B.card:ℝ) ≤ 1 := by exact_mod_cast (by omega : B.card ≤ 1)
    have hbs : (B.card:ℝ)^2 ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) h1
    exact not_le.mpr hs (hbs.trans (by linarith only [hH]))
  let T := auditDilate A a
  have teq : T.card = A.card := (ktScale A a ha0 K ha).1
  have ht : T.Nonempty := Finset.card_pos.mp (by omega)
  have hd : ((T+T).card:ℝ) ≤ K*T.card := by
    rw [teq]
    exact (ktScale A a ha0 K ha).2
  have hcomp (b) (hb : b ∈ B) : ((auditDilate A b - T).card:ℝ) ≤ 8*K^3*T.card := by
    obtain ⟨hb0,hi⟩ := hinter b hb
    apply ktCompare T _ K ht hk hd
    · rw [teq]
      exact (ktScale A b hb0 K ha).2
    · rw [teq]
      exact hi
  have hstep (z : F) (hz : ¬ Function.Injective (spLin B z)) :
      ((spIm B (z+1)).card:ℝ) ≤ H := by
    have HH := spNext A B T K ht hk hd hBA
      (fun b hb => spCover T _ K ht (hcomp b hb)) z hz
    rw [teq] at HH
    exact HH.trans hleH
  have hp : 0 ≤ H := le_trans zero_le_one hH
  obtain ⟨G,hG,hi⟩ := gfSub B H htwoB hp hs htwo hstep
  have hBG (b) (hb : b ∈ B) : b / a ∈ G := by
    rw [← neg_neg (b/a)]
    apply G.neg_mem
    apply (hG _).mpr
    apply gfLine A B a b ha0 hBA
    have hle := hcomp b hb
    rw [teq] at hle
    exact lt_of_le_of_lt (hle.trans hl) (lt_of_le_of_lt (by linarith only [hp] : H ≤ 2*H) hs)
  obtain ⟨X,hh,he⟩ := gfEx A B K G a ha0 hBA (card_pos.mp (by omega))
    (fun b hb => (hinter b hb).1) hBG hk hB ha hm
  exact ⟨G,a,X,(gfSize G B H hp hs hi).trans hsize,ha0,hh.trans hx,he⟩

end Sub.S10984
