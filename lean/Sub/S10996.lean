import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10996

open Audit.A4247 Finset
open scoped Pointwise Classical

abbrev SzSpace (F : Type) [Field F] := Submodule F (Fin 3 → F)
noncomputable def szDeg {F : Type} [Field F] (M : Finset (SzSpace F)) (p : SzSpace F) : ℝ :=
  ((M.filter (fun l => p ≤ l)).card : ℝ)

def SzCorners {F : Type} [Field F] (G M : Finset (SzSpace F)) (u v : SzSpace F) (s K : ℝ) : Prop :=
  s^2 / K^5 ≤ G.card ∧ szDeg M u ≤ K^2*s ∧ szDeg M v ≤ K^2*s ∧
  ∀ p ∈ G, p ≠ u ∧ p ≠ v ∧ (∃ l ∈ M, u ≤ l ∧ p ≤ l) ∧
    (∃ l ∈ M, v ≤ l ∧ p ≤ l) ∧ (∀ l ∈ M, u ≤ l → v ≤ l → ¬ p ≤ l) ∧
    s/K^2 ≤ szDeg M p

def SzChart {F : Type} [Field F] (G M : Finset (SzSpace F)) (u : SzSpace F)
    (x y : SzSpace F → F) : Prop :=
  Set.InjOn (fun p => (x p,y p)) ↑G ∧
  ∀ l ∈ M, ¬ u ≤ l →
    (∀ p ∈ G, p ≤ l → ∀ r ∈ G, r ≤ l → y p = y r → p = r) ∧
    ∀ p ∈ G, p ≤ l → ∀ r ∈ G, r ≤ l → ∀ w ∈ G, w ≤ l → ∀ t : F,
      y w = (1-t)*y p + t*y r → x w = (1-t)*x p + t*x r

noncomputable def szHits {F : Type} [Field F] [DecidableEq F]
    (A : Finset F) (t y : F) : ℝ :=
  ((A.filter (fun x => (1-t)*x+t*y ∈ A)).card:ℝ)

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

theorem spEnergy {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (B : Finset F) (H : ℝ) (hH : 0 ≤ H) (hi : ∀ z, ((spIm B z).card:ℝ) ≤ H) :
    min ((B.card:ℝ)^2) (Fintype.card F:ℝ) ≤ 2*H := by
  classical
  let N := Fintype.card (↥B × ↥B)
  let Q := Fintype.card F
  let L := spLin B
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
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination ez - ew
  let fib (z : F) (a : F) := (univ.filter (fun y => L z y = a)).card
  let E (z : F) := ∑ x, fib z (L z x)
  have cs (z : F) : N^2 ≤ (spIm B z).card * E z := by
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
      _ = ∑ _z : F, (N:ℝ)^2 := by simp [Q]
      _ ≤ ∑ z, H * (E z : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        exact (show (N:ℝ)^2 ≤ (spIm B z).card * (E z : ℝ) by exact_mod_cast cs z).trans
          (mul_le_mul_of_nonneg_right (hi z) (Nat.cast_nonneg (E z)))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hH
        rw [← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_mul]
        exact Nat.cast_le.mpr total
  have eq : (B.card:ℝ)^2 = N := by simp [N, Fintype.card_prod, sq]
  rw [eq]
  change min (N:ℝ) Q ≤ 2*H
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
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

theorem spInc {q : ℕ} [Fact q.Prime] (B : Finset (ZMod q)) (H : ℝ)
    (hb : (B.card:ℝ) ≤ H) (hbig : H < (B.card:ℝ)^2)
    (hstep : ∀ z, ¬ Function.Injective (spLin B z) → ((spIm B (z+1)).card:ℝ) ≤ H) :
    ∀ z, ((spIm B z).card:ℝ) ≤ H := by
  have aux (n : ℕ) : ((spIm B n).card:ℝ) ≤ H := by
    induction n with
    | zero =>
      refine le_trans ?_ hb
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
      simp [spLin]
    | succ n ih =>
      rw [Nat.cast_succ]
      apply hstep
      intro hinj
      rw [spIm,Finset.card_image_of_injective _ hinj] at ih
      simp [Fintype.card_prod] at ih
      exact not_le.mpr hbig (by simpa [pow_two] using ih)
  intro z
  simpa only [ZMod.natCast_zmod_val] using aux z.val

theorem spFinal {q : ℕ} [Fact q.Prime] (B : Finset (ZMod q)) (H : ℝ)
    (hb : (B.card:ℝ) ≤ H)
    (hstep : ∀ z, ¬ Function.Injective (spLin B z) → ((spIm B (z+1)).card:ℝ) ≤ H) :
    min ((B.card:ℝ)^2) (q:ℝ) ≤ 2*H := by
  have hp : 0 ≤ H := le_trans (by positivity) hb
  by_cases htiny : ((B.card:ℝ)^2) ≤ H
  · exact (min_le_left _ _).trans (htiny.trans (by linarith))
  have hh := spInc B H hb (not_le.mp htiny) hstep
  simpa only [ZMod.card] using spEnergy B H hp hh

theorem szDrop {ι : Type} (I : Finset ι) (f : ι → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    (∑ i ∈ I, f i) ≤ (∑ i ∈ I.filter (fun j => b ≤ f j), f i) + I.card * b := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => b ≤ f i) f]
  apply add_le_add le_rfl
  refine le_trans (Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hb

theorem szAvg {ι : Type} (I : Finset ι) (f : ι → ℝ) (b S : ℝ) (hb : 0 < b) (hs : 0 < S)
    (hi : (I.card:ℝ) ≤ S) (h : b*S ≤ ∑ i ∈ I, f i) :
    ∃ i ∈ I, b ≤ f i := by
  have hn : I.Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at h
    exact not_le.mpr (mul_pos hb hs) h
  apply Finset.exists_le_of_sum_le (f := fun _ => b) hn
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hi hb.le).trans h

def SzUnique {F : Type} [Field F] (P L : Finset (SzSpace F)) : Prop :=
  ∀ p ∈ P, ∀ r ∈ P, ∀ l ∈ L, ∀ m ∈ L, p ≤ l → p ≤ m → r ≤ l → r ≤ m → p = r ∨ l = m

theorem szUnique {F : Type} [Field F] (P L : Finset (SzSpace F))
    (hp : ∀ p ∈ P, Module.finrank F p = 1) (hl : ∀ l ∈ L, Module.finrank F l = 2) :
    SzUnique P L := by
  intro p h₁ r h₂ l h₃ m h₄ hpl hpm hrl hrm
  by_cases hh : p = r
  · exact Or.inl hh
  right
  have ht : p < p ⊔ r := lt_of_le_of_ne le_sup_left (fun he => hh
    (Submodule.eq_of_le_of_finrank_le (show r ≤ p by rw [he]; exact le_sup_right)
      (by rw [hp p h₁,hp r h₂])).symm)
  have h := Submodule.finrank_lt_finrank_of_lt ht
  rw [hp p h₁] at h
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hpl hrl) (by rw [hl l h₃]; exact h)).symm.trans
    (Submodule.eq_of_le_of_finrank_le (sup_le hpm hrm) (by rw [hl m h₄]; exact h))

theorem szPair {ι F : Type} [DecidableEq F] (M : Finset ι) (B : Finset F)
    (W : ι → Finset F) (H S s : ℝ) (hs : 0 < s) (hH : 4 ≤ H) (hS : 0 < S)
    (hm : (M.card:ℝ) ≤ s^2) (hB : (B.card:ℝ) ≤ S) (hw : ∀ l ∈ M, W l ⊆ B)
    (ht : 2*H*s^2 ≤ ∑ l ∈ M, ((W l).card:ℝ)) :
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ H^3*s^2/(4*S^2) ≤
      ∑ l ∈ M.filter (fun l => u ∈ W l ∧ v ∈ W l), (((W l) \ {u,v}).card:ℝ) := by
  let m (l) := ((W l).card:ℝ)
  let T := M.filter (fun l => H ≤ m l)
  have h0 : 0 < H := by linarith
  have hmass : H*s^2 ≤ ∑ l ∈ T, m l := by
    have h := szDrop M m H h0.le
    change (∑ l ∈ M, m l) ≤ (∑ l ∈ T, m l) + M.card * H at h
    change 2*H*s^2 ≤ ∑ l ∈ M, m l at ht
    linarith only [ht,h,mul_le_mul_of_nonneg_right hm h0.le]
  let U (C : Finset F) := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  let f (p : F × F) (l : ι) : ℝ :=
    if p.1 ∈ W l ∧ p.2 ∈ W l then (((W l) \ {p.1,p.2}).card:ℝ) else 0
  have hrow (l) (hl : l ∈ T) : H^2/4 * m l ≤ ∑ p ∈ U B, f p l := by
    have hc := (Finset.mem_filter.mp hl).2
    have hsub := hw l (Finset.mem_filter.mp hl).1
    have hsU : U (W l) ⊆ U B := fun _ h => Finset.mem_filter.mpr
      ⟨Finset.product_subset_product hsub hsub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
    have hcard : (U (W l)).card + (W l).card = (W l).card * (W l).card := by
      have he : U (W l) = (W l).offDiag := by ext p; simp [U,and_assoc]
      rw [he,Finset.offDiag_card]
      exact Nat.sub_add_cancel (by nlinarith)
    have hbound : (m l)*(H/2) ≤ ((U (W l)).card:ℝ) := by
      have hh : ((U (W l)).card:ℝ) + m l = m l * m l := by unfold m; exact_mod_cast hcard
      nlinarith
    calc
      _ = m l * (H/2) * (H/2) := by ring
      _ ≤ ∑ _p ∈ U (W l), H/2 := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr
      _ ≤ ∑ p ∈ U (W l), f p l := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hh := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        unfold f
        rw [ite_eq_left hh]
        have hh' : m l ≤ (((W l) \ {p.1,p.2}).card:ℝ) + 2 := by
          unfold m
          exact_mod_cast (Finset.card_le_card_sdiff_add_card.trans
            (Nat.add_le_add_left (Finset.card_le_two (a:=p.1) (b:=p.2)) _))
        linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsU
        (fun p _ _ => by unfold f; split <;> positivity)
  have hall : H^3*s^2/(4*S^2) * S^2 ≤ ∑ p ∈ U B, ∑ l ∈ M, f p l := by
    rw [Finset.sum_comm]
    calc
      _ = H^2/4 * (H*s^2) := by field_simp
      _ ≤ H^2/4 * ∑ l ∈ T, m l := by gcongr
      _ ≤ ∑ l ∈ T, ∑ p ∈ U B, f p l := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hrow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l _ _ => Finset.sum_nonneg fun p _ => by unfold f; split <;> positivity)
  have hU : ((U B).card:ℝ) ≤ S^2 := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    rw [Finset.card_product,Nat.cast_mul, sq]; gcongr
  obtain ⟨⟨u,v⟩,hp,hh⟩ := szAvg (U B) (fun p => ∑ l ∈ M, f p l)
    _ _ (by positivity) (by positivity) hU hall
  obtain ⟨hp,hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  refine ⟨u,hu,v,hv,hne,?_⟩
  simpa only [Finset.sum_filter,f] using hh

theorem szEncode {F ι : Type} [Field F] [DecidableEq F] (A T : Finset F) (J : Finset ι)
    (U : ι → Finset F) (a b : ι → F) (r : F → F) (hr : Function.Injective r)
    (h : ∀ l ∈ J, a l ∈ A ∧ b l ∈ A ∧ ∀ y ∈ U l, r y ∈ T ∧ (1-r y)*a l + r y*b l ∈ A)
    (hu : ∀ l ∈ J, ∀ m ∈ J, a l = a m → b l = b m → l=m) :
    (∑ l ∈ J, ((U l).card:ℝ)) ≤ ∑ y ∈ A, ∑ t ∈ T, szHits A t y := by
  let W (y : F) := T.sigma (fun t => A.filter fun x => (1-t)*x+t*y ∈ A)
  let f : (Σ _l : ι, F) → (Σ _y : F, Σ _t : F, F) :=
    fun z => ⟨b z.1,r z.2,a z.1⟩
  have hc : (J.sigma U).card ≤ (A.sigma W).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨l,y⟩ hy
      obtain ⟨hl,hy⟩ := Finset.mem_sigma.mp hy
      obtain ⟨ha,hb,hs⟩ := h l hl
      exact Finset.mem_sigma.mpr ⟨hb,Finset.mem_sigma.mpr
        ⟨(hs y hy).1,Finset.mem_filter.mpr ⟨ha,(hs y hy).2⟩⟩⟩
    · rintro ⟨l,y⟩ hy ⟨m,z⟩ hz he
      have hh := congrArg (fun z : (Σ _y : F, Σ _t : F, F) => (z.1,z.2.1,z.2.2)) he
      simp only [f,Prod.mk.injEq] at hh
      have hl := hu l (Finset.mem_sigma.mp hy).1 m (Finset.mem_sigma.mp hz).1 hh.2.2 hh.1
      have hyz := hr hh.2.1
      subst m z
      rfl
  simpa only [W,szHits,Finset.card_sigma,Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr hc

noncomputable def szRows {F : Type} [Field F] [DecidableEq F] (G : Finset (SzSpace F))
    (y : SzSpace F → F) (l : SzSpace F) := (G.filter (fun p => p ≤ l)).image y

theorem szTriple {F : Type} [Field F] [DecidableEq F] (G M : Finset (SzSpace F))
    (u : SzSpace F) (x y : SzSpace F → F) (hu : SzUnique G M) (hc : SzChart G M u x y)
    (i j : F) (hij : i ≠ j) (J : Finset (SzSpace F)) (hJ : J ⊆ M)
    (hL : ∀ l ∈ J, ¬ u ≤ l ∧ i ∈ szRows G y l ∧ j ∈ szRows G y l) :
    ∃ T : Finset F, T.card ≤ (G.image y).card ∧ (∀ t ∈ T, t ≠ 0 ∧ t ≠ 1) ∧
      (∑ l ∈ J, ((szRows G y l \ {i,j}).card:ℝ)) ≤
        ∑ b ∈ G.image x, ∑ t ∈ T, szHits (G.image x) t b := by
  let r := fun z : F => (z-i)/(j-i)
  have hji := sub_ne_zero.mpr (Ne.symm hij)
  have hr : Function.Injective r := fun z w h =>
    sub_left_inj.mp ((div_left_inj₀ hji).mp h)
  let T := ((G.image y) \ {i,j}).image r
  refine ⟨T,Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset),?_,?_⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    have h := (Finset.mem_sdiff.mp hz).2
    simp at h
    exact ⟨div_ne_zero (sub_ne_zero.mpr h.1) hji, fun e => h.2 (sub_left_inj.mp
      ((div_eq_one_iff_eq hji).mp e))⟩
  have get (z : F) (l : SzSpace F) (hz : z ∈ szRows G y l) :
      ∃ p ∈ G, p ≤ l ∧ y p = z := by
    obtain ⟨p,hp,hz⟩ := Finset.mem_image.mp hz
    exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,hz⟩
  choose! a ha hla hya using fun l (hl : l ∈ J) => get i l (hL l hl).2.1
  choose! b hb hlb hyb using fun l (hl : l ∈ J) => get j l (hL l hl).2.2
  apply szEncode _ _ J _ (fun l => x (a l)) (fun l => x (b l)) r hr
  · intro l hl
    refine ⟨Finset.mem_image_of_mem _ (ha l hl),Finset.mem_image_of_mem _ (hb l hl),?_⟩
    intro z hz
    obtain ⟨hz,hne⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨p,hp,hpl,hy⟩ := get z l hz
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨p,hp,hy⟩,hne⟩),Finset.mem_image.mpr ⟨p,hp,?_⟩⟩
    apply (hc.2 l (hJ hl) (hL l hl).1).2 (a l) (ha l hl) (hla l hl)
      (b l) (hb l hl) (hlb l hl) p hp hpl
    rw [hya l hl,hyb l hl,hy]
    unfold r
    field_simp
    ring
  · intro l hl m hm h₁ h₂
    have hA : a l = a m := hc.1 (ha l hl) (ha m hm)
      (Prod.ext h₁ ((hya l hl).trans (hya m hm).symm))
    have hB : b l = b m := hc.1 (hb l hl) (hb m hm)
      (Prod.ext h₂ ((hyb l hl).trans (hyb m hm).symm))
    have hn : a l ≠ b l := fun h =>
      hij ((hya l hl).symm.trans ((congrArg y h).trans (hyb l hl)))
    exact (hu _ (ha l hl) _ (hb l hl) l (hJ hl) m (hJ hm)
      (hla l hl) (hA.symm ▸ hla m hm) (hlb l hl) (hB.symm ▸ hlb m hm)).resolve_left hn

theorem szMass {F : Type} [Field F] [DecidableEq F]
    (G M : Finset (SzSpace F)) (u v : SzSpace F) (x y : SzSpace F → F) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^12 ≤ s) (hu : SzUnique (insert u G) M) (hc : SzChart G M u x y)
    (hd : SzCorners G M u v s K) :
    2*(s/K^8)*s^2 ≤ ∑ l ∈ M.filter (fun l => ¬ u ≤ l), ((szRows G y l).card:ℝ) := by
  let M' := M.filter (fun l => ¬ u ≤ l)
  have hk : 1 ≤ K := by linarith
  have h0 : 0 < K := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₄ : 4*K^2 ≤ s := by
    calc
      _ ≤ K*K^2 := by gcongr; linarith
      _ = K^3 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hk (by decide : 3 ≤ 12)).trans hs
  have hrow (p) (hp : p ∈ G) : s/(2*K^2) ≤ szDeg M' p := by
    have hf := hd.2.2.2 p hp
    let A := M.filter (fun l => p ≤ l)
    have ht : (A.filter (fun l => u ≤ l)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro l hl m hm
      obtain ⟨hl,hul⟩ := Finset.mem_filter.mp hl
      obtain ⟨hm,hum⟩ := Finset.mem_filter.mp hm
      obtain ⟨hl,hpl⟩ := Finset.mem_filter.mp hl
      obtain ⟨hm,hpm⟩ := Finset.mem_filter.mp hm
      exact (hu p (Finset.mem_insert_of_mem hp) u (Finset.mem_insert_self ..) l hl m hm hpl hpm hul hum).resolve_left hf.1
    have he : A.filter (fun l => ¬ u ≤ l) = M'.filter (fun l => p ≤ l) := by
      ext; simp [M',A,and_left_comm,and_comm]
    have hcard := Finset.card_filter_add_card_filter_not (s:=A) (fun l => u ≤ l)
    rw [he] at hcard
    have hh : szDeg M p ≤ 1 + szDeg M' p := by
      unfold szDeg; exact_mod_cast (show A.card ≤ 1+(M'.filter (fun l => p ≤ l)).card by omega)
    have h := hf.2.2.2.2.2.trans hh
    have hl : 2 ≤ s/K^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [mul_comm (2:ℝ),← div_div]; linarith
  have hi : 2*(s/K^8)*s^2 ≤ (G.card:ℝ)*(s/(2*K^2)) := by
    calc
      _ ≤ (s^2/K^5)*(s/(2*K^2)) := by
        field_simp
        nlinarith
      _ ≤ _ := by gcongr;exact hd.1
  refine hi.trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  change _ = ∑ l ∈ M', _
  simp only [szDeg, ← Finset.sum_boole]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hl,hul⟩ := Finset.mem_filter.mp hl
  rw [Finset.sum_boole,szRows,Finset.card_image_of_injOn]
  intro p hp r hr h
  obtain ⟨hp,hpl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,hrl⟩ := Finset.mem_filter.mp hr
  exact (hc.2 l hl hul).1 p hp hpl r hr hrl h

theorem szChartStep {F : Type} [Field F] [DecidableEq F]
    (G M : Finset (SzSpace F)) (u v : SzSpace F) (x y : SzSpace F → F) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^12 ≤ s) (hu : SzUnique (insert u G) M) (hc : SzChart G M u x y)
    (hd : SzCorners G M u v s K) (hm : (M.card:ℝ) ≤ s^2) (hy : ((G.image y).card:ℝ) ≤ K^2*s) :
    ∃ T : Finset F, (T.card:ℝ) ≤ K^2*s ∧ (∀ t ∈ T, t ≠ 0 ∧ t ≠ 1) ∧
      (1/K^35)*(K^2*s)^3 ≤ ∑ b ∈ G.image x, ∑ t ∈ T, szHits (G.image x) t b := by
  have hk : 1 ≤ K := by linarith
  have h0 : 0 < K := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₄ : 4 ≤ s/K^8 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ K*K^8 := by gcongr; linarith
      _ = K^9 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hk (by decide : 9 ≤ 12)).trans hs
  let M' := M.filter (fun l => ¬ u ≤ l)
  have hm' : (M'.card:ℝ) ≤ s^2 := (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hm
  obtain ⟨i,_,j,_,hij,h⟩ := szPair M' (G.image y) (szRows G y) _ _ s hs' h₄ (by positivity)
    hm' hy (fun l _ => Finset.image_mono y (Finset.filter_subset _ _))
    (szMass G M u v x y s K hK hs hu hc hd)
  let J := M'.filter (fun l => i ∈ szRows G y l ∧ j ∈ szRows G y l)
  have hU : SzUnique G M := fun p hp r hr =>
    hu p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr)
  obtain ⟨T,ht,ht',hh⟩ := szTriple G M u x y hU hc i j hij J
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (by
      intro l hl
      obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hl
      exact ⟨(Finset.mem_filter.mp hl).2,hp⟩)
  refine ⟨T,(Nat.cast_le.mpr ht).trans hy,ht',le_trans ?_ (h.trans hh)⟩
  field_simp
  linarith

noncomputable def c4Deg {X Y : Type} (B : Finset Y) (R : X → Y → Prop) (a : X) : ℝ :=
  (B.filter (R a)).card

noncomputable def c4Sum {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) : ℝ :=
  ∑ a ∈ A, c4Deg B R a

def c4Free {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ u ∈ B, ∀ v ∈ B, R a u → R a v → R b u → R b v → a = b ∨ u = v

noncomputable def c4Nbr {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    (a : X) : Finset X := A.filter fun r => r ≠ a ∧ ∃ b ∈ B, R a b ∧ R r b

theorem c4DegSum {X Y : Type} (B : Finset Y) (R : X → Y → Prop) (a : X) :
    c4Deg B R a = ∑ b ∈ B, if R a b then (1:ℝ) else 0 := by
  rw [sum_boole]
  rfl

theorem c4SumFlip {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) :
    c4Sum A B R = c4Sum B A (fun b a => R a b) := by
  simp only [c4Sum, c4DegSum]
  rw [sum_comm]

theorem c4SumInc {F : Type} [Field F] (P L : Finset (SzSpace F)) :
    (auditProjectiveIncidences P L : ℝ) = c4Sum P L (· ≤ ·) := by
  simp only [c4Sum, c4DegSum, auditProjectiveIncidences]
  rw [← sum_boole (s := P.product L) (p := fun z => z.1 ≤ z.2) (R := ℝ)]
  exact sum_product P L (fun z => if z.1 ≤ z.2 then (1:ℝ) else 0)

theorem c4CS {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) :
    (c4Sum A B R)^2 ≤ (A.card:ℝ) * ∑ a ∈ A, (c4Deg B R a)^2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, c4Sum] using
    Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (c4Deg B R)

theorem c4Energy {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    (hc : c4Free A B R) :
    ∑ b ∈ B, (c4Deg A (fun b a => R a b) b)^2 ≤
      (∑ a ∈ A, ((c4Nbr A B R a).card:ℝ)) + c4Sum A B R := by
  let f (a : X) (b : Y) : ℝ := if R a b then 1 else 0
  have e (b : Y) : (c4Deg A (fun b a => R a b) b)^2 =
      ∑ a ∈ A, ∑ r ∈ A, f a b * f r b := by
    rw [c4DegSum,sq,Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  simp_rw [e]
  rw [sum_comm, c4Sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [sum_comm]
  unfold c4Nbr
  rw [← sum_boole, ← (sum_ite_eq' A a (fun _ => c4Deg B R a)).trans (ite_eq_left ha), ← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  by_cases h : r = a
  · subst r
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,ite_true,zero_add,c4DegSum]
    refine sum_le_sum fun b _ => ?_
    by_cases h : R a b <;> simp [f,h]
  let S := B.filter fun b => R a b ∧ R r b
  have count : ∑ b ∈ B, f a b * f r b = (S.card:ℝ) := by
    unfold S
    rw [← sum_boole]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha' : R a b <;> by_cases hr' : R r b <;> simp [f,ha',hr']
  rw [count]
  by_cases hs : ∃ b ∈ B, R a b ∧ R r b
  · have one : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨hub,hau,hru⟩ := mem_filter.mp hu
      obtain ⟨hvb,hav,hrv⟩ := mem_filter.mp hv
      exact (hc a ha r hr u hub v hvb hau hav hru hrv).resolve_left (Ne.symm h)
    simpa [h, Ne.symm h, hs] using (show (S.card:ℝ) ≤ 1 by exact_mod_cast one)
  · have zero : S = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb =>
      hs ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
    simp [zero,h,hs]

theorem c4Reverse {X Y : Type} {A : Finset X} {B : Finset Y} {R : X → Y → Prop}
    (hc : c4Free A B R) : c4Free B A (fun b a => R a b) :=
  fun u hu v hv a ha b hb hau hbu hav hbv =>
    (hc a ha b hb u hu v hv hau hav hbu hbv).symm

theorem c4Max {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) (s : ℝ)
    (hA : (A.card:ℝ) ≤ s^2) (hB : (B.card:ℝ) ≤ s^2) (hc : c4Free A B R) :
    ∑ a ∈ A, (c4Deg B R a)^2 ≤ 2*s^4 := by
  apply (c4Energy B A (fun b a => R a b) (c4Reverse hc)).trans
  rw [c4Sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _b ∈ B, (s^2+s^2) := by
      refine sum_le_sum fun b _ => add_le_add ?_ ?_
      · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hB
      · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hA
    _ = (B.card:ℝ)*(s^2+s^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ s^2*(s^2+s^2) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

theorem szBasic {F : Type} [Field F] (P L : Finset (SzSpace F)) (s : ℝ) (hs : 1 ≤ s)
    (hP : (P.card:ℝ) ≤ s^2) (hL : (L.card:ℝ) ≤ s^2)
    (hc : ∀ p ∈ P, ∀ r ∈ P, ∀ l ∈ L, ∀ m ∈ L, p ≤ l → p ≤ m → r ≤ l → r ≤ m → p = r ∨ l = m) :
    (auditProjectiveIncidences P L:ℝ) ≤ 2*s^3 := by
  rw [c4SumInc]
  have pos : 0 < s := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := c4CS P L (· ≤ ·)
    _ ≤ s^2 * (2*s^4) := mul_le_mul hP (c4Max P L (· ≤ ·) s hP hL hc)
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg s)
    _ ≤ _ := by nlinarith [show 0 ≤ s^6 by positivity]

theorem c4Trim {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : 0 < s)
    (hA : (A.card:ℝ) ≤ s^2) (hB : (B.card:ℝ) ≤ s^2) (hc : c4Free A B R) :
    ∃ W ⊆ A, (∀ a ∈ W, s/K^2 ≤ c4Deg B R a ∧ c4Deg B R a ≤ K^2*s) ∧
      c4Sum A B R ≤ c4Sum W B R + s^3/(4*K) := by
  have pk : 0 < K := by linarith
  let d := c4Deg B R
  let good := fun a => s/K^2 ≤ d a ∧ d a ≤ K^2*s
  refine ⟨A.filter good, filter_subset _ _, fun _ h => (mem_filter.mp h).2, ?_⟩
  have aux (a) (_ha : a ∈ A) :
      d a ≤ (if good a then d a else 0) + s/K^2 + (d a)^2/(K^2*s) := by
    have nn : 0 ≤ (d a)^2/(K^2*s) := by positivity
    by_cases h : good a
    · rw [ite_eq_left h]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right nn)
    rw [ite_eq_right h,zero_add]
    rcases lt_or_ge (d a) (s/K^2) with lo|lo
    · exact lo.le.trans (le_add_of_nonneg_right nn)
    have big := le_of_not_ge fun hi => h ⟨lo,hi⟩
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < K^2*s),sq (d a)]
    exact mul_le_mul_of_nonneg_left big (show 0 ≤ d a from Nat.cast_nonneg _)
  have bound := sum_le_sum aux
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sum_div] at bound
  refine bound.trans ?_
  rw [add_assoc]
  refine add_le_add_right ?_ _
  calc
    _ ≤ s^2*(s/K^2)+(2*s^4)/(K^2*s) := add_le_add
      (mul_le_mul_of_nonneg_right hA (by positivity))
      (div_le_div_of_nonneg_right (c4Max A B R s hA hB hc) (by positivity))
    _ = 3*s^3/K^2 := by field_simp; ring
    _ ≤ _ := by
      field_simp
      linarith

theorem c4Power (s K : ℝ) (hK : 1024 ≤ K) (hs : K^8 ≤ s)
    (n : ℕ) (hn : n ≤ 7) : 1024*K^n ≤ s := by
  calc
    _ ≤ K*K^7 := mul_le_mul hK (pow_le_pow_right₀ (by linarith : 1 ≤ K) hn)
      (pow_nonneg (by linarith) _) (by linarith)
    _ = K^8 := by ring
    _ ≤ s := hs

theorem c4Many {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^8 ≤ s)
    (hA : (A.card:ℝ) ≤ s^2) (hB : (B.card:ℝ) ≤ s^2) (hc : c4Free A B R)
    (hI : s^3/(2*K) ≤ c4Sum A B R) (hD : ∀ a ∈ A, c4Deg B R a ≤ K^2*s) :
    s^4/(8*K^2) ≤ ∑ a ∈ A, ((c4Nbr A B R a).card:ℝ) := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have small : c4Sum A B R ≤ s^4/(8*K^2) := by
    calc
      _ ≤ ∑ _a ∈ A, K^2*s := sum_le_sum hD
      _ = (A.card:ℝ)*(K^2*s) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ s^2*(K^2*s) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ _ := by
        field_simp
        linarith [c4Power s K hK hs 4 (by decide),show 0 < K^4 by positivity]
  have dbl : s^4/(4*K^2) ≤ ∑ b ∈ B, (c4Deg A (fun b a => R a b) b)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ps)
    calc
      _ = (s^3/(2*K))^2 := by field_simp; ring
      _ ≤ (c4Sum A B R)^2 := pow_le_pow_left₀ (by positivity) hI 2
      _ ≤ _ := by
        rw [c4SumFlip]
        exact (c4CS _ _ _).trans (mul_le_mul_of_nonneg_right hB
          (sum_nonneg fun _ _ => sq_nonneg _))
  have hi := dbl.trans (c4Energy A B R hc)
  rw [show s^4/(4*K^2) = s^4/(8*K^2)+s^4/(8*K^2) by field_simp; ring] at hi
  linarith only [small,hi]

theorem c4Two {X : Type} (A : Finset X) (D : X → Finset X) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^8 ≤ s) (hA : (A.card:ℝ) ≤ s^2)
    (sub : ∀ a ∈ A, D a ⊆ A) (mass : s^4/(8*K^2) ≤ ∑ a ∈ A, ((D a).card:ℝ)) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ s^2/(128*K^4) ≤ ((D u ∩ D v).card:ℝ) := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have p1 := c4Power s K hK hs 0 (by decide)
  rw [pow_zero,mul_one] at p1
  by_contra! bad
  let M := s^2/(128*K^4)
  have pm : 0 < M := by unfold M; positivity
  have row (u) (hu : u ∈ A) :
      ∑ v ∈ A, ((D u ∩ D v).card:ℝ) ≤ s^2*M+s^2 := by
    calc
      _ ≤ ∑ v ∈ A, (M + if v = u then s^2 else 0) := by
        refine sum_le_sum fun v hv => ?_
        by_cases he : v = u
        · rw [ite_eq_left he]
          exact le_add_of_nonneg_of_le pm.le ((Nat.cast_le.mpr
            (card_le_card (inter_subset_left.trans (sub u hu)))).trans hA)
        · rw [ite_eq_right he,add_zero]
          exact (bad u hu v hv (Ne.symm he)).le
      _ = (A.card:ℝ)*M+s^2 := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left hu]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hA pm.le) _
  have tot : (s^4/(8*K^2))^2 ≤ s^2 * (s^2 * (s^2*M+s^2)) := by
    have ht := sum_le_sum row
    rw [sum_const,nsmul_eq_mul] at ht
    exact ((pow_le_pow_left₀ (by positivity) mass 2).trans (ktOverlap A A D sub)).trans
      (mul_le_mul hA (ht.trans (mul_le_mul_of_nonneg_right hA (by positivity)))
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (sq_nonneg s))
  unfold M at tot
  field_simp at tot
  nlinarith only [tot, c4Power s K hK hs 4 (by decide), p1,
    show 0 < K^4 by positivity, show s ≤ s^2 by nlinarith]

theorem c4Strip {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^8 ≤ s) (hc : c4Free A B R)
    (hD : ∀ b ∈ B, c4Deg A (fun b a => R a b) b ≤ K^2*s)
    {u v : X} (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v)
    (S : Finset X) (sub : S ⊆ A) (hS : s^2/(128*K^4) ≤ (S.card:ℝ)) :
    ∃ G ⊆ S, s^2/K^5 ≤ (G.card:ℝ) ∧ ∀ a ∈ G, ∀ b ∈ B, R u b → R v b → ¬ R a b := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  let G := S.filter (fun a => ∀ b ∈ B, R u b → R v b → ¬ R a b)
  have sg : G ⊆ S := filter_subset _ _
  refine ⟨G,sg,?_,fun _ ha => (mem_filter.mp ha).2⟩
  have rem : ((S \ G).card:ℝ) ≤ K^2*s := by
    by_cases existsB : ∃ b ∈ B, R u b ∧ R v b
    · obtain ⟨b,hb,hbu,hbv⟩ := existsB
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hD b hb)
      intro a ha
      obtain ⟨haS,haG⟩ := mem_sdiff.mp ha
      refine mem_filter.mpr ⟨sub haS,?_⟩
      by_contra h
      apply haG
      refine mem_filter.mpr ⟨haS,?_⟩
      intro m hm hum hvm
      have eq := (hc u hu v hv b hb m hm hbu hum hbv hvm).resolve_left hne
      subst m
      exact h
    · have eq : S \ G = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨haS,haG⟩ := mem_sdiff.mp ha
        exact haG (mem_filter.mpr ⟨haS,fun b hb hbu hbv =>
          (existsB ⟨b,hb,hbu,hbv⟩).elim⟩)
      rw [eq,card_empty,Nat.cast_zero]
      positivity
  have tot : ((S \ G).card:ℝ) + G.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sg
  have left : s^2/K^5 ≤ s^2/(256*K^4) := by field_simp; linarith
  have right : K^2*s ≤ s^2/(256*K^4) := by
    field_simp
    linarith [c4Power s K hK hs 6 (by decide),show 0 < K^6 by positivity]
  have id : s^2/(256*K^4)+s^2/(256*K^4) = s^2/(128*K^4) := by field_simp; ring
  linarith only [left,right,id,hS,rem,tot]

theorem szC4 {F : Type} [Field F] (P L : Finset (SzSpace F)) (s K : ℝ)
    (hK : 1024 ≤ K) (hs : K^8 ≤ s) (hP : (P.card:ℝ) ≤ s^2) (hL : (L.card:ℝ) ≤ s^2)
    (hI : s^3/K ≤ (auditProjectiveIncidences P L:ℝ))
    (hc : ∀ p ∈ P, ∀ r ∈ P, ∀ l ∈ L, ∀ m ∈ L, p ≤ l → p ≤ m → r ≤ l → r ≤ m → p = r ∨ l = m) :
    ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ ∃ G ⊆ P, ∃ M ⊆ L, SzCorners G M u v s K := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have free : c4Free P L (· ≤ ·) := hc
  rw [c4SumInc,c4SumFlip] at hI
  obtain ⟨M,hM,dM,iM⟩ := c4Trim L P (fun l p => p ≤ l) s K hK ps hL hP (c4Reverse free)
  have mc : (M.card:ℝ) ≤ s^2 := (Nat.cast_le.mpr (card_le_card hM)).trans hL
  have fm : c4Free P M (· ≤ ·) :=
    fun p hp r hr l hl m hm => hc p hp r hr l (hM hl) m (hM hm)
  obtain ⟨A,hA,dA,iA⟩ := c4Trim P M (· ≤ ·) s K hK ps hP mc fm
  have ac : (A.card:ℝ) ≤ s^2 := (Nat.cast_le.mpr (card_le_card hA)).trans hP
  have fa : c4Free A M (· ≤ ·) :=
    fun p hp r hr => fm p (hA hp) r (hA hr)
  have ia : s^3/(2*K) ≤ c4Sum A M (· ≤ ·) := by
    rw [c4SumFlip M P] at iM
    have split : s^3/K = s^3/(2*K) + s^3/(4*K) + s^3/(4*K) := by field_simp; ring
    linarith only [split,hI,iA,iM]
  let D := c4Nbr A M (· ≤ ·)
  have sub (p) (_hp : p ∈ A) : D p ⊆ A := filter_subset _ _
  have mass := c4Many A M (· ≤ ·) s K hK hs ac mc fa ia fun p hp => (dA p hp).2
  obtain ⟨u,hu,v,hv,hne,hS⟩ := c4Two A D s K hK hs ac sub mass
  have dc (l) (hl : l ∈ M) : c4Deg A (fun l p => p ≤ l) l ≤ K^2*s := by
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hA))).trans (dM l hl).2
  obtain ⟨G,hG,size,off⟩ := c4Strip A M (· ≤ ·) s K hK hs fa dc hu hv hne (D u ∩ D v)
    (inter_subset_left.trans (sub u hu)) hS
  refine ⟨u,hA hu,v,hA hv,hne,G,hG.trans (inter_subset_left.trans ((sub u hu).trans hA)),
    M,hM,size,(dA u hu).2,(dA v hv).2,?_⟩
  intro p hp
  obtain ⟨pu,pv⟩ := mem_inter.mp (hG hp)
  obtain ⟨pa,np,lp⟩ := mem_filter.mp pu
  obtain ⟨_,nq,lq⟩ := mem_filter.mp pv
  exact ⟨np,nq,lp,lq,off p hp,(dA p pa).1⟩

theorem szGRank {F : Type} [Field F] (u v : SzSpace F)
    (hu : Module.finrank F u = 1) (hv : Module.finrank F v = 1) (hne : u ≠ v) :
    Module.finrank F ↥(u ⊔ v) = 2 := by
  have h : ¬v ≤ u := fun hvu =>
    hne (Submodule.eq_of_le_of_finrank_eq hvu (hv.trans hu.symm)).symm
  have hl := Submodule.finrank_lt_finrank_of_lt (left_lt_sup.mpr h)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq u v
  omega

theorem szGSpan {F : Type} [Field F] (u : SzSpace F) (hu : Module.finrank F u = 1)
    (e : Fin 3 → F) (he : e ∈ u) (he0 : e ≠ 0) :
    Submodule.span F ({e} : Set (Fin 3 → F)) = u :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem e u).mpr he)
    ((finrank_span_singleton he0).trans hu.symm)

theorem szGCoords {F : Type} [Field F] (u v p : SzSpace F) (e f w : Fin 3 → F)
    (hu : Module.finrank F u = 1) (hp : Module.finrank F p = 1)
    (hpu : p ≠ u) (hv : ¬v ≤ u ⊔ p)
    (he : Submodule.span F ({e} : Set (Fin 3 → F)) = u)
    (hf : Submodule.span F ({f} : Set (Fin 3 → F)) = v) :
    ∃ x y : F, x • e + y • f + w ∈ p := by
  have hr := szGRank u p hu hp (Ne.symm hpu)
  have hh : u ⊔ p ⊔ v = ⊤ := by
    have hl := Submodule.finrank_lt_finrank_of_lt (left_lt_sup.mpr hv)
    have hd : Module.finrank F (Fin 3 → F) = 3 := by simp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by omega)
  have hw : -w ∈ u ⊔ p ⊔ v := by rw [hh]; trivial
  obtain ⟨r,hr,s,hs,h⟩ := Submodule.mem_sup.mp hw
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp hr
  rw [← he] at hz
  rw [← hf] at hs
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hs
  refine ⟨x,y,?_⟩
  have heq : x • e + y • f + w = -t := by
    rw [show w = -(x • e + t + y • f) by rw [h, neg_neg]]
    abel
  rw [heq]
  exact p.neg_mem ht

theorem szGCount {F : Type} [Field F] [DecidableEq F] (G M : Finset (SzSpace F))
    (u v : SzSpace F) (e f w : Fin 3 → F) (x y : SzSpace F → F)
    (he : e ∈ u) (hf : Submodule.span F ({f} : Set (Fin 3 → F)) = v)
    (hp : ∀ p ∈ G, x p • e + y p • f + w ∈ p)
    (hc : ∀ p ∈ G, ∃ l ∈ M, u ≤ l ∧ p ≤ l ∧ ¬v ≤ l) :
    ((G.image y).card:ℝ) ≤ szDeg M u := by
  have hsel (l : SzSpace F) (h : ∃ p ∈ G, p ≤ l) : ∃ p ∈ G, p ≤ l := h
  choose! sel hG hL using hsel
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun l => y (sel l))
  intro b hb
  obtain ⟨p,hpG,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl,hul,hpl,hvl⟩ := hc p hpG
  refine ⟨l,mem_filter.mpr ⟨hl,hul⟩,?_⟩
  have hs : ∃ p ∈ G, p ≤ l := ⟨p,hpG,hpl⟩
  have h₁ := hL l hs (hp (sel l) (hG l hs))
  have h₂ := hpl (hp p hpG)
  have h₃ : (y (sel l)-y p) • f ∈ l := by
    have hh := l.sub_mem (l.sub_mem h₁ h₂) (l.smul_mem (x (sel l)-x p) (hul he))
    convert hh using 1
    module
  by_contra h
  apply hvl
  rw [← hf,Submodule.span_singleton_le_iff_mem]
  exact (l.smul_mem_iff (sub_ne_zero.mpr h)).mp h₃

theorem szGChart {F : Type} [Field F] (G M : Finset (SzSpace F))
    (u v : SzSpace F) (e f w : Fin 3 → F) (x y : SzSpace F → F)
    (hG : ∀ p ∈ G, Module.finrank F p = 1)
    (he : Submodule.span F ({e} : Set (Fin 3 → F)) = u)
    (heu : e ∈ u) (hfv : f ∈ v) (hw : w ∉ u ⊔ v)
    (hp : ∀ p ∈ G, x p • e + y p • f + w ∈ p) :
    SzChart G M u x y := by
  have hspan (p : SzSpace F) (hpG : p ∈ G) :
      Submodule.span F ({x p • e + y p • f + w} : Set (Fin 3 → F)) = p := by
    refine szGSpan p (hG p hpG) _ (hp p hpG) ?_
    intro h
    apply hw
    have heq : w = -(x p • e + y p • f) := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    rw [heq]
    exact (u ⊔ v : SzSpace F).neg_mem
      (Submodule.mem_sup.mpr ⟨_,u.smul_mem (x p) heu,_,v.smul_mem (y p) hfv,rfl⟩)
  have inj : Set.InjOn (fun p => (x p,y p)) ↑G := by
    intro p hpG r hrG h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    exact (hspan p hpG).symm.trans (by rw [hx,hy]; exact hspan r hrG)
  refine ⟨inj,?_⟩
  intro l _ hul
  have hint (p : SzSpace F) (hpG : p ∈ G) (hpl : p ≤ l)
      (r : SzSpace F) (hrG : r ∈ G) (hrl : r ≤ l)
      (q : SzSpace F) (hqG : q ∈ G) (hql : q ≤ l)
      (t : F) (hy : y q = (1-t)*y p + t*y r) : x q = (1-t)*x p + t*x r := by
    by_contra hx
    apply hul
    rw [← he,Submodule.span_singleton_le_iff_mem]
    apply (l.smul_mem_iff (sub_ne_zero.mpr hx)).mp
    have hh := l.sub_mem (hql (hp q hqG)) (l.add_mem
      (l.smul_mem (1-t) (hpl (hp p hpG))) (l.smul_mem t (hrl (hp r hrG))))
    rw [hy] at hh
    convert hh using 1
    module
  refine ⟨?_,hint⟩
  intro p hpG hpl r hrG hrl hy
  have hx := hint r hrG hrl r hrG hrl p hpG hpl 0 (by simpa using hy)
  exact inj hpG hrG (Prod.ext (by simpa using hx) hy)

theorem szGeo {F : Type} [Field F] [DecidableEq F]
    (G M : Finset (SzSpace F)) (u v : SzSpace F) (s K : ℝ)
    (hu : Module.finrank F u = 1) (hv : Module.finrank F v = 1) (hne : u ≠ v)
    (hG : ∀ p ∈ G, Module.finrank F p = 1) (_hM : ∀ l ∈ M, Module.finrank F l = 2)
    (hc : SzCorners G M u v s K) :
    ∃ x y : SzSpace F → F, ((G.image x).card:ℝ) ≤ K^2*s ∧
      ((G.image y).card:ℝ) ≤ K^2*s ∧ SzChart G M u x y := by
  obtain ⟨_,hdu,hdv,hp⟩ := hc
  obtain ⟨e,heu,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hu.ge)
  obtain ⟨f,hfv,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hv.ge)
  have he := szGSpan u hu e heu he0
  have hf := szGSpan v hv f hfv hf0
  have hex : ∃ w : Fin 3 → F, w ∉ u ⊔ v := by
    by_contra! h
    have ht : u ⊔ v = ⊤ := top_unique (fun z _ => h z)
    have hr := szGRank u v hu hv hne
    rw [ht] at hr
    simp at hr
  obtain ⟨w,hw⟩ := hex
  have hU (p : SzSpace F) (h : p ∈ G) : ∃ l ∈ M, u ≤ l ∧ p ≤ l ∧ ¬v ≤ l := by
    obtain ⟨_,_,⟨l,hl,hul,hpl⟩,_,hh,_⟩ := hp p h
    exact ⟨l,hl,hul,hpl,fun hvl => hh l hl hul hvl hpl⟩
  have hV (p : SzSpace F) (h : p ∈ G) : ∃ l ∈ M, v ≤ l ∧ p ≤ l ∧ ¬u ≤ l := by
    obtain ⟨_,_,_,⟨l,hl,hvl,hpl⟩,hh,_⟩ := hp p h
    exact ⟨l,hl,hvl,hpl,fun hul => hh l hl hul hvl hpl⟩
  have hcoords (p : SzSpace F) (h : p ∈ G) :
      ∃ x y : F, x • e + y • f + w ∈ p := by
    obtain ⟨l,_,hul,hpl,hvl⟩ := hU p h
    exact szGCoords u v p e f w hu (hG p h) (hp p h).1
      (fun hvp => hvl (hvp.trans (sup_le hul hpl))) he hf
  choose! x y hxy using hcoords
  refine ⟨x,y,?_,(szGCount G M u v e f w x y heu hf hxy hU).trans hdu,
    szGChart G M u v e f w x y hG he heu hfv hw hxy⟩
  apply le_trans _ hdv
  exact szGCount G M v u f e w y x hfv he
    (fun p h => by rw [add_comm (y p • f)]; exact hxy p h) hV

noncomputable def szBBad {F : Type} (W : Finset F) (bad : F → F → Prop) : ℝ :=
  ∑ i ∈ W, ((W.filter (bad i)).card : ℝ)

theorem szBMissing {F : Type} [DecidableEq F] (A Y : Finset F) (W : F → Finset F)
    (hw : ∀ x ∈ A, W x ⊆ Y) (bad : F → F → Prop) (L : ℝ) (hl : 0 < L)
    (hbad : ∀ i j, bad i j →
      ((A.filter (fun x => i ∈ W x ∧ j ∈ W x)).card : ℝ) < L) :
    ∑ x ∈ A, szBBad (W x) bad ≤ Y.card * ((Y.card:ℝ) * L) := by
  let f (x i j : F) : ℝ := if i ∈ W x ∧ j ∈ W x ∧ bad i j then 1 else 0
  have rew (x : F) (hx : x ∈ A) : szBBad (W x) bad = ∑ i ∈ Y, ∑ j ∈ Y, f x i j := by
    rw [← Finset.sum_subset (hw x hx) (by intro i _ hi; simp [f, hi])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (hw x hx) (by intro j _ hj; simp [f, hj]), ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [f, hi, hj]
  have each (i j : F) : ∑ x ∈ A, f x i j ≤ L := by
    by_cases hij : bad i j
    · simpa only [f, hij, and_true, Finset.sum_boole] using
        (show (∑ x ∈ A, if i ∈ W x ∧ j ∈ W x then (1:ℝ) else 0) ≤ L by
          rw [Finset.sum_boole]; exact (hbad i j hij).le)
    · simp [f, hij, hl.le]
  rw [Finset.sum_congr rfl rew, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => each i j

theorem szBPick {F : Type} (A : Finset F) (W : F → Finset F) (bad : F → F → Prop)
    (S ρ : ℝ) (hs : 0 < S) (hr : 0 < ρ) (ha : (A.card:ℝ) ≤ S)
    (he : ρ*S^2/2 ≤ ∑ x ∈ A, ((W x).card : ℝ))
    (hl : ∑ x ∈ A, szBBad (W x) bad ≤ ρ^2*S^3/512) :
    ∃ x ∈ A, ρ*S/4 ≤ ((W x).card : ℝ) ∧
      64 * szBBad (W x) bad ≤ ((W x).card : ℝ)^2 := by
  let a (x : F) := ((W x).card : ℝ)
  have hquad : ρ^2*S^3/4 ≤ ∑ x ∈ A, (a x)^2 := by
    have h : ∑ x ∈ A, (ρ*S*a x - (ρ*S/2)^2) ≤ ∑ x ∈ A, (a x)^2 := by
      apply Finset.sum_le_sum
      intro x _
      linarith only [sq_nonneg (a x - ρ*S/2)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    apply le_trans _ h
    change ρ*S^2/2 ≤ ∑ x ∈ A, a x at he
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ρ*S by positivity),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (ρ*S/2))]
  have hex : ∃ x ∈ A, (ρ*S/4)^2 ≤ a x^2 - 64 * szBBad (W x) bad := by
    by_contra! hh
    have hsum : ∑ x ∈ A, (a x^2 - 64 * szBBad (W x) bad) ≤ ∑ _x ∈ A, (ρ*S/4)^2 :=
      Finset.sum_le_sum fun x hx => (hh x hx).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, hquad, hl, mul_le_mul_of_nonneg_right ha (sq_nonneg (ρ*S/4)),
      show 0 < ρ^2*S^3 by positivity]
  obtain ⟨x, hx, hh⟩ := hex
  have hbad : 0 ≤ szBBad (W x) bad := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact ⟨x, hx, (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
    (hh.trans (sub_le_self _ (by positivity))), by change _ ≤ (a x)^2; linarith only [hh, sq_nonneg (ρ*S/4)]⟩

theorem szBPrune {F : Type} [DecidableEq F] (W : Finset F) (bad : F → F → Prop)
    (hw : 0 < (W.card:ℝ)) (hb : 64 * szBBad W bad ≤ (W.card:ℝ)^2) :
    ∃ V ⊆ W, (W.card:ℝ)/2 ≤ V.card ∧ ∀ i ∈ V, ∀ j ∈ V,
      (W.card:ℝ)/2 ≤ ((W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)).card : ℝ) := by
  let D (i : F) := W.filter (bad i)
  let V := W.filter (fun i => ((D i).card:ℝ) ≤ (W.card:ℝ)/4)
  have hsub : V ⊆ W := Finset.filter_subset _ _
  have hsmall : ((W \ V).card:ℝ) * (W.card/4:ℝ) ≤ szBBad W bad := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc
      _ ≤ ∑ i ∈ W \ V, ((D i).card:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiw, hiv⟩ := Finset.mem_sdiff.mp hi
        exact le_of_not_ge fun h => hiv (Finset.mem_filter.mpr ⟨hiw, h⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => Nat.cast_nonneg _)
  have hcard : ((W \ V).card:ℝ) + V.card = W.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hV : (W.card:ℝ)/2 ≤ V.card := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [hsmall, hb, congrArg (fun r : ℝ => r * W.card) hcard, sq_nonneg (W.card:ℝ)]
  refine ⟨V, hsub, hV, ?_⟩
  intro i hi j hj
  let U := W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)
  have hall : W ⊆ U ∪ (D i ∪ D j) := by
    intro w hw'
    by_cases h₁ : bad i w
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', h₁⟩))
    by_cases h₂ : bad j w
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw', h₂⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', h₁, h₂⟩)
  have hle : (W.card:ℝ) ≤ U.card + ((D i).card:ℝ) + (D j).card := by
    rw [add_assoc]
    exact_mod_cast (Finset.card_le_card hall).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) U.card))
  change (W.card:ℝ)/2 ≤ U.card
  have hdeg (i : F) (hi : i ∈ V) : ((D i).card:ℝ) ≤ (W.card:ℝ)/4 :=
    (Finset.mem_filter.mp hi).2
  linarith only [hle, hdeg i hi, hdeg j hj]

theorem szBFibers {α F : Type} [DecidableEq F]
    (P : Finset α) (f : α → F) (D : Finset F) (L : ℝ)
    (h : ∀ d ∈ D, L ≤ ((P.filter (fun p => f p = d)).card : ℝ)) :
    (D.card:ℝ) * L ≤ (P.card:ℝ) := by
  have hc := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter] at hc
  exact hc.trans (by exact_mod_cast Finset.card_filter_le _ _)

theorem szBPopular {F : Type} [Field F] [DecidableEq F] (A : Finset F) (t : F)
    (W : F → Finset F) (L : ℝ) (ht : t ≠ 1) (hl : 0 < L)
    (hw : ∀ x ∈ A, ∀ i ∈ W x, (1-t)*x+t*i ∈ A) :
    ∃ D : Finset F, (D.card:ℝ) * L ≤ (A.card:ℝ)^2 ∧ ∀ i j,
      L ≤ ((A.filter (fun x => i ∈ W x ∧ j ∈ W x)).card:ℝ) → t*(i-j) ∈ D := by
  let P := A ×ˢ A
  let f (p : F × F) := p.1 - p.2
  let D := (A-A).filter (fun d => L ≤ ((P.filter (fun p => f p = d)).card:ℝ))
  refine ⟨D, ?_, ?_⟩
  · apply (szBFibers P f D L (fun d hd => (Finset.mem_filter.mp hd).2)).trans_eq
    simp [P, Finset.card_product, sq]
  intro i j h
  let T := A.filter (fun x => i ∈ W x ∧ j ∈ W x)
  let U := P.filter (fun p => f p = t*(i-j))
  let ψ (x : F) := ((1-t)*x+t*i, (1-t)*x+t*j)
  have hm : Set.MapsTo ψ ↑T ↑U := by
    intro x hx
    obtain ⟨hxA, hix, hjx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw x hxA i hix, hw x hxA j hjx⟩, ?_⟩
    dsimp [f, ψ]
    ring
  have hi : Function.Injective ψ := by
    intro x y hxy
    have he : (1-t)*x+t*i = (1-t)*y+t*i := congrArg Prod.fst hxy
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) (add_right_cancel he)
  have hc : L ≤ (U.card:ℝ) :=
    h.trans (by exact_mod_cast Finset.card_le_card_of_injOn ψ hm hi.injOn)
  have hu : 0 < U.card := by exact_mod_cast hl.trans_le hc
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hu
  obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨p.1, h₁, p.2, h₂, he⟩, hc⟩

theorem szBDiffCount {F : Type} [Field F] [DecidableEq F] (V W D : Finset F) (t : F)
    (ht : t ≠ 0) (bad : F → F → Prop)
    (hgood : ∀ i j, ¬ bad i j → t*(i-j) ∈ D)
    (hcommon : ∀ i ∈ V, ∀ j ∈ V,
      (W.card:ℝ)/2 ≤ ((W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)).card : ℝ)) :
    ((V-V).card:ℝ) * (W.card/2:ℝ) ≤ (D.card:ℝ)^2 := by
  let E := (V-V).image (fun x => t*x)
  have hi : Function.Injective (fun x => t*x) := fun _ _ he => mul_left_cancel₀ ht he
  have hE : E.card = (V-V).card := Finset.card_image_of_injective _ hi
  let f (p : F × F) := p.1 - p.2
  rw [← hE]
  apply le_trans _ (show (((D ×ˢ D).card:ℝ)) ≤ (D.card:ℝ)^2 by
    simp [Finset.card_product, sq])
  apply szBFibers _ f
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨i, hiV, j, hjV, rfl⟩ := Finset.mem_sub.mp hx
  let ψ (w : F) := (t*(i-w), t*(j-w))
  have hin : Function.Injective ψ := by
    intro w w' h
    have h' : t*(i-w) = t*(i-w') := congrArg Prod.fst h
    exact sub_right_inj.mp (hi h')
  apply (hcommon i hiV j hjV).trans
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn ψ ?_ hin.injOn
  intro w hw
  obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgood i w h₁, hgood j w h₂⟩, ?_⟩
  dsimp [f, ψ]
  ring

theorem szBScale (ρ S A D W V X : ℝ) (hr : 0 < ρ) (hs : 0 < S)
    (ha : A ≤ S) (ha0 : 0 ≤ A) (hd : D*(ρ^2*S/512) ≤ A^2) (hd0 : 0 ≤ D)
    (hw : ρ*S/4 ≤ W) (hv : W/2 ≤ V) (hx : X * (W/2) ≤ D^2) :
    X ≤ (2:ℝ)^24 * ρ⁻¹^6 * V := by
  have hw' : 0 < W := lt_of_lt_of_le (by positivity) hw
  have h1 : ρ^2 * D ≤ 512*S := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hd, pow_le_pow_left₀ ha0 ha 2]
  have h2 : (ρ*S)^2 ≤ 4*W*(8*V) := by
    rw [sq]
    exact mul_le_mul (by linarith only [hw]) (by linarith only [hv, hw])
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ρ^6 * W by positivity)
  calc
    _ = (2*ρ^2) * (ρ^4 * (X * (W/2))) := by ring
    _ ≤ (2*ρ^2) * (ρ^4 * D^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    _ = (2*ρ^2) * (ρ^2 * D)^2 := by ring
    _ ≤ (2*ρ^2) * (512*S)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    _ = 2^19 * (ρ*S)^2 := by ring
    _ ≤ 2^19 * (4*W*(8*V)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp; ring

theorem szBPlus {F : Type} [Field F] [DecidableEq F] (V : Finset F) (ρ : ℝ)
    (hv : 0 < (V.card:ℝ))
    (hd : ((V-V).card:ℝ) ≤ (2:ℝ)^24 * ρ⁻¹^6 * V.card) :
    ((V+V).card:ℝ) ≤ (2:ℝ)^48 * ρ⁻¹^12 * V.card := by
  have hv' : V.Nonempty := Finset.card_pos.mp (by exact_mod_cast hv)
  have hpl := NNRat.cast_mono (K := ℝ)
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hv' V 2 0)
  simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow,
    Nat.add_zero, two_nsmul, zero_nsmul, sub_zero] at hpl
  apply hpl.trans
  have he := (div_le_iff₀ hv).mpr hd
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hv.le).trans_eq
  ring

theorem szBSG {F : Type} [Field F] [DecidableEq F] (A Y : Finset F) (t : F)
    (S ρ : ℝ) (ht : t ≠ 0) (h1 : t ≠ 1) (hs : 0 < S) (hr : 0 < ρ)
    (_hr' : ρ ≤ 1) (ha : (A.card:ℝ) ≤ S) (hy : Y ⊆ A)
    (he : ρ*S^2/2 ≤ ∑ y ∈ Y, szHits A t y) :
    ∃ V ⊆ Y, ρ*S/8 ≤ (V.card:ℝ) ∧ ((V+V).card:ℝ) ≤ (2:ℝ)^48*ρ⁻¹^12*V.card := by
  let W (x : F) := Y.filter (fun y => (1-t)*x+t*y ∈ A)
  let L := ρ^2*S/512
  let bad (i j : F) := ((A.filter (fun x => i ∈ W x ∧ j ∈ W x)).card : ℝ) < L
  have hL : 0 < L := by unfold L; positivity
  have hw (x : F) (_ : x ∈ A) : W x ⊆ Y := Finset.filter_subset _ _
  have hsum : ρ*S^2/2 ≤ ∑ x ∈ A, ((W x).card : ℝ) := by
    apply he.trans_eq
    simp only [W, szHits, ← Finset.sum_boole]
    exact Finset.sum_comm
  have hY : (Y.card:ℝ) ≤ S := (show (Y.card:ℝ) ≤ A.card by
    exact_mod_cast Finset.card_le_card hy).trans ha
  have hbad : ∑ x ∈ A, szBBad (W x) bad ≤ ρ^2*S^3/512 := by
    apply (szBMissing A Y W hw bad L hL (fun _ _ h => h)).trans
    rw [← mul_assoc, ← sq]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Y.card) hY 2) hL.le).trans_eq
    unfold L
    ring
  obtain ⟨x, hx, hab, hsmall⟩ := szBPick A W bad S ρ hs hr ha hsum hbad
  have hw0 : 0 < ((W x).card:ℝ) := lt_of_lt_of_le (by positivity) hab
  obtain ⟨V, hV, hv, hcommon⟩ := szBPrune (W x) bad hw0 hsmall
  obtain ⟨D, hd, hgood⟩ := szBPopular A t W L h1 hL
    (fun _ _ _ hi => (Finset.mem_filter.mp hi).2)
  have hx' := szBDiffCount V (W x) D t ht bad
    (fun i j hij => hgood i j (le_of_not_gt hij)) hcommon
  refine ⟨V, hV.trans (hw x hx), by linarith only [hv, hab], ?_⟩
  have hv0 : 0 < (V.card:ℝ) := (half_pos hw0).trans_le hv
  exact szBPlus V ρ hv0 (szBScale ρ S _ _ _ _ _ hr hs ha (Nat.cast_nonneg _)
    hd (Nat.cast_nonneg _) hab hv hx')

theorem szRich {F : Type} [Field F] [DecidableEq F] (A T : Finset F) (S ρ : ℝ)
    (hs : 0 < S) (hr : 0 < ρ) (hr' : ρ ≤ 1) (ha : (A.card:ℝ) ≤ S) (ht : (T.card:ℝ) ≤ S)
    (ht0 : ∀ t ∈ T, t ≠ 0 ∧ t ≠ 1)
    (h : ρ*S^3 ≤ ∑ y ∈ A, ∑ t ∈ T, szHits A t y) :
    ∃ U V : Finset F, (U.card:ℝ) ≤ S ∧ (V.card:ℝ) ≤ S ∧
      ((V+V).card:ℝ) ≤ (2:ℝ)^48*ρ⁻¹^12*V.card ∧
      ρ^2*S^2/16 ≤ ∑ t ∈ T, ((auditDilate V t ∩ U).card:ℝ) := by
  let f (y : F) := ∑ t ∈ T, szHits A t y
  let b := ρ*S^2/2
  let Y := A.filter (fun y => b ≤ f y)
  have hb : 0 < b := by unfold b; positivity
  have hy : Y ⊆ A := Finset.filter_subset _ _
  have hY : b*S ≤ ∑ t ∈ T, ∑ y ∈ Y, szHits A t y := by
    rw [Finset.sum_comm]
    change b*S ≤ ∑ y ∈ Y, f y
    have hdrop : ρ*S^3 ≤ (∑ y ∈ Y, f y) + A.card*b := h.trans (szDrop A f b hb.le)
    have hle := mul_le_mul_of_nonneg_right ha hb.le
    unfold b at hdrop hle ⊢
    linarith only [hdrop, hle]
  obtain ⟨t, htT, hsum⟩ := szAvg T (fun t => ∑ y ∈ Y, szHits A t y) b S hb hs ht hY
  obtain ⟨htn, ht1⟩ := ht0 t htT
  obtain ⟨V₀, hv, hvbig, hplus⟩ := szBSG A Y t S ρ htn ht1 hs hr hr' ha hy hsum
  let G (x t : F) := V₀.filter (fun y => (1-t)*x+t*y ∈ A)
  have hG : ρ^2*S^2/16*S ≤ ∑ x ∈ A, ∑ t ∈ T, ((G x t).card:ℝ) := by
    calc
      _ = (ρ*S/8)*b := by unfold b; ring
      _ ≤ V₀.card*b := mul_le_mul_of_nonneg_right hvbig hb.le
      _ ≤ ∑ y ∈ V₀, ∑ t ∈ T, szHits A t y := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun y hy' => (Finset.mem_filter.mp (hv hy')).2
      _ = _ := by
        simp only [G, szHits, ← Finset.sum_boole]
        rw [Finset.sum_comm (s := V₀) (t := T), Finset.sum_comm (s := A) (t := T)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  obtain ⟨x, _, hx⟩ := szAvg A (fun x => ∑ t ∈ T, ((G x t).card:ℝ))
    (ρ^2*S^2/16) S (by positivity) hs ha hG
  let U := A.image (fun y => y-x)
  let V := V₀.image (fun y => y-x)
  have hc : V.card = V₀.card := Finset.card_image_of_injective _ sub_left_injective
  have hu : (U.card:ℝ) ≤ S := (Nat.cast_le.mpr Finset.card_image_le).trans ha
  have hv' : (V.card:ℝ) ≤ S := by
    rw [hc]
    exact (Nat.cast_le.mpr (Finset.card_le_card (hv.trans hy))).trans ha
  refine ⟨U, V, hu, hv', ?_, ?_⟩
  · have hsub : V+V ⊆ (V₀+V₀).image (fun w => w-x-x) := by
      intro w hw
      obtain ⟨u, hu', v, hv'', rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv''
      exact Finset.mem_image.mpr ⟨i+j, Finset.mem_add.mpr ⟨i, hi, j, hj, rfl⟩, by ring⟩
    rw [hc]
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans hplus
  · apply hx.trans
    apply Finset.sum_le_sum
    intro t ht'
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun y => t*(y-x)) ?_ ?_
    · intro y hy'
      obtain ⟨hy₀, hm⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨y-x, Finset.mem_image.mpr ⟨y, hy₀, rfl⟩, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨(1-t)*x+t*y, hm, by ring⟩
    · intro i _ j _ he
      exact sub_left_inj.mp (mul_left_cancel₀ (ht0 t ht').1 he)

theorem szSlopeAnchor {F : Type} [Field F] [DecidableEq F]
    (U V T : Finset F) (S ρ : ℝ) (hs : 0 < S) (hr : 0 < ρ)
    (hu : (U.card:ℝ) ≤ S) (ht : (T.card:ℝ) ≤ S)
    (hd : ρ^2*S^2/16 ≤ ∑ t ∈ T, ((auditDilate V t ∩ U).card:ℝ)) :
    ∃ c ∈ T, ∃ W ⊆ T,
      ρ^4*S/512*S ≤ ∑ t ∈ W, ((auditDilate V c ∩ auditDilate V t).card:ℝ) ∧
      ∀ t ∈ W, ρ^4*S/512 ≤ ((auditDilate V c ∩ auditDilate V t).card:ℝ) := by
  let D (t : F) := auditDilate V t ∩ U
  let f (c t : F) := ((D c ∩ D t).card:ℝ)
  let H := ρ^4*S/512
  have hH : 0 < H := by unfold H; positivity
  have hmass : 2*H*S*S ≤ ∑ c ∈ T, ∑ t ∈ T, f c t := by
    apply le_of_mul_le_mul_left _ hs
    calc
      _ = (ρ^2*S^2/16)^2 := by unfold H; ring
      _ ≤ (∑ t ∈ T, ((D t).card:ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) hd _
      _ ≤ U.card * ∑ c ∈ T, ∑ t ∈ T, f c t :=
        ktOverlap T U D (fun _ _ => inter_subset_right)
      _ ≤ _ := mul_le_mul_of_nonneg_right hu
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
  obtain ⟨c,hc,hc'⟩ := szAvg T (fun c => ∑ t ∈ T, f c t) (2*H*S) S
    (by positivity) hs ht hmass
  let W := T.filter fun t => H ≤ f c t
  have hd' : H*S ≤ ∑ t ∈ W, f c t := by
    have h := szDrop T (f c) H hH.le
    change (∑ t ∈ T, f c t) ≤ (∑ t ∈ W, f c t) + T.card * H at h
    linarith only [h,hc',mul_le_mul_of_nonneg_right ht hH.le]
  have hle (t : F) : f c t ≤ ((auditDilate V c ∩ auditDilate V t).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))
  exact ⟨c,hc,W,filter_subset _ _,hd'.trans (sum_le_sum fun t _ => hle t),
    fun t ht' => (mem_filter.mp ht').2.trans (hle t)⟩

theorem szSlopeHits {F : Type} [Field F] [DecidableEq F]
    (A V W : Finset F) (S H : ℝ) (hs : 0 < S) (hh : 1 ≤ H)
    (hv : (V.card:ℝ) ≤ S) (hw : (W.card:ℝ) ≤ S)
    (hd : 2*H*S ≤ ∑ t ∈ W, ((A ∩ auditDilate V t).card:ℝ)) :
    ∃ w ∈ V, w ≠ 0 ∧ H ≤ ((W.filter fun t => t*w ∈ A).card:ℝ) := by
  let X := V.erase 0
  let Y (t : F) := X.filter fun w => t*w ∈ A
  let Z (w : F) := W.filter fun t => t*w ∈ A
  have bound (t : F) :
      ((A ∩ auditDilate V t).card:ℝ) ≤ ((Y t).card:ℝ) + 1 := by
    have sub : A ∩ auditDilate V t ⊆ insert 0 (auditDilate (Y t) t) := by
      intro b hb
      obtain ⟨ha,hb'⟩ := mem_inter.mp hb
      obtain ⟨w,hw',rfl⟩ := mem_image.mp hb'
      by_cases h : w = 0
      · simp [h]
      exact mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨w,mem_filter.mpr ⟨mem_erase.mpr ⟨h,hw'⟩,ha⟩,rfl⟩))
    have h := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (show (auditDilate (Y t) t).card ≤ (Y t).card from card_image_le) 1))
    exact_mod_cast h
  have hmass : H*S ≤ ∑ w ∈ X, ((Z w).card:ℝ) := by
    have h := hd.trans (sum_le_sum fun t _ => bound t)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
    have he : (∑ t ∈ W, ((Y t).card:ℝ)) = ∑ w ∈ X, ((Z w).card:ℝ) := by
      simp only [Y,Z,← sum_boole]
      rw [sum_comm]
    rw [he] at h
    linarith only [h,hw,mul_le_mul_of_nonneg_right hh hs.le]
  have hx : (X.card:ℝ) ≤ S := (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hv
  obtain ⟨w,hw',hwz⟩ := szAvg X (fun w => ((Z w).card:ℝ)) H S (by linarith) hs hx hmass
  exact ⟨w,(mem_erase.mp hw').2,(mem_erase.mp hw').1,hwz⟩

theorem szSlope {F : Type} [Field F] [DecidableEq F] (U V T : Finset F)
    (S ρ : ℝ) (hs : 0 < S) (hr : 0 < ρ) (_hr' : ρ ≤ 1)
    (hu : (U.card:ℝ) ≤ S) (hv : (V.card:ℝ) ≤ S) (ht : (T.card:ℝ) ≤ S)
    (ht0 : ∀ t ∈ T, t ≠ 0)
    (hd : ρ^2*S^2/16 ≤ ∑ t ∈ T, ((auditDilate V t ∩ U).card:ℝ))
    (hl : 1024 ≤ ρ^4*S) :
    ∃ w ∈ V, w ≠ 0 ∧ ∃ B ⊆ V, ρ^4*S/1024 ≤ (B.card:ℝ) ∧
      ∀ b ∈ B, b ≠ 0 ∧ ρ^4*S/512 ≤ ((auditDilate V w ∩ auditDilate V b).card:ℝ) := by
  obtain ⟨c,hc,W,hW,h1,h2⟩ := szSlopeAnchor U V T S ρ hs hr hu ht hd
  have hc0 := ht0 c hc
  have hw : (W.card:ℝ) ≤ S := (Nat.cast_le.mpr (card_le_card hW)).trans ht
  obtain ⟨w,hwV,hw0,hw'⟩ := szSlopeHits (auditDilate V c) V W S (ρ^4*S/1024)
    hs (by linarith) hv hw (by rw [show 2*(ρ^4*S/1024) = ρ^4*S/512 by ring]; exact h1)
  let Z := W.filter fun t => t*w ∈ auditDilate V c
  have hj : Function.Injective (fun t => w/c*t) := mul_right_injective₀ (div_ne_zero hw0 hc0)
  refine ⟨w,hwV,hw0,Z.image (fun t => w/c*t),?_,?_,?_⟩
  · intro b hb
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hb
    obtain ⟨v,hv',he⟩ := mem_image.mp (mem_filter.mp ht').2
    have heq : w/c*t = v := by
      change c*v = t*w at he
      field_simp
      linear_combination -he
    rwa [heq]
  · rw [card_image_of_injective Z hj]
    exact hw'
  · intro b hb
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hb
    have htW := (mem_filter.mp ht').1
    refine ⟨mul_ne_zero (div_ne_zero hw0 hc0) (ht0 t (hW htW)),(h2 t htW).trans ?_⟩
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun x => w/c*x) ?_ hj.injOn
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
    apply mem_inter.mpr
    constructor
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha₁
      exact mem_image.mpr ⟨x,hx,by dsimp; field_simp⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha₂
      exact mem_image.mpr ⟨x,hx,mul_assoc _ _ _⟩

theorem szEndbound (K s B V q : ℝ) (hk : 1024 ≤ K) (hs : K^150 ≤ s)
    (hb : (1/K^35)^4*(K^2*s)/1024 ≤ B) (hv : V ≤ K^2*s) (hq : 0 < q)
    (hmin : min (B^2) q ≤ 2*((2:ℝ)^60*(K^500)^48*V)) :
    min (s^2) q ≤ K^(40000:ℕ)*s := by
  have h2 : 2 ≤ K := le_trans (by norm_num) hk
  have h1 : 1 ≤ K := le_trans (by norm_num) h2
  have h0 : 0 < K := lt_of_lt_of_le zero_lt_one h1
  have hs0 : 0 ≤ s := le_trans (pow_nonneg h0.le _) hs
  have hb0 : 0 ≤ B := le_trans (by positivity) hb
  have hscale : s ≤ K^150*B := by
    calc
      _ ≤ K^2*s := le_mul_of_one_le_left hs0 (one_le_pow₀ h1)
      _ = (K^35)^4 * ((1/K^35)^4 * (K^2*s)) := by
        rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity), one_pow, one_mul]
      _ ≤ (K^35)^4 * (B*1024) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ) < 1024)).mp hb) (by positivity)
      _ ≤ (K^35)^4 * (B*K) := by gcongr
      _ = K^(35*4+1)*B := by rw [mul_comm B,← mul_assoc, ← pow_mul, ← pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) hb0
  have hh : min (s^2) q ≤ K^(150*2)*min (B^2) q := by
    rw [mul_min_of_nonneg _ _ (pow_nonneg h0.le _)]
    refine min_le_min ?_ (le_mul_of_one_le_left hq.le (one_le_pow₀ h1))
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hs0 hscale _
  have hm : min (B^2) q ≤ K^(61+500*48+2)*s := by
    refine hmin.trans ?_
    calc
      _ ≤ 2*((2:ℝ)^60*(K^500)^48*(K^2*s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by norm_num)
      _ = (2:ℝ)^61*(K^500)^48*(K^2*s) := by
        rw [show (61:ℕ) = 60+1 from rfl,pow_succ' (2:ℝ) 60]
        simp only [mul_assoc]
      _ ≤ K^61*(K^500)^48*(K^2*s) := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← mul_assoc, ← pow_add]
  calc
    _ ≤ K^(150*2)*(K^(61+500*48+2)*s) :=
      hh.trans (mul_le_mul_of_nonneg_left hm (pow_nonneg h0.le _))
    _ = K^(150*2+(61+500*48+2))*s := by rw [← mul_assoc, ← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) hs0

set_option maxRecDepth 2000 in
theorem szSizes (K s : ℝ) (hK : 1024 ≤ K) (hs : K^150 ≤ s) :
    let ρ := 1/K^35
    let S := K^2*s
    1024 ≤ ρ^4*S ∧ (2:ℝ)^48*ρ⁻¹^12 ≤ K^500 ∧ S ≤ 8*K^500*(ρ^4*S/512) := by
  intro ρ S
  have h2 : 2 ≤ K := le_trans (by norm_num) hK
  have h1 : 1 ≤ K := le_trans (by norm_num) h2
  have h0 : 0 < K := lt_of_lt_of_le zero_lt_one h1
  have hs0 : 0 ≤ s := le_trans (pow_nonneg h0.le _) hs
  have he : K^(35*4)*(ρ^4*S) = S := by
    unfold ρ
    rw [pow_mul, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity), one_pow, one_mul]
  have hlarge : 1024 ≤ ρ^4*S := by
    have hpos := pow_pos h0 (35*4 : ℕ)
    refine le_of_mul_le_mul_left ?_ hpos
    rw [he]
    calc
      _ ≤ K^(35*4)*K := mul_le_mul_of_nonneg_left hK (pow_nonneg h0.le _)
      _ = K^(35*4+1) := (pow_succ _ _).symm
      _ ≤ K^150 := pow_le_pow_right₀ h1 (by decide)
      _ ≤ s := hs
      _ ≤ S := le_mul_of_one_le_left hs0 (one_le_pow₀ h1)
  refine ⟨hlarge,?_,?_⟩
  · have hi : ρ⁻¹ = K^35 := by simp [ρ]
    rw [hi, ← pow_mul]
    calc
      _ ≤ K^48*K^(35*12) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) h2 _) (pow_nonneg h0.le _)
      _ = K^(48+35*12) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  · have h512 : (512:ℝ) ≤ K := le_trans (by norm_num) hK
    have hp : 0 ≤ ρ^4*S/512 :=
      div_nonneg (le_trans (by norm_num) hlarge) (by norm_num)
    calc
      _ = K^(35*4)*(512:ℝ)*(ρ^4*S/512) := by
        rw [mul_assoc,mul_div_cancel₀ _ (by norm_num),he]
      _ ≤ K^(35*4)*K*(ρ^4*S/512) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h512 (pow_nonneg h0.le _)) hp
      _ = K^(35*4+1)*(ρ^4*S/512) := by rw [pow_succ K (35*4)]
      _ ≤ K^500*(ρ^4*S/512) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) hp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg h0.le _) (by norm_num : (1:ℝ) ≤ 8)) hp

theorem szReal (α : ℝ) (ha : 0 < α) (ha' : α < 2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ q s I : ℝ, 1 < q → 1 ≤ s → s^2 = q^α → I ≤ 2*s^3 →
      (∀ K : ℝ, 1024 ≤ K → K^12 ≤ s → s^3/K ≤ I → min (s^2) q ≤ K^(40000:ℕ)*s) →
      I ≤ C*(s^2)^((3:ℝ)/2-ε) := by
  let δ := min 1 (2/α-1)
  have hd : 0 < δ := lt_min zero_lt_one (sub_pos.mpr ((lt_div_iff₀ ha).mpr (by simpa using ha')))
  let ε := δ/(4*40000)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,2048,he,by norm_num,?_⟩
  intro q s I hq hs eq hi h
  have ps := zero_lt_one.trans_le hs
  have pq := zero_lt_one.trans hq
  let T := (s^2)^ε
  have ht : 1 ≤ T := Real.one_le_rpow (one_le_pow₀ hs) he.le
  have pt := zero_lt_one.trans_le ht
  let K := 1024*T
  have hk : 1024 ≤ K := by unfold K; linarith only [ht]
  have pk : 0 < K := by linarith only [hk]
  have small : s^δ ≤ s := (Real.rpow_le_rpow_of_exponent_le hs
    (show δ ≤ 1 from min_le_left _ _)).trans_eq (Real.rpow_one _)
  have big : s^δ * s ≤ q := by
    calc
      _ = s^(δ+1) := by rw [Real.rpow_add ps,Real.rpow_one]
      _ ≤ s^(2/α) := Real.rpow_le_rpow_of_exponent_le hs
        (by linarith only [show δ ≤ 2/α-1 from min_le_right _ _])
      _ = (s^2)^(1/α) := by rw [← Real.rpow_natCast_mul ps.le]; congr 1; norm_num; ring
      _ = q := by
        rw [eq,← Real.rpow_mul pq.le,show α*(1/α) = 1 by field_simp,Real.rpow_one]
  have prod : (s^2)^((3:ℝ)/2-ε) = s^3 / T := by
    rw [Real.rpow_sub (sq_pos_of_pos ps),← Real.rpow_natCast_mul ps.le,
      show ((2:ℕ):ℝ) * (3/2) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [prod,← mul_div_assoc,le_div_iff₀ pt]
  rcases le_total (s^3/K) I with high|low
  · have key : s^δ ≤ K^(40000:ℕ) := by
      rcases le_total (K^12) s with large|tiny
      · apply le_of_mul_le_mul_right _ ps
        exact (le_min (by rw [sq]; exact mul_le_mul_of_nonneg_right small ps.le) big).trans
          (h K hk large high)
      · exact (small.trans tiny).trans
          (pow_le_pow_right₀ (by linarith only [hk]) (by decide : 12 ≤ (40000:ℕ)))
    have square : T^2 ≤ K := by
      apply le_of_pow_le_pow_left₀ (by decide : (40000:ℕ) ≠ 0) pk.le
      have id : (T^2)^(40000:ℕ) = s^δ := by
        unfold T
        rw [← Real.rpow_natCast_mul ps.le,← Real.rpow_mul_natCast ps.le,
          ← Real.rpow_mul_natCast ps.le]
        congr 1
        unfold ε
        norm_num
        ring
      exact id.trans_le key
    have bound : T ≤ 1024 := by
      apply le_of_mul_le_mul_right _ pt
      rw [← sq]
      exact square
    calc
      _ ≤ 2*s^3 * 1024 := mul_le_mul hi bound pt.le (by positivity)
      _ = _ := by ring
  · have aux := (le_div_iff₀ pk).mp low
    unfold K at aux
    linarith only [aux,show 0 ≤ s^3 by positivity]

theorem szSp {q : ℕ} [Fact q.Prime] (V B : Finset (ZMod q)) (w : ZMod q)
    (hw : w ∈ V) (hw0 : w ≠ 0) (hB : B ⊆ V) (D : ℝ) (hD : 1 ≤ D)
    (hd : ((V+V).card:ℝ) ≤ D*V.card)
    (hi : ∀ b ∈ B, b ≠ 0 ∧
      (V.card:ℝ) ≤ 8*D*((auditDilate V w ∩ auditDilate V b).card:ℝ)) :
    min ((B.card:ℝ)^2) (q:ℝ) ≤ 2*((2:ℝ)^60*D^48*V.card) := by
  let T := auditDilate V w
  have teq : T.card = V.card := (ktScale V w hw0 D hd).1
  have ht : T.Nonempty := Finset.card_pos.mp (by rw [teq];exact card_pos.mpr ⟨w,hw⟩)
  have ht' : ((T+T).card:ℝ) ≤ D*T.card := by
    rw [teq]
    exact (ktScale V w hw0 D hd).2
  have hcov (b) (hb : b ∈ B) : ∃ X : Finset (ZMod q),
      (X.card:ℝ) ≤ 8*D^3 ∧ auditDilate V b ⊆ X+(T-T) := by
    obtain ⟨hb0,h⟩ := hi b hb
    apply spCover T _ D ht
    apply ktCompare T _ D ht hD ht'
    · rw [teq]
      exact (ktScale V b hb0 D hd).2
    · rw [teq]
      exact h
  let H := (2:ℝ)^60*D^48*V.card
  have hH : (V.card:ℝ) ≤ H := le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD))
  apply spFinal B H ((Nat.cast_le.mpr (Finset.card_le_card hB)).trans hH)
  intro z hz
  have hh := spNext V B T D ht hD ht' hB hcov z hz
  rw [teq] at hh
  exact hh

theorem szAlg {q : ℕ} [Fact q.Prime] (A T : Finset (ZMod q)) (s K : ℝ)
    (hk : 1024 ≤ K) (hs : K^150 ≤ s) (ha : (A.card:ℝ) ≤ K^2*s) (ht : (T.card:ℝ) ≤ K^2*s)
    (ht0 : ∀ t ∈ T, t ≠ 0 ∧ t ≠ 1)
    (h : (1/K^35)*(K^2*s)^3 ≤ ∑ y ∈ A, ∑ t ∈ T, szHits A t y) :
    min (s^2) (q:ℝ) ≤ K^(40000:ℕ)*s := by
  let S := K^2*s
  let ρ := 1/K^35
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hS : 0 < S := by unfold S; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hk1)
  obtain ⟨U,V,hu,hv,hplus,hd⟩ := szRich A T S ρ hS hr hr' ha ht ht0 h
  obtain ⟨hL,hD,hbig⟩ := szSizes K s hk hs
  obtain ⟨w,hw,hw0,B,hB,hb,hi⟩ := szSlope U V T S ρ hS hr hr' hu hv ht
    (fun t ht => (ht0 t ht).1) hd hL
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  apply szEndbound K s B.card V.card q hk hs hb hv hq
  apply szSp V B w hw hw0 hB (K^500) (one_le_pow₀ hk1)
    (hplus.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)))
  intro b hb
  exact ⟨(hi b hb).1, hv.trans (hbig.trans (mul_le_mul_of_nonneg_left (hi b hb).2 (by positivity)))⟩

-- [REPAIR] L560, L582-L584: the proof allows the real bound N=q^α without requiring integrality or padding P,L to size N. This includes every integer case.
theorem szIncidences : claim_15 := by
  intro α hα hα'
  obtain ⟨ε,C,hε,hC,hf⟩ := szReal α hα hα'
  refine ⟨ε,C,hε,hC,?_⟩
  intro q hq P L hp hl hP hL
  let s := Real.sqrt ((q:ℝ)^α)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq.out.one_lt
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (Real.one_le_rpow hq'.le hα.le)
  have he : s^2 = (q:ℝ)^α := Real.sq_sqrt (by positivity)
  rw [← he] at hP hL ⊢
  have hu := szUnique P L hp hl
  apply hf q s _ hq' hs he (szBasic P L s hs hP hL hu)
  intro K hk hsK hI
  have hk1 : 1 ≤ K := by linarith
  by_cases hlarge : K^150 ≤ s
  · obtain ⟨u,hup,v,hvp,hne,G,hG,M,hM,hc⟩ := szC4 P L s K hk
      ((pow_le_pow_right₀ hk1 (by decide : 8 ≤ 12)).trans hsK) hP hL hI hu
    obtain ⟨x,y,hx,hy,hxy⟩ := szGeo G M u v s K (hp u hup) (hp v hvp) hne
      (fun p h => hp p (hG h)) (fun l h => hl l (hM h)) hc
    have hU : SzUnique (insert u G) M := szUnique _ _
      (fun p h => hp p (Finset.insert_subset hup hG h)) (fun l h => hl l (hM h))
    obtain ⟨T,ht,ht0,hits⟩ := szChartStep G M u v x y s K hk hsK hU hxy hc
      ((Nat.cast_le.mpr (Finset.card_le_card hM)).trans hL) hy
    exact szAlg (G.image x) T s K hk hlarge hx ht ht0 hits
  · refine (min_le_left _ _).trans ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hs)
    exact (le_of_not_ge hlarge).trans (pow_le_pow_right₀ hk1 (by decide))

def KaLine {q : ℕ} [Fact q.Prime] (l : SpaceFlat q) : Prop :=
  Module.finrank (ZMod q) l.direction = 1
def KaPlane {q : ℕ} [Fact q.Prime] (l : SpaceFlat q) : Prop :=
  Module.finrank (ZMod q) l.direction = 2
def KaMeet {q : ℕ} [Fact q.Prime] (l m : SpaceFlat q) : Prop :=
  ∃ x : SpacePoint q, x ∈ l ∧ x ∈ m
def KaStem {q : ℕ} [Fact q.Prime] (u v l : SpaceFlat q) : Prop :=
  KaLine l ∧ l ≠ u ∧ l ≠ v ∧ ∃ x ∈ l, x ∈ u ∧ ∃ y ∈ l, y ∈ v ∧ x ≠ y
def KaBrush {q : ℕ} [Fact q.Prime] (u v T h : SpaceFlat q) : Prop :=
  KaLine h ∧ KaMeet h T ∧ ¬ KaMeet h u ∧ ¬ KaMeet h v
abbrev KaChart (q : ℕ) [Fact q.Prime] := SpacePoint q ≃ᵃ[ZMod q] SpacePoint q
def KaFibre {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (h : SpaceFlat q) : Prop :=
  ∃ z : ZMod q, z ≠ 0 ∧ z ≠ 1 ∧
    ∀ p : SpacePoint q, p ∈ h ↔ ∃ t : ZMod q, κ p = ![t / z, t*b / (z-1), z + t*d]
def KaQuad {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (p : SpacePoint q) : Prop :=
  (κ p 0)*(b*(κ p 2)+d*(κ p 1)) = (κ p 1)*(κ p 2-1)

theorem kaSub {q : ℕ} [Fact q.Prime] {l m : SpaceFlat q} {x : SpacePoint q}
    (hx : x ∈ l) (hy : x ∈ m) (h : l.direction ≤ m.direction) : l ≤ m := by
  intro p hp
  simpa using AffineSubspace.vadd_mem_of_mem_direction (h (AffineSubspace.vsub_mem_direction hp hx)) hy

theorem kaJoin {q : ℕ} [Fact q.Prime] {l π : SpaceFlat q} {x y : SpacePoint q}
    (hl : KaLine l) (hx : x ∈ l) (hy : y ∈ l) (h : x ≠ y) (ha : x ∈ π) (hb : y ∈ π) : l ≤ π := by
  have hv : x -ᵥ y ≠ (0 : SpacePoint q) := vsub_ne_zero.mpr h
  have he : (Submodule.span (ZMod q) {x -ᵥ y}) = l.direction :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (AffineSubspace.vsub_mem_direction hx hy)) (by rw [finrank_span_singleton hv, hl])
  exact kaSub hx ha (he ▸ ((Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction ha hb)))

theorem kaUniq {q : ℕ} [Fact q.Prime] {l m : SpaceFlat q} {x y : SpacePoint q}
    (hl : KaLine l) (hm : KaLine m) (hx : x ∈ l) (hy : y ∈ l) (ha : x ∈ m) (hb : y ∈ m)
    (h : l ≠ m) : x = y := by
  by_contra he
  exact h (le_antisymm (kaJoin hl hx hy he ha hb) (kaJoin hm ha hb he hx hy))

theorem kaGen {q : ℕ} [Fact q.Prime] {l m : SpaceFlat q}
    (hl : KaLine l) (hm : KaLine m) (hne : l ≠ m) (h : KaMeet l m) :
    ∃ π : SpaceFlat q, KaPlane π ∧ l ≤ π ∧ m ≤ π := by
  obtain ⟨x,hx,hy⟩ := h
  refine ⟨l ⊔ m, ?_, le_sup_left, le_sup_right⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq l.direction m.direction
  rw [hl,hm] at he
  have hz : Module.finrank (ZMod q) ↥(l.direction ⊓ m.direction) = 0 := by
    by_contra e
    have e₁ : l.direction ⊓ m.direction = l.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hl]; omega)
    have e₂ : l.direction ⊓ m.direction = m.direction :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hm]; omega)
    exact hne (le_antisymm (kaSub hx hy (e₁.symm.trans e₂).le) (kaSub hy hx (e₂.symm.trans e₁).le))
  unfold KaPlane
  rw [AffineSubspace.direction_sup hx hy,vsub_self]
  rw [show Submodule.span (ZMod q) ({0} : Set (SpacePoint q)) = ⊥ by
    apply le_bot_iff.mp; exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.zero_mem _), sup_bot_eq]
  simpa [hz] using he

theorem kaCard {q : ℕ} [Fact q.Prime] {l : SpaceFlat q} (hl : KaLine l) :
    (Finset.univ.filter (fun p : SpacePoint q => p ∈ l)).card = q := by
  obtain ⟨x,hx⟩ := l.nonempty_iff_ne_bot.mpr (by
    intro he; subst l; unfold KaLine at hl; rw [AffineSubspace.direction_bot,finrank_bot] at hl; contradiction)
  let e : {p : SpacePoint q // p ∈ l} ≃ ↥l.direction :=
    { toFun := fun p => ⟨p.val -ᵥ x, AffineSubspace.vsub_mem_direction p.property hx⟩
      invFun := fun v => ⟨v.val +ᵥ x, AffineSubspace.vadd_mem_of_mem_direction v.property hx⟩
      left_inv := fun p => Subtype.ext (vsub_vadd _ _)
      right_inv := fun v => Subtype.ext (vadd_vsub _ _) }
  rw [← Fintype.card_subtype, Fintype.card_congr e,Module.card_eq_pow_finrank (K:=ZMod q),hl,ZMod.card,pow_one]

def KaIn {q : ℕ} [Fact q.Prime] (R : SpacePoint q → Prop) (l : SpaceFlat q) : Prop :=
  ∀ p ∈ l, R p

noncomputable def kaNum {q : ℕ} [Fact q.Prime] (L : Finset (SpaceFlat q))
    (R : SpacePoint q → Prop) : ℝ := (L.filter (KaIn R)).card

def KaSmall {q : ℕ} [Fact q.Prime] (L : Finset (SpaceFlat q)) (s K : ℝ)
    (R : SpacePoint q → Prop) : Prop :=
  kaNum L R ≤ 4*K*s^2 ∧ ∀ l ∈ L, ¬ KaIn R l →
    ∀ P : Finset (SpacePoint q), (P.filter (fun p => p ∈ l ∧ R p)).card ≤ 2

theorem kaPow (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (i : ℕ) (hi : i < 200) : 1024*K^i ≤ s := by
  calc
    _ ≤ K*K^199 := mul_le_mul hk (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by omega))
      (pow_nonneg (by linarith) _) (by linarith)
    _ = K^200 := by ring
    _ ≤ _ := hs

theorem kaDegBound {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (l : SpaceFlat q)
    (hl : KaLine l) : c4Deg P (fun l p => p ∈ l) l ≤ q := by
  unfold c4Deg
  exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ (subset_univ _))).trans (kaCard hl).le)

theorem kaRichBound {q : ℕ} [Fact q.Prime] (P₁ : Finset (SpacePoint q))
    (L L₁ : Finset (SpaceFlat q)) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hq : (q:ℝ) = s^2) (hL : ∀ l ∈ L, KaLine l) (hsL : L₁ ⊆ L)
    (hN : (L.card:ℝ) ≤ K*s^4)
    (hp : ∀ p ∈ P₁, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : ∀ l ∈ L₁, s^2/K^4 ≤ c4Deg P₁ (fun l p => p ∈ l) l)
    (R : SpacePoint q → Prop) (hR : KaSmall L s K R) :
    kaNum L₁ R ≤ K^15*s := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  let A := P₁.filter R
  let B := L₁.filter (KaIn R)
  let M := (B.card:ℝ)
  have hA : (A.card:ℝ) ≤ 6*K^5*s^3 := by
    have lower : (A.card:ℝ)*(s/K^4) ≤ c4Sum A L (fun p l => p ∈ l) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p h => hp p (mem_filter.mp h).1
    rw [c4SumFlip] at lower
    have upper : c4Sum L A (fun l p => p ∈ l) ≤
        ∑ l ∈ L, ((if KaIn R l then s^2 else 0) + 2) := by
      refine sum_le_sum fun l h => ?_
      split
      · exact (kaDegBound A l (hL l h)).trans (by linarith only [hq])
      · rename_i ho
        rw [zero_add]
        unfold c4Deg
        simpa [A,filter_filter,and_comm] using
          (show (↑(P₁.filter (fun p => p ∈ l ∧ R p)).card:ℝ) ≤ 2 by exact_mod_cast hR.2 l h ho P₁)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at upper
    have u : (↑(L.filter (KaIn R)).card:ℝ)*s^2 ≤ (4*K*s^2)*s^2 :=
      mul_le_mul_of_nonneg_right hR.1 (sq_nonneg _)
    apply le_of_mul_le_mul_right _ (show 0 < s/K^4 by positivity)
    calc
      _ ≤ _ := lower.trans upper
      _ ≤ (4*K*s^2)*s^2 + K*s^4*2 := add_le_add u (by gcongr)
      _ = _ := by field_simp; ring
  have hB : ∀ l ∈ B, KaLine l := fun l h => hL l (hsL (mem_filter.mp h).1)
  have hc : c4Free B A (fun l p => p ∈ l) := by
    intro l h m h' x _ y _ a b c d
    exact or_iff_not_imp_left.mpr (kaUniq (hB l h) (hB m h') a b c d)
  have hI : M*(s^2/K^4) ≤ c4Sum B A (fun l p => p ∈ l) := by
    unfold M
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun l h => ?_
    have hh := mem_filter.mp h
    have eq : A.filter (fun p => p ∈ l) = P₁.filter (fun p => p ∈ l) := by
      ext p
      simp only [A, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hh.2 p h.2⟩,h.2⟩⟩
    unfold c4Deg
    rw [eq]
    exact hl l hh.1
  have hJ : c4Sum B A (fun l p => p ∈ l) ≤ M*s^2 := by
    unfold M
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun l h => (kaDegBound A l (hB l h)).trans hq.le
  have hE : (M*(s^2/K^4))^2 ≤ 6*K^5*s^3 * (M*M+M*s^2) := by
    apply (pow_le_pow_left₀ (by unfold M; positivity) hI 2).trans
    rw [c4SumFlip]
    apply (c4CS _ _ _).trans
    refine mul_le_mul hA ((c4Energy B A _ hc).trans (add_le_add ?_ hJ))
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    unfold M
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
  change M ≤ _
  have hM : 0 ≤ M := by unfold M; positivity
  by_contra! e
  have em : 0 < M := by exact lt_trans (by positivity) e
  have el : M*s ≤ 6*K^13*(M+s^2) := by
    field_simp at hE
    linarith only [hE]
  have e₁ : 12*K^13*M ≤ M*s := by
    have p := kaPow s K hk hs 13 (by decide)
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 < K^13 by positivity]) hM
  have e₂ : 12*K^13*s^2 < M*s := by
    have x : 12*K^13 ≤ K^15 := by
      have z := mul_le_mul_of_nonneg_right (show 12 ≤ K^2 by nlinarith) (show 0 ≤ K^13 by positivity)
      linarith only [z]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right e ps)
    rw [mul_assoc (K^15),← sq]; exact mul_le_mul_of_nonneg_right x (sq_nonneg _)
  linarith only [e₁,e₂,el]

theorem kaTrim {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s) (hq : (q:ℝ) = s^2)
    (hL : ∀ l ∈ L, KaLine l) (hsub : ∀ l ∈ L, ∀ p ∈ l, p ∈ P)
    (hN : (L.card:ℝ) ≤ K*s^4) (hM : s^4/K ≤ L.card) (hP : (P.card:ℝ) ≤ K*s^5) :
    ∃ P₂ : Finset (SpacePoint q), ∃ L₁ ⊆ L, ∃ L₂ ⊆ L₁, s^4/(2*K) ≤ L₂.card ∧
      (∀ p ∈ P₂, s/K^4 ≤ c4Deg L₁ (fun p l => p ∈ l) p) ∧
      (∀ l ∈ L₂, s^2/K^4 ≤ c4Deg P₂ (fun l p => p ∈ l) l) ∧
      ∀ R, KaSmall L s K R → kaNum L₁ R ≤ K^15*s := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  let R (p : SpacePoint q) (l : SpaceFlat q) := p ∈ l
  let T (l : SpaceFlat q) (p : SpacePoint q) := p ∈ l
  let U (A : Finset (SpacePoint q)) (B : Finset (SpaceFlat q)) :=
    A.filter (fun p => s/K^4 ≤ c4Deg B R p)
  let V (A : Finset (SpacePoint q)) (B : Finset (SpaceFlat q)) :=
    B.filter (fun l => s^2/K^4 ≤ c4Deg A T l)
  let P₁ := U P L
  let L₁ := V P₁ L
  let P₂ := U P₁ L₁
  let L₂ := V P₂ L₁
  have l₁ : L₁ ⊆ L := filter_subset _ _
  have l₂ : L₂ ⊆ L₁ := filter_subset _ _
  refine ⟨P₂,L₁,l₁,L₂,l₂,?_,fun p h => (mem_filter.mp h).2,fun l h => (mem_filter.mp h).2,
    kaRichBound P₁ L L₁ s K hk hs hq hL l₁ hN (fun p h => (mem_filter.mp h).2)
      (fun l h => (mem_filter.mp h).2)⟩
  have h₁ (A : Finset (SpacePoint q)) (B : Finset (SpaceFlat q)) (ha : A ⊆ P) :
      c4Sum A B R ≤ c4Sum B (U A B) T + s^6/K^3 := by
    rw [c4SumFlip B]
    refine (szDrop A (c4Deg B R) _ (by positivity)).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card ha)).trans hP)
      (by positivity)).trans (by field_simp; exact le_of_eq (by ring))
  have h₂ (A : Finset (SpacePoint q)) (B : Finset (SpaceFlat q)) (hb : B ⊆ L) :
      c4Sum B A T ≤ c4Sum A (V A B) R + s^6/K^3 := by
    rw [c4SumFlip A]
    refine (szDrop B (c4Deg A T) _ (by positivity)).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hb)).trans hN)
      (by positivity)).trans (by field_simp; exact le_of_eq (by ring))
  have lo : s^6/K ≤ c4Sum P L R := by
    rw [c4SumFlip]
    calc
      _ = s^4/K * s^2 := by field_simp
      _ ≤ (L.card:ℝ)*s^2 := by gcongr
      _ ≤ _ := by
        rw [← nsmul_eq_mul,← sum_const]
        refine sum_le_sum fun l h => ?_
        have e : P.filter (fun p => p ∈ l) = univ.filter (fun p => p ∈ l) := by
          ext p
          simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
          exact hsub l h p
        unfold c4Deg R
        rw [e,kaCard (hL l h),hq]
  have hi : c4Sum P₂ L₂ R ≤ (L₂.card:ℝ)*s^2 := by
    rw [c4SumFlip,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun l h => (kaDegBound P₂ l (hL l (l₁ (l₂ h)))).trans hq.le
  have e : s^6/(2*K) + 4*(s^6/K^3) ≤ s^6/K := by field_simp; nlinarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ps)
  rw [show s^4/(2*K)*s^2 = s^6/(2*K) by field_simp]
  linarith only [lo,hi,e,h₁ P L (Subset.refl P),h₂ P₁ L (Subset.refl L),
    h₁ P₁ L₁ (filter_subset _ _),h₂ P₂ L₁ l₁]

theorem kaCross {q : ℕ} [Fact q.Prime] {u v T U h : SpaceFlat q}
    (hu : KaLine u) (hv : KaLine v)
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π)
    (hT : KaStem u v T) (hU : KaStem u v U) (hne : U ≠ T)
    (hUT : KaMeet U T) (ht : KaBrush u v T h) (hw : KaBrush u v U h)
    (π ρ : SpaceFlat q) (htπ : T ≤ π) (huπ : u ≤ π) (htρ : T ≤ ρ) (hvρ : v ≤ ρ) :
    (U ≤ π ∧ h ≤ π) ∨ (U ≤ ρ ∧ h ≤ ρ) := by
  obtain ⟨lt,_,_,x,hx,ax,y,hy,by',hxy⟩ := hT
  obtain ⟨lu,nu,nv,a,ha,aa,b,hb,bb,hab⟩ := hU
  obtain ⟨w,wm,wt⟩ := hUT
  have hit : w ∈ u ∨ w ∈ v := by
    by_contra! ho
    have hx' : x ≠ a := by
      rintro rfl
      exact ho.1 ((kaUniq lt lu hx wt ha wm (Ne.symm hne)) ▸ ax)
    have hy' : y ≠ b := by
      rintro rfl
      exact ho.2 ((kaUniq lt lu hy wt hb wm (Ne.symm hne)) ▸ by')
    obtain ⟨τ,hτ,e,f⟩ := kaGen lu lt hne ⟨w,wm,wt⟩
    exact hsk ⟨τ,hτ,kaJoin hu ax aa hx' (f hx) (e ha),kaJoin hv by' bb hy' (f hy) (e hb)⟩
  obtain ⟨lh,⟨z,zh,zt⟩,zu,zv⟩ := ht
  obtain ⟨r,rh,ru⟩ := hw.2.1
  have hr : z ≠ r := by
    rintro rfl
    have e := kaUniq lu lt ru wm zt wt hne
    rcases hit with k | k
    · exact zu ⟨w,e ▸ zh,k⟩
    · exact zv ⟨w,e ▸ zh,k⟩
  rcases hit with k | k
  · have e := kaUniq lu hu wm ha k aa nu
    have ok := kaJoin lu ha hb hab (e ▸ htρ wt) (hvρ bb)
    exact .inr ⟨ok,kaJoin lh zh rh hr (htρ zt) (ok ru)⟩
  · have e := kaUniq lu hv wm hb k bb nv
    have ok := kaJoin lu ha hb hab (huπ aa) (e ▸ htπ wt)
    exact .inl ⟨ok,kaJoin lh zh rh hr (htπ zt) (ok ru)⟩

theorem kaOv {α β : Type} (S : Finset α) (L : Finset β)
    (D : α → Finset β) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hS : s^2/K^21 ≤ S.card) (hN : (L.card:ℝ) ≤ K*s^4)
    (hD : ∀ T ∈ S, D T ⊆ L) (hm : ∀ T ∈ S, s^3/K^10 ≤ (D T).card) :
    ∃ T ∈ S, s^4/K^42 ≤ ∑ U ∈ S, (↑(D T ∩ D U).card : ℝ) := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have pn : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hS
  apply szAvg S _ _ S.card (by positivity) pn le_rfl
  apply le_of_mul_le_mul_left _ (show 0 < K*s^4 by positivity)
  calc
    _ ≤ ((S.card:ℝ)*(s^3/K^10))^2 := by
      calc
        _ = (s^2/K^21)*S.card*(s^3/K^10)^2 := by field_simp
        _ ≤ (S.card:ℝ)*S.card*(s^3/K^10)^2 := by gcongr
        _ = _ := by ring
    _ ≤ (∑ T ∈ S, ((D T).card:ℝ))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum hm
    _ ≤ _ := (ktOverlap S L D hD).trans (mul_le_mul_of_nonneg_right hN
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))

theorem kaLoss {q : ℕ} [Fact q.Prime] (L S : Finset (SpaceFlat q)) (s K : ℝ)
    (hS : S ⊆ L) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hb : ∀ π : SpaceFlat q, KaPlane π → (↑(L.filter (fun l => l ≤ π)).card : ℝ) ≤ K^15*s)
    {u v T : SpaceFlat q} (hu : KaLine u) (hv : KaLine v)
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π)
    (hT : T ∈ S) (hSt : ∀ U ∈ S, KaStem u v U)
    (D : SpaceFlat q → Finset (SpaceFlat q))
    (hd : ∀ U ∈ S, D U ⊆ L ∧ (∀ h ∈ D U, KaBrush u v U h) ∧
      s^3/K^10 ≤ (D U).card ∧ ((D U).card:ℝ) ≤ s^3/K^9) :
    (∑ U ∈ S.filter (fun U => KaMeet U T), (↑(D T ∩ D U).card:ℝ)) ≤
      s^3 + (K^15*s)^2 + (K^15*s)^2 := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have st := hSt T hT
  obtain ⟨x,hx,ax,y,hy,by',_⟩ := st.2.2.2
  obtain ⟨π,hπ,tπ,uπ⟩ := kaGen st.1 hu st.2.1 ⟨x,hx,ax⟩
  obtain ⟨ρ,hρ,tρ,vρ⟩ := kaGen st.1 hv st.2.2.1 ⟨y,hy,by'⟩
  let B := S.filter (fun U => KaMeet U T)
  let f (m U : SpaceFlat q) : ℝ := if U ≤ m then K^15*s else 0
  have ef (m : SpaceFlat q) (hm : KaPlane m) : (∑ U ∈ B, f m U) ≤ (K^15*s)^2 := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hS)))).trans
      (hb m hm)) (by positivity)
  have eq : (∑ U ∈ B, if T = U then s^3 else 0) ≤ s^3 := by
    rw [sum_ite_eq]
    split <;> [exact le_rfl; positivity]
  apply le_trans _ (add_le_add (add_le_add eq (ef π hπ)) (ef ρ hρ))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U h => ?_
  obtain ⟨hU,hm⟩ := mem_filter.mp h
  have fp (m : SpaceFlat q) : 0 ≤ f m U := by unfold f; split <;> positivity
  by_cases e : T = U
  · rw [ite_eq_left e]
    have he := (hd T hT).2.2.2.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
    exact ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans he).trans
        ((le_add_of_nonneg_right (fp π)).trans (le_add_of_nonneg_right (fp ρ)))
  rw [ite_eq_right e,zero_add]
  let A (m : SpaceFlat q) := L.filter (fun l => U ≤ m ∧ l ≤ m)
  have ea (m : SpaceFlat q) (hπ : KaPlane m) : (↑(A m).card:ℝ) ≤ f m U := by
    unfold f A
    split
    · rename_i h
      simpa [h] using hb m hπ
    · rename_i h
      simp [h]
  have sub : D T ∩ D U ⊆ A π ∪ A ρ := by
    intro l h
    obtain ⟨ht,hu'⟩ := mem_inter.mp h
    have el := (hd T hT).1 ht
    exact mem_union.mpr ((kaCross hu hv hsk st (hSt U hU) (Ne.symm e) hm
      ((hd T hT).2.1 l ht) ((hd U hU).2.1 l hu') π ρ tπ uπ tρ vρ).imp
        (fun k => mem_filter.mpr ⟨el,k⟩) (fun k => mem_filter.mpr ⟨el,k⟩))
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add (ea π hπ) (ea ρ hρ)

theorem ksTrim {α : Type} (U : Finset α) (R K : ℝ) (hr : 2 ≤ R) (hk : 2 ≤ K)
    (hu : R ≤ U.card) : ∃ D ⊆ U, R/K ≤ D.card ∧ (D.card:ℝ) ≤ R := by
  have h := Nat.floor_le (show 0 ≤ R by linarith)
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (Nat.cast_le.mp (h.trans hu))
  refine ⟨D,hd,?_⟩
  rw [hc]
  refine ⟨(div_le_iff₀ (by linarith : 0 < K)).mpr ?_, h⟩
  exact (show R ≤ (⌊R⌋₊:ℝ)*2 by linarith [Nat.lt_floor_add_one R]).trans
    (mul_le_mul_of_nonneg_left hk (by positivity))

theorem ksLines {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (T : SpaceFlat q) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hL : ∀ l ∈ L, KaLine l) (ht : KaLine T)
    (hp : ∀ p ∈ P, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : s^2/K^4 ≤ c4Deg P (fun l p => p ∈ l) T)
    (E : Finset (SpacePoint q)) (he : E.card ≤ 2) :
    ∃ A ⊆ L, (∀ u ∈ A, T ≠ u ∧ ∃ x ∈ T, x ∈ u ∧ x ∉ E) ∧ s^3/(4*K^8) ≤ A.card := by
  have hK : 0 < K := by linarith
  have hS : 1 ≤ s := (one_le_pow₀ (by linarith : 1 ≤ K)).trans hs
  have h₁ : 2 ≤ s/K^4 := (le_div_iff₀ (by positivity)).mpr
    (by linarith [kaPow s K hk hs 4 (by decide), show 0 < K^4 by positivity])
  have h₂ : 4 ≤ s^2/K^4 := (le_div_iff₀ (by positivity)).mpr
    (by linarith [kaPow s K hk hs 4 (by decide), show 0 < K^4 by positivity, le_self_pow₀ hS (by decide : (2:ℕ) ≠ 0)])
  let U := (P.filter (fun p => p ∈ T)) \ E
  let D := fun p : SpacePoint q => (L.filter (fun l => p ∈ l)) \ {T}
  have sub (p) (h : p ∈ U) : p ∈ P ∧ p ∈ T := mem_filter.mp (mem_sdiff.mp h).1
  have hh (p u) (h : u ∈ D p) : u ∈ L ∧ p ∈ u ∧ T ≠ u := by
    simpa [D, and_assoc, eq_comm] using h
  have hd : (U : Set _).PairwiseDisjoint D := by
    intro p hp' t ht' h
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨huL,hpu,hne⟩ := hh p u hu
    exact h (kaUniq ht (hL u huL) (sub p hp').2 (sub t ht').2 hpu (hh t u hu').2.1 hne)
  refine ⟨U.biUnion D, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hu
    exact (hh p u h).1
  · intro u hu
    obtain ⟨p,hp',h⟩ := mem_biUnion.mp hu
    exact ⟨(hh p u h).2.2,p,(sub p hp').2,(hh p u h).2.1,(mem_sdiff.mp hp').2⟩
  have hU : s^2/K^4 / 2 ≤ U.card := by
    have h : c4Deg P (fun l p => p ∈ l) T ≤ (U.card:ℝ) + E.card := by
      unfold c4Deg U
      exact_mod_cast card_le_card_sdiff_add_card
    linarith [show (E.card:ℝ) ≤ 2 by exact_mod_cast he]
  rw [card_biUnion hd, Nat.cast_sum]
  calc
    _ = (s^2/K^4 / 2) * (s/K^4 / 2) := by field_simp; ring
    _ ≤ (U.card:ℝ) * (s/K^4 / 2) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _p ∈ U, s/K^4 / 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun p hp' => ?_
      have h : c4Deg L (fun p l => p ∈ l) p ≤ ((D p).card:ℝ) + ({T} : Finset _).card := by
        unfold c4Deg D
        exact_mod_cast card_le_card_sdiff_add_card
      rw [card_singleton, Nat.cast_one] at h
      linarith [hp p (sub p hp').1]

theorem ksPairs {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (T : SpaceFlat q) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hL : ∀ l ∈ L, KaLine l) (ht : KaLine T)
    (hp : ∀ p ∈ P, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : s^2/K^4 ≤ c4Deg P (fun l p => p ∈ l) T) :
    (s^3/(4*K^8))^2 ≤ c4Deg (L ×ˢ L) (fun t z => KaStem z.1 z.2 t) T := by
  have hK : 0 < K := by linarith
  have hS : 0 < s := (pow_pos hK _).trans_le hs
  obtain ⟨A,ha,hA,hm⟩ := ksLines P L T s K hk hs hL ht hp hl ∅ (by simp)
  rw [c4DegSum, sum_product, sq]
  calc
    _ ≤ (A.card:ℝ) * (s^3/(4*K^8)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ∑ _u ∈ A, s^3/(4*K^8) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A, ∑ v ∈ L, if KaStem u v T then (1:ℝ) else 0 := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hu',x,hxt,hxu,_⟩ := hA u hu
      obtain ⟨B,hb,hB,hm'⟩ := ksLines P L T s K hk hs hL ht hp hl {x} (by simp)
      rw [sum_boole]
      apply hm'.trans
      apply Nat.cast_le.mpr
      apply card_le_card
      intro v hv
      obtain ⟨hv',y,hyt,hyv,hne⟩ := hB v hv
      exact mem_filter.mpr ⟨hb hv,ht,hu',hv',x,hxt,hxu,y,hyt,hyv,
        fun h => hne (mem_singleton.mpr h.symm)⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sum_nonneg fun _ _ => by split <;> simp)

theorem ksSome {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q))
    (L W : Finset (SpaceFlat q)) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hL : ∀ l ∈ L, KaLine l) (hW : W ⊆ L)
    (hN : (L.card:ℝ) ≤ K*s^4) (hM : s^4/(2*K) ≤ W.card)
    (hp : ∀ p ∈ P, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : ∀ l ∈ W, s^2/K^4 ≤ c4Deg P (fun l p => p ∈ l) l) :
    ∃ u ∈ L, ∃ v ∈ L, s^2/K^20 ≤ ((W.filter (KaStem u v)).card:ℝ) := by
  have hK : 0 < K := by linarith
  have hS : 0 < s := (pow_pos hK _).trans_le hs
  let R := fun (t : SpaceFlat q) (z : SpaceFlat q × SpaceFlat q) => KaStem z.1 z.2 t
  have hh : s^2/K^20 * (K*s^4)^2 ≤ c4Sum (L ×ˢ L) W (fun z t => R t z) := by
    rw [← c4SumFlip W (L ×ˢ L) R]
    calc
      _ ≤ (s^4/(2*K)) * (s^3/(4*K^8))^2 := by
        field_simp
        linarith
      _ ≤ (W.card:ℝ) * (s^3/(4*K^8))^2 := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = ∑ _t ∈ W, (s^3/(4*K^8))^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun t ht =>
        ksPairs P L t s K hk hs hL (hL t (hW ht)) hp (hl t ht)
  have hn : ((L ×ˢ L).card:ℝ) ≤ (K*s^4)^2 := by
    rw [card_product,Nat.cast_mul,sq]
    gcongr
  obtain ⟨⟨u,v⟩,h,h'⟩ := szAvg (L ×ˢ L) (c4Deg W (fun z t => R t z))
    (s^2/K^20) ((K*s^4)^2) (by positivity) (by positivity) hn hh
  exact ⟨u,(mem_product.mp h).1,v,(mem_product.mp h).2,h'⟩

theorem ksBrush {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (T u v : SpaceFlat q) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hL : ∀ l ∈ L, KaLine l) (hu : KaLine u) (hv : KaLine v) (ht : KaStem u v T)
    (hp : ∀ p ∈ P, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : s^2/K^4 ≤ c4Deg P (fun l p => p ∈ l) T)
    (hb : ∀ π : SpaceFlat q, KaPlane π → (↑(L.filter (fun l => l ≤ π)).card : ℝ) ≤ K^15*s) :
    ∃ D ⊆ L, (∀ h ∈ D, KaBrush u v T h) ∧ s^3/K^10 ≤ D.card ∧ (D.card:ℝ) ≤ s^3/K^9 := by
  have hK : 0 < K := by linarith
  have hS : 1 ≤ s := (one_le_pow₀ (by linarith : 1 ≤ K)).trans hs
  obtain ⟨hT,htu,htv,x,hxt,hxu,y,hyt,hyv,_⟩ := ht
  obtain ⟨U,hU,htu',hu'⟩ := kaGen hT hu htu ⟨x,hxt,hxu⟩
  obtain ⟨V,hV,htv',hv'⟩ := kaGen hT hv htv ⟨y,hyt,hyv⟩
  obtain ⟨A,ha,hA,hm⟩ := ksLines P L T s K hk hs hL hT hp hl {x,y}
    ((card_insert_le _ _).trans (by simp))
  let B := (L.filter (fun l => l ≤ U)) ∪ (L.filter (fun l => l ≤ V))
  have hB : (B.card:ℝ) ≤ K^15*s + K^15*s := by
    exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add (hb U hU) (hb V hV))
  have hbig : s^3/K^9 ≤ ((A \ B).card:ℝ) := by
    have hd : (A.card:ℝ) ≤ ((A \ B).card:ℝ) + B.card := by exact_mod_cast card_le_card_sdiff_add_card
    have h₁ : s^3/K^9 ≤ s^3/(8*K^8) := by field_simp; linarith
    have h₂ : K^15*s + K^15*s ≤ s^3/(8*K^8) := by
      rw [← two_mul]
      field_simp
      linarith [kaPow s K hk hs 23 (by decide), show 0 < K^23 by positivity, le_self_pow₀ hS (by decide : (2:ℕ) ≠ 0)]
    linarith [show s^3/(4*K^8) = 2 * (s^3/(8*K^8)) by ring]
  have hr : 2 ≤ s^3/K^9 := (le_div_iff₀ (by positivity)).mpr
    (by linarith [kaPow s K hk hs 9 (by decide), show 0 < K^9 by positivity, le_self_pow₀ hS (by decide : (3:ℕ) ≠ 0)])
  obtain ⟨D,hD,hd,hc⟩ := ksTrim _ _ K hr (by linarith) hbig
  refine ⟨D,hD.trans (sdiff_subset.trans ha),?_,?_,hc⟩
  · intro h hh
    obtain ⟨hi,hout⟩ := mem_sdiff.mp (hD hh)
    obtain ⟨_,p,hpt,hph,hp'⟩ := hA h hi
    have hline := hL h (ha hi)
    refine ⟨hline,⟨p,hph,hpt⟩,?_,?_⟩
    · rintro ⟨z,hzh,hzu⟩
      have hne : p ≠ z := by
        rintro rfl
        exact hp' (mem_insert.mpr (Or.inl (kaUniq hT hu hpt hxt hzu hxu htu)))
      exact hout (mem_union_left _ (mem_filter.mpr ⟨ha hi,kaJoin hline hph hzh hne (htu' hpt) (hu' hzu)⟩))
    · rintro ⟨z,hzh,hzv⟩
      have hne : p ≠ z := by
        rintro rfl
        exact hp' (mem_insert.mpr (Or.inr (mem_singleton.mpr (kaUniq hT hv hpt hyt hzv hyv htv))))
      exact hout (mem_union_right _ (mem_filter.mpr ⟨ha hi,kaJoin hline hph hzh hne (htv' hpt) (hv' hzv)⟩))
  · rw [show s^3/K^10 = s^3/K^9/K by field_simp]
    exact hd

theorem kaExtract {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q))
    (L W : Finset (SpaceFlat q)) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s)
    (hL : ∀ l ∈ L, KaLine l) (hW : W ⊆ L)
    (hN : (L.card:ℝ) ≤ K*s^4) (hM : s^4/(2*K) ≤ W.card)
    (hp : ∀ p ∈ P, s/K^4 ≤ c4Deg L (fun p l => p ∈ l) p)
    (hl : ∀ l ∈ W, s^2/K^4 ≤ c4Deg P (fun l p => p ∈ l) l)
    (hb : ∀ π : SpaceFlat q, KaPlane π → (↑(L.filter (fun l => l ≤ π)).card : ℝ) ≤ K^15*s) :
    ∃ u ∈ L, ∃ v ∈ L, (¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π) ∧
    ∃ S ⊆ W, (∀ T ∈ S, KaStem u v T) ∧ s^2/K^21 ≤ S.card ∧ (S.card:ℝ) ≤ s^2 / K^20 ∧
    ∃ D : SpaceFlat q → Finset (SpaceFlat q), ∀ T ∈ S,
      D T ⊆ L ∧ (∀ h ∈ D T, KaBrush u v T h) ∧ s^3/K^10 ≤ (D T).card ∧ ((D T).card:ℝ) ≤ s^3/K^9 := by
  have hK : 0 < K := by linarith
  have hS : 1 ≤ s := (one_le_pow₀ (by linarith : 1 ≤ K)).trans hs
  obtain ⟨u,hu,v,hv,h⟩ := ksSome P L W s K hk hs hL hW hN hM hp hl
  have hr : 2 ≤ s^2/K^20 := (le_div_iff₀ (by positivity)).mpr
    (by linarith [kaPow s K hk hs 20 (by decide), show 0 < K^20 by positivity, le_self_pow₀ hS (by decide : (2:ℕ) ≠ 0)])
  obtain ⟨S,hS',hs₁,hs₂⟩ := ksTrim _ _ K hr (by linarith) h
  have sub : S ⊆ W := hS'.trans (filter_subset _ _)
  have hT (T) (ht : T ∈ S) := (mem_filter.mp (hS' ht)).2
  refine ⟨u,hu,v,hv,?_,S,sub,hT,?_,hs₂,?_⟩
  · rintro ⟨π,hπ,hπu,hπv⟩
    have inc : S ⊆ L.filter (fun l => l ≤ π) := by
      intro T ht
      obtain ⟨hline,_,_,x,hxt,hxu,y,hyt,hyv,hne⟩ := hT T ht
      exact mem_filter.mpr ⟨hW (sub ht),kaJoin hline hxt hyt hne (hπu hxu) (hπv hyv)⟩
    have hh := hs₁.trans ((Nat.cast_le.mpr (card_le_card inc)).trans (hb π hπ))
    field_simp at hh
    linarith [kaPow s K hk hs 36 (by decide), show 0 < K^36 by positivity]
  · rwa [show s^2/K^21 = s^2/K^20/K by field_simp]
  · choose! D hd using (fun T (ht : T ∈ S) =>
      ksBrush P L T u v s K hk hs hL (hL u hu) (hL v hv) (hT T ht) hp (hl T (sub ht)) hb)
    exact ⟨D,hd⟩

theorem kgParam {q : ℕ} [Fact q.Prime] {u : SpaceFlat q} (hu : KaLine u)
    {o : SpacePoint q} (ho : o ∈ u) :
    ∃ e : SpacePoint q, ∀ p : SpacePoint q, p ∈ u ↔ ∃ a : ZMod q, a • e + o = p := by
  obtain ⟨e,_,he⟩ := finrank_eq_one_iff'.mp hu
  refine ⟨e.val,fun p => ⟨fun hp => ?_,?_⟩⟩
  · have h : p-o ∈ u.direction := AffineSubspace.vsub_mem_direction hp ho
    obtain ⟨a,ha⟩ := he ⟨p-o,h⟩
    have eq : a • e.val = p-o := congrArg Subtype.val ha
    exact ⟨a,by rw [eq,sub_add_cancel]⟩
  · rintro ⟨a,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (u.direction.smul_mem a e.property) ho

theorem kgPair {q : ℕ} [Fact q.Prime] {l : SpaceFlat q} (hl : KaLine l)
    (κ : KaChart q) {x y : SpacePoint q} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (p : SpacePoint q) :
    p ∈ l ↔ ∃ t : ZMod q, κ p = (1-t) • κ x + t • κ y := by
  have id (t : ZMod q) : κ (t • (y-x)+x) = (1-t) • κ x + t • κ y := by
    rw [← AffineMap.lineMap_apply_module',κ.apply_lineMap,AffineMap.lineMap_apply_module]
  constructor
  · intro hp
    have hs : Submodule.span (ZMod q) ({y-x} : Set (SpacePoint q)) = l.direction :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (AffineSubspace.vsub_mem_direction hy hx))
        ((finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hne))).trans hl.symm)
    have h : p-x ∈ l.direction := AffineSubspace.vsub_mem_direction hp hx
    rw [← hs] at h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨t,by rw [← id,ht,sub_add_cancel]⟩
  · rintro ⟨t,ht⟩
    rw [← id] at ht
    rw [κ.injective ht]
    exact l.smul_vsub_vadd_mem t hy hx hx

theorem kgFull {q : ℕ} [Fact q.Prime] {u v : SpaceFlat q}
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π)
    (o : SpacePoint q) (f : SpacePoint q →ₗ[ZMod q] SpacePoint q)
    (hu : ∀ p ∈ u, ∃ w, f w + o = p) (hv : ∀ p ∈ v, ∃ w, f w + o = p) :
    Function.Bijective f := by
  suffices h : Function.Surjective f from ⟨LinearMap.injective_iff_surjective.mpr h,h⟩
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨g,hg,hm⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
  let π := AffineSubspace.mk' o (LinearMap.ker g)
  have mem {p : SpacePoint q} (hp : ∃ w, f w + o = p) : p ∈ π := by
    obtain ⟨w,rfl⟩ := hp
    rw [AffineSubspace.mem_mk']
    change f w + o - o ∈ LinearMap.ker g
    rw [add_sub_cancel_right,LinearMap.mem_ker,← Submodule.mem_bot (ZMod q),← hm]
    exact Submodule.mem_map.mpr ⟨f w,LinearMap.mem_range_self f w,rfl⟩
  refine hsk ⟨π,?_,fun p hp => mem (hu p hp),fun p hp => mem (hv p hp)⟩
  rw [KaPlane,AffineSubspace.direction_mk']
  have eq := Module.Dual.finrank_ker_add_one_of_ne_zero hg
  have hd : Module.finrank (ZMod q) (SpacePoint q) = 3 := by simp [SpacePoint]
  rw [hd] at eq
  exact Nat.succ.inj eq

def kgFrame {q : ℕ} [Fact q.Prime] (u v T : SpaceFlat q) (κ : KaChart q) : Prop :=
  (∀ p, p ∈ u ↔ ∃ x : ZMod q, κ p = ![x,0,0]) ∧
  (∀ p, p ∈ v ↔ ∃ y : ZMod q, κ p = ![0,y,1]) ∧
  (∀ p, p ∈ T ↔ ∃ z : ZMod q, κ p = ![0,0,z])

theorem kgBuild {q : ℕ} [Fact q.Prime] {u v T : SpaceFlat q}
    (hu : KaLine u) (hv : KaLine v)
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π) (hT : KaStem u v T) :
    ∃ κ : KaChart q, kgFrame u v T κ := by
  obtain ⟨hT,_,_,o,ho,hou,w,hw,hwv,hne⟩ := hT
  obtain ⟨e,he⟩ := kgParam hu hou
  obtain ⟨f,hf⟩ := kgParam hv hwv
  let g : SpacePoint q →ₗ[ZMod q] SpacePoint q :=
    { toFun := fun p => p 0 • e + p 1 • f + p 2 • (w-o)
      map_add' := by
        intro p r
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro a p
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,mul_smul] }
  have gu (x : ZMod q) : g ![x,0,0] + o = x • e + o := by simp [g]
  have gv (y : ZMod q) : g ![0,y,1] + o = y • f + w := by
    simp [g,add_assoc]
  have bij : Function.Bijective g := by
    apply kgFull hsk o g
    · intro p hp
      obtain ⟨x,hx⟩ := (he p).mp hp
      exact ⟨![x,0,0],(gu x).trans hx⟩
    · intro p hp
      obtain ⟨y,hy⟩ := (hf p).mp hp
      exact ⟨![0,y,1],(gv y).trans hy⟩
  let τ : KaChart q :=
    (LinearEquiv.ofBijective g bij).toAffineEquiv.trans (AffineEquiv.vaddConst (ZMod q) o)
  let κ := τ.symm
  have eq (p r : SpacePoint q) : κ p = r ↔ g r + o = p := by
    change τ.symm p = r ↔ τ r = p
    exact τ.symm_apply_eq.trans eq_comm
  have ko : κ o = ![0,0,0] := (eq _ _).mpr (by rw [gu,zero_smul,zero_add])
  have kw : κ w = ![0,0,1] := (eq _ _).mpr (by rw [gv,zero_smul,zero_add])
  refine ⟨κ,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · simp only [eq,gu,he]
  · simp only [eq,gv,hf]
  · rw [kgPair hT κ ho hw hne,ko,kw]
    refine exists_congr fun t => ?_
    have eT : (1-t) • (![0,0,0] : SpacePoint q) + t • ![0,0,1] = ![0,0,t] := by
      ext i
      fin_cases i <;> simp
    rw [eT]

def kgStemForm {q : ℕ} [Fact q.Prime] (κ : KaChart q) (l : SpaceFlat q) (x y : ZMod q) :
    Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∀ p, p ∈ l ↔ ∃ t : ZMod q, κ p = ![(1-t)*x,t*y,t]

theorem kgStem {q : ℕ} [Fact q.Prime] {u v T l : SpaceFlat q} {κ : KaChart q}
    (frame : kgFrame u v T κ) (hl : KaStem u v l) (hn : ¬ KaMeet l T) :
    ∃ x y : ZMod q, kgStemForm κ l x y := by
  obtain ⟨hl,_,_,a,ha,hau,b,hb,hbv,ne⟩ := hl
  obtain ⟨x,hx⟩ := (frame.1 a).mp hau
  obtain ⟨y,hy⟩ := (frame.2.1 b).mp hbv
  refine ⟨x,y,?_,?_,fun p => ?_⟩
  · intro h
    subst x
    exact hn ⟨a,ha,(frame.2.2 a).mpr ⟨0,hx⟩⟩
  · intro h
    subst y
    exact hn ⟨b,hb,(frame.2.2 b).mpr ⟨1,hy⟩⟩
  · rw [kgPair hl κ ha hb ne,hx,hy]
    refine exists_congr fun t => ?_
    have e : (1-t) • (![x,0,0] : SpacePoint q) + t • ![0,y,1] = ![(1-t)*x,t*y,t] := by
      ext i
      fin_cases i <;> simp
    rw [e]

theorem kgFibreParam {q : ℕ} [Fact q.Prime] {h : SpaceFlat q} {κ : KaChart q}
    (hh : KaLine h) {z A B C : ZMod q} (hz : z ≠ 0) (hz' : z ≠ 1)
    (ha : A ≠ 0) (hb : B ≠ 0) {a p : SpacePoint q} (ha' : a ∈ h) (hp : p ∈ h)
    (ea : κ a = ![0,0,z]) (ep : κ p = ![A,B,C]) :
    ∃ b d : ZMod q, b ≠ 0 ∧ KaFibre κ b d h := by
  have ne : a ≠ p := by
    intro e
    have bad : (![A,B,C] : SpacePoint q) = ![0,0,z] := ep.symm.trans (e ▸ ea)
    exact ha (congrFun bad 0)
  let b := B*(z-1)/(A*z)
  let d := (C-z)/(A*z)
  have h1 := sub_ne_zero.mpr hz'
  refine ⟨b,d,div_ne_zero (mul_ne_zero hb h1) (mul_ne_zero ha hz),z,hz,hz',fun r => ?_⟩
  have eq (t : ZMod q) :
      (1-t) • (![0,0,z] : SpacePoint q) + t • ![A,B,C] =
        ![(t*(A*z))/z, (t*(A*z))*b/(z-1), z+(t*(A*z))*d] := by
    ext i
    fin_cases i <;> simp [b,d] <;> field_simp
    ring
  rw [kgPair hh κ ha' hp ne,ea,ep]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t*(A*z),ht.trans (eq t)⟩
  · rintro ⟨t,ht⟩
    refine ⟨t/(A*z),?_⟩
    rw [eq,div_mul_cancel₀ _ (mul_ne_zero ha hz)]
    exact ht

theorem kgFibre {q : ℕ} [Fact q.Prime] {u v T h l : SpaceFlat q} {κ : KaChart q}
    {x y : ZMod q} (frame : kgFrame u v T κ) (hh : KaBrush u v T h)
    (hl : kgStemForm κ l x y) (hm : KaMeet h l) :
    ∃ b d : ZMod q, b ≠ 0 ∧ KaFibre κ b d h := by
  obtain ⟨a,ha,hat⟩ := hh.2.1
  obtain ⟨z,hz⟩ := (frame.2.2 a).mp hat
  have hz0 : z ≠ 0 := by
    intro h0
    subst z
    exact hh.2.2.1 ⟨a,ha,(frame.1 a).mpr ⟨0,hz⟩⟩
  have hz1 : z ≠ 1 := by
    intro h1
    subst z
    exact hh.2.2.2 ⟨a,ha,(frame.2.1 a).mpr ⟨0,hz⟩⟩
  obtain ⟨p,hp,hpl⟩ := hm
  obtain ⟨t,ht⟩ := (hl.2.2 p).mp hpl
  have ht0 : t ≠ 0 := by
    intro h0
    subst t
    exact hh.2.2.1 ⟨p,hp,(frame.1 p).mpr ⟨x,by simpa using ht⟩⟩
  have ht1 : t ≠ 1 := by
    intro h1
    subst t
    exact hh.2.2.2 ⟨p,hp,(frame.2.1 p).mpr ⟨y,by simpa using ht⟩⟩
  exact kgFibreParam hh.1 hz0 hz1 (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht1)) hl.1)
    (mul_ne_zero ht0 hl.2.1) ha hp hz ht

theorem kgHit {q : ℕ} [Fact q.Prime] {h l : SpaceFlat q} {κ : KaChart q}
    {x y b d : ZMod q} (hf : KaFibre κ b d h) (hl : kgStemForm κ l x y) (hm : KaMeet h l) :
    x⁻¹ + b * y⁻¹ + d = 0 := by
  obtain ⟨z,hz,hz',hf⟩ := hf
  obtain ⟨hx,hy,hl⟩ := hl
  obtain ⟨p,hp,hpl⟩ := hm
  obtain ⟨w,hw⟩ := (hf p).mp hp
  obtain ⟨t,ht⟩ := (hl p).mp hpl
  have ex : w/z = (1-t)*x := congrFun (hw.symm.trans ht) 0
  have ey : w*b/(z-1) = t*y := congrFun (hw.symm.trans ht) 1
  have ez : z+w*d = t := congrFun (hw.symm.trans ht) 2
  have nw : w ≠ 0 := by
    intro e
    subst w
    simp only [zero_mul,add_zero] at ez
    subst t
    rw [zero_div] at ex
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz')) hx) ex.symm
  have ax : w*x⁻¹ = (1-t)*z := by
    rw [← div_eq_mul_inv,div_eq_iff hx,(div_eq_iff hz).mp ex]
    ring
  have ay : w*b*y⁻¹ = t*(z-1) := by
    rw [← div_eq_mul_inv,div_eq_iff hy,(div_eq_iff (sub_ne_zero.mpr hz')).mp ey]
    ring
  apply mul_left_cancel₀ nw
  rw [mul_zero,mul_add,mul_add,← mul_assoc w b,ax,ay]
  linear_combination ez

theorem kaCoord {q : ℕ} [Fact q.Prime] {u v T : SpaceFlat q}
    (hu : KaLine u) (hv : KaLine v)
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π) (hT : KaStem u v T) :
    ∃ (κ : KaChart q) (X Y : SpaceFlat q → ZMod q),
      (∀ l, KaStem u v l → ¬ KaMeet l T → ∀ m, KaStem u v m → ¬ KaMeet m T →
        X l = X m → Y l = Y m → l = m) ∧
      ∀ h, KaBrush u v T h → (∃ l, KaStem u v l ∧ ¬ KaMeet l T ∧ KaMeet h l) →
        ∃ b d : ZMod q, b ≠ 0 ∧ KaFibre κ b d h ∧
          ∀ l, KaStem u v l → ¬ KaMeet l T → KaMeet h l → X l + b * Y l + d = 0 := by
  obtain ⟨κ,frame⟩ := kgBuild hu hv hsk hT
  have chooseXY (l : SpaceFlat q) :
      ∃ x y, KaStem u v l → ¬ KaMeet l T → kgStemForm κ l x y := by
    by_cases hl : KaStem u v l ∧ ¬ KaMeet l T
    · obtain ⟨x,y,hs⟩ := kgStem frame hl.1 hl.2
      exact ⟨x,y,fun _ _ => hs⟩
    · exact ⟨0,0,fun h h' => (hl ⟨h,h'⟩).elim⟩
  choose X Y form using chooseXY
  refine ⟨κ,fun l => (X l)⁻¹,fun l => (Y l)⁻¹,?_,?_⟩
  · intro l hl hlt m hm hmt ex ey
    have hx : X l = X m := inv_injective ex
    have hy : Y l = Y m := inv_injective ey
    ext p
    rw [(form l hl hlt).2.2 p,(form m hm hmt).2.2 p,hx,hy]
  · rintro h hh ⟨l,hl,hlt,hm⟩
    obtain ⟨b,d,hb,hf⟩ := kgFibre frame hh (form l hl hlt) hm
    exact ⟨b,d,hb,hf,fun m hsm hmt hhm => kgHit hf (form m hsm hmt) hhm⟩

theorem kaFibreIn {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (_hb : b ≠ 0)
    {h : SpaceFlat q} (hh : KaFibre κ b d h) : ∀ p ∈ h, KaQuad κ b d p := by
  obtain ⟨z,hz,hz',hzp⟩ := hh
  intro p hp
  obtain ⟨t,ht⟩ := (hzp p).mp hp
  unfold KaQuad
  rw [ht]
  change t/z*(b*(z+t*d)+d*(t*b/(z-1))) = t*b/(z-1)*(z+t*d-1)
  have hz1 := sub_ne_zero.mpr hz'
  field_simp
  ring

theorem kqParam {q : ℕ} [Fact q.Prime] (κ : KaChart q) {l : SpaceFlat q}
    (hl : KaLine l) :
    ∃ x y z a c e : ZMod q, (a ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0) ∧
      ∀ p : SpacePoint q, p ∈ l ↔ ∃ t : ZMod q, κ p = ![x+t*a,y+t*c,z+t*e] := by
  have hd : l.direction ≠ ⊥ := Submodule.one_le_finrank_iff.mp (le_of_eq hl.symm)
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  have hw' : κ.linear w ≠ 0 := (map_ne_zero_iff _ κ.linear.injective).mpr hw0
  obtain ⟨o,ho⟩ := l.nonempty_iff_ne_bot.mpr (by
    intro h
    apply hd
    rw [h,AffineSubspace.direction_bot])
  have hs : Submodule.span (ZMod q) ({w} : Set (SpacePoint q)) = l.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
      ((finrank_span_singleton hw0).trans hl.symm)
  let v := κ.linear w
  refine ⟨κ o 0,κ o 1,κ o 2,v 0,v 1,v 2,?_,?_⟩
  · by_contra! h
    apply hw'
    change v = 0
    ext i
    fin_cases i <;> simp [h.1,h.2.1,h.2.2]
  have hparam (t : ZMod q) : κ (t • w +ᵥ o) =
      ![κ o 0+t*v 0,κ o 1+t*v 1,κ o 2+t*v 2] := by
    rw [κ.map_vadd,map_smul]
    ext i
    fin_cases i <;> simp [v,vadd_eq_add,add_comm]
  intro p
  constructor
  · intro hp
    have hh := AffineSubspace.vsub_mem_direction hp ho
    rw [← hs] at hh
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hh
    exact ⟨t,by rw [← hparam,ht,vsub_vadd]⟩
  · rintro ⟨t,ht⟩
    rw [κ.injective (ht.trans (hparam t).symm)]
    exact AffineSubspace.vadd_mem_of_mem_direction (l.direction.smul_mem t hw) ho

theorem kqZeros {F : Type} [Field F] (A B C i j k : F) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : A*i^2+B*i+C=0) (hj : A*j^2+B*j+C=0) (hk : A*k^2+B*k+C=0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : A*(i+j)+B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hij)
    linear_combination hi - hj
  have h₂ : A*(i+k)+B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hik)
    linear_combination hi - hk
  have hA : A = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hjk)
    linear_combination h₁ - h₂
  subst A
  simp only [zero_mul,zero_add] at h₁ hi
  exact ⟨rfl,h₁,by simpa [h₁] using hi⟩

theorem kqExpand {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d x y z a c e t : ZMod q)
    {p : SpacePoint q} (hp : κ p = ![x+t*a,y+t*c,z+t*e]) :
    KaQuad κ b d p ↔
      (a*(b*e+d*c)-c*e)*t^2 + (x*(b*e+d*c)+a*(b*z+d*y)-y*e-c*(z-1))*t +
        (x*(b*z+d*y)-y*(z-1)) = 0 := by
  unfold KaQuad
  rw [hp,← sub_eq_zero]
  change (x+t*a)*(b*(z+t*e)+d*(y+t*c))-(y+t*c)*(z+t*e-1) = 0 ↔ _
  ring_nf

theorem kaQuadOuter {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (_hb : b ≠ 0)
    (P : Finset (SpacePoint q)) {l : SpaceFlat q} (hl : KaLine l)
    (hout : ¬ ∀ p ∈ l, KaQuad κ b d p) :
    (P.filter (fun p => p ∈ l ∧ KaQuad κ b d p)).card ≤ 2 := by
  obtain ⟨x,y,z,a,c,e,_,par⟩ := kqParam κ hl
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp h
  obtain ⟨_,hul,huq⟩ := mem_filter.mp hu
  obtain ⟨_,hvl,hvq⟩ := mem_filter.mp hv
  obtain ⟨_,hwl,hwq⟩ := mem_filter.mp hw
  obtain ⟨i,hi⟩ := (par u).mp hul
  obtain ⟨j,hj⟩ := (par v).mp hvl
  obtain ⟨k,hk⟩ := (par w).mp hwl
  have hij : i ≠ j := by rintro rfl; exact huv (κ.injective (hi.trans hj.symm))
  have hik : i ≠ k := by rintro rfl; exact huw (κ.injective (hi.trans hk.symm))
  have hjk : j ≠ k := by rintro rfl; exact hvw (κ.injective (hj.trans hk.symm))
  obtain ⟨hA,hB,hC⟩ := kqZeros _ _ _ i j k hij hik hjk
    ((kqExpand κ b d x y z a c e i hi).mp huq)
    ((kqExpand κ b d x y z a c e j hj).mp hvq)
    ((kqExpand κ b d x y z a c e k hk).mp hwq)
  apply hout
  intro p hp
  obtain ⟨t,ht⟩ := (par p).mp hp
  rw [kqExpand κ b d x y z a c e t ht,hA,hB,hC]
  simp

theorem kqContained {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d x y z a c e : ZMod q)
    (hq : 3 ≤ q) {l : SpaceFlat q}
    (par : ∀ p : SpacePoint q, p ∈ l ↔ ∃ t : ZMod q, κ p = ![x+t*a,y+t*c,z+t*e])
    (h : ∀ p ∈ l, KaQuad κ b d p) :
    a*(b*e+d*c)-c*e = 0 ∧ x*(b*e+d*c)+a*(b*z+d*y)-y*e-c*(z-1) = 0 ∧
      x*(b*z+d*y)-y*(z-1) = 0 := by
  have hsize : 2 < (univ : Finset (ZMod q)).card := by rw [card_univ,ZMod.card]; exact hq
  obtain ⟨i,_,j,_,k,_,hij,hik,hjk⟩ := two_lt_card.mp hsize
  refine kqZeros _ _ _ i j k hij hik hjk ?_ ?_ ?_
  all_goals
    apply (kqExpand κ b d x y z a c e _ (κ.apply_symm_apply _)).mp
    exact h _ ((par _).mpr ⟨_,κ.apply_symm_apply _⟩)

def kqLine {q : ℕ} [Fact q.Prime] (b d : ZMod q) :
    Bool × Bool × ZMod q → ZMod q → SpacePoint q
  | (false,false,x), t => ![x,t,1+d*x]
  | (false,true,x), t => ![x,b*x,t]
  | (true,false,z), t => ![t,t*(b*z/(z-1)),z+t*(d*z)]
  | (true,true,y), t => ![t,y+t*(b+d*y),1+t*(b/y+d)]

theorem kqShift {q : ℕ} [Fact q.Prime] {f g : ZMod q → SpacePoint q}
    (x a : ZMod q) (ha : a ≠ 0) (h : ∀ t, f t = g (x+t*a)) :
    Set.range f = Set.range g := by
  have hs : Function.Surjective (fun t => x+t*a) := by
    intro s
    exact ⟨(s-x)/a, by dsimp; rw [div_mul_cancel₀ _ ha]; ring⟩
  rw [show f = g ∘ (fun t => x+t*a) from funext h, hs.range_comp]

theorem kqNormal {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (hb : b ≠ 0)
    (hq : 3 ≤ q) {l : SpaceFlat q} (h : ∀ p ∈ l, KaQuad κ b d p)
    (y z c e : ZMod q)
    (par : ∀ p : SpacePoint q, p ∈ l ↔ ∃ t : ZMod q, κ p = ![t,y+t*c,z+t*e]) :
    ∃ j, ∀ p : SpacePoint q, p ∈ l ↔ κ p ∈ Set.range (kqLine b d j) := by
  obtain ⟨hA,hB,hC⟩ := kqContained κ b d 0 y z 1 c e hq
    (by simpa only [mul_one,zero_add] using par) h
  simp only [zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,sub_eq_zero] at hC
  rcases hC with hy|hz
  · subst y
    simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at hA hB
    have hz : z-1 ≠ 0 := by
      intro h'
      rw [sub_eq_zero.mp h'] at hB
      exact hb (by simpa using hB)
    have hc : c = b*z/(z-1) := (eq_div_iff hz).mpr (sub_eq_zero.mp hB).symm
    have he : e = d*z := by
      apply mul_left_cancel₀ hb
      linear_combination -(z-1)*hA - (d-e)*hB
    refine ⟨(true,false,z),fun p => ?_⟩
    rw [par p,Set.mem_range]
    exact exists_congr fun t => by rw [eq_comm]; simp [kqLine,hc,he]
  · subst z
    simp only [one_mul,mul_one,zero_mul,mul_zero,zero_add,sub_self,sub_zero] at hA hB
    have hy : y ≠ 0 := by
      intro h'
      rw [h'] at hB
      exact hb (by simpa using hB)
    have hc : c = b+d*y := by
      apply mul_left_cancel₀ hb
      linear_combination -y*hA + (c-b)*hB
    have he : e = b/y+d := by
      field_simp
      linear_combination -hB
    refine ⟨(true,true,y),fun p => ?_⟩
    rw [par p,Set.mem_range]
    exact exists_congr fun t => by rw [eq_comm]; simp [kqLine,hc,he]

theorem kqClassify {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (hb : b ≠ 0)
    (hq : 3 ≤ q) {l : SpaceFlat q} (hl : KaLine l) (h : ∀ p ∈ l, KaQuad κ b d p) :
    ∃ j, ∀ p : SpacePoint q, p ∈ l ↔ κ p ∈ Set.range (kqLine b d j) := by
  obtain ⟨x,y,z,a,c,e,hne,par⟩ := kqParam κ hl
  let f (t : ZMod q) : SpacePoint q := ![x+t*a,y+t*c,z+t*e]
  have hr (p : SpacePoint q) : p ∈ l ↔ κ p ∈ Set.range f := by
    rw [par,Set.mem_range]
    exact exists_congr fun t => eq_comm
  by_cases ha : a = 0
  · obtain ⟨hA,hB,_⟩ := kqContained κ b d x y z a c e hq par h
    simp only [ha,zero_mul,add_zero,zero_sub,neg_eq_zero,mul_eq_zero] at hA hB
    rcases hA with hc|he
    · have he : e ≠ 0 := by tauto
      have hy : y = b*x := by
        apply mul_right_cancel₀ he
        rw [hc] at hB
        linear_combination -hB
      refine ⟨(false,true,x),fun p => ?_⟩
      rw [hr, kqShift (g := kqLine b d (false,true,x)) z e he ?_]
      intro t
      simp [f,ha,hc,kqLine,hy]
    · have hc : c ≠ 0 := by tauto
      have hz : z = 1+d*x := by
        apply mul_right_cancel₀ hc
        rw [he] at hB
        linear_combination -hB
      refine ⟨(false,false,x),fun p => ?_⟩
      rw [hr, kqShift (g := kqLine b d (false,false,x)) y c hc ?_]
      intro t
      simp [f,ha,he,kqLine,hz]
  · let g (t : ZMod q) : SpacePoint q :=
      ![t,(y-x*(c/a))+t*(c/a),(z-x*(e/a))+t*(e/a)]
    have hg : Set.range f = Set.range g := by
      apply kqShift x a ha
      intro t
      ext i
      fin_cases i <;> simp [g,f] <;> field_simp <;> ring
    apply kqNormal κ b d hb hq h (y-x*(c/a)) (z-x*(e/a)) (c/a) (e/a)
    intro p
    rw [hr,hg,Set.mem_range]
    exact exists_congr fun t => eq_comm

theorem kaQuadCount {q : ℕ} [Fact q.Prime] (κ : KaChart q) (b d : ZMod q) (hb : b ≠ 0)
    (hq : 3 ≤ q) (L : Finset (SpaceFlat q)) (hL : ∀ l ∈ L, KaLine l) :
    (L.filter (fun l => ∀ p ∈ l, KaQuad κ b d p)).card ≤ 4*q := by
  let X := L.filter fun l => ∀ p ∈ l, KaQuad κ b d p
  have code (l : SpaceFlat q) (hl : l ∈ X) :
      ∃ j, ∀ p : SpacePoint q, p ∈ l ↔ κ p ∈ Set.range (kqLine b d j) :=
    kqClassify κ b d hb hq (hL l (mem_filter.mp hl).1) (mem_filter.mp hl).2
  choose! f hf using code
  have hinj : Set.InjOn f ↑X := by
    intro l hl m hm h
    exact AffineSubspace.ext fun p => by rw [hf l hl,hf m hm,h]
  refine (card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj).trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  omega

noncomputable def kfP {q : ℕ} [Fact q.Prime] (x y : ZMod q) :
    Submodule (ZMod q) (SpacePoint q) := Submodule.span (ZMod q) {![x,y,1]}

noncomputable def kfForm {q : ℕ} [Fact q.Prime] (b d : ZMod q) :
    SpacePoint q →ₗ[ZMod q] ZMod q where
  toFun z := z 0 + b * z 1 + d * z 2
  map_add' := by
    intro x y
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

noncomputable def kfL {q : ℕ} [Fact q.Prime] (b d : ZMod q) :
    Submodule (ZMod q) (SpacePoint q) := LinearMap.ker (kfForm b d)

theorem kfPointRank {q : ℕ} [Fact q.Prime] (x y : ZMod q) :
    Module.finrank (ZMod q) (kfP x y) = 1 := by
  apply finrank_span_singleton
  intro h
  exact one_ne_zero (congrFun h 2)

theorem kfLineRank {q : ℕ} [Fact q.Prime] (b d : ZMod q) :
    Module.finrank (ZMod q) (kfL b d) = 2 := by
  have hn : kfForm b d ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun h ![1,0,0]
    simp [kfForm] at hz
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [show Module.finrank (ZMod q) (SpacePoint q) = 3 by simp [SpacePoint]] at hd
  exact Nat.succ.inj hd

theorem kfPointInj {q : ℕ} [Fact q.Prime] {x y x' y' : ZMod q}
    (h : kfP x y = kfP x' y') : x = x' ∧ y = y' := by
  have hp : ![x,y,1] ∈ kfP x y := Submodule.subset_span (Set.mem_singleton _)
  rw [h] at hp
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hp
  have h1 : a = 1 := by simpa using congrFun ha 2
  rw [h1,one_smul] at ha
  exact ⟨congrFun ha.symm 0,congrFun ha.symm 1⟩

theorem kfLineInj {q : ℕ} [Fact q.Prime] {b d b' d' : ZMod q}
    (h : kfL b d = kfL b' d') : b = b' ∧ d = d' := by
  have hb : ![-b,1,0] ∈ kfL b d := by
    rw [kfL,LinearMap.mem_ker]
    simp [kfForm]
  have hd : ![-d,0,1] ∈ kfL b d := by
    rw [kfL,LinearMap.mem_ker]
    simp [kfForm]
  rw [h,kfL,LinearMap.mem_ker] at hb hd
  simp [kfForm] at hb hd
  exact ⟨by linear_combination -hb,by linear_combination -hd⟩

theorem kfInc {q : ℕ} [Fact q.Prime] {x y b d : ZMod q} (h : x+b*y+d = 0) :
    kfP x y ≤ kfL b d := by
  rw [kfP,Submodule.span_singleton_le_iff_mem,kfL,LinearMap.mem_ker]
  simpa [kfForm] using h

theorem kfCount {q : ℕ} [Fact q.Prime] (P L : Finset (Submodule (ZMod q) (SpacePoint q))) :
    (auditProjectiveIncidences P L : ℝ) = c4Sum L P (fun l p => p ≤ l) := by
  rw [c4SumFlip]
  simp only [c4Sum,c4DegSum,auditProjectiveIncidences]
  rw [← sum_boole (s := P.product L) (p := fun z => z.1 ≤ z.2) (R := ℝ)]
  exact sum_product P L (fun z => if z.1 ≤ z.2 then (1:ℝ) else 0)

theorem kfPick {A B : Type} (H : Finset A) (φ : A → B) (g : A → ℝ) (f : B → ℝ)
    (q : ℕ) (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s) (hq : (q:ℝ) = s^2)
    (hn : ∀ l, 0 ≤ f l) (hi : ∀ h ∈ H, g h ≤ f (φ h)) (hm : s^4/K^44 ≤ ∑ h ∈ H, g h)
    (hD : ∀ h ∈ H, s/K^44 ≤ g h)
    (hf : ∀ h ∈ H, ((H.filter (fun j => φ j = φ h)).card:ℝ) ≤ K^15*s) :
    ∃ L ⊆ H.image φ, L.card ≤ q ∧ s^3/K^59 ≤ ∑ l ∈ L, f l := by
  have hk1 : 1 ≤ K := by linarith
  have pk := zero_lt_one.trans_le hk1
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  rcases le_total q (H.image φ).card with hlarge|hsmall
  · obtain ⟨L,hL,he⟩ := exists_subset_card_eq hlarge
    refine ⟨L,hL,he.le,?_⟩
    calc
      _ ≤ s^3/K^44 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hk1 (by decide))
      _ = ∑ _l ∈ L, s/K^44 := by rw [sum_const,nsmul_eq_mul,he,hq]; ring
      _ ≤ _ := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨h,hh,rfl⟩ := mem_image.mp (hL hl)
        exact (hD h hh).trans (hi h hh)
  · refine ⟨H.image φ,Subset.refl _,hsmall,?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K^15*s)
    have mapH : ∀ h ∈ H, φ h ∈ H.image φ := fun h hh => mem_image_of_mem φ hh
    calc
      _ = s^4/K^44 := by field_simp
      _ ≤ _ := hm
      _ ≤ ∑ h ∈ H, f (φ h) := sum_le_sum hi
      _ = ∑ l ∈ H.image φ, ∑ _h ∈ H.filter (fun j => φ j = l), f l :=
        (sum_fiberwise_of_maps_to' mapH f).symm
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun l hl => ?_
        obtain ⟨h,hh,rfl⟩ := mem_image.mp hl
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hf h hh) (hn _)

theorem kaProject {q : ℕ} [Fact q.Prime] (S H : Finset (SpaceFlat q)) (s K : ℝ)
    (hk : 1024 ≤ K) (hs : K^200 ≤ s) (hq : (q:ℝ) = s^2) (hn : S.card ≤ q)
    (X Y b d : SpaceFlat q → ZMod q) (R : SpaceFlat q → SpaceFlat q → Prop)
    (inj : ∀ l ∈ S, ∀ m ∈ S, X l = X m → Y l = Y m → l = m)
    (hi : ∀ h ∈ H, ∀ l ∈ S, R h l → X l + b h * Y l + d h = 0)
    (hm : s^4/K^44 ≤ c4Sum H S R)
    (hD : ∀ h ∈ H, s/K^44 ≤ c4Deg S R h)
    (hf : ∀ h ∈ H, (↑(H.filter (fun g => b g = b h ∧ d g = d h)).card:ℝ) ≤ K^15*s) :
    ∃ P L : Finset (Submodule (ZMod q) (Fin 3 → ZMod q)),
      (∀ p ∈ P, Module.finrank (ZMod q) p = 1) ∧
      (∀ l ∈ L, Module.finrank (ZMod q) l = 2) ∧
      P.card ≤ q ∧ L.card ≤ q ∧
      s^3 / K^59 ≤ (auditProjectiveIncidences P L:ℝ) := by
  let φ (h : SpaceFlat q) := kfL (b h) (d h)
  let ψ (l : SpaceFlat q) := kfP (X l) (Y l)
  let P := S.image ψ
  let f := c4Deg P (fun l p => p ≤ l)
  have hn' (l) : 0 ≤ f l := Nat.cast_nonneg _
  have hi' (h) (hh : h ∈ H) : c4Deg S R h ≤ f (φ h) := by
    unfold f c4Deg
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn ψ
    · intro l hl
      obtain ⟨hls,hr⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_image_of_mem ψ hls,kfInc (hi h hh l hls hr)⟩
    · intro l hl m hml eq
      obtain ⟨hx,hy⟩ := kfPointInj eq
      exact inj l (mem_filter.mp hl).1 m (mem_filter.mp hml).1 hx hy
  have hf' (h) (hh : h ∈ H) :
      ((H.filter (fun j => φ j = φ h)).card:ℝ) ≤ K^15*s := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hf h hh)
    intro j hj
    obtain ⟨hjH,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjH,kfLineInj eq⟩
  obtain ⟨L,hL,lc,tot⟩ := kfPick H φ (c4Deg S R) f q s K hk hs hq hn' hi' hm hD hf'
  refine ⟨P,L,?_,?_,card_image_le.trans hn,lc,?_⟩
  · intro p hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    exact kfPointRank _ _
  · intro l hl
    obtain ⟨h,_,rfl⟩ := mem_image.mp (hL hl)
    exact kfLineRank _ _
  · rw [kfCount]
    exact tot

theorem kaTrans {q : ℕ} [Fact q.Prime] {u v T : SpaceFlat q}
    (hu : KaLine u) (hv : KaLine v)
    (hsk : ¬ ∃ π : SpaceFlat q, KaPlane π ∧ u ≤ π ∧ v ≤ π) (hT : KaStem u v T)
    (L S H : Finset (SpaceFlat q)) (s K : ℝ)
    (hk : 1024 ≤ K) (hs : K^200 ≤ s) (hq : (q:ℝ) = s^2) (hn : S.card ≤ q)
    (hSt : ∀ l ∈ S, KaStem u v l ∧ ¬ KaMeet l T)
    (hH : ∀ h ∈ H, KaBrush u v T h) (hsub : H ⊆ L)
    (hQ : ∀ (κ : KaChart q) (b d : ZMod q), b ≠ 0 →
      (↑(L.filter (fun l => ∀ p ∈ l, KaQuad κ b d p)).card:ℝ) ≤ K^15*s)
    (R : SpaceFlat q → SpaceFlat q → Prop)
    (hi : ∀ h ∈ H, ∀ l ∈ S, R h l → KaMeet h l)
    (hm : s^4/K^44 ≤ c4Sum H S R)
    (hD : ∀ h ∈ H, s/K^44 ≤ c4Deg S R h) :
    ∃ P L : Finset (Submodule (ZMod q) (Fin 3 → ZMod q)),
      (∀ p ∈ P, Module.finrank (ZMod q) p = 1) ∧
      (∀ l ∈ L, Module.finrank (ZMod q) l = 2) ∧
      P.card ≤ q ∧ L.card ≤ q ∧
      s^3 / K^59 ≤ (auditProjectiveIncidences P L:ℝ) := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨κ,X,Y,inj,coords⟩ := kaCoord hu hv hsk hT
  have get (h : SpaceFlat q) :
      ∃ b d : ZMod q, h ∈ H → b ≠ 0 ∧ KaFibre κ b d h ∧
        ∀ l ∈ S, R h l → X l + b * Y l + d = 0 := by
    by_cases hh : h ∈ H
    · have pos : (0:ℝ) < ((S.filter (R h)).card : ℝ) :=
        lt_of_lt_of_le (by positivity) (hD h hh)
      obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp pos)
      obtain ⟨hlS,hlR⟩ := mem_filter.mp hl
      obtain ⟨b,d,hb,hf,eq⟩ := coords h (hH h hh)
        ⟨l,(hSt l hlS).1,(hSt l hlS).2,hi h hh l hlS hlR⟩
      exact ⟨b,d,fun _ => ⟨hb,hf,fun m hm hr =>
        eq m (hSt m hm).1 (hSt m hm).2 (hi h hh m hm hr)⟩⟩
    · exact ⟨0,0,fun h' => (hh h').elim⟩
  choose b d fact using get
  refine kaProject S H s K hk hs hq hn X Y b d R ?_ (fun h hh => (fact h hh).2.2) hm hD ?_
  · exact fun l hl m hm => inj l (hSt l hl).1 (hSt l hl).2 m (hSt m hm).1 (hSt m hm).2
  · intro h hh
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hQ κ (b h) (d h) (fact h hh).1)
    intro g hg
    obtain ⟨hgH,eb,ed⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hsub hgH,kaFibreIn κ (b h) (d h) (fact h hh).1 ?_⟩
    rw [← eb,← ed]
    exact (fact g hgH).2.1

theorem kaLast (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s) :
    s^3 + (K^15*s)^2 + (K^15*s)^2 + s^3*(s/K^44) + s^4/K^44 ≤ s^4/K^42 := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  have a : 4*s^3 ≤ s^4/K^42 := by
    field_simp
    linarith only [kaPow s K hk hs 42 (by decide),show 0 < K^42 by positivity]
  have b : (K^15*s)^2 ≤ s^3 := by
    field_simp
    linarith only [kaPow s K hk hs 30 (by decide),show 0 < K^30 by positivity]
  have e : 8*(s^4/K^44) ≤ s^4/K^42 := by field_simp; nlinarith
  rw [show s^3*(s/K^44)=s^4/K^44 by field_simp]
  linarith only [a,b,e]

theorem kaMain {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (s K : ℝ) (hk : 1024 ≤ K) (hs : K^200 ≤ s) (hq : (q:ℝ) = s^2)
    (hL : ∀ l ∈ L, KaLine l) (hsub : ∀ l ∈ L, ∀ p ∈ l, p ∈ P)
    (hN : (L.card:ℝ) ≤ K*s^4) (hM : s^4/K ≤ L.card) (hP : (P.card:ℝ) ≤ K*s^5)
    (hw : ∀ π : SpaceFlat q, KaPlane π → (auditLinesInPlane L π:ℝ) ≤ K*s^2) :
    ∃ U V : Finset (Submodule (ZMod q) (Fin 3 → ZMod q)),
      (∀ p ∈ U, Module.finrank (ZMod q) p = 1) ∧
      (∀ l ∈ V, Module.finrank (ZMod q) l = 2) ∧
      U.card ≤ q ∧ V.card ≤ q ∧
      s^3 / K^59 ≤ (auditProjectiveIncidences U V:ℝ) := by
  have pk : 0 < K := by linarith
  have ps : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨A,B,bl,W,wb,nw,hA,hW,rich⟩ := kaTrim P L s K hk hs hq hL hsub hN hM hP
  have nb := (Nat.cast_le (α:=ℝ)).mpr (card_le_card bl) |>.trans hN
  have lb : ∀ l ∈ B, KaLine l := fun l h => hL l (bl h)
  have hpl (π : SpaceFlat q) (hp : KaPlane π) :
      (↑(B.filter (fun l => l ≤ π)).card : ℝ) ≤ K^15*s := by
    apply rich (fun p => p ∈ π)
    refine ⟨(hw π hp).trans (by nlinarith [show 0 < K*s^2 by positivity]),?_⟩
    intro l h ho E
    apply le_trans _ (by decide : 1 ≤ 2)
    rw [card_le_one]
    intro a ha b hb
    have x := (mem_filter.mp ha).2
    have y := (mem_filter.mp hb).2
    exact of_not_not fun e => ho (fun _ k => kaJoin (hL l h) x.1 y.1 e x.2 y.2 k)
  have hquad (κ : KaChart q) (b d : ZMod q) (e : b ≠ 0) :
      (↑(B.filter (fun l => ∀ p ∈ l, KaQuad κ b d p)).card:ℝ) ≤ K^15*s := by
    have h3 : 3 ≤ q := by
      have h := kaPow s K hk hs 0 (by decide)
      rw [pow_zero,mul_one] at h
      exact_mod_cast (show (3:ℝ) ≤ q by nlinarith)
    have eq (M : Finset (SpaceFlat q)) : kaNum M (KaQuad κ b d) =
        (↑(M.filter (fun l => ∀ p ∈ l, KaQuad κ b d p)).card:ℝ) := by
      unfold kaNum
      congr 2
      ext l; simp [KaIn]
    rw [← eq B]
    apply rich (KaQuad κ b d)
    refine ⟨(eq L).le.trans ((Nat.cast_le.mpr (kaQuadCount κ b d e h3 L hL)).trans ?_),?_⟩
    · push_cast
      rw [hq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg s) (by linarith only [hk])) (by norm_num)
    · exact fun l h e' F => kaQuadOuter κ b d e F (hL l h) e'
  obtain ⟨u,hu,v,hv,hsk,S,sw,hSt,hsl,hsu,D,hd⟩ :=
    kaExtract A B W s K hk hs lb wb nb nw hA hW hpl
  obtain ⟨T,ht,hrow⟩ := kaOv S B D s K hk hs hsl nb
    (fun l h => (hd l h).1) (fun l h => (hd l h).2.2.1)
  have loss := kaLoss B S s K (sw.trans wb) hk hs hpl (lb u hu) (lb v hv) hsk ht hSt D hd
  let G := S.filter (fun U => ¬ KaMeet U T)
  let R (h U : SpaceFlat q) := h ∈ D U
  have hmass : s^4/K^42 ≤ s^3 + (K^15*s)^2 + (K^15*s)^2 + c4Sum (D T) G R := by
    rw [c4SumFlip]
    have eq (U : SpaceFlat q) : c4Deg (D T) (fun l h => R h l) U = (↑(D T ∩ D U).card:ℝ) := by
      simp only [c4Deg,R,filter_mem_eq_inter]
    simp only [c4Sum,eq]
    rw [← sum_filter_add_sum_filter_not S (fun U => KaMeet U T)] at hrow
    exact hrow.trans (add_le_add loss le_rfl)
  let H := (D T).filter (fun h => s/K^44 ≤ c4Deg G R h)
  have hn : G.card ≤ q := by
    apply (card_filter_le _ _).trans
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [hq]
    exact hsu.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
  have gs (l : SpaceFlat q) (hl : l ∈ G) : KaStem u v l ∧ ¬ KaMeet l T :=
    ⟨hSt l (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
  refine kaTrans (lb u hu) (lb v hv) hsk (hSt T ht) B G H s K hk hs hq hn gs
    (fun h hh => (hd T ht).2.1 h (mem_filter.mp hh).1) ((filter_subset _ _).trans (hd T ht).1)
    hquad R (fun h _ l m e => ((hd l (mem_filter.mp m).1).2.1 h e).2.1) ?_
    (fun _ h => (mem_filter.mp h).2)
  have hlim : ((D T).card:ℝ) ≤ s^3 :=
    (hd T ht).2.2.2.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
  have cut : c4Sum (D T) G R ≤ c4Sum H G R + s^3*(s/K^44) :=
    (szDrop (D T) (c4Deg G R) _ (by positivity)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlim (by positivity)))
  linarith only [hmass,kaLast s K hk hs,cut]

-- [REPAIR] L854-L856: read the lower-case l in the Wolff condition as the collection L. Write the fixed size and plane constants explicitly as c₀,C₀,W; ε is absolute and the resulting lower-bound constant is uniform in q,L,P.
-- [REPAIR] L908-L927: count common transversals with distinct intersection points on each transversal, so coplanar base lines force such transversals into that plane even if the base lines meet.
-- [REPAIR] L1075-L1081: normalize by a nonzero horizontal coefficient, retaining a free vertical direction coefficient d. This includes d=0 and avoids division by a possibly vanishing vertical direction.
theorem krNonempty {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (hL : ∀ l ∈ L, KaLine l) (hsub : ∀ l ∈ L, ∀ p ∈ l, p ∈ P) (h : 0 < (L.card:ℝ)) :
    1 ≤ (P.card:ℝ) := by
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp h)
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  rw [← kaCard (hL l hl)] at hq
  obtain ⟨p,hp⟩ := card_pos.mp hq
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨p,hsub l hl p (mem_filter.mp hp).2⟩)

theorem krSmall (Q D ε B : ℝ) (hq : 0 < Q) (hd : 1 ≤ D) (he : 0 < ε) (hp : 1 ≤ B)
    (h : Q^ε ≤ D) :
    (D^((5/2+ε)/ε))⁻¹ * Q^(5/2+ε) ≤ B := by
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  refine le_trans ((inv_mul_le_one₀ (by positivity : 0 < D^((5/2+ε)/ε))).mpr ?_) hp
  have hw := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (5/2+ε)/ε)
  rw [← Real.rpow_mul hq.le, mul_div_cancel₀ _ he.ne'] at hw
  exact hw

set_option maxRecDepth 2400 in
theorem krGrowth (Q D ε θ : ℝ) (hq : 1 ≤ Q) (hd : 1 ≤ D) (he : 0 < ε)
    (heq : ε*400 = θ) (h : D < Q^ε) :
    ∃ K : ℝ, D ≤ K ∧ Q^ε ≤ K ∧ K^200 < Q^θ := by
  have hq0 : 0 < Q := lt_of_lt_of_le zero_lt_one hq
  have hd0 : 0 < D := lt_of_lt_of_le zero_lt_one hd
  refine ⟨D * Q^ε,le_mul_of_one_le_right hd0.le (Real.one_le_rpow hq he.le),
    le_mul_of_one_le_left (by positivity) hd,?_⟩
  calc
    _ < ((Q^ε)^2)^200 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
      rw [sq]
      exact mul_lt_mul_of_pos_right h (by positivity)
    _ = (Q^ε)^(2*200) := (pow_mul _ _ _).symm
    _ = _ := by rw [← Real.rpow_mul_natCast hq0.le,← heq]; norm_num

theorem krInc (Q K C η : ℝ) (hq : 0 < Q) (hk : 1 ≤ K) (hc : C ≤ K)
    (h : (Q^(1/2:ℝ))^3 / K^59 ≤ C * Q^((3:ℝ)/2-η)) :
    Q^η ≤ K^200 := by
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one hk
  rw [← Real.rpow_mul_natCast hq.le, show (1/2:ℝ)*(↑(3:ℕ)) = 3/2 by norm_num,
    Real.rpow_sub hq, ← mul_div_assoc] at h
  have hx := (div_le_div_iff₀ (pow_pos hp 59) (Real.rpow_pos_of_pos hq η)).mp h
  calc
    _ ≤ C*K^59 := by
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hq (3/2))
      exact hx.trans_eq (by ac_rfl)
    _ ≤ K*K^59 := mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le _)
    _ = K^(59+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hk (by decide)

theorem krPrep {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q))
    (hL : ∀ l ∈ L, KaLine l) (hsub : ∀ l ∈ L, ∀ p ∈ l, p ∈ P)
    (K c₀ C₀ W ε : ℝ) (hK : 1024 ≤ K) (hc₀ : 0 < c₀)
    (hk₁ : c₀⁻¹ ≤ K) (hk₂ : C₀ ≤ K) (hk₃ : W ≤ K) (hk₄ : (q:ℝ)^ε ≤ K)
    (hs : K^200 ≤ (q:ℝ)^(1/2:ℝ))
    (hlow : c₀*(q:ℝ)^2 ≤ L.card) (hhigh : (L.card:ℝ) ≤ C₀*(q:ℝ)^2)
    (hplane : ∀ π : SpaceFlat q, KaPlane π → (auditLinesInPlane L π:ℝ) ≤ W*q)
    (hbad : (P.card:ℝ) ≤ (q:ℝ)^(5/2+ε)) :
    ∃ U V : Finset (Submodule (ZMod q) (Fin 3 → ZMod q)),
      (∀ p ∈ U, Module.finrank (ZMod q) p = 1) ∧
      (∀ l ∈ V, Module.finrank (ZMod q) l = 2) ∧
      U.card ≤ q ∧ V.card ≤ q ∧
      ((q:ℝ)^(1/2:ℝ))^3 / K^59 ≤ (auditProjectiveIncidences U V:ℝ) := by
  let s := (q:ℝ)^(1/2:ℝ)
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hs2 : s^2 = (q:ℝ) := by
    unfold s
    rw [← Real.rpow_mul_natCast hq.le,show (1/2:ℝ)*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
  have hs4 : s^4 = (q:ℝ)^2 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,hs2]
  have hs5 : s^5 = (q:ℝ)^(5/2:ℝ) := by
    unfold s
    rw [← Real.rpow_mul_natCast hq.le,show (1/2:ℝ)*↑(5:ℕ) = 5/2 by norm_num]
  refine kaMain P L s K hK hs hs2.symm hL hsub ?_ ?_ ?_ ?_
  · rw [hs4]
    exact hhigh.trans (mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _))
  · have hKi : K⁻¹ ≤ c₀ := (inv_le_iff_one_le_mul₀ hK0).mpr (by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hc₀).mp hk₁)
    rw [hs4,div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right hKi (sq_nonneg _)).trans hlow
  · rw [hs5]
    rw [Real.rpow_add hq,mul_comm] at hbad
    exact hbad.trans (mul_le_mul_of_nonneg_right hk₄ (by positivity))
  · intro π hπ
    rw [hs2]
    exact (hplane π hπ).trans (mul_le_mul_of_nonneg_right hk₃ hq.le)

set_option maxRecDepth 1800 in
theorem prove_claim_17 : claim_17 := by
  obtain ⟨η,C,hη,_,hinc⟩ := szIncidences 1 (by norm_num) (by norm_num)
  obtain ⟨ε,he,heq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*400 = min η (1/2) :=
    ⟨min η (1/2) / 400,by positivity,div_mul_cancel₀ _ (by norm_num)⟩
  refine ⟨ε,he,?_⟩
  intro c₀ C₀ W hc₀ _ _
  obtain ⟨D,hD,hD₁,hD₂,hD₃,hD₄⟩ :
      ∃ D : ℝ, 1024 ≤ D ∧ c₀⁻¹ ≤ D ∧ C₀ ≤ D ∧ W ≤ D ∧ C ≤ D := by
    refine ⟨max 1024 (max c₀⁻¹ (max C₀ (max W C))),?_⟩
    simp [le_max_iff]
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  refine ⟨(D^((5/2+ε)/ε))⁻¹,by positivity,?_⟩
  intro q hprime P L hL hlow hhigh hplane hsub
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr hprime.out.pos
  have hq1 : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hprime.out.pos
  by_cases hsmall : (q:ℝ)^ε ≤ D
  · exact krSmall q D ε P.card hq hD1 he
      (krNonempty P L hL hsub (lt_of_lt_of_le (by positivity) hlow)) hsmall
  refine le_trans (mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (Real.one_le_rpow hD1 (by positivity)))) ?_
  apply le_of_not_gt
  intro hbad
  obtain ⟨K,hDK,hqK,hg⟩ := krGrowth q D ε _ hq1 hD1 he heq (lt_of_not_ge hsmall)
  have hs : K^200 ≤ (q:ℝ)^(1/2:ℝ) := hg.le.trans
    (Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _))
  obtain ⟨U,V,hU,hV,hUq,hVq,hI⟩ := krPrep P L hL hsub K c₀ C₀ W ε
    (hD.trans hDK) hc₀ (hD₁.trans hDK) (hD₂.trans hDK) (hD₃.trans hDK) hqK
    hs hlow hhigh hplane hbad.le
  specialize hinc q U V hU hV
  rw [Real.rpow_one] at hinc
  have hηq : (q:ℝ)^η ≤ K^200 := krInc q K C η hq (hD1.trans hDK) (hD₄.trans hDK)
    (hI.trans (hinc (Nat.cast_le.mpr hUq) (Nat.cast_le.mpr hVq)))
  exact (not_le.mpr hg) ((Real.rpow_le_rpow_of_exponent_le hq1
    (min_le_left _ _)).trans hηq)

end Sub.S10996
