import Mathlib
import Audit.A9075

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11004

open Audit.A9075 Finset
open scoped Pointwise Classical

abbrev DePt (F : Type) := Fin 2 → F
abbrev DeSpace (F : Type) [Field F] := Submodule F (Fin 3 → F)
def deD {F : Type} [Field F] (x y : DePt F) := (x 0-y 0)^2+(x 1-y 1)^2
noncomputable def deInc {F : Type} [Field F] (P L : Finset (DeSpace F)) : ℕ :=
  ((P.product L).filter (fun p => p.1 ≤ p.2)).card

def auditDilate {F : Type*} [Mul F] [DecidableEq F] (A : Finset F) (x : F) : Finset F :=
  A.image (fun a => x * a)

def DeST : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime] (P L : Finset (Submodule (ZMod q) (Fin 3 → ZMod q))),
        (∀ p ∈ P, Module.finrank (ZMod q) p = 1) →
        (∀ l ∈ L, Module.finrank (ZMod q) l = 2) →
        (P.card : ℝ) ≤ (q : ℝ) ^ α → (L.card : ℝ) ≤ (q : ℝ) ^ α →
          (deInc P L : ℝ) ≤ C * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - ε)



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
    (deInc P L : ℝ) = c4Sum P L (· ≤ ·) := by
  simp only [c4Sum, c4DegSum, deInc]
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
    (deInc P L:ℝ) ≤ 2*s^3 := by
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
    (hI : s^3/K ≤ (deInc P L:ℝ))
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
theorem deST : DeST := by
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

theorem dgNe {p : ℕ} [Fact p.Prime] (hp : p%4=3) {z y : DePt (ZMod p)}
    (hz : z ≠ y) : deD z y ≠ 0 := by
  intro h
  unfold deD at h
  by_cases hb : z 1-y 1 = 0
  · rw [hb,zero_pow (by decide : 2 ≠ 0),add_zero,sq_eq_zero_iff] at h
    exact hz (funext (Fin.forall_fin_two.mpr ⟨sub_eq_zero.mp h,sub_eq_zero.mp hb⟩))
  have sq : IsSquare (-1 : ZMod p) := by
    refine ⟨(z 0-y 0)/(z 1-y 1),?_⟩
    rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hb)]
    linear_combination -h
  exact FiniteField.isSquare_neg_one_iff.mp sq (by rw [ZMod.card,hp])

noncomputable def dgL {F : Type} [Field F] (y z : DePt F) : (Fin 3 → F) →ₗ[F] F where
  toFun u := 2 * ((z 0-y 0)*u 0 + (z 1-y 1)*u 1) - deD z y * u 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem dgKer {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {y z w : DePt F}
    (hz : deD z y ≠ 0) (hw : deD w y ≠ 0)
    (he : (dgL y z).ker = (dgL y w).ker) : z = w := by
  have h (u : Fin 3 → F) (hu : dgL y z u = 0) : dgL y w u = 0 :=
    LinearMap.mem_ker.mp (he ▸ LinearMap.mem_ker.mpr hu)
  have ha : (w 0-y 0)*deD z y = (z 0-y 0)*deD w y := by
    have hx := h ![deD z y,0,2*(z 0-y 0)] (by simp [dgL]; ring)
    simp [dgL] at hx
    apply mul_left_cancel₀ h2
    linear_combination hx
  have hb : (w 1-y 1)*deD z y = (z 1-y 1)*deD w y := by
    have hx := h ![0,deD z y,2*(z 1-y 1)] (by simp [dgL]; ring)
    simp [dgL] at hx
    apply mul_left_cancel₀ h2
    linear_combination hx
  have eq : deD z y = deD w y := by
    apply mul_left_cancel₀ (mul_ne_zero hw hz)
    calc
      _ = ((w 0-y 0)*deD z y)^2 + ((w 1-y 1)*deD z y)^2 := by unfold deD; ring
      _ = _ := by rw [ha,hb]; unfold deD; ring
  rw [← eq] at ha hb
  exact funext (Fin.forall_fin_two.mpr
    ⟨(sub_left_inj.mp (mul_right_cancel₀ hz ha)).symm,(sub_left_inj.mp (mul_right_cancel₀ hz hb)).symm⟩)

theorem deGeo {p : ℕ} [Fact p.Prime] (hp : p%4=3) (y : DePt (ZMod p)) :
    ∃ A B : DePt (ZMod p) → DeSpace (ZMod p), Function.Injective A ∧
      Set.InjOn B {z | z ≠ y} ∧
      (∀ x, Module.finrank (ZMod p) (A x) = 1) ∧
      (∀ z, z ≠ y → Module.finrank (ZMod p) (B z) = 2) ∧
      (∀ x z, z ≠ y → deD x y = deD x z → A x ≤ B z) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2:ℕ) : ZMod p) = 0 := by simpa using h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    omega
  let a : DePt (ZMod p) → Fin 3 → ZMod p := fun x => ![x 0-y 0,x 1-y 1,1]
  refine ⟨fun x => Submodule.span (ZMod p) {a x},fun z => (dgL y z).ker,?_,?_,?_,?_,?_⟩
  · intro x z h
    dsimp only at h
    have hmem : a x ∈ Submodule.span (ZMod p) {a z} := by
      rw [← h]
      exact Submodule.subset_span (by simp)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc1 : c = 1 := by simpa [a] using congrFun hc 2
    rw [hc1,one_smul] at hc
    exact funext (Fin.forall_fin_two.mpr
      ⟨sub_left_inj.mp (congrFun hc.symm 0),sub_left_inj.mp (congrFun hc.symm 1)⟩)
  · exact fun _ hz _ hw => dgKer h2 (dgNe hp hz) (dgNe hp hw)
  · exact fun x => finrank_span_singleton (fun h => one_ne_zero (congrFun h 2))
  · intro z hz
    have ne : dgL y z ≠ 0 := by
      intro he
      exact dgNe hp hz (by simpa [dgL] using LinearMap.congr_fun he ![0,0,1])
    have hr := (dgL y z).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr ne),
      finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hr
    dsimp only
    omega
  · intro x z _ h
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    simp [a,dgL,deD]
    unfold deD at h
    linear_combination h

theorem dpSum {X : Type} (S : Finset X) (f : X → ℝ) (N C U : ℝ)
    (hn : 1 ≤ N) (hu : 0 ≤ U) (hc : (S.card:ℝ) ≤ C*N)
    (h : ∀ A ⊆ S, (A.card:ℝ) ≤ N → ∑ x ∈ A, f x ≤ U) :
    ∑ x ∈ S, f x ≤ (2*C+1)*U := by
  have hn0 : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have hfloor := Nat.floor_le hn0.le
  have hn1 := (Nat.one_le_floor_iff N).mpr hn
  have hhalf : N ≤ 2*(⌊N⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one N,show (1:ℝ) ≤ ⌊N⌋₊ from Nat.one_le_cast.mpr hn1]
  refine le_of_mul_le_mul_left ?_ hn0
  calc
    _ ≤ (2*(S.card:ℝ)+N)*U := by
      clear hc
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        by_cases hs : (S.card:ℝ) ≤ N
        · refine (mul_le_mul_of_nonneg_left (h S (Subset.refl _) hs) hn0.le).trans ?_
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hu
        obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq
          (Nat.cast_le.mp (hfloor.trans (lt_of_not_ge hs).le))
        have hne : A.Nonempty := card_pos.mp (by rw [hcard]; exact hn1)
        have ht := ih (S \ A) (sdiff_ssubset hA hne)
          (fun B hB => h B (hB.trans sdiff_subset))
        have hsz : ((S \ A).card:ℝ) + ⌊N⌋₊ = S.card := by
          rw [← hcard]
          exact_mod_cast card_sdiff_add_card_eq_card hA
        rw [← sum_sdiff hA,mul_add]
        refine (add_le_add ht (mul_le_mul_of_nonneg_left
          (h A hA (hcard.symm ▸ hfloor)) hn0.le)).trans ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hsz,hhalf]) hu
    _ ≤ (2*(C*N)+N)*U := by gcongr
    _ = _ := by ring

theorem dpInc {F : Type} [Field F] (P L : Finset (DeSpace F)) :
    (deInc P L:ℝ) = ∑ x ∈ P, ∑ y ∈ L, if x ≤ y then (1:ℝ) else 0 := by
  rw [← sum_product',sum_boole]
  rfl

theorem dePart {p : ℕ} [Fact p.Prime] (P L : Finset (DeSpace (ZMod p))) (N C U : ℝ)
    (hn : 1 ≤ N) (hc : 0 < C) (hu : 0 ≤ U)
    (hp : (P.card:ℝ) ≤ C*N) (hl : (L.card:ℝ) ≤ C*N)
    (h : ∀ A ⊆ P, ∀ B ⊆ L, (A.card:ℝ) ≤ N → (B.card:ℝ) ≤ N → (deInc A B:ℝ) ≤ U) :
    (deInc P L:ℝ) ≤ (2*C+1)^2*U := by
  rw [dpInc,sq,mul_assoc]
  apply dpSum P _ N C _ hn (by positivity) hp
  intro A hA ha
  rw [sum_comm]
  apply dpSum L _ N C U hn hu hl
  intro B hB hb
  rw [sum_comm,← dpInc]
  exact h A hA B hB ha hb

theorem dcFiber {α β : Type} [DecidableEq β] (A : Finset α) (D : Finset β)
    (g : α → β) (hg : ∀ y ∈ A, g y ∈ D) :
    (A.card:ℝ)^2 ≤ (D.card:ℝ) * ∑ y ∈ A, ∑ z ∈ A, if g y = g z then (1:ℝ) else 0 := by
  let w (t : β) : ℝ := ∑ z ∈ A, if t = g z then 1 else 0
  have key (r : β → ℝ) : ∑ t ∈ D, w t * r t = ∑ y ∈ A, r (g y) := by
    simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y hy => by simp [hg y hy]
  have hm := key (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at hm
  have he := key w
  simp only [← sq] at he
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hm, he] at h
  exact h

theorem dcColumn {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (g : α → α → β) (y : α) (hy : y ∈ A) :
    (∑ x ∈ A, ∑ z ∈ A, if g x y = g x z then (1:ℝ) else 0) =
      (A.card:ℝ) + (((A ×ˢ A.erase y).filter (fun t => g t.1 y = g t.1 t.2)).card:ℝ) := by
  have h (x : α) : (∑ z ∈ A, if g x y = g x z then (1:ℝ) else 0) =
      1 + ∑ z ∈ A.erase y, if g x y = g x z then (1:ℝ) else 0 := by
    rw [← sum_erase_add _ _ hy]
    simp [add_comm]
  rw [← sum_boole, sum_product]
  simp only [h, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

theorem deCount {p : ℕ} [Fact p.Prime] (P : Finset (DePt (ZMod p))) (U : ℝ)
    (h : ∀ y ∈ P, (((P ×ˢ P.erase y).filter (fun t => deD t.1 y = deD t.1 t.2)).card:ℝ) ≤ U) :
    (P.card:ℝ)^2 ≤ ((auditDistances P).card:ℝ)*(P.card+U) := by
  rcases P.eq_empty_or_nonempty with h0 | hp
  · subst P
    simp [auditDistances]
  have hp' : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  apply le_of_mul_le_mul_left _ hp'
  calc
    _ = ∑ _x ∈ P, (P.card:ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ P, ((auditDistances P).card:ℝ) *
        ∑ y ∈ P, ∑ z ∈ P, if deD x y = deD x z then (1:ℝ) else 0 := by
      refine sum_le_sum fun x hx => dcFiber P _ (deD x) ?_
      intro y hy
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    _ = ((auditDistances P).card:ℝ) *
        ∑ y ∈ P, ∑ x ∈ P, ∑ z ∈ P, if deD x y = deD x z then (1:ℝ) else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ ((auditDistances P).card:ℝ) * ∑ _y ∈ P, ((P.card:ℝ)+U) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun y hy => ?_
      rw [dcColumn P deD y hy]
      exact add_le_add le_rfl (h y hy)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem deReal (ε C : ℝ) (he : 0 < ε) (hc : 0 < C) :
    ∃ e : ℝ, 0 < e ∧ ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ →
    ∃ c : ℝ, 0 < c ∧ ∀ N M D : ℝ, 1 ≤ N → c₀*N ≤ M → 1 ≤ M → 0 ≤ D →
      M^2 ≤ D*(M + (2*C₀+1)^2*(C*N^((3:ℝ)/2-ε))) →
      c*M^((1:ℝ)/2+e) ≤ D := by
  let e := min ε (1/2)
  have he' : 0 < e := lt_min he (by norm_num)
  have hε : e ≤ ε := min_le_left _ _
  have he2 : e ≤ 1/2 := min_le_right _ _
  let a := 3/2 - e
  have ha : 1 ≤ a := by unfold a; linarith
  refine ⟨e,he',?_⟩
  intro c₀ C₀ hc₀ hC₀
  let K := (2*C₀+1)^2 * C / c₀^a
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(1+K)⁻¹,by positivity,?_⟩
  intro N M D hn hnm hm hd h
  have hm0 : 0 < M := zero_lt_one.trans_le hm
  have hN : N^((3:ℝ)/2-ε) ≤ M^a / c₀^a := by
    calc
      _ ≤ N^a := Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_left hε _)
      _ ≤ (M/c₀)^a := Real.rpow_le_rpow (by linarith)
        ((le_div_iff₀ hc₀).mpr (by rwa [mul_comm])) (by linarith)
      _ = _ := Real.div_rpow hm0.le hc₀.le a
  have hb : M + (2*C₀+1)^2*(C*N^((3:ℝ)/2-ε)) ≤ (1+K)*M^a := by
    rw [add_mul, one_mul]
    refine add_le_add (by simpa using Real.rpow_le_rpow_of_exponent_le hm ha) ?_
    calc
      _ ≤ (2*C₀+1)^2*(C*(M^a / c₀^a)) := by gcongr
      _ = K*M^a := by unfold K; ring
  apply le_of_mul_le_mul_right _ (show 0 < (1+K)*M^a by positivity)
  calc
    _ = M^2 := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ (by positivity : 1+K ≠ 0), one_mul,
        ← Real.rpow_add hm0, show 1/2 + e + a = (2:ℝ) by unfold a; ring]
      norm_num
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hb hd)

theorem dePairs {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    (P : Finset (DePt (ZMod p))) (y : DePt (ZMod p)) (N C U : ℝ)
    (hn : 1 ≤ N) (hc : 0 < C) (hu : 0 ≤ U) (hP : (P.card:ℝ) ≤ C*N)
    (h : ∀ A B : Finset (DeSpace (ZMod p)), (∀ a ∈ A, Module.finrank (ZMod p) a = 1) →
      (∀ b ∈ B, Module.finrank (ZMod p) b = 2) →
      (A.card:ℝ) ≤ N → (B.card:ℝ) ≤ N → (deInc A B:ℝ) ≤ U) :
    (((P ×ˢ P.erase y).filter (fun t => deD t.1 y = deD t.1 t.2)).card:ℝ) ≤
      (2*C+1)^2 * U := by
  obtain ⟨A,B,ha,hb,da,db,hh⟩ := deGeo hp y
  let S := P.image A
  let T := (P.erase y).image B
  have hS : (S.card:ℝ) ≤ C*N := (Nat.cast_le.mpr card_image_le).trans hP
  have hT : (T.card:ℝ) ≤ C*N :=
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card (erase_subset y P)))).trans hP
  have hw := dePart S T N C U hn hc hu hS hT (by
    intro X hx Y hy
    apply h
    · intro a ha'
      obtain ⟨x,_,rfl⟩ := mem_image.mp (hx ha')
      exact da x
    · intro b hb'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hy hb')
      exact db z (mem_erase.mp hz).1)
  refine le_trans ?_ hw
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun t => (A t.1, B t.2))
  · rintro ⟨x,z⟩ hx
    obtain ⟨h0,hd⟩ := mem_filter.mp hx
    obtain ⟨hu',hz⟩ := mem_product.mp h0
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hu',mem_image_of_mem _ hz⟩,
      hh x z (mem_erase.mp hz).1 hd⟩
  · intro t ht u htu e
    exact Prod.ext (ha (congrArg Prod.fst e)) (hb
      (mem_erase.mp (mem_product.mp (mem_filter.mp ht).1).2).1
      (mem_erase.mp (mem_product.mp (mem_filter.mp htu).1).2).1 (congrArg Prod.snd e))

-- [REPAIR] L811-L815: stronger size range. The frozen claim extends the printed equality
-- |P| = p^α to c₀ p^α ≤ |P| ≤ C₀ p^α. The gain ε only depends on α, and c may
-- also depend on c₀ and C₀. Taking c₀ = C₀ = 1 recovers the exact statement.
theorem prove_claim_3 : claim_3 := by
  intro α ha ha'
  obtain ⟨ε,C,he,hc,hs⟩ := deST α ha ha'
  obtain ⟨e,hpos,hh⟩ := deReal ε C he hc
  refine ⟨e,hpos,?_⟩
  intro c₀ C₀ h0 h1
  obtain ⟨c,hc',hr⟩ := hh c₀ C₀ h0 h1
  refine ⟨c,hc',?_⟩
  intro p hpr P hp hmin hmax
  have hn : 1 ≤ (p:ℝ)^α := Real.one_le_rpow (by exact_mod_cast hpr.out.one_le) ha.le
  have hm : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hmin
  refine hr _ _ _ hn hmin (by exact_mod_cast (show 1 ≤ P.card from Nat.cast_pos.mp hm)) (by positivity) ?_
  apply deCount
  intro y _
  exact dePairs hp P y _ _ _ hn h1 (by positivity) hmax (hs p)

end Sub.S11004
