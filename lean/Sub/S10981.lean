import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10981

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

theorem spScalar (δ N q B K : ℝ) (hδ : 0 < δ) (hn : 1 ≤ N)
    (hnq : N < q^(1-δ)) (hq : 1 < q) (_hb : 0 ≤ B) (hk : 1 ≤ K)
    (hbig : N ≤ 8*K*B) (hmin : min (B^2) q ≤ 2*((2:ℝ)^60*K^48*N)) :
    1/4*N^(1+min δ 1/50) ≤ K*N := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hQ : 0 < q := zero_lt_one.trans hq
  have hK : 0 < K := zero_lt_one.trans_le hk
  let η := min δ 1
  have hbase : N^η * N ≤ (8*K)^2 * (2*((2:ℝ)^60*K^48*N)) := by
    rcases min_le_iff.mp hmin with hb | hq'
    · calc
        _ ≤ N * N := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hn (min_le_right δ 1)).trans_eq (Real.rpow_one N)) hN.le
        _ = N^2 := (sq _).symm
        _ ≤ (8*K*B)^2 := pow_le_pow_left₀ hN.le hbig 2
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    · have hNq : N ≤ q := hnq.le.trans
        ((Real.rpow_le_rpow_of_exponent_le hq.le (show 1-δ ≤ 1 by linarith only [hδ])).trans_eq (Real.rpow_one q))
      have hη : N^η ≤ q^δ :=
        (Real.rpow_le_rpow_of_exponent_le hn (min_le_left _ _)).trans
          (Real.rpow_le_rpow hN.le hNq hδ.le)
      calc
        _ ≤ q^δ * q^(1-δ) :=
          mul_le_mul hη hnq.le hN.le (Real.rpow_pos_of_pos hQ δ).le
        _ = q := by rw [← Real.rpow_add hQ, show δ+(1-δ) = 1 by ring, Real.rpow_one]
        _ ≤ _ := hq'.trans (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (show 1 ≤ 8*K by linarith only [hk])))
  have hpow : N^η ≤ 2^67 * K^50 := by
    apply le_of_mul_le_mul_right _ hN
    apply hbase.trans_eq
    ring
  have hroot : N^(η/50) ≤ 4*K := by
    apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hN.le, show η/50 * ((50:ℕ):ℝ) = η by norm_num, mul_pow]
    exact hpow.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [Real.rpow_add hN, Real.rpow_one]
  change 1/4 * (N * N^(η/50)) ≤ K*N
  linarith only [mul_le_mul_of_nonneg_left hroot hN.le]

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

theorem spMin {q : ℕ} [Fact q.Prime] (A : Finset (ZMod q)) (K : ℝ)
    (hn : 2 ≤ A.card) (hk : 1 ≤ K)
    (ha : ((A+A).card:ℝ) ≤ K*A.card) (hm : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ B : Finset (ZMod q), (A.card:ℝ) ≤ 8*K*B.card ∧
      min ((B.card:ℝ)^2) (q:ℝ) ≤ 2*((2:ℝ)^60*K^48*A.card) := by
  obtain ⟨a,_,ha0,B,hBA,hB,hinter⟩ := ktAnchor A K hn hk hm
  refine ⟨B,hB,?_⟩
  let T := auditDilate A a
  have teq : T.card = A.card := (ktScale A a ha0 K ha).1
  have ht : T.Nonempty := Finset.card_pos.mp (by omega)
  have hd : ((T+T).card:ℝ) ≤ K*T.card := by
    rw [teq]
    exact (ktScale A a ha0 K ha).2
  have hcov (b) (hb : b ∈ B) : ∃ X : Finset (ZMod q),
      (X.card:ℝ) ≤ 8*K^3 ∧ auditDilate A b ⊆ X+(T-T) := by
    obtain ⟨hb0,hi⟩ := hinter b hb
    apply spCover T _ K ht
    apply ktCompare T _ K ht hk hd
    · rw [teq]
      exact (ktScale A b hb0 K ha).2
    · rw [teq]
      exact hi
  let H := (2:ℝ)^60*K^48*A.card
  have hH : (A.card:ℝ) ≤ H := le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk))
  apply spFinal B H ((Nat.cast_le.mpr (Finset.card_le_card hBA)).trans hH)
  intro z hz
  have hh := spNext A B T K ht hk hd hBA hcov z hz
  rw [teq] at hh
  exact hh

theorem prove_claim_1 : claim_1 := by
  intro δ hδ
  refine ⟨min δ 1 / 50,by positivity,1/4,by norm_num,?_⟩
  intro q hq A hlo hhi
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.out.one_lt
  have hn : (1:ℝ) < A.card := (Real.one_lt_rpow hq' hδ).trans hlo
  have h2 : 2 ≤ A.card := by exact_mod_cast (show 1 < A.card by exact_mod_cast hn)
  have hp : (0:ℝ) < A.card := by linarith
  have hne := Finset.card_pos.mp (by omega : 0 < A.card)
  let M := max ((A+A).card:ℝ) ((A*A).card:ℝ)
  let K := M / A.card
  have hk : 1 ≤ K := by
    apply (le_div_iff₀ hp).mpr
    rw [one_mul]
    exact (Nat.cast_le.mpr (Finset.card_le_card_add_right hne)).trans (le_max_left _ _)
  have he : K * A.card = M := div_mul_cancel₀ _ hp.ne'
  obtain ⟨B,hB,hmin⟩ := spMin A K h2 hk
    (by rw [he]; exact le_max_left _ _) (by rw [he]; exact le_max_right _ _)
  change 1/4*(A.card:ℝ)^(1+min δ 1/50) ≤ M
  rw [← he]
  exact (spScalar δ A.card q B.card K hδ hn.le hhi hq' (by positivity) hk hB hmin)

end Sub.S10981
