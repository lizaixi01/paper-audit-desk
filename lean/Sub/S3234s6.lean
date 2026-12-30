import Mathlib
import Audit.A3234
import Audit.A3234s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3234s6

open Audit.A3234 Audit.A3234s6 Finset
open scoped Classical

variable {n : ℕ}
private abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

private theorem matching (H : Edges n) :
    H ∈ matchingsK n ↔ Set.InjOn Prod.fst (H : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (H : Set (Fin n × Fin n)) := by
  simp only [matchingsK, mem_filter, mem_powerset, subset_univ, true_and]
  constructor
  · intro h
    exact ⟨fun _ ha _ hb e => Classical.byContradiction fun ne => (h _ ha _ hb ne).1 e,
      fun _ ha _ hb e => Classical.byContradiction fun ne => (h _ ha _ hb ne).2 e⟩
  · rintro ⟨l,r⟩ a ha b hb ne
    exact ⟨fun e => ne (l ha hb e), fun e => ne (r ha hb e)⟩

private def graphOf (S : Finset (Fin n)) (f : S ↪ Fin n) : Edges n :=
  univ.image fun a : S => (a.val,f a)

private theorem domain (S : Finset (Fin n)) (f : S ↪ Fin n) :
    (graphOf S f).image Prod.fst = S := by
  ext a
  rw [graphOf, image_image]
  simp

private theorem valid (S : Finset (Fin n)) (f : S ↪ Fin n) :
    graphOf S f ∈ matchingsK n := by
  apply matching _ |>.mpr
  constructor
  · intro _ ha _ hb e
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    rw [show a = b from Subtype.ext e]
  · intro _ ha _ hb e
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    rw [show a = b from f.injective e]

private theorem recover {S : Finset (Fin n)} (f g : S ↪ Fin n)
    (e : graphOf S f = graphOf S g) : f = g := by
  ext a : 1
  have m : (a.val, f a) ∈ graphOf S g := e ▸ mem_image_of_mem _ (mem_univ a)
  obtain ⟨b,_,h⟩ := mem_image.mp m
  have : b = a := Subtype.ext (congrArg Prod.fst h)
  subst b
  exact (congrArg Prod.snd h).symm

private theorem representation (H : Edges n) (h : H ∈ matchingsK n) (S : Finset (Fin n))
    (e : H.image Prod.fst = S) : ∃ f : S ↪ Fin n, graphOf S f = H := by
  have covers (a : S) : ∃ b, (a.val,b) ∈ H := by
    obtain ⟨⟨i,j⟩,hij,r⟩ := mem_image.mp (show a.val ∈ H.image Prod.fst from e.symm ▸ a.property)
    change i = a.val at r
    exact ⟨j, r ▸ hij⟩
  choose t ht using covers
  obtain ⟨l,r⟩ := (matching _).mp h
  let f : S ↪ Fin n := ⟨t,fun a b eq => Subtype.ext (congrArg Prod.fst (r (ht a) (ht b) eq))⟩
  refine ⟨f,?_⟩
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact ht a
  · intro z hz
    let a : S := ⟨z.1, e ▸ mem_image_of_mem Prod.fst hz⟩
    exact mem_image.mpr ⟨a,mem_univ _, l (ht a) hz rfl⟩

private theorem number (S : Finset (Fin n)) :
    ((matchingsK n).filter (fun H => H.image Prod.fst = S)).card =
    S.card.factorial * n.choose S.card := by
  have q : Fintype.card (S ↪ Fin n) = S.card.factorial * n.choose S.card := by
    rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [← q, ← card_univ]
  symm
  refine card_bij (fun f _ => graphOf S f)
    (fun f _ => mem_filter.mpr ⟨valid S f, domain S f⟩) (fun f _ g _ => recover f g) ?_
  intro H h
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨f,rfl⟩ := representation H a S b
  exact ⟨f,mem_univ _,rfl⟩

private theorem bySize (n : ℕ) (g : ℕ → ℝ) :
    (∑ H ∈ matchingsK n, g H.card) =
      ∑ k ∈ range (n+1), ((n.choose k : ℝ)^2 * k.factorial) * g k := by
  let allS := (univ : Finset (Fin n)).powerset
  have hm (H : Edges n) (_ : H ∈ matchingsK n) : H.image Prod.fst ∈ allS :=
    mem_powerset.mpr (subset_univ _)
  have hs (S : Finset (Fin n)) (_ : S ∈ allS) : S.card ∈ range (n+1) := by
    rw [mem_range, Nat.lt_succ_iff]
    simpa using card_le_univ S
  rw [← sum_fiberwise_of_maps_to hm]
  rw [← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro k _
  have u : allS.filter (fun S => S.card = k) = powersetCard k (univ : Finset (Fin n)) := by
    ext S
    simp [allS,mem_powersetCard]
  calc
    _ = ∑ S ∈ allS.filter (fun S => S.card = k),
        ((k.factorial * n.choose k : ℕ) : ℝ) * g k := by
      apply sum_congr rfl
      intro S hS
      have h := (mem_filter.mp hS).2
      have eq (H : Edges n)
          (hH : H ∈ (matchingsK n).filter (fun E => E.image Prod.fst = S)) :
          H.card = k := by
        obtain ⟨a,b⟩ := mem_filter.mp hH
        rw [← card_image_iff.mpr ((matching H).mp a).1, b, h]
      rw [sum_congr rfl (fun H hH => congrArg g (eq H hH)),sum_const,number,h,nsmul_eq_mul]
    _ = _ := by
      rw [u,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

private theorem poly (n : ℕ) (z : ℝ) :
    matchingPolyK n z = matchPolyKdd n z := by
  exact bySize n fun m => z ^ m

private theorem total (d : ℕ) (z : ℝ) :
    (∑ H ∈ matchingsK (d+1), (H.card : ℝ) * z ^ H.card) =
      ((d+1 : ℕ) : ℝ)^2 * z * matchPolyKdd d z := by
  rw [bySize (d+1) (fun k => (k : ℝ) * z^k), sum_range_succ', matchPolyKdd, mul_sum]
  simp only [Nat.cast_zero, zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Nat.factorial_succ, pow_succ z]
  have t : (((d+1 : ℕ) : ℝ) * (d.choose i : ℝ)) =
      (((d+1).choose (i+1) : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d i
  rw [Nat.cast_mul]
  calc
    _ = ((((d+1).choose (i+1) : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ))^2 *
        (i.factorial : ℝ) * z^i * z := by ring
    _ = _ := by rw [← t]; ring

private theorem density (d : ℕ) (z : ℝ) (hd : 2 ≤ d) :
    Audit.A3234s6.alphaMK d z = Audit.A3234.alphaMK d z := by
  cases d with
  | zero => omega
  | succ d =>
    unfold Audit.A3234s6.alphaMK Audit.A3234.alphaMK
    rw [total, poly, Nat.add_sub_cancel, mul_assoc _ z, mul_div_mul_left _ _ (by positivity)]

private theorem row (d i : ℕ) (z : ℝ) (hd : 2 ≤ d) (hi : i ≤ d-1) (U : ℕ → ℝ) :
    equalityDC d z U i ↔
      U (i-1) * ((i : ℝ)^2*z) =
        U i * (((d-1-i : ℕ) : ℝ) + (i : ℝ)^2*z) -
        U (i+1) * ((d-1-i : ℕ) : ℝ) + (i : ℝ)*z*betaVal i z -
        Audit.A3234.alphaMK d z * betaVal i z *
          (((d-1 : ℕ) : ℝ) * betaVal i z + (i : ℝ)*z) := by
  have dp : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold equalityDC
  rw [density d z hd, Nat.cast_sub hi,Nat.cast_sub (show 1 ≤ d by omega)]
  unfold beta betaVal
  push_cast
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

private theorem validDual (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z) :
    dualLam d z (d-1) = 0 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ d-1 → equalityDC d z (dualLam d z) i := by
  constructor
  · simp [dualLam, dualLamDown]
  intro i hi hle
  apply (row _ _ _ hd hle _).mpr
  have hpos : 0 < (i : ℝ) := by exact_mod_cast hi
  by_cases h : i = d-1
  · have h₁ : d - 1 - (i - 1) = 1 := by omega
    have h₂ : d - 1 - i = 0 := by omega
    unfold dualLam
    rw [h₁, h₂, dualLamDown, dualLamDown]
    rw [h]
    have hp : 0 < ((d-1 : ℕ) : ℝ) := by rw [← h]; exact hpos
    simp only [Nat.cast_zero,zero_add,zero_mul,mul_zero,sub_zero, betaVal,Int.cast_natCast]
    field_simp
    rw [Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    ring
  · let k := d-1-(i+1)
    have s₁ : d-1-(i-1) = k+2 := by omega
    have s₂ : d-1-i = k+1 := by omega
    unfold dualLam
    rw [s₁, s₂, dualLamDown]
    rw [show d-2-k = i by omega, ← s₂, div_mul_cancel₀ _ (by positivity)]

private theorem uniqueDual (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z) (U : ℕ → ℝ)
    (h0 : U (d-1) = 0) (hu : ∀ i : ℕ, 1 ≤ i → i ≤ d-1 → equalityDC d z U i) :
    ∀ t : ℕ, t ≤ d-1 → U t = dualLam d z t := by
  obtain ⟨v0,hv⟩ := validDual d z hd hz
  intro t ht
  have step : ∀ s, s ≤ d-1 → ∀ t, s ≤ t → t ≤ d-1 → U t = dualLam d z t := by
    intro s hs
    induction hs using Nat.decreasingInduction with
    | self =>
      intro t ht lt
      rw [show t = d-1 by omega, h0, v0]
    | of_succ s hs ih =>
      intro t ht lt
      by_cases e : s = t
      · subst t
        have a := (row d (s+1) z hd hs U).mp (hu (s+1) (by omega) hs)
        have b := (row d (s+1) z hd hs _).mp (hv (s+1) (by omega) hs)
        have w : U (s+1+1) * ((d-1-(s+1) : ℕ) : ℝ) =
            dualLam d z (s+1+1) * ((d-1-(s+1) : ℕ) : ℝ) := by
          by_cases hv : s+1+1 ≤ d-1
          · rw [ih _ (by omega) hv]
          · rw [show d-1-(s+1) = 0 by omega,Nat.cast_zero,mul_zero,mul_zero]
        rw [ih _ le_rfl hs,w,Nat.add_sub_cancel] at a
        rw [Nat.add_sub_cancel] at b
        exact mul_right_cancel₀ (by positivity) (a.trans b.symm)
      · exact ih t (by omega) lt
  exact step t ht t le_rfl ht

private theorem valEq (d t : ℕ) (z : ℝ) (hd : 2 ≤ d) (ht : 1 ≤ t) (tl : t ≤ d-1)
    (U : ℕ → ℝ) (u : ∀ i, i ≤ d-1 → U i = dualLam d z i) :
    Fval d z U t = FdVal d z t := by
  unfold Fval FdVal
  rw [if_neg (by omega : t ≠ 0), density d z hd, u t tl, u (t-1) (by omega)]

private theorem expression (d t : ℕ) (z : ℝ) (hd : 2 ≤ d) :
    ((t : ℝ) * ((d : ℝ) - 1) / matchingPolyK d z) *
      (∑ l ∈ Finset.Icc (t-1) (d-2),
        (((d-1-t).factorial : ℝ) / ((l+1-t).factorial : ℝ)) *
          z^(d-l) * matchingPolyK l z) = FdExplicit d z t := by
  simp only [FdExplicit,poly,Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]

theorem solution : Audit.A3234.claim_6 ↔ Audit.A3234s6.claim_1 := by
  constructor
  · intro h d hd z hz U h0 hu t ht tl
    exact (valEq d t z hd ht tl U (uniqueDual d z hd hz U h0 hu)).trans
      ((h d hd z hz t ht tl).trans (expression d t z hd).symm)
  · intro h d hd z hz t ht tl
    obtain ⟨h0,hu⟩ := validDual d z hd hz
    exact (valEq d t z hd ht tl (dualLam d z) (fun _ _ => rfl)).symm.trans
      ((h d hd z hz _ h0 hu t ht tl).trans (expression d t z hd))

end Sub.S3234s6
