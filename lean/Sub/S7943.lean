import Mathlib
import Audit.A6035

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7943

open Audit.A6035

open Finset Matrix

theorem charOdd {K : Type} [Field K] [Fintype K]
    (h : Fintype.card K % 4 = 3) : ringChar K ≠ 2 := by
  intro e
  have hh := FiniteField.even_card_of_char_two e
  omega

theorem charNeg {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Fintype.card K % 4 = 3) (a : K) :
    quadraticChar K (-a) = -quadraticChar K a := by
  have he : quadraticChar K (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by rw [FiniteField.isSquare_neg_one_iff]; simp [h])
  rw [← neg_one_mul a, map_mul, he, neg_one_mul]

theorem charTranslate {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Fintype.card K % 4 = 3) (a : K) : ∑ y : K, quadraticChar K (a+y) = 0 :=
  (Equiv.sum_comp (Equiv.addLeft a) (quadraticChar K)).trans (quadraticChar_sum_zero (charOdd h))

theorem charCorrelation {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Fintype.card K % 4 = 3) (a b : K) :
    ∑ y : K, quadraticChar K (a+y) * quadraticChar K (b+y) =
      (if a = b then (Fintype.card K:ℤ) else 0) - 1 := by
  let χ := quadraticChar K
  by_cases hab : a = b
  · subst b
    have hs (y : K) : χ (a+y) * χ (a+y) = 1 - (if y = -a then 1 else 0) := by
      by_cases hy : y = -a
      · simp [χ,hy]
      · have hn : a+y ≠ 0 := by rw [add_comm]; exact mt eq_neg_iff_add_eq_zero.mpr hy
        rw [← sq, show χ (a+y)^2 = 1 from quadraticChar_sq_one hn, ite_eq_right hy, sub_zero]
    rw [ite_eq_left rfl, sum_congr rfl (fun y _ => hs y), sum_sub_distrib]
    simp
  · let E : K ≃ K := (((Equiv.addLeft b).trans (Equiv.inv K)).trans
        (Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab))).trans (Equiv.addLeft 1)
    have hs (y : K) : χ (a+y)*χ (b+y) = χ (E y) - (if y = -b then 1 else 0) := by
      have hE : E y = 1+(a-b)/(b+y) := by rw [div_eq_mul_inv]; rfl
      rw [hE]
      by_cases hy : y = -b
      · simp [χ,hy]
      · have hn : b+y ≠ 0 := by
          rw [add_comm]
          exact mt eq_neg_iff_add_eq_zero.mpr hy
        rw [ite_eq_right hy, sub_zero]
        have he : (1+(a-b)/(b+y))*(b+y) = a+y := by field_simp; ring
        calc
          _ = χ ((1+(a-b)/(b+y))*(b+y))*χ (b+y) := by rw [he]
          _ = _ := by
            rw [map_mul, mul_assoc, ← sq, show χ (b+y)^2 = 1 from quadraticChar_sq_one hn, mul_one]
    rw [ite_eq_right hab, sum_congr rfl (fun y _ => hs y), sum_sub_distrib, Equiv.sum_comp E]
    rw [show ∑ x, χ x = 0 from quadraticChar_sum_zero (charOdd h)]
    simp

structure SquareList {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} (x : Fin n → K) : Prop where
  size : 2*n+1 = Fintype.card K
  mod4 : Fintype.card K % 4 = 3
  inj : Function.Injective x
  pos : ∀ i, quadraticChar K (x i) = 1

theorem noZeroEntry {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (i : Fin n) : x i ≠ 0 := by
  intro hi
  have ht := h.pos i
  rw [hi,quadraticChar_zero] at ht
  exact zero_ne_one ht

theorem noOpposite {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (i j : Fin n) : x i ≠ -x j := by
  intro he
  have ht := h.pos i
  rw [he,charNeg h.mod4,h.pos] at ht
  norm_num at ht

theorem signedEnumeration {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (f : K → ℤ) :
    (∑ i, (f (x i)+f (-x i))) + f 0 = ∑ y, f y := by
  let e : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (fun i => -x i)) (fun _ => 0)
  have hi : Function.Injective e := by
    rintro ((i|i)|⟨⟩) ((j|j)|⟨⟩) he <;>
      simp [e, h.inj.eq_iff, noOpposite h, (noOpposite h _ _).symm, noZeroEntry h,
        (noZeroEntry h _).symm] at he ⊢ <;> assumption
  have hc : Fintype.card ((Fin n ⊕ Fin n) ⊕ Unit) = Fintype.card K := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [← h.size, two_mul]
  let E := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hi,hc⟩)
  rw [← Equiv.sum_comp E f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    sum_add_distrib]
  rfl

def qMatrix {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (x : Fin n → K) (t : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => t + quadraticChar K (x i + x j) + quadraticChar K (x i - x j))

theorem qRow {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (i : Fin n) :
    ∑ j, qMatrix x 0 i j = -1 := by
  have ht := signedEnumeration h (fun y => quadraticChar K (x i + y))
  rw [charTranslate h.mod4, add_zero, h.pos] at ht
  simp only [qMatrix, Matrix.of_apply, zero_add, sub_eq_add_neg]
  exact eq_neg_of_add_eq_zero_left ht

theorem qGramEntry {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (i j : Fin n) :
    (qMatrix x 0 * (qMatrix x 0)ᵀ) i j = (if i = j then (Fintype.card K:ℤ) else 0) - 2 := by
  let f (y : K) := quadraticChar K (x i+y) *
    (quadraticChar K (x j+y) + quadraticChar K (x j-y))
  have hp : ∑ y, f y = (if i = j then (Fintype.card K:ℤ) else 0) := by
    have hf (y : K) : f y =
        quadraticChar K (x i+y)*quadraticChar K (x j+y) -
          quadraticChar K (x i+y)*quadraticChar K (-x j+y) := by
      unfold f
      rw [show -x j+y = -(x j-y) by ring, charNeg h.mod4]
      ring
    simp_rw [hf]
    rw [sum_sub_distrib, charCorrelation h.mod4, charCorrelation h.mod4,
      ite_eq_right (noOpposite h i j)]
    simp only [h.inj.eq_iff]
    ring
  have hz : f 0 = 2 := by simp only [f, add_zero, sub_zero, h.pos]; norm_num
  rw [← signedEnumeration h f, hz] at hp
  rw [← hp, add_sub_cancel_right, Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro k _
  simp only [transpose_apply, qMatrix, Matrix.of_apply, f, sub_neg_eq_add, zero_add]
  simp only [sub_eq_add_neg]
  ring

def allEntries {R : Type} (n : ℕ) (z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => z

theorem rankOneDet {R : Type} [CommRing R] (n : ℕ) (z : R) :
    (1 + allEntries n z).det = 1 + (n:R)*z := by
  have h : allEntries n z =
      replicateCol Unit (fun _ : Fin n => z) * replicateRow Unit (fun _ : Fin n => (1:R)) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_unique,replicateCol_apply,replicateRow_apply,mul_one]
    rfl
  rw [h,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,nsmul_eq_mul]

theorem qPerturbation {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (t : ℤ) :
    (qMatrix x t).det = (qMatrix x 0).det * (1 - (n:ℤ)*t) := by
  have he : qMatrix x t = qMatrix x 0 * (1 + allEntries n (-t)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [allEntries,Matrix.of_apply,← sum_mul, qRow h]
    simp only [qMatrix,Matrix.of_apply]
    ring
  rw [he,det_mul,rankOneDet,mul_neg,sub_eq_add_neg]

theorem qDetSquare {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) :
    (qMatrix x 0).det ^ 2 = ((Fintype.card K:ℤ)^((Fintype.card K - 3)/4)) ^ 2 := by
  let q := Fintype.card K
  let m := (q-3)/4
  have hmod : q % 4 = 3 := h.mod4
  have hs : 2*n+1 = q := h.size
  have hn : n = 2*m+1 := by unfold m; omega
  have hq : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let M := qMatrix x 0
  let ι := Int.castRingHom ℚ
  have hg : ι.mapMatrix (M*Mᵀ) = (q:ℚ) • (1 + allEntries n (-2/(q:ℚ))) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, allEntries, Matrix.of_apply, smul_eq_mul]
    have he : (M*Mᵀ) i j = (if i = j then (q:ℤ) else 0) - 2 := qGramEntry h i j
    rw [he, map_sub]
    split <;> simp only [ι, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero]
    all_goals field_simp
    all_goals ring
  have hh : (q:ℚ)-2*(n:ℚ) = 1 := by
    have hx := congrArg (Nat.cast : ℕ → ℚ) hs
    push_cast at hx
    linarith
  apply Int.cast_injective (α := ℚ)
  change ι (M.det ^ 2) = ι (((q:ℤ)^m)^2)
  rw [show M.det^2 = (M*Mᵀ).det by rw [det_mul,det_transpose,sq], RingHom.map_det,
    hg, det_smul, Fintype.card_fin, rankOneDet, map_pow, map_pow]
  have hι : ι (q:ℤ) = (q:ℚ) := by simp [ι]
  rw [hι, show (q:ℚ)^n = ((q:ℚ)^m)^2*q by rw [hn,pow_succ,mul_comm 2 m,pow_mul]]
  field_simp
  linarith

-- A nonidentity permutation moves at least two indices. When off-diagonal
-- entries are even, its contribution vanishes modulo four.
theorem detModFour {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ)
    (hd : ∀ i, M i i = a) (he : ∀ i j, i ≠ j → (2:ℤ) ∣ M i j) :
    a^n ≡ M.det [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, Matrix.det_apply',
    ← add_sum_erase _ _ (mem_univ (1:Equiv.Perm (Fin n)))]
  have hw : (↑(Equiv.Perm.sign (1:Equiv.Perm (Fin n))) : ℤ) * ∏ i, M i i = a^n := by
    simp [hd]
  simp only [Equiv.Perm.one_apply, Int.cast_id, hw, add_sub_cancel_left]
  apply dvd_sum
  intro σ hσ
  have hn := (mem_erase.mp hσ).1
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! e
    exact hn (Equiv.ext e)
  have hsub : ({i,σ i} : Finset (Fin n)) ⊆ univ := subset_univ _
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun j => M (σ j) j) hsub)
  rw [prod_insert (by simp [hi.symm]),prod_singleton, show (4:ℤ) = 2*2 by norm_num]
  exact mul_dvd_mul (he _ _ hi) (he _ _ (σ.injective.ne hi))

theorem characterOrientation {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Fintype.card K % 4 = 3) :
    quadraticChar K 2 = -(-1:ℤ)^((Fintype.card K-3)/4) := by
  rw [quadraticChar_two (charOdd h), ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega)]
  rcases Nat.even_or_odd ((Fintype.card K-3)/4) with he|ho
  · rw [he.neg_pow,one_pow]
    obtain ⟨r,hr⟩ := he
    rw [ite_eq_right (by omega)]
  · rw [ho.neg_pow,one_pow, neg_neg]
    obtain ⟨r,hr⟩ := ho
    rw [ite_eq_left (by omega)]

theorem qDetAtZero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) :
    (qMatrix x 0).det = -(Fintype.card K:ℤ)^((Fintype.card K-3)/4) := by
  have hz (i : Fin n) : qMatrix x 0 i i = quadraticChar K 2 := by
    rw [qMatrix, Matrix.of_apply, zero_add, sub_self, quadraticChar_zero, add_zero,
      ← two_mul, map_mul, h.pos, mul_one]
  have he (i j : Fin n) (hij : i ≠ j) : (2:ℤ) ∣ qMatrix x 0 i j := by
    have h1 : x i + x j ≠ 0 := mt eq_neg_iff_add_eq_zero.mpr (noOpposite h i j)
    have h2 := sub_ne_zero.mpr (h.inj.ne hij)
    rw [qMatrix, Matrix.of_apply, zero_add]
    rcases quadraticChar_dichotomy h1 with h3|h3 <;>
      rcases quadraticChar_dichotomy h2 with h4|h4 <;> rw [h3,h4] <;> norm_num
  let m := (Fintype.card K-3)/4
  have ht := h.mod4
  have hs := h.size
  have hn : n = 2*m+1 := by unfold m; omega
  have hsign := detModFour (qMatrix x 0) _ hz he
  have hp : quadraticChar K 2 ^ n = quadraticChar K 2 := by
    rw [hn, pow_succ, pow_mul, quadraticChar_sq_one (Ring.two_ne_zero (charOdd ht)), one_pow, one_mul]
  rw [hp, characterOrientation ht] at hsign
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (qDetSquare h) with hh|hh
  · rw [hh] at hsign
    have hcon : (Fintype.card K:ℤ) ≡ -1 [ZMOD 4] := by
      change (Fintype.card K:ℤ) % 4 = (-1:ℤ) % 4
      omega
    have hbad : -(-1:ℤ)^m ≡ (-1)^m [ZMOD 4] := hsign.trans (hcon.pow m)
    rcases Nat.even_or_odd m with h0|h1
    · rw [h0.neg_pow,one_pow] at hbad
      exact absurd hbad (by decide)
    · rw [h1.neg_pow,one_pow] at hbad
      exact absurd hbad (by decide)
  · exact hh

theorem qDetFormula {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {x : Fin n → K} (h : SquareList x) (t : ℤ) :
    ((qMatrix x t).det:ℚ) =
      ((((Fintype.card K - 1:ℕ):ℚ)/2)*(t:ℚ) - 1)*(Fintype.card K:ℚ)^((Fintype.card K-3)/4) := by
  rw [qPerturbation h, qDetAtZero h, show Fintype.card K - 1 = 2*n by have := h.size; omega]
  push_cast
  ring

theorem prove_claim_2 : Audit.A6035.claim_2 := by
  intro K _ _ t _ hq e
  classical
  let n := (Fintype.card K-1)/2
  let x (i : Fin n) : K := (e i).val
  have hl : SquareList x := by
    refine ⟨by unfold n; omega,hq,?_,?_⟩
    · intro i j he
      exact e.injective (Subtype.ext he)
    · intro i
      have hm : x i ∈ (univ.filter (fun u : K => u ≠ 0)).image (fun u => u^2) :=
        (e i).property
      obtain ⟨u,hu,he⟩ := mem_image.mp hm
      rw [← he]
      exact quadraticChar_sq_one' (mem_filter.mp hu).2
  have hc (y : K) : (if y = 0 then (0:ℤ) else if IsSquare y then 1 else -1) =
      quadraticChar K y := by
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_right hy]
    by_cases hs : IsSquare y
    · rw [ite_eq_left hs, (quadraticChar_one_iff_isSquare hy).mpr hs]
    · rw [ite_eq_right hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  rw [← qDetFormula hl t]
  apply congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => (M.det:ℚ))
  ext i j
  let χ (y : K) := if y = 0 then (0:ℤ) else if IsSquare y then 1 else -1
  change t + χ (x i + x j) + χ (x i - x j) = t + quadraticChar K (x i + x j) +
    quadraticChar K (x i - x j)
  unfold χ
  rw [hc,hc]

theorem prove_claim_4 : Audit.A6035.claim_4 := by
  intro p _ t hp M
  let n := (p-1)/2
  let c (i : Fin n) := ((i.val+1 : ℕ) : ZMod p)
  let x (i : Fin n) := (c i)^2
  have hv (i : Fin n) : i.val+1 < p := by
    have h : i.val < (p-1)/2 := i.isLt
    omega
  have hs : SquareList x := by
    refine ⟨by rw [ZMod.card]; unfold n; omega,by rwa [ZMod.card],?_,?_⟩
    · intro i j he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
      · have hi := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (hv i), ZMod.val_natCast_of_lt (hv j)] at hi
        exact Fin.ext (Nat.add_right_cancel hi)
      · have hsum : ((i.val+1+(j.val+1):ℕ):ZMod p) = 0 := by
          rw [Nat.cast_add]
          exact eq_neg_iff_add_eq_zero.mp h
        have hd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
        have hi : i.val < (p-1)/2 := i.isLt
        have hj : j.val < (p-1)/2 := j.isLt
        have hh := Nat.le_of_dvd (by omega : 0 < i.val+1+(j.val+1)) hd
        omega
    · intro i
      apply quadraticChar_sq_one'
      intro h
      have hl := (ZMod.natCast_eq_zero_iff _ _).mp h
      exact (hv i).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hl)
  have he : M = qMatrix x t := by
    ext i j
    simp only [M, qMatrix, Matrix.of_apply, legendreSym, x, c]
    push_cast
    rfl
  have ht := qDetFormula hs t
  rw [ZMod.card] at ht
  exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => (A.det:ℚ)) he).trans ht

open Matrix Finset
open scoped Fin.CommRing

-- Positive representatives of the pairs {i,-i} in the odd cyclic index set.
abbrev HalfIx (n : ℕ) := Fin (n / 2)
abbrev FullIx (n : ℕ) := (HalfIx n ⊕ HalfIx n) ⊕ Unit

def posIx {n : ℕ} (i : HalfIx n) : Fin n := ⟨i.val+1,by have := i.isLt; unfold HalfIx at i; omega⟩

theorem posInject {n : ℕ} : Function.Injective (posIx (n := n)) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  exact Nat.add_right_cancel he

theorem posNonzero {n : ℕ} [NeZero n] (i : HalfIx n) : posIx i ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero _ (Fin.val_eq_zero_iff.mpr h)

theorem posSeparated {n : ℕ} [NeZero n] (hn : Odd n) (i j : HalfIx n) : posIx i ≠ -posIx j := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_neg, ite_eq_right (posNonzero _)] at he
  change i.val + 1 = n - (j.val+1) at he
  obtain ⟨m,hm⟩ := hn
  have hi : i.val < n/2 := i.isLt
  have hj : j.val < n/2 := j.isLt
  omega

theorem signedIndex {n : ℕ} [NeZero n] (x : Fin n) :
    x = 0 ∨ ∃ i : HalfIx n, x = posIx i ∨ x = -posIx i := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have h : x.val ≠ 0 := mt Fin.val_eq_zero_iff.mp hx
  by_cases hh : x.val ≤ n/2
  · refine ⟨⟨x.val-1,by omega⟩,Or.inl ?_⟩
    exact Fin.ext (show x.val = x.val-1+1 by omega)
  · let i : HalfIx n := ⟨n-x.val-1,by omega⟩
    refine ⟨i,Or.inr (Fin.ext ?_)⟩
    rw [Fin.val_neg, ite_eq_right (posNonzero i)]
    change x.val = n - (n-x.val-1+1)
    omega

def secondCenter (n : ℕ) [NeZero n] : Fin n := ((n/2+1:ℕ):Fin n)

theorem twiceCenter {n : ℕ} [NeZero n] (hn : Odd n) :
    secondCenter n + secondCenter n = 1 := by
  unfold secondCenter
  obtain ⟨m,hm⟩ := hn
  rw [← Nat.cast_add, show n/2+1+(n/2+1) = n+1 by omega, Nat.cast_succ, Fin.natCast_self, zero_add]

def edgeVec (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (c x : Fin n) : Fin n → R := Pi.single (c+x) 1 - Pi.single (c-x) 1

def oddColumns (R : Type) [CommRing R] (n : ℕ) [NeZero n] : FullIx n → (Fin n → R)
  | .inl (.inl i) => edgeVec R 0 (posIx i)
  | .inl (.inr i) => edgeVec R (secondCenter n) (posIx i)
  | .inr _ => Pi.single 0 1

-- The two reflections generate translation by one. This makes the displayed
-- columns span without any assumption that two is invertible in the ring.
theorem oddSpans (R : Type) [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n) :
    ⊤ ≤ Submodule.span R (Set.range (oddColumns R n)) := by
  let W := Submodule.span R (Set.range (oddColumns R n))
  have hW (i : FullIx n) : oddColumns R n i ∈ W :=
    Submodule.subset_span (Set.mem_range_self _)
  have hbalance (c : Fin n) (hc : c = 0 ∨ c = secondCenter n) (x : Fin n) :
      edgeVec R c x ∈ W := by
    have hp (i : HalfIx n) : edgeVec R c (posIx i) ∈ W := by
      rcases hc with rfl|rfl
      · exact hW (.inl (.inl i))
      · exact hW (.inl (.inr i))
    rcases signedIndex x with rfl | ⟨i,rfl|rfl⟩
    · simp [edgeVec]
    · exact hp i
    · have he : edgeVec R c (-posIx i) = -edgeVec R c (posIx i) := by
        simp [edgeVec, sub_eq_add_neg]
      rw [he]
      exact W.neg_mem (hp i)
  have hsingle (k : ℕ) : Pi.single (k:Fin n) (1:R) ∈ W := by
    induction k with
    | zero => rw [Nat.cast_zero]; exact hW (.inr ())
    | succ k ih =>
      have h1 := hbalance 0 (Or.inl rfl) (k:Fin n)
      have h2 := hbalance (secondCenter n) (Or.inr rfl) (secondCenter n + (k:Fin n))
      have he : secondCenter n + (secondCenter n + (k:Fin n)) = ((k+1:ℕ):Fin n) := by
        rw [← add_assoc, twiceCenter hn, Nat.cast_succ, add_comm]
      rw [edgeVec, zero_add, zero_sub] at h1
      rw [edgeVec, he, show secondCenter n - (secondCenter n + (k:Fin n)) = -(k:Fin n) by abel] at h2
      have h := W.add_mem h2 (W.sub_mem ih h1)
      simpa only [sub_sub_cancel, sub_add_cancel] using h
  rw [← (Pi.basisFun R (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  have h := hsingle i.val
  rw [Fin.cast_val_eq_self] at h
  exact h

theorem oddBasisExists (R : Type) [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n] (hn : Odd n) :
    ∃ B : Module.Basis (FullIx n) R (Fin n → R), ⇑B = oddColumns R n := by
  have hc : Fintype.card (FullIx n) = Module.finrank R (Fin n → R) := by
    obtain ⟨m,hm⟩ := hn
    simp only [FullIx,HalfIx,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
      Module.finrank_pi]
    omega
  exact ⟨_,coe_basisOfTopLeSpanOfCardEqFinrank _ (oddSpans R hn) hc⟩

def cyclicMatrix {R : Type} [CommRing R] {n : ℕ} [NeZero n] (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => b (i-j))

def smallBlock {R : Type} [CommRing R] {n : ℕ} [NeZero n] (b : Fin n → R) :
    Matrix (HalfIx n) (HalfIx n) R :=
  Matrix.of (fun j i => b (posIx j - posIx i) - b (posIx j + posIx i))

theorem oddImage {R : Type} [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n)
    (b : Fin n → R) (hb : ∀ x, b (-x) = b x) (c : Fin n) (i : HalfIx n) :
    (cyclicMatrix b).toLin' (edgeVec R c (posIx i)) =
      ∑ j : HalfIx n, smallBlock b j i • edgeVec R c (posIx j) := by
  have he (x : Fin n) :
      (cyclicMatrix b).toLin' (edgeVec R c (posIx i)) (c+x) =
        b (x - posIx i) - b (x + posIx i) := by
    rw [Matrix.toLin'_apply, edgeVec, mulVec_sub, mulVec_single_one, mulVec_single_one,
      Pi.sub_apply, Matrix.col_apply, Matrix.col_apply]
    simp only [cyclicMatrix, Matrix.of_apply]
    rw [show c+x-(c+posIx i) = x-posIx i by abel,
      show c+x-(c-posIx i) = x+posIx i by abel]
  have hs (x : Fin n) (j : HalfIx n) :
      edgeVec R c (posIx j) (c+x) =
        (if x = posIx j then 1 else 0) - (if x = -posIx j then 1 else 0) := by
    simp [edgeVec, Pi.single_apply, sub_eq_add_neg]
  funext y
  obtain ⟨x,rfl⟩ := show ∃ x : Fin n, y = c + x from ⟨y-c, by abel⟩
  rw [he, Finset.sum_apply]
  simp only [Pi.smul_apply, hs, smul_eq_mul]
  rcases signedIndex x with rfl|⟨j,rfl|rfl⟩
  · simp [hb, posNonzero, Ne.symm (posNonzero _)]
  · simp only [posInject.eq_iff, ite_eq_right (posSeparated hn _ _), sub_zero, mul_ite,
      mul_zero, mul_one, sum_ite_eq, ite_eq_left (mem_univ _)]
    rfl
  · have hne (k : HalfIx n) : -posIx j ≠ posIx k := (posSeparated hn _ _).symm
    rw [show -posIx j - posIx i = -(posIx j + posIx i) by abel,
      show -posIx j + posIx i = -(posIx j - posIx i) by abel, hb, hb]
    simp only [ite_eq_right (hne _), neg_inj, posInject.eq_iff, zero_sub, mul_neg, mul_ite,
      mul_zero, mul_one, sum_neg_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    rw [smallBlock, Matrix.of_apply, neg_sub]

theorem sumCoordinate {R : Type} [CommRing R] {n : ℕ} [NeZero n]
    (B : Module.Basis (FullIx n) R (Fin n → R)) (hB : ⇑B = oddColumns R n)
    (x : Fin n → R) : B.repr x (.inr ()) = ∑ i, x i := by
  have hs (t : FullIx n) : (∑ i, B t i) = if t = .inr () then 1 else 0 := by
    rw [hB]
    rcases t with (i|i)|⟨⟩ <;>
      simp [oddColumns,edgeVec, Pi.single_apply, sum_sub_distrib]
  have he := congrArg (fun v : Fin n → R => ∑ i, v i) (B.sum_repr x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [sum_comm] at he
  simp only [← mul_sum, hs, mul_ite, mul_one, mul_zero, sum_ite_eq',
    ite_eq_left (mem_univ _)] at he
  exact he

theorem blockCoordinates {R : Type} [CommRing R] {n : ℕ} [NeZero n] (hn : Odd n)
    (b : Fin n → R) (hb : ∀ x, b (-x) = b x)
    (B : Module.Basis (FullIx n) R (Fin n → R)) (c : Fin n) (f : HalfIx n → FullIx n)
    (hf : ∀ i : HalfIx n, B (f i) = edgeVec R c (posIx i)) (u : FullIx n) (i : HalfIx n) :
    LinearMap.toMatrix B B (cyclicMatrix b).toLin' u (f i) =
      ∑ j : HalfIx n, if f j = u then smallBlock b j i else 0 := by
  rw [LinearMap.toMatrix_apply, hf i, oddImage hn b hb]
  simp_rw [← hf, map_sum, map_smul, B.repr_self]
  rw [Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  simp [Finsupp.single_apply]

theorem oddDeterminant {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (hn : Odd n) (b : Fin n → R) (hb : ∀ x, b (-x) = b x) :
    (cyclicMatrix b).det = (∑ i, b i) * (smallBlock b).det ^ 2 := by
  obtain ⟨B,hB⟩ := oddBasisExists R hn
  let M := LinearMap.toMatrix B B (cyclicMatrix b).toLin'
  have hL (u : FullIx n) (i : HalfIx n) :
      M u (.inl (.inl i)) = ∑ j : HalfIx n, if Sum.inl (Sum.inl j) = u then smallBlock b j i else 0 :=
    blockCoordinates hn b hb B 0 (fun k => .inl (.inl k)) (fun _ => by rw [hB]; rfl) u i
  have hR (u : FullIx n) (i : HalfIx n) :
      M u (.inl (.inr i)) = ∑ j : HalfIx n, if Sum.inl (Sum.inr j) = u then smallBlock b j i else 0 :=
    blockCoordinates hn b hb B (secondCenter n) (fun k => .inl (.inr k)) (fun _ => by rw [hB]; rfl) u i
  have h11 : M.toBlocks₁₁ = fromBlocks (smallBlock b) 0 0 (smallBlock b) := by
    ext i j
    change M (.inl i) (.inl j) = _
    cases i <;> cases j <;> simp [hL,hR]
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (.inr i) (.inl j) = 0
    cases j <;> simp [hL,hR]
  have h22 : M.toBlocks₂₂.det = ∑ i, b i := by
    rw [det_unique]
    change LinearMap.toMatrix B B (cyclicMatrix b).toLin' (.inr ()) (.inr ()) = _
    rw [LinearMap.toMatrix_apply, sumCoordinate B hB, hB]
    simp [oddColumns, toLin'_apply, Function.swap, cyclicMatrix]
  have hM : M.det = (cyclicMatrix b).det := by
    unfold M
    rw [LinearMap.det_toMatrix, LinearMap.det_toLin']
  rw [← hM]
  conv_lhs => rw [← fromBlocks_toBlocks M, h11, h21, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, h22]
  ring

theorem prove_claim_6 : Audit.A6035.claim_6 := by
  intro R _ n hn b ho hs
  have _ : NeZero n := ⟨hn.ne'⟩
  rcases subsingleton_or_nontrivial R with h|h
  · exact ⟨0,Subsingleton.elim _ _⟩
  have he (i : Fin n) : b (-i) = b i := by
    by_cases hi : i = 0
    · rw [hi,neg_zero]
    have hv : i.val ≠ 0 := mt Fin.val_eq_zero_iff.mp hi
    rw [hs i hv]
    apply congrArg b
    exact Fin.ext ((Fin.val_neg _).trans (ite_eq_right hi))
  refine ⟨(smallBlock b).det,?_⟩
  rw [← oddDeterminant ho b he]
  apply congrArg Matrix.det
  ext i j
  change b ⟨(i.val+n-j.val)%n,Nat.mod_lt _ hn⟩ = b (i-j)
  apply congrArg b
  apply Fin.ext
  rw [Fin.val_sub]
  exact congrArg (· % n) (show i.val+n-j.val = n-j.val+i.val by omega)

end Sub.S7943
