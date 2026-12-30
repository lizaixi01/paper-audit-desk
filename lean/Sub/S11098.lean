import Mathlib
import Audit.A6050

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11098

open Audit.A6050 Finset
open scoped Classical Pointwise

noncomputable def liCoef {L : Type} [Field L] (a b c d y : L) : L :=
  (y*a*d - y⁻¹*b*c) * ((y⁻¹-y)*a*b)

def liDiag {L : Type} [Field L] (X : HelfSL L) : Prop :=
  X.val 0 1 = 0 ∧ X.val 1 0 = 0

theorem liBasis {K : Type} [Field K] (V : Finset (HelfSL K))
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K))
    (hV : helfCommonEigenbasis V b) (g : HelfSL K) (hg : helfAvoidBasisLines g b) :
    ∃ φ : HelfSL K →* HelfSL (AlgebraicClosure K), Function.Injective φ ∧
      (∀ x ∈ V, liDiag (φ x)) ∧ (∀ i j, (φ g).val i j ≠ 0) := by
  let s : HelfSL K →* HelfSL (AlgebraicClosure K) :=
    Matrix.SpecialLinearGroup.map (algebraMap K (AlgebraicClosure K))
  let e := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have det (x : HelfSL K) : (e (s x).val).det = 1 := by
    change (LinearMap.toMatrix b b (Matrix.toLin' (s x).val)).det = 1
    rw [LinearMap.det_toMatrix, LinearMap.det_toLin']
    exact (s x).property
  let φ : HelfSL K →* HelfSL (AlgebraicClosure K) := {
    toFun := fun x => ⟨e (s x).val, det x⟩
    map_one' := by
      apply Subtype.ext
      change e (s 1).val = (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K))
      rw [map_one]
      exact e.map_one
    map_mul' := fun x y => by
      apply Subtype.ext
      change e (s (x*y)).val = e (s x).val * e (s y).val
      rw [s.map_mul, Matrix.SpecialLinearGroup.coe_mul]
      exact e.map_mul (s x).val (s y).val
  }
  have coord (x : HelfSL K) (i j : Fin 2) :
      (φ x).val i j = b.repr (helfVectorAction x (b j)) i := by
    change LinearMap.toMatrix b b (Matrix.toLin' (s x).val) i j = _
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y h
    have hs : (s x).val = (s y).val := e.injective (congrArg Subtype.val h)
    apply Subtype.ext
    ext i j
    exact (algebraMap K (AlgebraicClosure K)).injective (congrFun (congrFun hs i) j)
  · intro x hx
    obtain ⟨a, ha⟩ := (hV x hx 0).2
    obtain ⟨c, hc⟩ := (hV x hx 1).2
    simp [liDiag, coord, ha, hc]
  · intro i j hij
    rw [coord] at hij
    let v := helfVectorAction g (b j)
    change b.repr v i = 0 at hij
    fin_cases i
    · apply hg j 1 (b.repr v 1)
      change v = _
      apply b.repr.injective
      ext k
      fin_cases k <;> simp
      exact hij
    · apply hg j 0 (b.repr v 0)
      change v = _
      apply b.repr.injective
      ext k
      fin_cases k <;> simp
      exact hij

theorem liEnDiag {L : Type} [Field L] (X : HelfSL L) (hx : liDiag X) :
    X.val 0 0 * X.val 1 1 = 1 := by
  have h := X.property
  rwa [Matrix.det_fin_two, hx.1, zero_mul, sub_zero] at h

theorem liEntries {L : Type} [Field L] (X G Y Z : HelfSL L)
    (hx : liDiag X) (hy : liDiag Y) (hz : liDiag Z) :
    let P := X * G * Y * G⁻¹ * Z
    let a := G.val 0 0
    let b := G.val 0 1
    let c := G.val 1 0
    let d := G.val 1 1
    let y := Y.val 0 0
    P.val 0 1 * P.val 1 0 = -(y-y⁻¹)^2 * (a*b*c*d) ∧
    P.val 0 0 * P.val 0 1 = (X.val 0 0)^2 * liCoef a b c d y := by
  intro P a b c d y
  have hy' : Y.val 1 1 = (Y.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right (liEnDiag Y hy)
  constructor
  · calc
      _ = (X.val 0 0 * X.val 1 1) * (Z.val 0 0 * Z.val 1 1) *
          (-(y-y⁻¹)^2 * (a*b*c*d)) := by
        simp [P, a, b, c, d, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
          hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hy']
        ring
      _ = _ := by rw [liEnDiag X hx, liEnDiag Z hz, one_mul, one_mul]
  · calc
      _ = (Z.val 0 0 * Z.val 1 1) * ((X.val 0 0)^2 * liCoef a b c d y) := by
        simp [P, a, b, c, d, y, liCoef, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
          hx.1, hy.1, hy.2, hz.1, hz.2, hy']
        ring
      _ = _ := by rw [liEnDiag Z hz, one_mul]

theorem liAtMostTwo {L : Type} [Field L] (Y : Finset L)
    (t : L) (he : ∀ y ∈ Y, y^2 = t) : Y.card ≤ 2 := by
  rcases Y.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hsub : Y ⊆ {x, -x} := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((he y hy).trans (he x hx).symm)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem liFiTwoSquares {L : Type} [Field L] (Y : Finset L)
    (s t : L) (he : ∀ y ∈ Y, y^2 = s ∨ y^2 = t) : Y.card ≤ 4 := by
  let A := Y.filter (fun y => y^2 = s)
  let B := Y.filter (fun y => y^2 = t)
  have hs : A.card ≤ 2 := liAtMostTwo A s fun y hy => (Finset.mem_filter.mp hy).2
  have ht : B.card ≤ 2 := liAtMostTwo B t fun y hy => (Finset.mem_filter.mp hy).2
  have hsub : Y ⊆ A ∪ B := by
    intro y hy
    simpa [A, B, hy] using he y hy
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add hs ht))

theorem liSmall {L : Type} [Field L] (a b c d : L) (ha : a ≠ 0)
    (hb : b ≠ 0) (_hc : c ≠ 0) (hd : d ≠ 0)
    (Y : Finset L) (hn : ∀ y ∈ Y, y ≠ 0) :
    (Y.filter (fun y => liCoef a b c d y = 0)).card ≤ 4 := by
  refine liFiTwoSquares _ (b * c / (a * d)) 1 ?_
  intro y hy
  obtain ⟨hy, h⟩ := Finset.mem_filter.mp hy
  have hcancel := mul_inv_cancel₀ (hn y hy)
  rcases mul_eq_zero.mp h with h | h
  · left
    rw [eq_div_iff (mul_ne_zero ha hd)]
    linear_combination y * h + b * c * hcancel
  · right
    have he : y⁻¹ - y = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)).resolve_right ha
    linear_combination -y * he + hcancel

theorem liAtMostFour {L : Type} [Field L] (Y : Finset L)
    (hn : ∀ y ∈ Y, y ≠ 0) (t : L) (he : ∀ y ∈ Y, (y-y⁻¹)^2 = t) :
    Y.card ≤ 4 := by
  rcases Y.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  refine liFiTwoSquares Y (x ^ 2) ((x⁻¹) ^ 2) ?_
  intro y hy
  have hx0 := hn x hx
  have hy0 := hn y hy
  have h : (y ^ 2 - x ^ 2) * (y ^ 2 - (x⁻¹) ^ 2) = 0 := by
    calc
      _ = y ^ 2 * ((y - y⁻¹) ^ 2 - (x - x⁻¹) ^ 2) := by field_simp; ring
      _ = 0 := by rw [he y hy, he x hx, sub_self, mul_zero]
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

theorem liCount {G L : Type} [Group G] [DecidableEq G] [Field L]
    (V : Finset G) (g : G) (f : G → L)
    (hi : Set.InjOn f V) (hn : ∀ x ∈ V, f x ≠ 0)
    (a b c d : L) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (R J : G → L)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      R (x*g*y*g⁻¹*z) = (f y - (f y)⁻¹)^2 ∧
      J (x*g*y*g⁻¹*z) = (f x)^2 * liCoef a b c d (f y)) :
    1/2 * ((V.card : ℝ)/4-5) * (V.card : ℝ)^2 ≤
      ((V * {g} * V * {g⁻¹} * V).card : ℝ) := by
  let good := fun y : G => liCoef a b c d (f y) ≠ 0
  let U := V.filter good
  have four : V.card ≤ 4 + U.card := by
    have hn' : ∀ y ∈ V.image f, y ≠ 0 := by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact hn w hw
    have aux := liSmall a b c d ha hb hc hd _ hn'
    have h : (V.filter fun y => liCoef a b c d (f y) = 0).card ≤ 4 := by
      refine le_trans (card_le_card_of_injOn f ?_ ?_) aux
      · intro x hx
        obtain ⟨h1,h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem f h1,h2⟩
      · exact hi.mono (filter_subset _ _)
    have t := card_filter_add_card_filter_not (s := V) (fun y => liCoef a b c d (f y) = 0)
    change _ + U.card = V.card at t
    omega
  let T := V ×ˢ (U ×ˢ V)
  let W := V * {g} * V * {g⁻¹} * V
  let p := fun q : G × G × G => q.1 * g * q.2.1 * g⁻¹ * q.2.2
  have main : Set.MapsTo p T W := by
    intro q hq
    obtain ⟨hx,hy,hz⟩ := (show q.1 ∈ V ∧ q.2.1 ∈ U ∧ q.2.2 ∈ V by
      simpa only [T,mem_coe,mem_product] using hq)
    apply mem_mul.mpr
    refine ⟨_,?_,_,hz,rfl⟩
    apply mem_mul.mpr
    refine ⟨_,?_,g⁻¹,mem_singleton_self _,rfl⟩
    apply mem_mul.mpr
    exact ⟨_,mem_mul.mpr ⟨_,hx,_,mem_singleton_self _,rfl⟩,_,(mem_filter.mp hy).1,rfl⟩
  have bound (w : G) : (T.filter (fun q => p q = w)).card ≤ 8 := by
    let B := T.filter (fun q => p q = w)
    have hB (q : G × G × G) (hq : q ∈ B) :
        q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2 ∈ V ∧ good q.2.1 ∧ p q = w := by
      simp only [B,T,U,mem_filter,mem_product] at hq
      exact ⟨hq.1.1,hq.1.2.1.1,hq.1.2.2,hq.1.2.1.2,hq.2⟩
    let Y := B.image (fun q => f q.2.1)
    have small : Y.card ≤ 4 := by
      refine liAtMostFour Y ?_ (R w) ?_
      · intro y hy
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
        exact hn _ (hB q hq).2.1
      · intro y hy
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
        obtain ⟨hx,ht,hz,_,hw⟩ := hB q hq
        rw [← hw]
        exact (hs _ hx _ ht _ hz).1.symm
    have pairs (y : L) :
        (B.filter (fun q => f q.2.1 = y)).card ≤ 2 := by
      let C := B.filter (fun q => f q.2.1 = y)
      let u := fun q : G × G × G => f q.1
      have inj : Set.InjOn u C := by
        intro q hq q' hq' hu
        obtain ⟨hq,hy⟩ := mem_filter.mp hq
        obtain ⟨hq',hy'⟩ := mem_filter.mp hq'
        obtain ⟨hx,ht,_,_,hw⟩ := hB q hq
        obtain ⟨hx',ht',_,_,hw'⟩ := hB q' hq'
        have ex := hi hx hx' hu
        have ey := hi ht ht' (hy.trans hy'.symm)
        have ez := hw.trans hw'.symm
        unfold p at ez
        rw [ex,ey] at ez
        exact Prod.ext ex (Prod.ext ey (mul_left_cancel ez))
      change C.card ≤ 2
      rw [← card_image_iff.mpr inj]
      apply liAtMostTwo _ (J w / liCoef a b c d y)
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨hbq,heq⟩ := mem_filter.mp hq
      rw [← heq]
      obtain ⟨hx,ht,hz,hne,hw⟩ := hB q hbq
      rw [eq_div_iff hne,← hw]
      exact (hs _ hx _ ht _ hz).2.symm
    change B.card ≤ 8
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo (fun q : G × G × G => f q.2.1) B Y from
      fun _ h => mem_image_of_mem _ h)]
    exact (sum_le_sum (fun i _ => pairs i)).trans (by simpa using Nat.mul_le_mul_right 2 small)
  have tot : T.card ≤ W.card * 8 := by
    rw [card_eq_sum_card_fiberwise main]
    simpa using sum_le_sum (s := W) (fun w _ => bound w)
  simp only [T,card_product] at tot
  have a1 : (V.card:ℝ) ≤ 4 + U.card := by exact_mod_cast four
  have a2 : (V.card:ℝ) * (U.card * (V.card:ℝ)) ≤ W.card * 8 := by exact_mod_cast tot
  change _ ≤ (W.card:ℝ)
  nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg (V.card:ℝ))]

theorem prove_claim_31 : Audit.A6050.claim_31 := by
  intro K _ _ V b hV g hg
  obtain ⟨φ,hin,hD,hG⟩ := liBasis V b hV g hg
  let f := fun x => (φ x).val 0 0
  have unit (x) (hx : x ∈ V) := liEnDiag (φ x) (hD x hx)
  have hn (x) (hx : x ∈ V) : f x ≠ 0 := by
    intro he
    have hu := unit x hx
    change f x * _ = 1 at hu
    rw [he,zero_mul] at hu
    exact zero_ne_one hu
  have hi : Set.InjOn f V := by
    intro x hx y hy he
    apply hin
    have hu := unit y hy
    change f y * _ = 1 at hu
    rw [← he] at hu
    have hw := mul_left_cancel₀ (hn x hx) ((unit x hx).trans hu.symm)
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact he
    · exact (hD x hx).1.trans (hD y hy).1.symm
    · exact (hD x hx).2.trans (hD y hy).2.symm
    · exact hw
  let A := (φ g).val
  let u := A 0 0 * A 0 1 * A 1 0 * A 1 1
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hG _ _) (hG _ _))
    (hG _ _)) (hG _ _)
  refine liCount V g f hi hn (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (hG _ _) (hG _ _) (hG _ _) (hG _ _)
    (fun w => -((φ w).val 0 1 * (φ w).val 1 0) / u)
    (fun w => (φ w).val 0 0 * (φ w).val 0 1) ?_
  intro x hx y hy z hz
  have h := liEntries (φ x) (φ g) (φ y) (φ z) (hD x hx) (hD y hy) (hD z hz)
  simp only [map_mul, map_inv]
  refine ⟨?_, h.2⟩
  rw [div_eq_iff hu,h.1,neg_mul,neg_neg]

end Sub.S11098
