import Mathlib
import Audit.A6050

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11106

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

-- Matrix product estimate proved in submission 11098, used below for Proposition 4.8.
theorem llProduct : Audit.A6050.claim_31 := by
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

theorem llEPair {L : Type} [Field L] [IsAlgClosed L] (G : HelfSL L)
    (hp : G.val.trace ≠ 2) (hm : G.val.trace ≠ -2) :
    ∃ w : Fin 2 → L, Function.Injective w ∧ ∀ i, Module.End.HasEigenvalue G.val.toLin' (w i) := by
  have root (a : L) : Module.End.HasEigenvalue G.val.toLin' a ↔ a^2 - G.val.trace * a + 1 = 0 := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Matrix.charpoly_fin_two, G.property]
    simp [Polynomial.IsRoot]
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue G.val.toLin'
  have h := (root a).mp ha
  have hb : Module.End.HasEigenvalue G.val.toLin' (G.val.trace - a) := by
    apply (root _).mpr
    linear_combination h
  have hne : a ≠ G.val.trace - a := by
    intro he
    have ht : G.val.trace = a + a := by linear_combination -he
    rw [ht] at h
    have hs : a^2 = 1 := by linear_combination -h
    rcases sq_eq_one_iff.mp hs with ha1 | ha1
    · exact hp (by rw [ht, ha1]; ring)
    · exact hm (by rw [ht, ha1]; ring)
  refine ⟨![a, G.val.trace - a], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact ha
    · exact hb

theorem llELine {L : Type} [Field L] (G : HelfSL L) (w : Fin 2 → L)
    (hw : Function.Injective w) (v : Fin 2 → Fin 2 → L)
    (hv : ∀ i, Module.End.HasEigenvector G.val.toLin' (w i) (v i))
    (X : HelfSL L) (hc : X * G = G * X) (i : Fin 2) :
    ∃ a : L, X.val.toLin' (v i) = a • v i := by
  let W := Module.End.eigenspace G.val.toLin' (w i)
  have hproper : W ≠ ⊤ := by
    intro he
    obtain ⟨j, hji⟩ := exists_ne i
    have hj : v j ∈ W := by rw [he]; exact Submodule.mem_top
    have hj' := Module.End.mem_eigenspace_iff.mp hj
    exact hji (hw (smul_left_injective L (hv j).2 ((hv j).apply_eq_smul.symm.trans hj')))
  have hspan : Submodule.span L {v i} = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv i).1)
    · rw [finrank_span_singleton (hv i).2]
      have hlt := Submodule.finrank_lt hproper
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
      exact Nat.le_of_lt_succ hlt
  have hmem : X.val.toLin' (v i) ∈ W := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hmul : G.val * X.val = X.val * G.val := congrArg Subtype.val hc.symm
    rw [← Matrix.toLin'_mul_apply, hmul, Matrix.toLin'_mul_apply, (hv i).apply_eq_smul, map_smul]
  rw [← hspan] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨a, ha.symm⟩

theorem llEigen {K : Type} [Field K] (g : HelfSL K)
    (hp : helfTrace g ≠ 2) (hm : helfTrace g ≠ -2)
    (V : Finset (HelfSL K)) (hV : ∀ x ∈ V, x * g = g * x) :
    ∃ b, helfCommonEigenbasis V b := by
  let f := algebraMap K (AlgebraicClosure K)
  let φ : HelfSL K →* HelfSL (AlgebraicClosure K) := Matrix.SpecialLinearGroup.map f
  have ht : f (helfTrace g) = (φ g).val.trace := by
    rw [helfTrace, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    rfl
  have hp' : (φ g).val.trace ≠ 2 := by
    intro h
    apply hp
    apply f.injective
    rw [ht, h, map_ofNat]
  have hm' : (φ g).val.trace ≠ -2 := by
    intro h
    apply hm
    apply f.injective
    rw [ht, h, map_neg, map_ofNat]
  obtain ⟨w, hw, he⟩ := llEPair (φ g) hp' hm'
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hlin := Module.End.eigenvectors_linearIndependent' (φ g).val.toLin' w hw v hv
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hlin
    (Module.finrank_fintype_fun_eq_card (AlgebraicClosure K)).symm, ?_⟩
  intro x hx i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hc : φ x * φ g = φ g * φ x := by rw [← map_mul, hV x hx, map_mul]
  exact ⟨(hv i).2, llELine (φ g) w hw v hv (φ x) hc i⟩

theorem llOrbit {K : Type} [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K))
    (hA : A.Nonempty) (hT : 2 < (helfTraces A).card) :
    ∃ g : HelfSL K, helfTrace g ≠ 2 ∧ helfTrace g ≠ -2 ∧
      ∃ V ⊆ helfWords A 4, ((helfTraces A).card - 2) * A.card ≤ (helfWords A 6).card * V.card ∧
      ∀ x ∈ V, x * g = g * x := by
  classical
  let T := ((helfTraces A).erase 2).erase (-2)
  have hsize : (helfTraces A).card - 2 ≤ T.card := by
    have h₁ : (helfTraces A).card - 1 ≤ ((helfTraces A).erase 2).card :=
      Finset.pred_card_le_card_erase
    have h₂ : ((helfTraces A).erase 2).card - 1 ≤ T.card := Finset.pred_card_le_card_erase
    omega
  have pick : ∀ t ∈ T, ∃ g ∈ A, helfTrace g = t := by
    intro t ht
    exact Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
  choose! g hg ht using pick
  let P := T ×ˢ A
  let F := fun p : K × HelfSL K => p.2 * g p.1 * p.2⁻¹
  let W := insert 1 (A ∪ A⁻¹)
  have hw : 1 ∈ W := Finset.mem_insert_self _ _
  have fw {x : HelfSL K} (hx : x ∈ A) : x ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have bw {x : HelfSL K} (hx : x ∈ A) : x⁻¹ ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.inv_mem_inv hx))
  have hs : P.image F ⊆ helfWords A 6 := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    change F p ∈ W ^ 6
    apply Finset.pow_subset_pow_right hw (show 3 ≤ 6 by decide)
    rw [pow_succ, sq]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul (fw hp₂) (fw (hg _ hp₁))) (bw hp₂)
  have traceF (p : K × HelfSL K) (hp : p ∈ P) : helfTrace (F p) = p.1 := by
    unfold F helfTrace
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    exact ht _ (Finset.mem_product.mp hp).1
  let fiber := fun y => P.filter (fun p => F p = y)
  have hP : P.Nonempty := (Finset.card_pos.mp (show 0 < T.card by omega)).product hA
  obtain ⟨y, hy, hmax⟩ :=
    Finset.exists_max_image (P.image F) (fun y => (fiber y).card) (hP.image F)
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hy
  let S := fiber (F p₀)
  let shift := fun p : K × HelfSL K => p₀.2⁻¹ * p.2
  have same (p : K × HelfSL K) (hp : p ∈ S) : p.1 = p₀.1 := by
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
    rw [← traceF p hp', he, traceF p₀ hp₀]
  have hinj : Set.InjOn shift (S : Set (K × HelfSL K)) := by
    intro p hp q hq he
    exact Prod.ext ((same p hp).trans (same q hq).symm) (mul_left_cancel he)
  obtain ⟨ht₀, ha₀⟩ := Finset.mem_product.mp hp₀
  refine ⟨g p₀.1, ?_, ?_, S.image shift, ?_, ?_, ?_⟩
  · rw [ht _ ht₀]
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht₀).2).1
  · rw [ht _ ht₀]
    exact (Finset.mem_erase.mp ht₀).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    change shift p ∈ W ^ 4
    apply Finset.pow_subset_pow_right hw (show 2 ≤ 4 by decide)
    rw [sq]
    exact Finset.mul_mem_mul (bw ha₀) (fw (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
  · rw [Finset.card_image_of_injOn hinj]
    calc
      _ ≤ T.card * A.card := Nat.mul_le_mul_right _ hsize
      _ = P.card := by simp [P]
      _ = ∑ y ∈ P.image F, (fiber y).card := Finset.card_eq_sum_card_image F P
      _ ≤ ∑ _y ∈ P.image F, S.card := Finset.sum_le_sum hmax
      _ = (P.image F).card * S.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hs)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have he : p.2 * g p₀.1 * p.2⁻¹ = p₀.2 * g p₀.1 * p₀.2⁻¹ := by
      have he' := (Finset.mem_filter.mp hp).2
      unfold F at he'
      rwa [same p hp] at he'
    unfold shift
    calc
      _ = p₀.2⁻¹ * (p.2 * g p₀.1 * p.2⁻¹) * p.2 := by group
      _ = _ := by rw [he]; group

theorem prove_claim_26 : Audit.A6050.claim_26 := by
  intro K _ _ A hA _ ht _
  rcases ht.eq_or_lt with h|h
  · refine ⟨∅,empty_subset _,?_,Pi.basisFun _ _,?_⟩
    · simp [helfDiagonalFamilyBound,← h]
    · simp [helfCommonEigenbasis]
  obtain ⟨g,hp,hm,V,hV,hsize,hcomm⟩ := llOrbit A hA h
  refine ⟨V,hV,?_,llEigen g hp hm V hcomm⟩
  have h₁ : 1 ∈ helfWords A 6 := by
    exact Finset.one_mem_pow (mem_insert_self _ _)
  have hz : (0:ℝ) < (helfWords A 6).card := by
    exact_mod_cast (card_pos.mpr ⟨1,h₁⟩)
  have ha : (2:ℝ) ≤ (helfTraces A).card := by exact_mod_cast ht
  have hb : (((helfTraces A).card:ℝ) - 2) * A.card ≤ ((helfWords A 6).card:ℝ) * V.card := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_sub ht]
    exact_mod_cast hsize
  apply (div_le_iff₀ hz).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (A.card:ℝ) by positivity)]


theorem llGInv {G : Type} [Group G] [DecidableEq G] (A : Finset G) (k : ℕ) :
    (helfWords A k)⁻¹ = helfWords A k := by
  unfold helfWords
  have h : (A ∪ A⁻¹)⁻¹ = A ∪ A⁻¹ := by
    ext x
    simp [or_comm]
  rw [← inv_pow]
  simp [h]

theorem llGMul {G : Type} [Group G] [DecidableEq G] {A X Y : Finset G} {m n : ℕ}
    (hx : X ⊆ helfWords A m) (hy : Y ⊆ helfWords A n) :
    X * Y ⊆ helfWords A (m + n) := by
  unfold helfWords
  rw [pow_add]
  exact Finset.mul_subset_mul hx hy

theorem prove_claim_32 : Audit.A6050.claim_32 := by
  obtain ⟨k, hk⟩ := Audit.A6050.prove_claim_28
  refine ⟨4 + k + 4 + k + 4, ?_⟩
  intro K _ _ A hcl ht hA hK d
  rcases le_total (d / 4 - 5) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) (sq_nonneg d)).trans (by positivity)
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨V, hV, hd, b, hb⟩ := prove_claim_26 K A hn hcl ht hA
  obtain ⟨g, hg, hgb⟩ := hk K A hcl hK b
  have hg₁ : ({g} : Finset (HelfSL K)) ⊆ helfWords A k :=
    Finset.singleton_subset_iff.mpr hg
  have hg₂ : ({g⁻¹} : Finset (HelfSL K)) ⊆ helfWords A k := by
    refine Finset.singleton_subset_iff.mpr ?_
    rw [← llGInv A k, Finset.mem_inv]
    exact ⟨g, hg, rfl⟩
  have hsub := llGMul (llGMul (llGMul (llGMul hV hg₁) hV) hg₂) hV
  change d ≤ (V.card : ℝ) at hd
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ 1/2 * ((V.card : ℝ)/4-5) * (V.card : ℝ)^2 := by
      gcongr
      linarith
    _ ≤ ((V * {g} * V * {g⁻¹} * V).card : ℝ) := llProduct K V b hb g hgb
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub



abbrev LkMat (K : Type) := Matrix (Fin 2) (Fin 2) K

theorem lkAll {K : Type} [Field K] (W : Submodule K (LkMat K)) (h : ∀ g : HelfSL K, g.val ∈ W) : W = ⊤ := by
  have h' (X : LkMat K) (hx : X.det = 1) : X ∈ W := h ⟨X,hx⟩
  have u : (!![0,1; -1,0] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  have v : (!![1,0; 0,1] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  have e (x : K) : (!![x,1; -1,0] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  have f (x : K) : (!![1,x; 0,1] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  have g (x : K) : (!![1,0; x,1] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  have j (x : K) : (!![0,1; -1,x] : LkMat K) ∈ W := h' _ (by simp [Matrix.det_fin_two])
  apply top_unique
  intro X _
  have t := W.add_mem (W.add_mem (W.sub_mem (e (X 0 0)) u) (W.sub_mem (f (X 0 1)) v))
    (W.add_mem (W.sub_mem (g (X 1 0)) v) (W.sub_mem (j (X 1 1)) u))
  convert t using 1
  ext i l
  fin_cases i <;> fin_cases l <;> simp

theorem lkSpan {K : Type} [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K))
    (hA : Subgroup.closure (A : Set (HelfSL K)) = ⊤) :
    Submodule.span K (Set.range (fun g : ↥(helfWords A 3) => (g.val).val)) =
      (⊤ : Submodule K (LkMat K)) := by
  let W := fun n => Submodule.span K (Set.range (fun g : ↥(helfWords A n) => (g.val).val))
  have word (n : ℕ) (g : HelfSL K) (hg : g ∈ helfWords A n) : g.val ∈ W n :=
    Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
  have h1 (n : ℕ) : (1 : HelfSL K).val ∈ W n :=
    word n 1 (Finset.one_mem_pow (Finset.mem_insert_self _ _))
  have step (n : ℕ) (g : HelfSL K) (hg : g ∈ insert 1 (A ∪ A⁻¹)) (M : LkMat K)
      (hM : M ∈ W n) : g.val * M ∈ W (n+1) := by
    unfold W at hM
    induction hM using Submodule.span_induction with
    | mem M h =>
      obtain ⟨x, rfl⟩ := h
      apply word (n+1) (g * x.val)
      rw [helfWords, pow_succ']
      exact Finset.mul_mem_mul hg x.property
    | zero => rw [mul_zero]; exact (W (n+1)).zero_mem
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact (W (n+1)).add_mem hx hy
    | smul a x _ hx =>
      rw [Matrix.mul_smul]
      exact (W (n+1)).smul_mem a hx
  have mono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro n M hM
    simpa only [Matrix.SpecialLinearGroup.coe_one, one_mul] using
      step n 1 (Finset.mem_insert_self _ _) M hM
  have stable (n : ℕ) (hs : W (n+1) ≤ W n) : W n = ⊤ := by
    apply lkAll
    intro g
    have hg : g ∈ Subgroup.closure (A : Set (HelfSL K)) := by rw [hA]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction_left with
    | one => exact h1 n
    | mul_left x hx y _ hy =>
      exact hs (step n x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) y.val hy)
    | inv_mul_cancel x hx y _ hy =>
      exact hs (step n x⁻¹ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.inv_mem_inv hx))) y.val hy)
  change W 3 = ⊤
  by_contra h
  have grow (n : ℕ) (hn : n ≤ 3) : Module.finrank K (W n) < Module.finrank K (W (n+1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (mono (Nat.le_succ n)) fun hs => ?_
    exact h (top_unique ((stable n hs).symm.le.trans (mono hn)))
  have h0 : W 0 ≠ ⊥ := by
    intro hz
    have he := h1 0
    rw [hz, Submodule.mem_bot, Matrix.SpecialLinearGroup.coe_one] at he
    exact one_ne_zero he
  have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h0)
  have hdim := Submodule.finrank_lt h
  rw [finrank_bot] at hpos
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hdim
  have h01 : 1 < Module.finrank K (W 1) :=
    lt_of_le_of_lt (Nat.succ_le_of_lt hpos) (grow 0 (by omega))
  have h12 : 2 < Module.finrank K (W 2) :=
    lt_of_le_of_lt (Nat.succ_le_of_lt h01) (grow 1 (by omega))
  have h23 : 3 < Module.finrank K (W 3) :=
    lt_of_le_of_lt (Nat.succ_le_of_lt h12) (grow 2 (by omega))
  exact (not_lt_of_ge (Nat.succ_le_of_lt h23)) hdim

theorem lkRead {K : Type} [Field K] (V : Finset (HelfSL K))
    (hV : Submodule.span K (Set.range (fun g : ↥V => (g.val).val)) =
      (⊤ : Submodule K (LkMat K))) :
    ∃ (U : Fin 4 → ↥V) (F : (Fin 4 → K) →ₗ[K] LkMat K),
      ∀ X : LkMat K, F (fun i => Matrix.trace ((U i).val.val * X)) = X := by
  let v : ↥V → LkMat K := fun g => g.val.val
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K v
  have htop : Submodule.span K (Set.range (v ∘ a)) = ⊤ := hs.trans hV
  let b := Module.Basis.mk hi htop.ge
  let _ : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι = 4 := by
    rw [← Module.finrank_eq_card_basis b]
    norm_num [LkMat, Module.finrank_matrix]
  let e := Fintype.equivFinOfCardEq hc
  let U := a ∘ e.symm
  let T : LkMat K →ₗ[K] (Fin 4 → K) := {
    toFun := fun X i => Matrix.trace (v (U i) * X)
    map_add' := fun X Y => by ext i; simp [mul_add]
    map_smul' := fun c X => by ext i; simp
  }
  have hinj : Function.Injective T := by
    intro X Y he
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro Z
    have hz : Z ∈ Submodule.span K (Set.range (v ∘ a)) := by rw [htop]; trivial
    induction hz using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨i, rfl⟩ := hZ
      have h := congrFun he (e i)
      change Matrix.trace (v (a (e.symm (e i))) * X) =
        Matrix.trace (v (a (e.symm (e i))) * Y) at h
      simpa using h
    | zero => simp
    | add Z W _ _ hZ hW => simp [add_mul, hZ, hW]
    | smul c Z _ hZ => simp [hZ]
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨U, F, fun X => LinearMap.congr_fun hF X⟩

theorem lkLinDegree {K : Type} [Field K] (a : Fin 4 → K) (S : Finset (Fin 4)) :
    (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin 4) K) *
      MvPolynomial.C (a i)).totalDegree ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem lkCount {K : Type} [Field K] [DecidableEq K] (T : Finset K)
    (F : (Fin 4 → K) →ₗ[K] LkMat K) :
    ((Fintype.piFinset (fun _ : Fin 4 => T)).filter (fun x => (F x).det = 1)).card ≤
      2 * T.card^3 := by
  let L (i j : Fin 2) : MvPolynomial (Fin 4) K :=
    ∑ k, MvPolynomial.X k * MvPolynomial.C (F (Pi.basisFun K (Fin 4) k) i j)
  have hL (x : Fin 4 → K) (i j : Fin 2) :
      MvPolynomial.eval x (L i j) = F x i j := by
    have hx := congrArg F ((Pi.basisFun K (Fin 4)).sum_repr x)
    simp only [map_sum, Pi.basisFun_repr, map_smul] at hx
    simpa only [L, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : LkMat K => M i j) hx
  let P := L 0 0 * L 1 1 - L 0 1 * L 1 0 - 1
  have hP (x : Fin 4 → K) : MvPolynomial.eval x P = (F x).det - 1 := by
    simp only [P, map_sub, map_mul, map_one, hL, Matrix.det_fin_two]
  have hp : P ≠ 0 := by
    intro h
    have hz := hP 0
    simp [h] at hz
  have hdeg (i j : Fin 2) : (L i j).totalDegree ≤ 1 :=
    lkLinDegree (fun k => F (Pi.basisFun K (Fin 4) k) i j) Finset.univ
  have h2 : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdeg 0 0) (hdeg 1 1))
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdeg 0 1) (hdeg 1 0))
  have hz := MvPolynomial.schwartz_zippel_totalDegree hp T
  simp only [hP, sub_eq_zero] at hz
  rcases T.eq_empty_or_nonempty with ht | ht
  · refine (Finset.card_filter_le _ _).trans ?_
    simp [ht]
  have ht' := Finset.card_pos.mpr ht
  rw [div_le_div_iff₀, pow_succ, ← mul_assoc] at hz
  · have hz' := le_of_mul_le_mul_right hz (by positivity)
    refine le_trans ?_ (Nat.mul_le_mul_right (T.card ^ 3) h2)
    exact_mod_cast hz'
  · positivity
  · positivity

theorem prove_claim_34 : Audit.A6050.claim_34 := by
  refine ⟨4,1/2,by norm_num,?_⟩
  intro K _ _ A hA
  obtain ⟨U,F,hF⟩ := lkRead _ (lkSpan A hA)
  let T := helfTraces (helfWords A 4)
  let R := fun x : HelfSL K => fun i : Fin 4 => Matrix.trace ((U i).val.val * x.val)
  have recov (x : HelfSL K) : F (R x) = x.val := hF _
  have bound : A.card ≤ 2*T.card^3 := by
    refine le_trans (card_le_card_of_injOn R ?_ ?_) (lkCount T F)
    · intro x hx
      apply mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr ?_, by rw [recov]; exact x.property⟩
      intro i
      have w : (U i).val * x ∈ helfWords A 4 := by
        rw [helfWords, pow_succ]
        exact mem_mul.mpr ⟨_,(U i).property,_,mem_insert_of_mem (mem_union_left _ hx),rfl⟩
      exact mem_image.mpr ⟨_,w,rfl⟩
    · intro x _ y _ he
      exact Subtype.ext ((recov x).symm.trans ((congrArg F he).trans (recov y)))
  have b : (A.card:ℝ) ≤ 2 * (T.card:ℝ)^3 := by exact_mod_cast bound
  have hs : ((A.card:ℝ)^(1/3:ℝ))^3 = A.card := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu : (A.card:ℝ)^(1/3:ℝ) ≤ 2 * T.card := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [hs]
    linarith [show 0 ≤ (T.card:ℝ)^3 by positivity]
  change 1/2 * (A.card:ℝ)^(1/3:ℝ) ≤ (T.card:ℝ)
  linarith

end Sub.S11106
