import Mathlib
import Audit.A3555

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8485

open Audit.A3555 Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

-- arXiv 1005.1392v1, Lemma 3.1. Conditioning independent bits on
-- their total costs only a polynomial factor in the tail estimate.
-- This avoids invoking a negative association theorem.
variable {A : Type} [Fintype A] {n b m t r : ℕ}

noncomputable def point (P : Prop) : ℝ := if P then 1 else 0

lemma pointNonneg (P : Prop) : 0 ≤ point P := by unfold point; split <;> simp

lemma pointCount (P : A → Prop) [DecidablePred P] :
    ∑ i, point (P i) = ((univ.filter P).card : ℝ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [point,h]

-- Hoeffding's lemma on an arbitrary finite probability mass function.
lemma mgfStep (w Y : A → ℝ) (nw : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (rangeY : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1) (d : ℝ) :
    ∑ x, w x * Real.exp (4*d * (Y x - ∑ y, w y * Y y)) ≤ Real.exp (2*d^2) := by
  let : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have norm : ∑ x, ENNReal.ofReal (w x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => nw x),hw,ENNReal.ofReal_one]
  let p := PMF.ofFintype (fun x => ENNReal.ofReal (w x)) norm
  have prob (x : A) : (p x).toReal = w x := ENNReal.toReal_ofReal (nw x)
  have int (f : A → ℝ) : (∫ x, f x ∂p.toMeasure) = ∑ x, w x * f x := by
    rw [p.integral_eq_sum]
    simp only [prob,smul_eq_mul]
  have z := (hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure)
    (X := Y) (Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall rangeY)).mgf_le (4*d)
  rw [mgf,int,int] at z
  convert z using 2
  simp
  ring

lemma independentTail (m : ℕ) (w : A → ℝ) (nw : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (P : A → Prop) [DecidablePred P] {p d : ℝ}
    (bound : ∑ x, w x * point (P x) ≤ p) (hd : 0 ≤ d) :
    (∑ v : Fin m → A, (∏ i, w (v i)) *
      point ((p+d)*m ≤ ((univ.filter (fun i => P (v i))).card : ℝ))) ≤
        Real.exp (-2*d^2*m) := by
  let Y (a : A) := point (P a)
  let q := ∑ a, w a * Y a
  let e (a : A) := 4*d*(Y a-q)-4*d^2
  let W (a : A) := w a * Real.exp (e a)
  have nW (a : A) : 0 ≤ W a := mul_nonneg (nw _) (Real.exp_pos _).le
  have mW : ∑ a, W a ≤ Real.exp (-2*d^2) := by
    have hy (x : A) : Y x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold Y point
      split <;> simp
    simp only [W,e,sub_eq_add_neg,Real.exp_add,← mul_assoc]
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (mgfStep w Y nw hw hy d) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  calc
    _ ≤ ∑ v : Fin m → A, ∏ i, W (v i) := by
      apply sum_le_sum
      intro v _
      simp only [W,prod_mul_distrib,← Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => nw _)
      unfold point
      split
      · rename_i h
        apply Real.one_le_exp_iff.mpr
        have eY : ∑ i, Y (v i) = ((univ.filter fun i => P (v i)).card : ℝ) :=
          pointCount (fun i => P (v i))
        have l : d*m ≤ (∑ i, Y (v i)) - m*q := by
          rw [eY]
          nlinarith [mul_le_mul_of_nonneg_left (show q ≤ p from bound) (Nat.cast_nonneg (α := ℝ) m)]
        simp only [e,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left l hd]
      · exact (Real.exp_pos _).le
    _ = (∑ a, W a)^m := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (a : A) => W a)]
      simp
    _ ≤ Real.exp (-2*d^2)^m := pow_le_pow_left₀ (sum_nonneg fun _ _ => nW _) mW _
    _ = _ := by rw [← Real.exp_nat_mul,mul_comm]

abbrev Bits (m b : ℕ) := Fin m → Fin b → Bool
noncomputable def bitW (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p
noncomputable def rowW (p : ℝ) (x : Fin b → Bool) := ∏ j, bitW p (x j)
noncomputable def matrixW (p : ℝ) (x : Bits m b) := ∏ i, rowW p (x i)

def rowBad (p d : ℝ) (x : Fin b → Bool) :=
  (p+d)*b ≤ ((univ.filter fun j => x j).card : ℝ)

def overloaded (p d z : ℝ) (x : Bits m b) :=
  z*m ≤ ((univ.filter fun i => rowBad p d (x i)).card : ℝ)

lemma bitPos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Bool) : 0 ≤ bitW p x := by
  unfold bitW
  split
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

lemma rowPos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Fin b → Bool) : 0 ≤ rowW p x :=
  prod_nonneg fun _ _ => bitPos hp _

lemma matrixPos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Bits m b) : 0 ≤ matrixW p x :=
  prod_nonneg fun _ _ => rowPos hp _

lemma rowNorm (p : ℝ) (b : ℕ) : ∑ x : Fin b → Bool, rowW p x = 1 := by
  unfold rowW
  rw [← Fintype.prod_sum (fun (_ : Fin b) (a : Bool) => bitW p a)]
  simp [bitW]

lemma matrixBound (m b : ℕ) {p d z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hz : z = 2 * Real.exp (-2*d^2*b)) :
    ∑ x : Bits m b, matrixW p x * point (overloaded p d z x) ≤ Real.exp (-z^2/2*m) := by
  have norm : ∑ a, bitW p a = 1 := by simp [bitW]
  have expect : ∑ a, bitW p a * point (a = true) ≤ p := by simp [point,bitW]
  have first : ∑ x : Fin b → Bool, rowW p x * point (rowBad p d x) ≤ z/2 := by
    rw [hz,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact independentTail b _ (bitPos hp) norm (fun a => a = true) expect hd
  have pos : 0 ≤ z/2 := by rw [hz]; positivity
  have second := independentTail m _ (rowPos hp) (rowNorm p b) (rowBad p d) first pos
  rw [show z/2+z/2=z by ring,show -2*(z/2)^2 = -z^2/2 by ring] at second
  exact second

noncomputable def cellW (n s : ℕ) (p : ℝ) := p^s * (1-p)^(n-s)
noncomputable def levelW (n s : ℕ) (p : ℝ) := cellW n s p * (n.choose s : ℝ)

lemma adjLevel {k : ℕ} (h : k < n) (p : ℝ) :
    levelW n (k+1) p * (((k : ℝ)+1)*(1-p)) =
      levelW n k p * (((n : ℝ)-k)*p) := by
  have eq : (n.choose (k+1) : ℝ) * ((k : ℝ)+1) = (n.choose k : ℝ) * ((n : ℝ)-k) := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold levelW cellW
  rw [pow_succ,show n-k = n-(k+1)+1 by omega,pow_succ (1-p)]
  linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p))*eq

lemma levelMode {s k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (e : (n : ℝ)*p = s) (hk : k ≤ n) : levelW n k p ≤ levelW n s p := by
  rcases hp.2.eq_or_lt with u|u
  · subst p
    simp only [mul_one,Nat.cast_inj] at e
    subst s
    by_cases eq : k = n
    · exact le_of_eq (by rw [eq])
    · simp [levelW,cellW,zero_pow (by omega : n-k ≠ 0)]
  have pos (i : ℕ) : 0 < ((i : ℝ)+1)*(1-p) :=
    mul_pos (by positivity) (sub_pos.mpr u)
  have nn (i : ℕ) : 0 ≤ levelW n i p := by
    have z := hp.1
    have l := sub_nonneg.mpr hp.2
    unfold levelW cellW
    positivity
  rcases le_total k s with ks|ks
  · have hn : s ≤ n := by
      have z : (s : ℝ) ≤ n := by nlinarith [hp.2]
      exact_mod_cast z
    clear hk
    induction ks using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      apply le_trans _ ih
      apply (mul_le_mul_iff_left₀ (pos k)).mp
      rw [adjLevel (h.trans_le hn)]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      have t : (k : ℝ)+1 ≤ s := by exact_mod_cast h
      nlinarith [hp.1]
  · induction k,ks using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      apply le_trans _ (ih (by omega))
      apply (mul_le_mul_iff_left₀ (pos k)).mp
      rw [adjLevel hk]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      have t : (s : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [hp.2]

lemma modeWeight {s : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (e : (n : ℝ)*p = s) :
    1 ≤ ((n : ℝ)+1)*levelW n s p := by
  calc
    (1 : ℝ) = (p+(1-p))^n := by simp
    _ = ∑ k ∈ range (n+1), levelW n k p := add_pow _ _ _
    _ ≤ ∑ _ ∈ range (n+1), levelW n s p :=
      sum_le_sum fun k hk => levelMode hp e (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp

abbrev Layout (n m b : ℕ) := Fin m × Fin b ≃ Fin n
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Parts (n : ℕ) := Finset (Block n)

variable (e : Layout n m b)

noncomputable def readBits (S : Block n) : Bits m b := fun i j => decide (e (i,j) ∈ S)
noncomputable def groupRow (i : Fin m) : Block n := univ.image (fun j => e (i,j))
noncomputable def parts : Parts n := univ.image (groupRow e)

lemma readInj : Function.Injective (readBits e) := by
  intro S T h
  ext x
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
  have eq := congrFun (congrFun h i) j
  simpa [readBits] using eq

lemma groupMem (i : Fin m) (x : Fin n) :
    x ∈ groupRow e i ↔ (e.symm x).1 = i := by
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  simp [groupRow]
  exact eq_comm

lemma groupSize (i : Fin m) : (groupRow e i).card = b := by
  rw [groupRow,card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun x y h => (Prod.mk.inj (e.injective h)).2

lemma partGood :
    (parts e : Set (Block n)).PairwiseDisjoint id ∧
    (parts e).biUnion id = univ ∧ ∀ A ∈ parts e, A.card = b := by
  constructor
  · intro X hx Y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact disjoint_left.mpr fun z hz q => ne (congrArg (groupRow e)
      (((groupMem e _ z).mp hz).symm.trans ((groupMem e _ z).mp q)))
  constructor
  · ext x
    exact iff_of_true (mem_biUnion.mpr ⟨groupRow e (e.symm x).1,
      mem_image_of_mem _ (mem_univ _),(groupMem e _ _).mpr rfl⟩) (mem_univ _)
  · intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact groupSize _ _

lemma readW (S : Block n) (p : ℝ) : matrixW p (readBits e S) = cellW n S.card p := by
  have eq : matrixW p (readBits e S) = ∏ x, if x ∈ S then p else 1-p := by
    let g (u : Fin m × Fin b) := bitW p (readBits e S u.1 u.2)
    rw [show matrixW p (readBits e S) = ∏ u, g u by rw [Fintype.prod_prod_type];rfl]
    exact Fintype.prod_equiv e _ _ (fun u => by simp [g,bitW,readBits])
  have h : univ.filter (fun x => x ∈ S) = S := by ext; simp
  have hc : univ.filter (fun x => x ∉ S) = univ \ S := by ext; simp
  rw [eq,prod_ite,prod_const,prod_const,h,hc,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,cellW]

abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def shifted (σ : Shuffle n) : Layout n m b := e.trans σ.symm
noncomputable def collection (σ : Shuffle n) := parts (shifted e σ)

def danger (b : ℕ) (d z : ℝ) (S : Block n) (P : Parts n) :=
  z*((n : ℝ)/b) ≤ ((P.filter fun A =>
    ((S.card : ℝ)/n+d)*b ≤ ((A ∩ S).card : ℝ)).card : ℝ)

include e in
lemma sizeLayout : n = m*b := by
  simpa using (Fintype.card_congr e).symm

lemma readShift (σ : Shuffle n) (S : Block n) :
    readBits (shifted e σ) S = readBits e (S.image σ) := by
  funext i j
  have eq : σ.symm (e (i,j)) ∈ S ↔ e (i,j) ∈ S.image σ := by
    constructor
    · intro h
      exact mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩
    · intro h
      obtain ⟨x,hx,eq⟩ := mem_image.mp h
      rw [←eq,σ.symm_apply_apply]
      exact hx
  simp only [readBits,shifted,Equiv.trans_apply,eq]

lemma dangerBound {d z : ℝ} {S : Block n} (hb : 0 < b) (h : danger b d z S (parts e)) :
    overloaded (S.card/n : ℝ) d z (readBits e S) := by
  let p : ℝ := S.card / n
  have sub : ((parts e).filter fun A => (p+d)*b ≤ ((A ∩ S).card : ℝ)) ⊆
      (univ.filter fun i => rowBad p d (readBits e S i)).image (groupRow e) := by
    intro X hx
    obtain ⟨hX,le⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le.trans ?_⟩,rfl⟩
    have sub' : groupRow e i ∩ S ⊆ (univ.filter fun j => readBits e S i j).image
        (fun j => e (i,j)) := by
      intro x hx
      obtain ⟨mx,sx⟩ := mem_inter.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp mx
      exact mem_image.mpr ⟨j,by simp [readBits,sx],rfl⟩
    exact_mod_cast (card_le_card sub').trans card_image_le
  have hm : (n : ℝ)/b = m := by
    rw [sizeLayout e,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  unfold danger at h
  rw [hm] at h
  exact h.trans (by exact_mod_cast (card_le_card sub).trans card_image_le)

noncomputable def chance (P : A → Prop) : ℝ := (∑ x, point (P x)) / (Fintype.card A : ℝ)

lemma chanceMono {P Q : A → Prop} (s : ∀ x, P x → Q x) : chance P ≤ chance Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · simp [point,hx,s x hx]
  · simpa [point,hx] using pointNonneg (Q x)

lemma uniformImage (F : Parts n) {k : ℕ} (hk : ∀ S ∈ F, S.card = k) (X : Block n)
    (hX : X.card = k) :
    chance (fun σ : Shuffle n => X.image σ ∈ F) = (F.card : ℝ) / n.choose k := by
  have h := condExp_edgeInd_zero F hk X hX (Equiv.refl _)
  rw [condExp_zero] at h
  rw [chance,pointCount]
  simpa [edgeInd,Shuffle] using h

noncomputable def badLevel (k : ℕ) (p d z : ℝ) : Parts n :=
  univ.filter (fun S => S.card = k ∧ overloaded p d z (readBits e S))

lemma badMass (k : ℕ) {p d z : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hz : z = 2 * Real.exp (-2*d^2*b)) :
    ((badLevel e k p d z).card : ℝ) * cellW n k p ≤ Real.exp (-z^2/2*m) := by
  let T := badLevel e k p d z
  let W (x : Bits m b) := matrixW p x * point (overloaded p d z x)
  calc
    _ = ∑ _ ∈ T, cellW n k p := by simp [T]
    _ = ∑ x ∈ T.image (readBits e), W x := by
      rw [sum_image (readInj e).injOn]
      apply sum_congr rfl
      intro S hS
      obtain ⟨_,hs,u⟩ := mem_filter.mp hS
      simp [W,point,u,readW,hs]
    _ ≤ ∑ x, W x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (matrixPos hp _) (pointNonneg _))
    _ ≤ _ := matrixBound m b hp hd hz

lemma onePart (S : Block n) (hn : 0 < n) (hb : 0 < b) {d z : ℝ}
    (hd : 0 ≤ d) (hz : z = 2 * Real.exp (-2*d^2*b)) :
    chance (fun σ : Shuffle n => danger b d z S (collection e σ)) ≤
      ((n : ℝ)+1)*Real.exp (-z^2/2*m) := by
  let k := S.card
  let p := (k : ℝ)/n
  let T := badLevel e k p d z
  have le : k ≤ n := by simpa [k] using card_le_univ S
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast le
  have ep : (n : ℝ)*p = k := mul_div_cancel₀ _ (by positivity)
  have ht : ∀ X ∈ T, X.card = k := fun _ h => (mem_filter.mp h).2.1
  have sub (σ : Shuffle n) (h : danger b d z S (collection e σ)) : S.image σ ∈ T := by
    have bad := dangerBound (shifted e σ) hb h
    rw [readShift] at bad
    exact mem_filter.mpr ⟨mem_univ _,card_image_of_injective _ σ.injective,bad⟩
  apply (chanceMono sub).trans
  rw [uniformImage T ht _ rfl]
  have pos : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos le
  apply (div_le_iff₀ pos).mpr
  calc
    (T.card : ℝ) ≤ T.card * (((n : ℝ)+1)*levelW n k p) :=
      le_mul_of_one_le_right (by positivity) (modeWeight hp ep)
    _ = ((n : ℝ)+1) * (T.card*cellW n k p) * n.choose k := by rw [levelW]; ring
    _ ≤ _ := by gcongr; exact badMass e k hp hd hz

lemma unionBound {I : Type} (S : Finset I) (P : I → A → Prop) :
    chance (fun x => ∃ i ∈ S, P i x) ≤ ∑ i ∈ S, chance (P i) := by
  unfold chance
  rw [← sum_div,sum_comm (s := S)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases h : ∃ i ∈ S, P i x
  · rw [point,ite_eq_left h]
    obtain ⟨i,hi,hx⟩ := h
    apply le_trans _ (single_le_sum (f := fun i => point (P i x))
      (fun _ _ => pointNonneg _) hi)
    simp [point,hx]
  · rw [point,ite_eq_right h]
    exact sum_nonneg fun _ _ => pointNonneg _

lemma chanceNonneg (P : A → Prop) : 0 ≤ chance P :=
  div_nonneg (sum_nonneg fun _ _ => pointNonneg _) (Nat.cast_nonneg _)

lemma combineBad (P Q : A → Prop) :
    chance (fun x => P x ∨ Q x) ≤ chance P + chance Q := by
  unfold chance
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases h : P x <;> by_cases j : Q x <;> simp [point,h,j]

lemma notAll [Nonempty A] (P : A → Prop) (h : chance P < 1) : ∃ x, ¬P x := by
  by_contra! all
  have pos : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [chance,point,all,pos] at h

lemma jointProb [Nonempty A] (K : Finset (Fin t)) (P : A → Prop) :
    chance (fun σ : Fin t → A => ∀ i ∈ K, P (σ i)) = chance P ^ K.card := by
  let a := (Fintype.card A : ℝ)
  let w (i : Fin t) (x : A) := if i ∈ K then point (P x) else 1
  have eq (σ : Fin t → A) : point (∀ i ∈ K, P (σ i)) = ∏ i, w i (σ i) := by
    simp only [w,prod_ite,prod_const_one,mul_one]
    have idK : univ.filter (fun i => i ∈ K) = K := by ext; simp
    rw [idK]
    simp only [point,prod_boole]
    by_cases h : ∀ i ∈ K, P (σ i) <;> simp [h]
  have norm : (Fintype.card (Fin t → A) : ℝ) = ∏ _ : Fin t, a := by
    simp [a]
  rw [chance,norm]
  simp only [eq]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => A) w,← prod_div_distrib]
  have h (i : Fin t) : (∑ x, w i x)/a = if i ∈ K then chance P else 1 := by
    by_cases h : i ∈ K
    · simp only [w,h,↓reduceIte]; rfl
    · have pa : (Fintype.card A : ℝ) ≠ 0 := by positivity
      simp [w,h,a,pa]
  simp only [h]
  rw [prod_ite,prod_const,prod_const_one,mul_one]
  simp

lemma manyProb [Nonempty A] (t r : ℕ) (P : A → Prop) [DecidablePred P]
    {u : ℝ} (hu : chance P ≤ u) :
    chance (fun σ : Fin t → A => r ≤ (univ.filter fun i => P (σ i)).card) ≤
      (2 : ℝ)^t * u^r := by
  let S := (univ : Finset (Fin t)).powersetCard r
  let bad (K : Finset (Fin t)) (σ : Fin t → A) := ∀ i ∈ K, P (σ i)
  apply le_trans _ ((unionBound S bad).trans _)
  · apply chanceMono
    intro σ h
    obtain ⟨K,sub,card⟩ := exists_subset_card_eq h
    exact ⟨K,mem_powersetCard.mpr ⟨subset_univ _,card⟩,fun i hi => (mem_filter.mp (sub hi)).2⟩
  · have up := (chanceNonneg P).trans hu
    calc
      _ ≤ ∑ _ ∈ S, u^r := by
        apply sum_le_sum
        intro K hK
        unfold bad
        rw [jointProb K P,(mem_powersetCard.mp hK).2]
        exact pow_le_pow_left₀ (chanceNonneg _) hu _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have q := card_le_univ S
        simpa [Fintype.card_finset] using (Nat.cast_le (α := ℝ)).mpr q

noncomputable def triples : Parts n := univ.biUnion (fun i => (groupRow e i).powersetCard 3)

lemma tripleSize : (triples e).card ≤ m * b^3 := by
  calc
    _ ≤ ∑ i, ((groupRow e i).powersetCard 3).card := card_biUnion_le
    _ ≤ ∑ _ : Fin m, b^3 := by
      apply sum_le_sum
      intro i _
      rw [card_powersetCard, groupSize]
      exact Nat.choose_le_pow b 3
    _ = _ := by simp

lemma tripleMem {σ : Shuffle n} {X T : Block n} (hX : X ∈ collection e σ)
    (sub : T ⊆ X) (card : T.card = 3) : T.image σ ∈ triples e := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hX
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,mem_powersetCard.mpr ⟨?_,(card_image_of_injective _ σ.injective).trans card⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,eq⟩ := mem_image.mp (sub hx)
  exact mem_image.mpr ⟨j,mem_univ _,by rw [←eq];simp [shifted]⟩

abbrev Trial (n t : ℕ) := Fin t → Shuffle n

def collision (σ : Trial n t) :=
  ∃ T ∈ (univ : Block n).powersetCard 3,
    2 ≤ (univ.filter fun i => T.image (σ i) ∈ triples e).card

lemma noTriples (σ : Trial n t) (h : ¬collision e σ) :
    ∀ i j, i ≠ j → ∀ X ∈ collection e (σ i), ∀ Y ∈ collection e (σ j), (X ∩ Y).card ≤ 2 := by
  intro i j ne X hx Y hy
  by_contra! many
  obtain ⟨T,s,c⟩ := exists_subset_card_eq (show 3 ≤ (X ∩ Y).card from many)
  apply h
  refine ⟨T,mem_powersetCard.mpr ⟨subset_univ _,c⟩,?_⟩
  have sub : ({i,j} : Finset (Fin t)) ⊆ (univ.filter fun k => T.image (σ k) ∈ triples e) := by
    intro k hk
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hk with rfl|hj
    · exact tripleMem e hx (s.trans inter_subset_left) c
    · rw [mem_singleton.mp hj]
      exact tripleMem e hy (s.trans inter_subset_right) c
  simpa [ne] using card_le_card sub

lemma collisionBound (t : ℕ) :
    chance (collision (t := t) e) ≤
      (n.choose 3 : ℝ)*(2^t*((triples e).card / (n.choose 3 : ℝ))^2) := by
  let S := (univ : Block n).powersetCard 3
  let P (T : Block n) (σ : Trial n t) := 2 ≤ (univ.filter fun i => T.image (σ i) ∈ triples e).card
  apply (unionBound S P).trans
  rw [show (n.choose 3 : ℝ) = (S.card : ℝ) by simp [S],← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T hT
  have size : ∀ X ∈ triples e, X.card = 3 := by
    intro X h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp hi).2
  have hu := uniformImage (triples e) size T (mem_powersetCard.mp hT).2
  simpa [S] using manyProb t 2 _ hu.le

def excess (r : ℕ) (d z : ℝ) (σ : Trial n t) :=
  ∃ S ∈ (univ : Parts n), r ≤ (univ.filter fun i => danger b d z S (collection e (σ i))).card

lemma manyParts (t r : ℕ) (hn : 0 < n) (hb : 0 < b) {d z : ℝ}
    (hd : 0 ≤ d) (hz : z = 2 * Real.exp (-2*d^2*b)) :
    chance (excess (t := t) e r d z) ≤
      (2 : ℝ)^n * (2^t * (((n : ℝ)+1)*Real.exp (-z^2/2*m))^r) := by
  let Q (S : Block n) (σ : Trial n t) := r ≤
    (univ.filter fun i => danger b d z S (collection e (σ i))).card
  apply (unionBound univ Q).trans
  calc
    _ ≤ ∑ _ : Block n, (2 : ℝ)^t * (((n : ℝ)+1)*Real.exp (-z^2/2*m))^r :=
      sum_le_sum fun S _ => manyProb t r _ (onePart e S hn hb hd hz)
    _ = _ := by simp [Block,Fintype.card_finset]

lemma threeLower (hn : 4 ≤ n) : (n : ℝ)^3 ≤ 24*(n.choose 3 : ℝ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ,Nat.factorial] at h
  have eq : ((n : ℝ)-2)*(((n : ℝ)-1)*n) = 6*(n.choose 3 : ℝ) := by
    have w : ((n-2 : ℕ) : ℝ)*(((n-1 : ℕ) : ℝ)*n) = 6*(n.choose 3 : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_sub (show 1 ≤ n by omega)] using w
  have l : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have t : (n : ℝ)/2 ≤ (n : ℝ)-2 := by linarith
  have u : (n : ℝ)/2 ≤ (n : ℝ)-1 := by linarith
  have c := mul_le_mul t (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg n))
    (by positivity) (by linarith)
  linarith

lemma fewCollisions (t : ℕ) (hn : 4 ≤ n) (hb : 0 < b) :
    chance (collision (t := t) e) ≤ (2 : ℝ)^t * 24 * (b : ℝ)^6 / n := by
  apply (collisionBound e t).trans
  have pn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pc : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have vm : m ≤ n := by
    have h := sizeLayout e
    exact (Nat.le_mul_of_pos_right m hb).trans_eq h.symm
  have card : ((triples e).card : ℝ) ≤ (n : ℝ)*b^3 := by
    exact_mod_cast (tripleSize e).trans (Nat.mul_le_mul_right _ vm)
  calc
    _ ≤ (n.choose 3 : ℝ) * (2^t * ((n*b^3)/(n.choose 3 : ℝ))^2) := by gcongr
    _ = 2^t * (b : ℝ)^6 / n * ((n : ℝ)^3 / n.choose 3) := by field_simp
    _ ≤ 2^t * (b : ℝ)^6 / n * 24 :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ pc).mpr (threeLower hn)) (by positivity)
    _ = _ := by ring

noncomputable def rate := 2 * Real.exp (-2)
noncomputable def cost (b r t n : ℕ) :=
  (2 : ℝ)^t * 24 * (b : ℝ)^6 / n + 2^t * 2^r * ((n : ℝ)^r * rate^n)

lemma fewExcess (t r : ℕ) (hn : 0 < n) (hb : 0 < b) {d z : ℝ}
    (hd : 0 ≤ d) (hz : z = 2 * Real.exp (-2*d^2*b)) (hr : 4*(b : ℝ) ≤ r*z^2) :
    chance (excess (t := t) e r d z) ≤
      (2 : ℝ)^t * 2^r * ((n : ℝ)^r * rate^n) := by
  apply (manyParts e t r hn hb hd hz).trans
  have expLe : Real.exp (-z^2/2*m)^r ≤ Real.exp (-2)^n := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,sizeLayout e,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg m)]
  have l : (n : ℝ)+1 ≤ 2*n := by
    have w : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [mul_pow]
  calc
    _ ≤ (2 : ℝ)^n * (2^t * ((2*n)^r*Real.exp (-2)^n)) := by gcongr
    _ = _ := by unfold rate; rw [mul_pow,mul_pow]; ring

lemma vanishes (b r t : ℕ) : Tendsto (cost b r t) atTop (nhds 0) := by
  have h : rate < 1 := by
    rw [rate,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 2]
  have pt : 0 ≤ rate := by unfold rate; positivity
  have l := tendsto_pow_const_mul_const_pow_of_lt_one r pt h
  have c := tendsto_const_nhds.div_atTop
    (a := (2 : ℝ)^t * 24 * (b : ℝ)^6)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold cost
  simpa only [mul_zero,add_zero] using c.add (l.const_mul ((2 : ℝ)^t * 2^r))

theorem prove_claim_15 : Audit.A3555.claim_15 := by
  intro d hd b z r t
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have hz : 0 < z := by unfold z; positivity
  have hr : 4*(b : ℝ) ≤ r*z^2 := by
    have l : 4*z⁻¹^2*(b : ℝ) ≤ r := Nat.le_ceil _
    calc
      _ = (4*z⁻¹^2*b)*z^2 := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((vanishes b r t).eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N 4,?_⟩
  intro n hn div
  have upper := hN n ((le_max_left _ _).trans hn)
  have four : 4 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨m,equal⟩ := div
  let e : Layout n m b := Fintype.equivOfCardEq (by simp [equal,Nat.mul_comm])
  have small : chance (fun σ : Trial n t => collision e σ ∨ excess e r d z σ) < 1 := by
    apply (combineBad _ _).trans_lt
    apply lt_of_le_of_lt _ upper
    exact add_le_add (fewCollisions e t four hb)
      (fewExcess e t r (by omega) hb hd.le rfl hr)
  obtain ⟨σ,hσ⟩ := notAll _ small
  refine ⟨fun i => collection e (σ i),fun i => partGood _,noTriples e σ (mt Or.inl hσ),?_⟩
  intro S
  exact lt_of_not_ge fun h => hσ (Or.inr ⟨S,mem_univ _,h⟩)

end Sub.S8485
