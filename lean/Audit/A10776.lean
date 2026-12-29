import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10776

open Finset
open scoped Classical

variable {V W C : Type}

def Apart (G : SimpleGraph V) (A B : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → A u = true → B v = true → False

def Stable (G : SimpleGraph V) (A : V → Bool) : Prop := Apart G A A

def crossG (R : V → W → Prop) : SimpleGraph (V ⊕ W) where
  Adj a b := match a, b with
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

def completeB (d : ℕ) := crossG (fun (_ _ : Fin d) => True)

def Bip (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def lr (V W : Type) : V ⊕ W → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem cross_bip (R : V → W → Prop) : Bip (crossG R) (lr V W) := by
  intro u v
  cases u <;> cases v <;> simp [crossG,lr]

noncomputable def deg [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ v, if G.Adj u v then 1 else 0

def Reg [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop := ∀ u, deg G u = d

open scoped BigOperators

theorem holder_family [Fintype C] [Nonempty C] (s : Finset W)
    (d : ℕ) (hd : 0 < d) (hs : s.card = d)
    (f : W → C → ℝ) (hf : ∀ j x, 0 ≤ f j x) :
    (𝔼 x, ∏ j ∈ s, (f j x) ^ (d : ℝ)⁻¹) ≤
      ∏ j ∈ s, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  let a (j : W) := 𝔼 x, f j x
  have ha : ∀ j, 0 ≤ a j := fun j => expect_nonneg fun x _ => hf j x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : (∑ _j ∈ s, (d : ℝ)⁻¹) = 1 := by
    simp [hs, hd'.ne']
  by_cases hn : ∀ j ∈ s, 0 < a j
  · apply (div_le_one (prod_pos fun j hj => Real.rpow_pos_of_pos (hn j hj) _)).mp
    rw [expect_div]
    calc
      _ ≤ 𝔼 x, ∑ j ∈ s, (d : ℝ)⁻¹ * (f j x / a j) := by
        apply expect_le_expect
        intro x _
        rw [← prod_div_distrib]
        have hm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (d : ℝ)⁻¹)
          (fun j => f j x / a j) (fun _ _ => by positivity) hw
          (fun j _ => div_nonneg (hf j x) (ha j))
        refine le_trans (le_of_eq ?_) hm
        apply prod_congr rfl
        intro j _
        exact (Real.div_rpow (hf j x) (ha j) _).symm
      _ = 1 := by
        rw [expect_sum_comm]
        refine Eq.trans (sum_congr rfl ?_) hw
        intro j hj
        rw [← mul_expect, ← expect_div, show (𝔼 x, f j x) = a j from rfl,
          div_self (hn j hj).ne', mul_one]
  · push Not at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : (𝔼 x, f j x) = 0 := le_antisymm hz (ha j)
    have he := (expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ => hf j x)).mp hz'
    have hzero : (𝔼 x, ∏ k ∈ s, (f k x) ^ (d : ℝ)⁻¹) = 0 := by
      apply expect_eq_zero
      intro x hx
      exact prod_eq_zero hj (by rw [he x hx, Real.zero_rpow (by positivity)])
    rw [hzero]
    exact prod_nonneg fun k _ => Real.rpow_nonneg (ha k) _

noncomputable def swapCoordinate (i : V) (C : Type) : ((V → C) × C) ≃ ((V → C) × C) :=
  let t : ((V → C) × C) → ((V → C) × C) := fun p => (Function.update p.1 i p.2,p.1 i)
  have invol : Function.Involutive t := by
    rintro ⟨x,y⟩
    simp [t]
  ⟨t,t,invol,invol⟩

theorem refresh [Fintype V] [Fintype C] [Nonempty C] (i : V) (f : (V → C) → ℝ) :
    (𝔼 x, 𝔼 y, f (Function.update x i y)) = 𝔼 x, f x := by
  have h := Fintype.sum_equiv (swapCoordinate i C)
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simp only [Fintype.expect_eq_sum_div_card,← sum_div,h]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hc]

theorem one_step [Fintype C] [Nonempty C] [Fintype W] (R : W → Prop)
    (d : ℕ) (hd : 0 < d) (hs : (univ.filter R).card = d) (f : W → C → ℝ)
    (hf : ∀ j x, 0 ≤ f j x) (hg : ∀ j, ¬ R j → ∀ x y, f j x = f j y) :
    (𝔼 x, ∏ j, (f j x) ^ (d : ℝ)⁻¹) ≤ ∏ j, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  let A := univ.filter R
  let B := univ.filter (fun j => ¬ R j)
  have he (x : C) : (∏ j, (f j x) ^ (d : ℝ)⁻¹) =
      (∏ j ∈ A, (f j x) ^ (d : ℝ)⁻¹) * ∏ j ∈ B, (𝔼 y, f j y) ^ (d : ℝ)⁻¹ := by
    rw [← prod_filter_mul_prod_filter_not univ R]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hc : (𝔼 y, f j y) = f j x := by
      simp_rw [show ∀ y, f j y = f j x from fun y => hg j (mem_filter.mp hj).2 y x]
      exact Fintype.expect_const _
    rw [hc]
  simp_rw [he]
  rw [← expect_mul, ← prod_filter_mul_prod_filter_not univ R (fun j => (𝔼 x, f j x) ^ (d : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (holder_family _ d hd hs f hf)
    (prod_nonneg (fun j _ => Real.rpow_nonneg (expect_nonneg fun x _ => hf j x) _))

theorem finner [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    (R : V → W → Prop) (d : ℕ) (hd : 0 < d)
    (hR : ∀ i, (univ.filter (R i)).card = d)
    (s : Finset V) (f : W → (V → C) → ℝ) (hf : ∀ j x, 0 ≤ f j x)
    (loc : ∀ j x y, (∀ i ∈ s, R i j → x i = y i) → f j x = f j y) :
    (𝔼 x, ∏ j, (f j x) ^ (d : ℝ)⁻¹) ≤ ∏ j, (𝔼 x, f j x) ^ (d : ℝ)⁻¹ := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let c : V → C := fun _ => Classical.arbitrary C
    have he : ∀ j x, f j x = f j c := fun j x => loc j x c (by simp)
    simp only [he, Fintype.expect_const, le_refl]
  | @insert i s hi ih =>
    let g (j : W) (x : V → C) := 𝔼 y, f j (Function.update x i y)
    have hg : ∀ j x, 0 ≤ g j x := fun j x => expect_nonneg fun y _ => hf j _
    have hloc : ∀ j x y, (∀ k ∈ s, R k j → x k = y k) → g j x = g j y := by
      intro j x y h
      apply expect_congr rfl
      intro t _
      apply loc
      intro k hk hkj
      by_cases eq : k = i
      · simp [eq]
      · simp [Function.update_of_ne eq, h k ((mem_insert.mp hk).resolve_left eq) hkj]
    calc
      _ = 𝔼 x, 𝔼 y, ∏ j, (f j (Function.update x i y)) ^ (d : ℝ)⁻¹ :=
        (refresh i (fun x => ∏ j, (f j x) ^ (d : ℝ)⁻¹)).symm
      _ ≤ 𝔼 x, ∏ j, (g j x) ^ (d : ℝ)⁻¹ := by
        apply expect_le_expect
        intro x _
        refine one_step (R i) d hd (hR i) (fun j y => f j (Function.update x i y))
          (fun j y => hf j _) ?_
        intro j hj a b
        apply loc
        intro k _ hk
        have hne : k ≠ i := by rintro rfl; contradiction
        simp [Function.update_of_ne hne]
      _ ≤ ∏ j, (𝔼 x, g j x) ^ (d : ℝ)⁻¹ := ih g hg hloc
      _ = _ := by simp only [g,refresh]

def IsHom (G : SimpleGraph V) (H : C → C → Prop) (f : V → C) : Prop :=
  ∀ i j, G.Adj i j → H (f i) (f j)

noncomputable def Z [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (w : V → C → ℝ) : ℝ :=
  ∑ f : V → C, if IsHom G H f then ∏ i, w i (f i) else 0

noncomputable def Z₂ [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) : ℝ := Z G H (fun v => if c v then b else a)

theorem Z_nonneg [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (w : V → C → ℝ) (hw : ∀ i x, 0 ≤ w i x) : 0 ≤ Z G H w := by
  apply sum_nonneg
  intro f _
  split
  · exact prod_nonneg fun i _ => hw i _
  · exact le_rfl

theorem Z₂_nonneg [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) {a b : C → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    0 ≤ Z₂ G H c a b := by
  apply Z_nonneg
  intro i x
  split
  · exact hb x
  · exact ha x

theorem Z_reindex [Fintype V] [Fintype W] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ)
    (e : (V → C) ≃ W) (g : W → ℝ)
    (h : ∀ f, (if IsHom G H f then ∏ i, w i (f i) else 0) = g (e f)) :
    Z G H w = ∑ x, g x := Fintype.sum_equiv e _ _ h

theorem Z_congr [Fintype V] [Fintype W] [Fintype C] (G : SimpleGraph V)
    (G' : SimpleGraph W) (H : C → C → Prop) (w : V → C → ℝ) (w' : W → C → ℝ)
    (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    (hw : ∀ u, w u = w' (e u)) : Z G H w = Z G' H w' := by
  symm
  apply Z_reindex _ _ _ (Equiv.arrowCongr e.symm (Equiv.refl C))
  intro f
  have heq : IsHom G' H f ↔ IsHom G H (fun i => f (e i)) := by
    constructor
    · exact fun h i j hij => h _ _ ((he i j).mp hij)
    · intro h i j
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      exact fun h' => h _ _ ((he u v).mpr h')
  by_cases hom : IsHom G' H f
  · change _ = if IsHom G H (fun i => f (e i)) then ∏ i, w i (f (e i)) else 0
    rw [ite_eq_left hom,ite_eq_left (heq.mp hom)]
    exact (Fintype.prod_equiv e _ _ (by intro i; rw [hw])).symm
  · change _ = if IsHom G H (fun i => f (e i)) then ∏ i, w i (f (e i)) else 0
    rw [ite_eq_right hom,ite_eq_right (mt heq.mpr hom)]

noncomputable def star [Fintype C] (S : V → Prop) (H : C → C → Prop)
    (b : C → ℝ) (x : V → C) : ℝ :=
  ∑ c, if ∀ i, S i → H (x i) c then b c else 0

theorem star_nonneg [Fintype C] (S : V → Prop) (H : C → C → Prop)
    {b : C → ℝ} (hb : ∀ x, 0 ≤ b x) (x : V → C) : 0 ≤ star S H b x := by
  apply sum_nonneg
  intro c _
  split
  · exact hb c
  · exact le_rfl

theorem cross_Z [Fintype V] [Fintype W] [Fintype C] (R : V → W → Prop)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i) (a b : C → ℝ) :
    Z₂ (crossG R) H (lr V W) a b =
      ∑ x : V → C, (∏ i, a (x i)) * ∏ j, star (fun i => R i j) H b x := by
  let F (p : (V → C) × (W → C)) : ℝ :=
    (∏ i, a (p.1 i)) * ∏ j, if ∀ i, R i j → H (p.1 i) (p.2 j) then b (p.2 j) else 0
  trans ∑ p, F p
  · unfold Z₂
    apply Z_reindex _ _ _ (Equiv.sumArrowEquivProdArrow V W C)
    intro f
    have he : IsHom (crossG R) H f ↔ ∀ j i, R i j → H (f (.inl i)) (f (.inr j)) := by
      constructor
      · exact fun h j i => h (.inl i) (.inr j)
      · intro h u v huv
        cases u with
        | inl i =>
          cases v with
          | inl k => exact False.elim huv
          | inr j => exact h j i huv
        | inr j =>
          cases v with
          | inl i => exact hsym _ _ (h j i huv)
          | inr k => exact False.elim huv
    rw [Fintype.prod_sum_type]
    let P (j : W) := ∀ i, R i j → H (f (.inl i)) (f (.inr j))
    by_cases hh : IsHom (crossG R) H f
    · rw [ite_eq_left hh]
      change _ = (∏ i, a (f (.inl i))) *
        ∏ j, if ∀ i, R i j → H (f (.inl i)) (f (.inr j)) then b (f (.inr j)) else 0
      have h' := he.mp hh
      congr 1
      apply prod_congr rfl
      intro j _
      rw [ite_eq_left (h' j)]
      rfl
    · rw [ite_eq_right hh]
      have h' : ¬ ∀ j, P j := mt he.mpr hh
      push Not at h'
      obtain ⟨j,hj⟩ := h'
      unfold F
      symm
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ j)
      split
      · exact False.elim (hj (by assumption))
      · rfl
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    unfold star
    rw [Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro y _
    unfold F
    congr 1
    apply prod_congr rfl
    intro j _
    dsimp
    split_ifs <;> rfl

theorem expect_fst [Fintype V] [Fintype W] [Nonempty W] (f : V → ℝ) :
    (𝔼 p : V × W, f p.1) = 𝔼 v, f v := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.card_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  rw [mul_comm (Fintype.card V : ℝ), mul_div_mul_left _ _ (by positivity)]

theorem expect_restrict [Fintype V] [Fintype C] [Nonempty C]
    (S : V → Prop) (g : ({i // S i} → C) → ℝ) :
    (𝔼 x : V → C, g (fun i => x i.val)) = 𝔼 y, g y := by
  exact (Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd S (fun _ => C)) _
    (fun p => g p.1) (fun _ => rfl)).trans (expect_fst g)

noncomputable def marginal [Fintype V] [Fintype C] (d : ℕ) (S : V → Prop)
    (H : C → C → Prop) (a b : C → ℝ) (x : V → C) :=
  (∏ i ∈ univ.filter S, a (x i)) * (star S H b x) ^ d

theorem marginal_eq [Fintype V] [Fintype C] (d : ℕ) (S : V → Prop)
    (H : C → C → Prop) (a b : C → ℝ) (x : V → C) :
    marginal d S H a b x =
      marginal d (fun _ : {i // S i} => True) H a b (fun i => x i.val) := by
  unfold marginal
  rw [prod_subtype (univ.filter S) (p := S) (by simp)]
  simp only [filter_true]
  congr 2
  apply sum_congr rfl
  intro j _
  simp [Subtype.forall]

theorem marginal_congr [Fintype V] [Fintype W] [Fintype C] (d : ℕ)
    (H : C → C → Prop) (a b : C → ℝ) (e : V ≃ W) (x : W → C) :
    marginal d (fun _ : V => True) H a b (fun i => x (e i)) =
      marginal d (fun _ : W => True) H a b x := by
  simp only [marginal, filter_true]
  congr 1
  · exact Fintype.prod_equiv e _ _ fun _ => rfl
  · congr 1
    unfold star
    apply sum_congr rfl
    intro j _
    have h : (∀ i, H (x (e i)) j) ↔ ∀ k, H (x k) j := (e.surjective.forall (p := fun k => H (x k) j)).symm
    simp [h]

theorem full_sum [Fintype C] (d : ℕ) (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    (a b : C → ℝ) :
    (∑ x : Fin d → C, marginal d (fun _ => True) H a b x) =
      Z₂ (completeB d) H (lr _ _) a b := by
  rw [completeB, cross_Z _ _ hsym]
  simp only [marginal, filter_true,prod_const,card_univ,Fintype.card_fin]
  congr 2
  exact Subsingleton.elim _ _

theorem marginal_mean [Fintype V] [Fintype C] [Nonempty C] (d : ℕ) (S : V → Prop)
    (hS : (univ.filter S).card = d) (H : C → C → Prop)
    (hsym : ∀ i j, H i j → H j i) (a b : C → ℝ) :
    (𝔼 x, marginal d S H a b x) =
      Z₂ (completeB d) H (lr _ _) a b / (Fintype.card C : ℝ) ^ d := by
  simp_rw [marginal_eq d S]
  rw [expect_restrict S]
  let e := Fintype.equivFinOfCardEq ((Fintype.card_subtype S).trans hS)
  trans 𝔼 x : Fin d → C, marginal d (fun _ => True) H a b x
  · symm
    exact Fintype.expect_equiv (Equiv.arrowCongr e.symm (Equiv.refl C)) _ _
      (fun x => (marginal_congr d H a b e x).symm)
  · rw [Fintype.expect_eq_sum_div_card,full_sum _ _ hsym,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow]

theorem cross_degs [Fintype V] [Fintype W] (R : V → W → Prop) :
    (∀ i, deg (crossG R) (.inl i) = (univ.filter (R i)).card) ∧
    (∀ j, deg (crossG R) (.inr j) = (univ.filter (fun i => R i j)).card) := by
  constructor
  · intro i
    simp [deg, Fintype.sum_sum_type,crossG]
    exact sum_boole _ _
  · intro j
    simp [deg, Fintype.sum_sum_type,crossG]
    exact sum_boole _ _

theorem reg_both [Fintype V] [Fintype W] {R : V → W → Prop} {d : ℕ}
    (h : Reg (crossG R) d) :
    (∀ i, (univ.filter (R i)).card = d) ∧
    (∀ j, (univ.filter (fun i => R i j)).card = d) := by
  exact ⟨fun i => ((cross_degs R).1 i).symm.trans (h _),
    fun j => ((cross_degs R).2 j).symm.trans (h _)⟩

theorem equal_sides [Fintype V] [Fintype W] {R : V → W → Prop} {d : ℕ} (hd : 0 < d)
    (h : Reg (crossG R) d) : Fintype.card V = Fintype.card W := by
  have h₁ (i : V) : (∑ j, if R i j then 1 else 0 : ℕ) = d :=
    (sum_boole _ _).trans ((reg_both h).1 i)
  have h₂ (j : W) : (∑ i, if R i j then 1 else 0 : ℕ) = d :=
    (sum_boole _ _).trans ((reg_both h).2 j)
  apply Nat.eq_of_mul_eq_mul_right hd
  have he := sum_comm (s := univ) (t := univ) (f := fun (i : V) (j : W) =>
    if R i j then (1:ℕ) else 0)
  simpa only [h₁,h₂,sum_const,smul_eq_mul,card_univ] using he

theorem marginal_product [Fintype V] [Fintype W] [Fintype C] {d : ℕ} (hd : 0 < d)
    {R : V → W → Prop} (hR : Reg (crossG R) d) (H : C → C → Prop)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : V → C) :
    (∏ j, marginal d (fun i => R i j) H a b x ^ (d : ℝ)⁻¹) =
      (∏ i, a (x i)) * ∏ j, star (fun i => R i j) H b x := by
  have hn (j : W) : 0 ≤ marginal d (fun i => R i j) H a b x :=
    mul_nonneg (prod_nonneg fun i _ => ha _) (pow_nonneg (star_nonneg _ _ hb _) _)
  rw [Real.finsetProd_rpow _ _ (fun j _ => hn j), ← Real.pow_rpow_inv_natCast
    (mul_nonneg (prod_nonneg fun i _ => ha (x i))
      (prod_nonneg fun j _ => star_nonneg (fun i => R i j) H hb x)) hd.ne']
  unfold marginal
  rw [prod_mul_distrib, mul_pow, prod_pow]
  congr 2
  simp_rw [prod_filter]
  rw [prod_comm,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter,prod_const,(reg_both hR).1 i]

theorem cross_bound [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    {d : ℕ} (hd : 0 < d) {R : V → W → Prop} (hR : Reg (crossG R) d)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Z₂ (crossG R) H (lr _ _) a b ≤
      Z₂ (completeB d) H (lr _ _) a b ^ ((Fintype.card W : ℝ) / d) := by
  let m (j : W) (x : V → C) := marginal d (fun i => R i j) H a b x
  have mp : ∀ j x, 0 ≤ m j x := fun j x =>
    mul_nonneg (prod_nonneg fun i _ => ha _) (pow_nonneg (star_nonneg _ _ hb _) _)
  have ml : ∀ j x y, (∀ i ∈ (univ : Finset V), R i j → x i = y i) → m j x = m j y := by
    intro j x y h
    unfold m marginal
    congr 1
    · apply prod_congr rfl
      intro i hi
      rw [h i (mem_univ _) (mem_filter.mp hi).2]
    · congr 1
      unfold star
      apply sum_congr rfl
      intro c _
      have he : (∀ i, R i j → H (x i) c) ↔ ∀ i, R i j → H (y i) c := by
        apply forall_congr'
        intro i
        exact imp_congr_ctx Iff.rfl fun hij => by rw [h i (mem_univ _) hij]
      simp only [he]
      split_ifs <;> rfl
  have key := finner R d hd (reg_both hR).1 univ m mp ml
  have mpj (x : V → C) := marginal_product hd hR H ha hb x
  have mm (j : W) := marginal_mean d (fun i => R i j) ((reg_both hR).2 j) H hsym a b
  unfold m at key
  simp_rw [mpj,mm] at key
  rw [Fintype.expect_eq_sum_div_card,← cross_Z _ _ hsym,Fintype.card_fun,
    Nat.cast_pow,equal_sides hd hR,prod_const,card_univ] at key
  have pos : 0 < (Fintype.card C : ℝ) := by positivity
  have hn := Z₂_nonneg (completeB d) H (lr _ _) ha hb
  rw [Real.div_rpow hn (by positivity), Real.pow_rpow_inv_natCast pos.le hd.ne',
    div_pow,div_le_div_iff_of_pos_right (by positivity)] at key
  rw [div_eq_mul_inv,mul_comm (Fintype.card W : ℝ), Real.rpow_mul_natCast hn]
  exact key

theorem congr_reg [Fintype V] [Fintype W] (G : SimpleGraph V) (G' : SimpleGraph W)
    (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    {d : ℕ} (h : Reg G' d) : Reg G d := by
  intro i
  rw [← h (e i)]
  unfold deg
  apply Fintype.sum_equiv e
  intro j
  simp only [he]

theorem bip_iso (G : SimpleGraph V) (c : V → Bool) (hc : Bip G c) :
    ∃ (R : {i // c i = false} → {i // ¬ c i = false} → Prop)
      (e : {i // c i = false} ⊕ {i // ¬ c i = false} ≃ V),
      (∀ u v, (crossG R).Adj u v ↔ G.Adj (e u) (e v)) ∧
      (∀ u, lr _ _ u = c (e u)) := by
  refine ⟨fun i j => G.Adj i.val j.val, Equiv.sumCompl (fun i => c i = false), ?_, ?_⟩
  · intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        refine iff_of_false id (fun hij => hc _ _ hij ?_)
        exact i.property.trans j.property.symm
      | inr j => rfl
    | inr i =>
      cases v with
      | inl j => exact G.adj_comm j.val i.val
      | inr j =>
        refine iff_of_false id (fun hij => hc _ _ hij ?_)
        exact (Bool.eq_true_of_not_eq_false i.property).trans
          (Bool.eq_true_of_not_eq_false j.property).symm
  · intro u
    cases u with
    | inl i => exact i.property.symm
    | inr j => exact (Bool.eq_true_of_not_eq_false j.property).symm

theorem reg_halves [Fintype V] [Fintype W] {d : ℕ} (hd : 0 < d)
    {R : V → W → Prop} (hR : Reg (crossG R) d) :
    Fintype.card (V ⊕ W) = 2 * Fintype.card W := by
  rw [Fintype.card_sum,equal_sides hd hR,two_mul]

theorem Z_empty_domain [Fintype V] [IsEmpty V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ) : Z G H w = 1 := by
  simp [Z,IsHom]

theorem bip_hom [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool)
    (hc : Bip G c) {d : ℕ} (hd : 0 < d) (hr : Reg G d)
    (H : C → C → Prop) (hsym : ∀ i j, H i j → H j i)
    {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Z₂ G H c a b ≤ Z₂ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ) / (2*d)) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [Z₂,Z_empty_domain]
  | inr hv =>
    cases isEmpty_or_nonempty C with
    | inl h =>
      have h0 : Z₂ G H c a b = 0 := by simp [Z₂,Z]
      rw [h0]
      exact Real.rpow_nonneg (Z₂_nonneg _ _ _ ha hb) _
    | inr h =>
      obtain ⟨R,e,he,hl⟩ := bip_iso G c hc
      have hg := congr_reg _ _ e he hr
      have hz : Z₂ (crossG R) H (lr _ _) a b = Z₂ G H c a b :=
        Z_congr _ _ _ _ _ e he (by intro i; rw [hl])
      have hcard := (Fintype.card_congr e).symm.trans (reg_halves hd hg)
      rw [← hz,hcard,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num)]
      exact cross_bound hd hg H hsym ha hb

theorem mono_activity [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a : C → ℝ) : Z₂ G H c a a = Z G H (fun _ => a) := by
  simp [Z₂]

def hard (x y : Bool) : Prop := x = true → y = true → False

theorem hard_symm : ∀ x y, hard x y → hard y x := fun _ _ h hy hx => h hx hy

noncomputable def active (z : ℝ) (i : Bool) := z ^ i.toNat

theorem active_nn {z : ℝ} (hz : 0 ≤ z) (i : Bool) : 0 ≤ active z i := pow_nonneg hz _

noncomputable def sideSize [Fintype V] (c x : V → Bool) (s : Bool) :=
  ∑ v, if c v = s then (x v).toNat else 0

noncomputable def poly₂ [Fintype V] (G : SimpleGraph V) (c : V → Bool) (μ z : ℝ) :=
  ∑ x : V → Bool, if Stable G x then μ ^ sideSize c x false * z ^ sideSize c x true else 0

theorem hard_Z [Fintype V] (G : SimpleGraph V) (c : V → Bool) (μ z : ℝ) :
    Z₂ G hard c (active μ) (active z) = poly₂ G c μ z := by
  unfold Z₂ Z poly₂
  apply sum_congr rfl
  intro x _
  have he : IsHom G hard x ↔ Stable G x := Iff.rfl
  by_cases hx : Stable G x
  · rw [ite_eq_left (he.mpr hx),ite_eq_left hx]
    unfold sideSize
    rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    cases h : c v <;> simp [active,h]
  · rw [ite_eq_right (mt he.mp hx),ite_eq_right hx]

theorem bool_mass [Fintype V] (μ : ℝ) :
    (∑ x : V → Bool, ∏ i, active μ (x i)) = (1+μ)^Fintype.card V := by
  rw [← Fintype.prod_sum (fun (_ : V) j => active μ j)]
  simp [active,add_comm]

theorem star_bool (x : V → Bool) (z : ℝ) :
    star (fun _ => True) hard (active z) x = if x = (fun _ => false) then 1+z else 1 := by
  simp [star,hard,active,funext_iff]
  split <;> simp [add_comm]

theorem complete_eval (d : ℕ) (μ z : ℝ) :
    poly₂ (completeB d) (lr _ _) μ z = (1+μ)^d + (1+z)^d - 1 := by
  rw [← hard_Z, completeB, cross_Z _ _ hard_symm]
  let _ : DecidableEq (Fin d) := fun i j => Classical.propDecidable (i = j)
  let empty : Fin d → Bool := fun _ => false
  let w (x : Fin d → Bool) := ∏ i, active μ (x i)
  trans ∑ x : Fin d → Bool, (w x + if x = empty then (1+z)^d - 1 else 0)
  · apply sum_congr rfl
    intro x _
    rw [prod_const, card_univ, Fintype.card_fin,star_bool]
    by_cases hx : x = empty
    · subst x
      simp [w,empty,active]
    · simp [hx,empty,w] at *
  · rw [sum_add_distrib]
    have h : (∑ x, w x) = (1+μ)^d := by
      simpa only [Fintype.card_fin] using bool_mass (V := Fin d) μ
    rw [h]
    simp [sub_eq_add_neg,add_assoc]

-- [REPAIR] Zhao L293 cites [GT] without a second displayed bound.
-- Fix the cited conventions as in Galvin–Tetali, arXiv 1206.3160v1,
-- p. 4, equation (1) and Proposition 1.8. False names E, true names O.
-- The λ vector acts on E, the μ vector on O, including in K_{d,d}.
noncomputable def partVertices [Fintype V] (c : V → Bool) (s : Bool) : Finset V :=
  univ.filter (fun i => c i = s)

noncomputable def gtWeight [Fintype V] (c : V → Bool) (a b : C → ℝ) (f : V → C) : ℝ :=
  (∏ i ∈ partVertices c false, a (f i)) * (∏ i ∈ partVertices c true, b (f i))

noncomputable def gtZ [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) : ℝ :=
  ∑ f ∈ univ.filter (IsHom G H), gtWeight c a b f

lemma splitClasses [Fintype V] (c : V → Bool) (f g : V → ℝ) :
    (∏ i ∈ partVertices c false, f i) * (∏ i ∈ partVertices c true, g i) =
      ∏ i, if c i then g i else f i := by
  rw [partVertices,partVertices,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : c i <;> simp

lemma gtZ_eq [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) :
    gtZ G H c a b = Z₂ G H c a b := by
  rw [gtZ,sum_filter,Z₂,Z]
  refine sum_congr rfl fun f _ => ?_
  rw [gtWeight,splitClasses]
  split
  · refine prod_congr rfl fun i _ => ?_
    cases h : c i <;> simp
  rfl

lemma gtZ_reverse [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) :
    gtZ G H (fun i => !(c i)) b a = gtZ G H c a b := by
  rw [gtZ_eq,gtZ_eq,Z₂,Z₂]
  refine congrArg (Z G H) ?_
  funext i
  cases h : c i <;> simp

lemma gtZ_complete_reverse [Fintype C] (H : C → C → Prop) (a b : C → ℝ) (d : ℕ) :
    gtZ (completeB d) H (lr _ _) a b = gtZ (completeB d) H (lr _ _) b a := by
  rw [gtZ_eq,gtZ_eq,Z₂,Z₂]
  apply Z_congr _ _ _ _ _ (Equiv.sumComm _ _)
  · intro i j
    cases i <;> cases j <;> rfl
  intro i
  cases i <;> rfl

lemma gtZ_zero [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) (hr : Reg G 0) :
    gtZ G H c a b = (∑ i, a i)^(partVertices c false).card *
      (∑ i, b i)^(partVertices c true).card := by
  have hall (f : V → C) : IsHom G H f := by
    intro i j hij
    have hi := hr i
    rw [deg,sum_boole] at hi
    have hpos := card_pos.mpr (show (univ.filter (G.Adj i)).Nonempty from
      ⟨j,mem_filter.mpr ⟨mem_univ j,hij⟩⟩)
    exact False.elim (hpos.ne' hi)
  rw [gtZ_eq,Z₂,Z]
  simp only [ite_eq_left (hall _)]
  rw [← Fintype.prod_sum (fun (i : V) (x : C) => (if c i then b else a) x),
    ← prod_const,← prod_const,splitClasses]
  refine prod_congr rfl fun i _ => ?_
  cases h : c i <;> simp

lemma power_iff_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    x^(2*d) ≤ y^N ↔ x ≤ y^((N:ℝ)/(2*d)) := by
  have hne : ((2:ℕ)*d) ≠ 0 := by positivity
  have hid : (y^((N:ℝ)/(2*d)))^(2*d) = y^N := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy, Nat.cast_mul,Nat.cast_ofNat,
      div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hy _) hne,hid]

lemma gtZ_nonnegative [Fintype V] [Fintype C] (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ gtZ G H c a b := by
  rw [gtZ_eq]
  exact Z₂_nonneg _ _ _ ha hb

lemma gtZ_bound [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool)
    (hc : Bip G c) {d : ℕ} (hd : 0 < d) (hr : Reg G d) (H : C → C → Prop)
    (hs : ∀ i j, H i j → H j i) {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    gtZ G H c a b ≤ gtZ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ)/(2*d)) := by
  rw [gtZ_eq,gtZ_eq]
  exact bip_hom G c hc hd hr H hs ha hb

-- This is the positive-activity form of [GT], Proposition 1.8.
theorem gtZ_positive_activities [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool)
    (hc : Bip G c) {d : ℕ} (hd : 0 < d) (hr : Reg G d) (H : C → C → Prop)
    (hs : ∀ i j, H i j → H j i) {a b : C → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    gtZ G H c a b ≤ gtZ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ)/(2*d)) :=
  gtZ_bound G c hc hd hr H hs (fun i => (ha i).le) (fun i => (hb i).le)

lemma gtZ_power [Fintype V] [Fintype C] (G : SimpleGraph V) (c : V → Bool)
    (hc : Bip G c) {d : ℕ} (hr : Reg G d) (H : C → C → Prop)
    (hs : ∀ i j, H i j → H j i) {a b : C → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    gtZ G H c a b^(2*d) ≤ gtZ (completeB d) H (lr _ _) a b ^ Fintype.card V := by
  by_cases hd : d = 0
  · subst d
    simp [gtZ_eq,Z₂,Z_empty_domain]
  have hpos := Nat.pos_of_ne_zero hd
  apply (power_iff_bound (gtZ_nonnegative _ _ _ ha hb)
    (gtZ_nonnegative _ _ _ ha hb) _ hpos).mpr
  exact gtZ_bound G c hc hpos hr H hs ha hb

noncomputable def selected [Fintype V] (c x : V → Bool) (s : Bool) :=
  (partVertices c s).filter fun i => x i = true

lemma selected_card [Fintype V] (c x : V → Bool) (s : Bool) :
    (selected c x s).card = sideSize c x s := by
  rw [selected,partVertices,filter_filter,sideSize]
  trans ∑ i, if c i = s ∧ x i = true then (1:ℕ) else 0
  · exact (sum_boole _ _).symm
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp

-- Write the μ factor first, exactly as in (7), while the vector arguments
-- in gtZ are in the order E then O used by [GT].
noncomputable def independentGF [Fintype V] (G : SimpleGraph V) (c : V → Bool) (z μ : ℝ) :=
  ∑ x ∈ univ.filter (Stable G),
    μ^(selected c x true).card * z^(selected c x false).card

lemma hard_specialization [Fintype V] (G : SimpleGraph V) (c : V → Bool) (z μ : ℝ) :
    gtZ G hard c (active z) (active μ) = independentGF G c z μ := by
  rw [gtZ_eq,hard_Z,poly₂,independentGF,sum_filter]
  exact sum_congr rfl fun x _ => by rw [selected_card,selected_card,mul_comm]

-- [REPAIR] The regular degree is allowed to vanish in the integer-power
-- identity and in the separate edgeless formula. Only the N/(2d) form uses
-- positive d. Nonnegative vectors extend the cited strictly positive ones.
-- [REPAIR] Zhao L293 credits [GT] without giving the general formula.
-- We spell out Galvin and Tetali, Proposition 1.8 (p. 4): finite symmetric
-- targets may have loops, and the two parts receive vectors a and b.
-- In addition to that inequality we prove these consistency statements:
-- flipping the two source parts and swapping a,b preserves the partition
-- function, the K_{d,d} value is symmetric in a and b, and setting b=a
-- gives the single-vector specialization. We prove equivalence with the
-- integer-power form for positive d and the exact edgeless value for d=0.
-- Finally we identify the independent-set specialization on both graphs,
-- compute its K_{d,d} polynomial and recover (7) with nonnegative activities.
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Bool),
    Bip G c → ∀ d : ℕ, Reg G d →
    (∀ (C : Type) [Fintype C] (H : C → C → Prop), (∀ i j, H i j → H j i) →
      ∀ a b : C → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      let X := gtZ G H c a b
      let Y := gtZ (completeB d) H (lr _ _) a b
      gtZ G H (fun i => !(c i)) b a = X ∧
      gtZ (completeB d) H (lr _ _) b a = Y ∧
      gtZ G H c a a = Z G H (fun _ => a) ∧
      X^(2*d) ≤ Y^Fintype.card V ∧
      (d = 0 → X = (∑ i, a i)^(partVertices c false).card *
        (∑ i, b i)^(partVertices c true).card) ∧
      (0 < d →
        (X^(2*d) ≤ Y^Fintype.card V ↔ X ≤ Y^((Fintype.card V : ℝ)/(2*d))) ∧
        X ≤ Y^((Fintype.card V : ℝ)/(2*d)))) ∧
    (0 < d → ∀ z μ : ℝ, 0 ≤ z → 0 ≤ μ →
      gtZ G hard c (active z) (active μ) = independentGF G c z μ ∧
      gtZ (completeB d) hard (lr _ _) (active z) (active μ) = (1+μ)^d+(1+z)^d-1 ∧
      independentGF G c z μ ≤ ((1+μ)^d+(1+z)^d-1)^((Fintype.card V : ℝ)/(2*d)))

theorem prove_claim_1 : claim_1 := by
  intro V _ G c hc d hr
  constructor
  · intro C _ H hs a b ha hb X Y
    have hp := gtZ_power G c hc hr H hs ha hb
    refine ⟨gtZ_reverse G H c a b,(gtZ_complete_reverse H a b d).symm,
      by rw [gtZ_eq,mono_activity],hp,fun he => gtZ_zero G H c a b (he ▸ hr),?_⟩
    intro hd
    have hx : 0 ≤ X := gtZ_nonnegative _ _ _ ha hb
    have hy : 0 ≤ Y := gtZ_nonnegative _ _ _ ha hb
    have hi := power_iff_bound hx hy (Fintype.card V) hd
    exact ⟨hi,hi.mp hp⟩
  intro hd z μ hz hμ
  have h1 := hard_specialization G c z μ
  have h2 : gtZ (completeB d) hard (lr _ _) (active z) (active μ) = (1+μ)^d+(1+z)^d-1 := by
    rw [gtZ_eq,hard_Z,complete_eval,add_comm ((1+z)^d)]
  refine ⟨h1,h2,?_⟩
  rw [← h1,← h2]
  exact gtZ_bound G c hc hd hr hard hard_symm (active_nn hz) (active_nn hμ)

end Audit.A10776
