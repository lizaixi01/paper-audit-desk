import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9839

open Finset
open scoped Classical BigOperators

variable {V W C : Type}

def Apart (G : SimpleGraph V) (A B : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → A u = true → B v = true → False

def Stable (G : SimpleGraph V) (A : V → Bool) : Prop := Apart G A A

def wtN [Fintype V] (x : V → Bool) : ℕ := ∑ v, (x v).toNat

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

noncomputable def poly [Fintype V] (G : SimpleGraph V) (z : ℝ) : ℝ :=
  ∑ a : V → Bool, if Stable G a then z ^ wtN a else 0

noncomputable def nIS [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter (Stable G)).card

theorem at_one [Fintype V] (G : SimpleGraph V) : poly G 1 = nIS G := by
  simp [poly,nIS]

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

theorem poly_diag [Fintype V] (G : SimpleGraph V) (c : V → Bool) (z : ℝ) :
    poly₂ G c z z = poly G z := by
  unfold poly₂ poly
  apply sum_congr rfl
  intro x _
  have hs : sideSize c x false + sideSize c x true = wtN x := by
    unfold sideSize wtN
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases c i <;> simp
  rw [← pow_add,hs]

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

theorem complete_poly (d : ℕ) (z : ℝ) :
    poly (completeB d) z = 2 * (1+z)^d - 1 := by
  rw [← poly_diag _ (lr _ _),complete_eval,two_mul]

theorem complete_count (d : ℕ) : (nIS (completeB d) : ℝ) = 2^(d+1) - 1 := by
  rw [← at_one,complete_poly,one_add_one_eq_two,pow_succ,mul_comm]

def bipWeighted : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Bool), Bip G c →
    ∀ d, 0 < d → Reg G d → ∀ μ z : ℝ, 0 ≤ μ → 0 ≤ z →
    poly₂ G c μ z ≤ ((1+μ)^d + (1+z)^d - 1) ^ ((Fintype.card V : ℝ) / (2*d))

theorem prove_bipWeighted : bipWeighted := by
  intro V fv G c hc d hd hr μ z hμ hz
  simpa only [hard_Z,complete_eval] using
    bip_hom G c hc hd hr hard hard_symm (active_nn hμ) (active_nn hz)

def positiveRegular : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, 0 < d → Reg G d → ∀ z : ℝ, 0 ≤ z →
    poly G z ≤ (2*(1+z)^d - 1)^((Fintype.card V : ℝ) / (2*d))

theorem prove_positiveRegular : positiveRegular := by
  rintro V fv G ⟨c,hc⟩ d hd hr z hz
  simpa only [poly_diag,two_mul] using prove_bipWeighted V G c hc d hd hr z z hz hz

def copies (t : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin t × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def copySide (t : ℕ) (c : V → Bool) (i : Fin t × V) := c i.2

theorem hom_copies (t : ℕ) (G : SimpleGraph V) (H : C → C → Prop)
    (f : Fin t × V → C) :
    IsHom (copies t G) H f ↔ ∀ i, IsHom G H (fun v => f (i,v)) := by
  constructor
  · exact fun h i u v huv => h (i,u) (i,v) ⟨rfl,huv⟩
  · rintro h ⟨i,u⟩ ⟨j,v⟩ ⟨he,hg⟩
    change i = j at he
    subst j
    exact h i _ _ hg

theorem Z_copies [Fintype V] [Fintype C] (t : ℕ) (G : SimpleGraph V)
    (H : C → C → Prop) (w : V → C → ℝ) :
    Z (copies t G) H (fun v => w v.2) = (Z G H w) ^ t := by
  let W (f : V → C) := if IsHom G H f then ∏ i, w i (f i) else 0
  trans ∑ x : Fin t → V → C, ∏ i, W (x i)
  · apply Z_reindex _ _ _ (Equiv.curry _ _ _)
    intro f
    rw [hom_copies,Fintype.prod_prod_type]
    by_cases h : ∀ i, IsHom G H (fun v => f (i,v))
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro i _
      unfold W
      exact (ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by unfold W; exact ite_eq_right hi)).symm
  · rw [← Fintype.prod_sum (fun (_ : Fin t) f => W f),prod_const,card_univ,Fintype.card_fin]
    rfl

theorem hard_poly [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    Z G hard (fun _ => active z) = poly G z := by
  rw [← mono_activity _ _ (fun _ => false),hard_Z,poly_diag]

def copyPower : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ) (z : ℝ),
    poly (copies t G) z = poly G z ^ t

theorem prove_copyPower : copyPower := by
  intro V fv G t z
  simpa only [hard_poly] using Z_copies t G hard (fun _ => active z)

theorem reg_copies [Fintype V] {G : SimpleGraph V} (t : ℕ) {d : ℕ} (h : Reg G d) :
    Reg (copies t G) d := by
  rintro ⟨i,u⟩
  rw [← h u]
  unfold deg
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · apply sum_congr rfl
    intro v _
    simp [copies]
  · intro j _ hji
    exact sum_eq_zero fun v _ => ite_eq_right (fun e => hji e.1.symm)
  · simp

theorem bip_copies {G : SimpleGraph V} (t : ℕ) {c : V → Bool} (h : Bip G c) :
    Bip (copies t G) (copySide t c) := fun _ _ e => h _ _ e.2

theorem reg_complete (d : ℕ) : Reg (completeB d) d := by
  intro u
  cases u with
  | inl i => rw [completeB, (cross_degs _).1]; simp
  | inr j => rw [completeB, (cross_degs _).2]; simp

def positiveEquality : Prop :=
  ∀ (d t : ℕ), 0 < d →
    Reg (copies t (completeB d)) d ∧
    Bip (copies t (completeB d)) (copySide t (lr _ _)) ∧
    Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2*d*t ∧
    (∀ z : ℝ, 0 ≤ z → poly (copies t (completeB d)) z =
      (2*(1+z)^d-1) ^ (((2:ℝ)*d*t) / (2*d))) ∧
    (nIS (copies t (completeB d)) : ℝ) =
      ((2:ℝ)^(d+1)-1) ^ (((2:ℝ)*d*t) / (2*d))

theorem prove_positiveEquality : positiveEquality := by
  intro d t hd
  refine ⟨reg_copies t (reg_complete _),bip_copies t (cross_bip _), ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  · intro z hz
    rw [prove_copyPower,complete_poly,mul_div_cancel_left₀ _ (by positivity),Real.rpow_natCast]
  · rw [← at_one,prove_copyPower,at_one,complete_count,
       mul_div_cancel_left₀ _ (by positivity),Real.rpow_natCast]

theorem zeroRegValue [Fintype V] (G : SimpleGraph V) (h : Reg G 0) (z : ℝ) :
    poly G z = (1+z)^Fintype.card V := by
  have noEdge (i j : V) : ¬ G.Adj i j := by
    intro e
    have hle : (if G.Adj i j then 1 else 0 : ℕ) ≤ deg G i :=
      single_le_sum (f := fun v => if G.Adj i v then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [ite_eq_left e,h i] at hle
    omega
  have hall (x : V → Bool) : Stable G x :=
    fun i j hadj _ _ => noEdge i j hadj
  rw [poly, ← bool_mass (V := V) z]
  refine sum_congr rfl fun x _ => ?_
  rw [ite_eq_left (hall x),wtN,← prod_pow_eq_pow_sum]
  rfl

-- [REPAIR] Equation (3) has a denominator 2d. For positive d retain
-- that exact expression, including the activity zero. Keep every d in
-- the statement and evaluate the edgeless case directly instead of
-- assigning a mathematical meaning to N/0.
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ c, Bip G c) →
    ∀ d, Reg G d → ∀ z : ℝ, 0 ≤ z →
      (d = 0 → poly G z = (1+z)^Fintype.card V) ∧
      (0 < d → poly G z ≤ (2*(1+z)^d - 1)^((Fintype.card V : ℝ) / (2*d)))

theorem prove_claim_1 : claim_1 := by
  intro V fv G hb d hr z hz
  exact ⟨fun he => zeroRegValue G (he ▸ hr) z,
    fun hd => prove_positiveRegular V G hb d hd hr z hz⟩

-- [REPAIR] Sharpness for disjoint unions. Include the degree, bipartition,
-- vertex count, divisibility, the powers of both complete graph quantities,
-- and the two closed forms. The integer t is the number of components.
-- If d=0 this construction only realizes N=0 and both powers still equal 1.
-- Only the ratios with denominator 2d need d>0.
def equalityForms (d t : ℕ) : Prop :=
  Reg (copies t (completeB d)) d ∧
  Bip (copies t (completeB d)) (copySide t (lr _ _)) ∧
  Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2*d*t ∧
  (2*d ∣ Fintype.card (Fin t × (Fin d ⊕ Fin d))) ∧
  (∀ z : ℝ, 0 ≤ z →
    poly (copies t (completeB d)) z = poly (completeB d) z ^ t ∧
    poly (copies t (completeB d)) z = (2*(1+z)^d-1)^t ∧
    (0 < d → poly (copies t (completeB d)) z =
      (2*(1+z)^d-1)^(((2:ℝ)*d*t)/(2*d)))) ∧
  (nIS (copies t (completeB d)) : ℝ) = (nIS (completeB d) : ℝ)^t ∧
  (nIS (copies t (completeB d)) : ℝ) = ((2:ℝ)^(d+1)-1)^t ∧
  (0 < d → (nIS (copies t (completeB d)) : ℝ) =
    ((2:ℝ)^(d+1)-1)^(((2:ℝ)*d*t)/(2*d)))

theorem sharpComponents (d t : ℕ) : equalityForms d t := by
  have hc : Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2*d*t := by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  have hn : (nIS (copies t (completeB d)) : ℝ) = (nIS (completeB d) : ℝ)^t := by
    rw [← at_one, prove_copyPower, at_one]
  refine ⟨reg_copies t (reg_complete _),bip_copies t (cross_bip _),hc,⟨t,hc⟩,?_,
    hn, by rw [hn,complete_count], fun hd => (prove_positiveEquality d t hd).2.2.2.2⟩
  intro z hz
  refine ⟨prove_copyPower _ _ _ _, ?_, fun hd => (prove_positiveEquality d t hd).2.2.2.1 z hz⟩
  rw [prove_copyPower,complete_poly]

-- [REPAIR] Give the witness in both the component and vertex parametrizations.
def claim_2 : Prop :=
  (∀ d t : ℕ, equalityForms d t) ∧
  ∀ N d : ℕ, 2*d ∣ N → ∃ t : ℕ, N = 2*d*t ∧ equalityForms d t

theorem prove_claim_2 : claim_2 := by
  refine ⟨sharpComponents, ?_⟩
  rintro N d ⟨t,ht⟩
  exact ⟨t,ht,sharpComponents d t⟩

end Audit.A9839
