import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.CosetCover
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6050

/- Graph BSG proof adapted from Adam McKenna under Apache 2.0. Copyright (c) 2026 Adam McKenna. Full license and source in the companion JSON. -/

open scoped BigOperators

abbrev HelfGroup (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

def helfTransition {G : Type} [Group G] [Fintype G]
    (weight f : G → ℝ) (x : G) : ℝ :=
  ∑ y, weight (y⁻¹ * x) * f y

def helfSpectralUpper {G : Type} [Group G] [Fintype G]
    (weight : G → ℝ) (upper : ℝ) : Prop :=
  ∀ (eigenvalue : ℝ) (f : G → ℝ), f ≠ 0 → (∑ x, f x) = 0 →
    (∀ x, helfTransition weight f x = eigenvalue * f x) → eigenvalue ≤ upper

def claim_39 : Prop :=
  ∃ C c : ℝ, 0 < C ∧
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (A : Set (HelfGroup p)), Subgroup.closure A = ⊤ →
      ∀ (weight : HelfGroup p → ℝ), (∀ g, 0 ≤ weight g) →
        (∑ g, weight g) = 1 → (∀ g, weight g⁻¹ = weight g) →
        (∀ g ∈ A, 0 < weight g) →
        ∀ η : ℝ, IsLeast (weight '' (A ∪ (fun g => g⁻¹) '' A)) η →
          helfSpectralUpper weight (1 - C / (η * Real.log (p : ℝ) ^ (2*c)))

noncomputable def helfLazyUniform {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (ε : ℝ) (g : G) : ℝ :=
  ε / (Fintype.card G : ℝ) + if g = 1 then 1-ε else 0

lemma helfLazyUniform_eigenvalue {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (ε : ℝ) (f : G → ℝ) (hf : (∑ x, f x) = 0) (x : G) :
    helfTransition (helfLazyUniform ε) f x = (1-ε)*f x := by
  simp only [helfTransition, helfLazyUniform, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hf, mul_zero, zero_add]
  have h (y : G) : y⁻¹*x = 1 ↔ y = x := by
    rw [inv_mul_eq_iff_eq_mul, mul_one]
    exact eq_comm
  simp [h, ite_mul]

lemma helfGroupTwo_has_nontrivial : ∃ u : HelfGroup 2, u ≠ 1 := by
  let U : HelfGroup 2 := ⟨!![1,1;0,1], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨U, ?_⟩
  intro h
  have hx := congrArg (fun g : HelfGroup 2 => g.val 0 1) h
  change (1 : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 at hx
  simp at hx

theorem refute_claim_39 : ¬ claim_39 := by
  classical
  rintro ⟨C,c,hC,hpaper⟩
  let G := HelfGroup 2
  obtain ⟨u,hu⟩ : ∃ u : G, u ≠ 1 := helfGroupTwo_has_nontrivial
  let q : ℝ := Fintype.card G
  let L := Real.log (2:ℝ) ^ (2*c)
  have hq : 0 < q := by
    change 0 < (Fintype.card G : ℝ)
    exact_mod_cast Fintype.card_pos (α := G)
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  let ε := min (1/2 : ℝ) (C*q/(2*L))
  have he : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hC hq) (by positivity))
  have he1 : ε ≤ 1/2 := min_le_left _ _
  have hrest : ε/q*L ≤ C/2 := by
    have hle : ε ≤ C*q/(2*L) := min_le_right _ _
    have hle' := (le_div_iff₀ (show 0 < 2*L by positivity)).mp hle
    have hh : ε*L ≤ (C/2)*q := by nlinarith only [hle']
    rw [show ε/q*L = ε*L/q by ring]
    exact (div_le_iff₀ hq).mpr hh
  let A : Set G := Set.univ
  let weight : G → ℝ := helfLazyUniform ε
  have hconst : 0 < ε/q := div_pos he hq
  have hweight (g : G) : ε/q ≤ weight g := by
    dsimp [weight, helfLazyUniform, q]
    split <;> linarith
  have hsymm (g : G) : weight g⁻¹ = weight g := by
    simp [weight, helfLazyUniform]
  have hsum : (∑ g, weight g) = 1 := by
    have hs : (∑ g : G, (if g = 1 then (1-ε : ℝ) else 0)) = 1-ε := by simp
    change (∑ g : G, (ε/q + if g = 1 then 1-ε else 0)) = 1
    rw [Finset.sum_add_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change q*(ε/q)+(1-ε) = 1
    field_simp
    <;> ring
  have hmin : IsLeast (weight '' (A ∪ (fun g => g⁻¹) '' A)) (ε/q) := by
    refine ⟨⟨u,Or.inl (Set.mem_univ u), ?_⟩, ?_⟩
    · simp [weight,helfLazyUniform,hu,q]
    · rintro _ ⟨g,_,rfl⟩
      exact hweight g
  have hbound := hpaper 2 (by decide) A (by simp [A]) weight
    (fun g => (hconst.trans_le (hweight g)).le) hsum hsymm
    (fun g _ => hconst.trans_le (hweight g)) (ε/q) hmin
  let f : G → ℝ := fun g => (if g = 1 then 1 else 0) - (if g = u then 1 else 0)
  have hfun : f ≠ 0 := by
    intro h
    have hh := congrFun h 1
    simp [f,Ne.symm hu] at hh
  have hf : (∑ x, f x) = 0 := by simp [f,Finset.sum_sub_distrib]
  have hresult := hbound (1-ε) f hfun hf (helfLazyUniform_eigenvalue ε f hf)
  change 1-ε ≤ 1-C/(ε/q*L) at hresult
  have hbig : 1 < C/(ε/q*L) := by
    apply (lt_div_iff₀ (mul_pos hconst hL)).mpr
    linarith
  linarith

def helfReduction (p : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* HelfGroup p :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

def helfWordDiameterBound {G : Type} [Group G] (A : Set G) (bound : ℝ) : Prop :=
  ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ A ∨ x⁻¹ ∈ A) ∧
    w.prod = g ∧ (w.length : ℝ) ≤ bound

def claim_45 : Prop :=
  ∀ A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ),
    IsFreeGroup (Subgroup.closure A) →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
      let Abar := helfReduction p '' A
      IsFreeGroup (Subgroup.closure Abar) →
      helfWordDiameterBound Abar (C * Real.log (p : ℝ))

lemma helfFreeSubsingleton {G : Type} [Group G] [Subsingleton G] : IsFreeGroup G := by
  let f : FreeGroup Empty →* G := 1
  have hf : Function.Bijective f := ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun g => ⟨1, Subsingleton.elim _ g⟩⟩
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective f hf)

lemma helfEmptyClosureFree {G : Type} [Group G] : IsFreeGroup (Subgroup.closure (∅ : Set G)) := by
  rw [Subgroup.closure_empty]
  exact helfFreeSubsingleton

theorem refute_claim_45 : ¬ claim_45 := by
  intro h
  obtain ⟨C,_,hbound⟩ := h ∅ helfEmptyClosureFree
  have himg : helfReduction 2 '' (∅ : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = ∅ :=
    Set.image_empty _
  have hfree : IsFreeGroup (Subgroup.closure (helfReduction 2 '' ∅)) := by
    rw [himg]
    exact helfEmptyClosureFree
  have hb := hbound 2 (by decide) hfree
  rw [himg] at hb
  have hb' : helfWordDiameterBound (∅ : Set (HelfGroup 2)) (C * Real.log 2) := by norm_num at hb ⊢; exact hb
  obtain ⟨u,hu⟩ := helfGroupTwo_has_nontrivial
  obtain ⟨w,hw,hprod,_⟩ := hb' u
  cases w with
  | nil => exact hu hprod.symm
  | cons x xs => simpa using hw x (List.mem_cons_self)

open scoped Pointwise

noncomputable def helfRuzsaDistance {G : Type} [Group G] [DecidableEq G]
    (A B : Finset G) : ℝ :=
  Real.log (((A / B).card : ℝ) / Real.sqrt ((A.card : ℝ) * B.card))

def claim_11 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A B C : Finset G),
    A.Nonempty → B.Nonempty → C.Nonempty →
    helfRuzsaDistance A C ≤ helfRuzsaDistance A B + helfRuzsaDistance B C

private lemma helfInvDiv {G : Type} [Group G] [DecidableEq G] (B C : Finset G) :
    (B / C)⁻¹ = C / B := by
  ext x
  rw [Finset.mem_inv']
  constructor
  · intro hx
    obtain ⟨b,hb,c,hc,he⟩ := Finset.mem_div.mp hx
    exact Finset.mem_div.mpr ⟨c,hc,b,hb, by
      simpa [div_eq_mul_inv, mul_inv_rev] using congrArg Inv.inv he⟩
  · intro hx
    obtain ⟨c,hc,b,hb,he⟩ := Finset.mem_div.mp hx
    exact Finset.mem_div.mpr ⟨b,hb,c,hc, by
      simpa [div_eq_mul_inv, mul_inv_rev] using congrArg Inv.inv he⟩

theorem prove_claim_11 : claim_11 := by
  intro G _ _ A B C ha hb hc
  have apos : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have bpos : 0 < (B.card : ℝ) := by exact_mod_cast hb.card_pos
  have cpos : 0 < (C.card : ℝ) := by exact_mod_cast hc.card_pos
  have abpos : 0 < ((A / B).card : ℝ) := by exact_mod_cast (ha.div hb).card_pos
  have bcpos : 0 < ((B / C).card : ℝ) := by exact_mod_cast (hb.div hc).card_pos
  have acpos : 0 < ((A / C).card : ℝ) := by exact_mod_cast (ha.div hc).card_pos
  have hcard : ((A / C).card : ℝ) * B.card ≤ ((A / B).card : ℝ) * (B / C).card := by
    rw [← Finset.card_inv (B / C), helfInvDiv]
    exact_mod_cast Finset.ruzsa_triangle_inequality_div_div_div A B C
  have hs : Real.sqrt ((A.card : ℝ) * B.card) * Real.sqrt ((B.card : ℝ) * C.card) =
      Real.sqrt ((A.card : ℝ) * C.card) * B.card := by
    rw [Real.sqrt_mul apos.le, Real.sqrt_mul bpos.le, Real.sqrt_mul apos.le]
    have sq := Real.mul_self_sqrt bpos.le
    calc
      _ = Real.sqrt A.card * Real.sqrt C.card * (Real.sqrt B.card * Real.sqrt B.card) := by ring
      _ = _ := by rw [sq]
  unfold helfRuzsaDistance
  rw [← Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)), div_mul_div_comm, hs]
  have hratio := (div_le_div_iff₀
    (show 0 < Real.sqrt ((A.card : ℝ) * C.card) by positivity)
    (show 0 < Real.sqrt ((A.card : ℝ) * C.card) * B.card by positivity)).2 (by
      calc
        ((A / C).card : ℝ) * (Real.sqrt ((A.card : ℝ) * C.card) * B.card) =
            (((A / C).card : ℝ) * B.card) * Real.sqrt ((A.card : ℝ) * C.card) := by ring
        _ ≤ (((A / B).card : ℝ) * (B / C).card) * Real.sqrt ((A.card : ℝ) * C.card) :=
          mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
  exact Real.log_le_log (by positivity) hratio

def claim_12 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
    helfRuzsaDistance A A ≤
      helfRuzsaDistance A A⁻¹ + helfRuzsaDistance A⁻¹ A ∧
    helfRuzsaDistance A A⁻¹ + helfRuzsaDistance A⁻¹ A = 2 * helfRuzsaDistance A A⁻¹

theorem prove_claim_12 : claim_12 := by
  intro G _ _ A ha
  refine ⟨prove_claim_11 G A A⁻¹ A ha ha.inv ha, ?_⟩
  have hsymm : helfRuzsaDistance A⁻¹ A = helfRuzsaDistance A A⁻¹ := by
    unfold helfRuzsaDistance
    rw [← Finset.card_inv (A⁻¹ / A), helfInvDiv, Finset.card_inv]
  rw [hsymm, two_mul]

def claim_13 : Prop :=
  ∀ (G : Type) [CommGroup G] [DecidableEq G] (A : Finset G), A.Nonempty →
    helfRuzsaDistance A A⁻¹ ≤ 3 * helfRuzsaDistance A A

theorem prove_claim_13 : claim_13 := by
  intro G _ _ A ha
  have apos : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have hsum : 0 < ((A * A).card : ℝ) := by exact_mod_cast (ha.mul ha).card_pos
  have hr : (A.card : ℝ) ≤ (A / A).card := by
    exact_mod_cast Finset.card_le_card_div_self (s := A)
  have hD : 1 ≤ ((A / A).card : ℝ) / A.card := (le_div_iff₀ apos).2 (by simpa using hr)
  have hs : ((A ^ (2 : ℕ)).card : ℝ) ≤ (((A / A).card : ℝ) / A.card)^2 * A.card := by
    have hcast := (NNRat.cast_strictMono (K := ℝ)).monotone
      (Finset.pluennecke_ruzsa_inequality_pow_div ha A 2)
    simpa using hcast
  have h₂ : ((A * A).card : ℝ) / A.card ≤ (((A / A).card : ℝ) / A.card)^2 := by
    apply (div_le_iff₀ apos).2
    simpa [pow_two] using hs
  have h₃ : (((A / A).card : ℝ) / A.card)^2 ≤ (((A / A).card : ℝ) / A.card)^3 :=
    pow_le_pow_right₀ hD (by decide)
  unfold helfRuzsaDistance
  simp only [Finset.card_inv, div_eq_mul_inv A A⁻¹, inv_inv, Real.sqrt_mul_self apos.le]
  calc
    _ ≤ Real.log ((((A / A).card : ℝ) / A.card)^3) :=
      Real.log_le_log (div_pos hsum apos) (h₂.trans h₃)
    _ = _ := by rw [Real.log_pow]; norm_num

def helfWords {G : Type} [Group G] [DecidableEq G] (A : Finset G) (n : ℕ) : Finset G :=
  (insert 1 (A ∪ A⁻¹)) ^ n

def claim_22 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A B : Finset G),
    B.Nonempty → ∃ F ⊆ A, (F.card : ℝ) ≤ (A * B).card / (B.card : ℝ) ∧
      A ⊆ F * helfWords B 2

theorem prove_claim_22 : claim_22 := by
  intro G _ _ A B hB
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hk : ((A * B).card : ℝ) ≤ ((A * B).card : ℝ) / B.card * B.card := by
    rw [div_mul_cancel₀ _ (ne_of_gt hb)]
  obtain ⟨F,hFA,hF,hCover⟩ := Finset.ruzsa_covering_mul hB hk
  refine ⟨F,hFA,hF,hCover.trans (Finset.mul_subset_mul Finset.Subset.rfl ?_)⟩
  intro x hx
  obtain ⟨b₁,hb₁,b₂,hb₂,rfl⟩ := Finset.mem_div.mp hx
  rw [helfWords, pow_two, div_eq_mul_inv]
  exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb₁))
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa))))

def claim_16 : Prop :=
  ∀ (n : ℕ), 2 < n → ∀ c ε : ℝ, 0 < c → 0 < ε →
    ∃ c' ε' : ℝ, 0 < c' ∧ 0 < ε' ∧
      ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
        c * (A.card : ℝ)^(1+ε) < (helfWords A n).card →
        c' * (A.card : ℝ)^(1+ε') < (A * A * A).card

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  obtain ⟨c',ε',_,hε',hw⟩ := h 3 (by decide) 1 1 (by norm_num) (by norm_num)
  have hzero : 1+ε' ≠ 0 := by linarith
  have hcard : (helfWords (∅ : Finset (Multiplicative ℤ)) 3).card = 1 := by
    change ((insert 1 ((∅ : Finset (Multiplicative ℤ)) ∪ ∅⁻¹)) ^ (3 : ℕ)).card = 1
    simp
  have hbad := hw (Multiplicative ℤ) ∅ (by simp [hcard])
  simp [Real.zero_rpow hzero] at hbad

open scoped BigOperators

def helfConvolution {G R : Type} [AddCommGroup G] [Fintype G] [Semiring R]
    (f g : G → R) (x : G) : R :=
  ∑ y, f y * g (x-y)

private lemma helfSumConvolution {G R : Type} [AddCommGroup G] [Fintype G] [CommSemiring R]
    (w f g : G → R) :
    (∑ x, w x * helfConvolution f g x) = ∑ a, ∑ b, w (a+b) * f a * g b := by
  simp only [helfConvolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ b, w (a+b) * (f a * g (a+b-a)) := by
      exact (Equiv.sum_comp (Equiv.addLeft a) (fun x => w x * (f a * g (x-a)))).symm
    _ = _ := by simp [mul_assoc]

def claim_9 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (f g : ZMod p → ℂ) (y : ZMod p),
      ZMod.dft (helfConvolution f g) y = ZMod.dft f y * ZMod.dft g y

theorem prove_claim_9 : claim_9 := by
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro f g y
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [helfSumConvolution, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [add_mul, neg_add, (ZMod.stdAddChar (N := p)).map_add_eq_mul]
  ring

def claim_10 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ A B : Finset (ZMod p),
      (∑ x, helfConvolution (fun y => if y ∈ A then 1 else (0 : ℕ))
          (fun y => if y ∈ B then 1 else 0) x) = A.card * B.card

theorem prove_claim_10 : claim_10 := by
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro A B
  have hm := helfSumConvolution (fun _ : ZMod p => (1 : ℕ))
    (fun y => if y ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0)
  simp only [one_mul, ← Finset.mul_sum] at hm
  rw [hm, ← Finset.sum_mul]
  simp

def claim_8 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ f : ZMod p → ℂ, (∑ y, ‖ZMod.dft f y‖^2) = (p : ℝ) * ∑ x, ‖f x‖^2

private lemma helfConjChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  calc
    _ = (↑((ZMod.toCircle x)⁻¹) : ℂ) := (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm
    _ = _ := by rw [ZMod.stdAddChar_apply, (ZMod.toCircle (N := n)).map_neg_eq_inv]

theorem prove_claim_8 : claim_8 := by
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro f
  have h (x : ZMod p) : (∑ y, ZMod.stdAddChar (x*y) * ZMod.dft f y) = (p : ℂ) * f x := by
    have hv := congrFun (ZMod.dft_dft f) (-x)
    simpa only [ZMod.dft_apply (ZMod.dft f), smul_eq_mul, mul_neg, neg_neg, mul_comm _ x] using hv
  have hmain : (∑ y, ZMod.dft f y * star (ZMod.dft f y)) = (p : ℂ) * ∑ x, f x * star (f x) := by
    calc
      _ = ∑ y, ∑ x, (ZMod.stdAddChar (x*y) * ZMod.dft f y) * star (f x) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [ZMod.dft_apply f y]
        have hexp : star (ZMod.dft f y) = ∑ x, ZMod.stdAddChar (x*y) * star (f x) := by
          simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul',
            helfConjChar, neg_neg]
        rw [← ZMod.dft_apply f y, hexp, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = ∑ x, ((p : ℂ) * f x) * star (f x) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, h]
      _ = _ := by simp only [mul_assoc, Finset.mul_sum]
  have hnorm (z : ℂ) : z * star z = (‖z‖^2 : ℝ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
  simp only [hnorm] at hmain
  exact_mod_cast hmain

def helfIndicator {α : Type} [DecidableEq α] (A : Finset α) (x : α) : ℂ :=
  if x ∈ A then 1 else 0

lemma helfIndicator_norm_sum {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) :
    (∑ x, ‖helfIndicator A x‖^2) = (A.card : ℝ) := by
  have h (x : α) : ‖helfIndicator A x‖^2 = if x ∈ A then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ A <;> simp [helfIndicator,hx]
  simp only [h, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_one]

lemma helfIndicator_dft_zero {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ZMod.dft (helfIndicator A) 0 = (A.card : ℂ) := by
  rw [ZMod.dft_apply_zero]
  simp only [helfIndicator, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_one]

lemma helfIndicator_nonzero_mass {p : ℕ} (hp : p.Prime) [NeZero p] (A : Finset (ZMod p)) :
    (∑ x ∈ (Finset.univ.erase 0 : Finset (ZMod p)), ‖ZMod.dft (helfIndicator A) x‖^2) =
      (p : ℝ) * A.card - (A.card : ℝ)^2 := by
  have he := prove_claim_8 p hp (helfIndicator A)
  rw [helfIndicator_norm_sum] at he
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
    (f := fun x => ‖ZMod.dft (helfIndicator A) x‖^2) (Finset.mem_univ (0 : ZMod p))
  rw [helfIndicator_dft_zero, Complex.norm_natCast, he] at h
  linarith

open scoped BigOperators

def helfEigenvalue {G : Type} [Group G] [Fintype G] (weight : G → ℝ) (a : ℝ) : Prop :=
  ∃ f : G → ℝ, f ≠ 0 ∧ ∀ x, helfTransition weight f x = a * f x

private lemma helfTransition_row {G : Type} [Group G] [Fintype G] (weight : G → ℝ)
    (htotal : (∑ g, weight g) = 1) (x : G) : (∑ y, weight (y⁻¹*x)) = 1 := by
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight x)
    calc
      _ = ∑ y, weight (e y) := rfl
      _ = ∑ y, weight y := e.sum_comp weight
      _ = 1 := htotal

lemma helfEigenvalue_modulus {G : Type} [Group G] [Fintype G] (weight : G → ℝ)
    (hw : ∀ g, 0 ≤ weight g) (htotal : (∑ g, weight g) = 1) (a : ℝ)
    (ha : helfEigenvalue weight a) : |a| ≤ 1 := by
    classical
    obtain ⟨f,hf,he⟩ := ha
    obtain ⟨x,_,hx⟩ := Finset.exists_max_image (Finset.univ : Finset G)
      (fun x => |f x|) ⟨1, Finset.mem_univ _⟩
    have hfpos : 0 < |f x| := by
      by_contra! hz
      apply hf
      funext y
      have hy := (hx y (Finset.mem_univ y)).trans hz
      exact abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
    have hb : |a| * |f x| ≤ |f x| := calc
      |a| * |f x| = |helfTransition weight f x| := by rw [he, abs_mul]
      _ ≤ ∑ y, |weight (y⁻¹*x) * f y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, weight (y⁻¹*x) * |f x| := by
        apply Finset.sum_le_sum
        intro y hy
        rw [abs_mul, abs_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (hx y hy) (hw _)
      _ = |f x| := by rw [← Finset.sum_mul, helfTransition_row weight htotal, one_mul]
    apply (le_div_iff₀ hfpos).2 at hb
    simpa only [div_self (ne_of_gt hfpos)] using hb

def claim_38 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (A : Set G) (weight : G → ℝ),
    Subgroup.closure A = ⊤ → (∀ g, 0 ≤ weight g) → (∑ g, weight g) = 1 →
    (∀ g, weight g⁻¹ = weight g) → (∀ g ∈ A, 0 < weight g) →
    IsGreatest {a : ℝ | helfEigenvalue weight a} 1

theorem prove_claim_38 : claim_38 := by
  intro G _ _ A weight _ hw htotal _ _
  refine ⟨⟨fun _ => 1, ?_, ?_⟩, ?_⟩
  · intro h
    have hv := congrFun h (1 : G)
    norm_num at hv
  · intro x
    simpa [helfTransition] using helfTransition_row weight htotal x
  · intro a ha
    exact (le_abs_self a).trans (helfEigenvalue_modulus weight hw htotal a ha)

open scoped Pointwise

def claim_3 : Prop :=
  ∃ C c : ℝ, 0 < C ∧
    ∀ p : ℕ, p.Prime → ∀ A : Set (HelfGroup p), Subgroup.closure A = ⊤ →
      helfWordDiameterBound A (C * Real.log (p : ℝ) ^ c)

def claim_4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ (p : ℕ) (hp : p.Prime) (A : Finset (HelfGroup p)),
      Subgroup.closure (A : Set (HelfGroup p)) = ⊤ →
      (A.card : ℝ) < (p : ℝ)^(3-δ) →
      c * (A.card : ℝ)^(1+ε) < ((A * A * A).card : ℝ)

def claim_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧
    ∀ (p : ℕ) (hp : p.Prime) (A : Finset (HelfGroup p)),
      Subgroup.closure (A : Set (HelfGroup p)) = ⊤ →
      (p : ℝ)^δ < (A.card : ℝ) →
      ∀ g : HelfGroup p, g ∈ helfWords A k

def helfRestrictedSums {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset (G × G)) :
    Finset G := S.image (fun pair => pair.1 + pair.2)

def claim_17 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (S : Finset (G × G)) (K : ℝ),
      0 < K → S ⊆ A.product A → (A.card : ℝ)^2 / K ≤ (S.card : ℝ) →
      ((helfRestrictedSums S).card : ℝ) ≤ K * A.card →
      ∃ A' ⊆ A, c*K^(-C)*(A.card : ℝ) ≤ (A'.card : ℝ) ∧
        ((A'+A').card : ℝ) ≤ C * K^C * A.card

def claim_18 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (p α : ℕ), p.Prime → 0 < α →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
      Fintype.card K = p^α →
      ∀ A : Finset K, (∀ x ∈ A, x ≠ 0) →
        C < (A.card : ℝ) → (A.card : ℝ) < (p : ℝ)^(1-δ) →
        (A.card : ℝ)^(1+ε) < max ((A*A).card : ℝ) ((A+A).card : ℝ)

noncomputable def helfDilationShape (p : ℕ) (a s : ℕ) : ℝ :=
  (1/(p : ℝ) + 1/((s : ℝ)*(a : ℝ)^2/p))⁻¹

def helfDilationCard {p : ℕ} (A : Finset (ZMod p)) (ξ : ZMod p) : ℕ :=
  (A + A.image (fun a => ξ*a)).card

def claim_20 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A S : Finset (ZMod p), A.Nonempty → S.Nonempty →
    (∀ ξ ∈ S, ξ ≠ 0) →
    (∃ ξ ∈ S, helfDilationShape p A.card S.card ≤ (helfDilationCard A ξ : ℝ)) ∧
    1/2 * min (p : ℝ) ((S.card : ℝ)*(A.card : ℝ)^2/p) ≤ helfDilationShape p A.card S.card ∧
    ∀ c : ℝ, 0 < c → c ≤ 1 →
      (1-c)*(S.card : ℝ) ≤
        ((S.filter (fun ξ => c*helfDilationShape p A.card S.card ≤ (helfDilationCard A ξ : ℝ))).card : ℝ)

noncomputable def helfFieldWords {K : Type} [Field K] (A : Finset K) (n : ℕ) :
    Finset K := by
  classical
  let U := A.image (fun x =>
    if h : x ≠ 0 then Units.mk0 x h else 1)
  exact (helfWords U n).image Units.val

noncomputable def helfTraceFormProducts {K : Type} [Field K] (A : Finset K) : Finset K := by
  classical
  let W := (helfFieldWords A 2).image (fun x => x+x⁻¹)
  exact W * W

def claim_21 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (p α : ℕ), p.Prime → 0 < α →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
        Fintype.card K = p^α →
        ∀ A : Finset K, (∀ x ∈ A, x ≠ 0) →
          C < (A.card : ℝ) → (A.card : ℝ) < (p : ℝ)^(1-δ) →
          (A.card : ℝ)^(1+ε) < ((helfTraceFormProducts A).card : ℝ)

noncomputable def helfWeightedTraceForms {K : Type} [Field K] (A : Finset K) (a₁ a₂ : K) : Finset K := by
  classical
  let W := helfFieldWords A 20
  exact (W.product W).image (fun (x,y) =>
    a₁ * (x*y + x⁻¹*y⁻¹) + a₂ * (x⁻¹*y+x*y⁻¹))

def claim_23 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (p α : ℕ), p.Prime → 0 < α →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
        Fintype.card K = p^α →
        ∀ (a₁ a₂ : K) (A : Finset K), a₁ ≠ 0 → a₂ ≠ 0 → (∀ x ∈ A, x ≠ 0) →
          C < (A.card : ℝ) → (A.card : ℝ) < (p : ℝ)^(1-δ) →
          (A.card : ℝ)^(1+ε) < ((helfWeightedTraceForms A a₁ a₂).card : ℝ)

open scoped Pointwise

abbrev HelfSL (K : Type) [CommRing K] := Matrix.SpecialLinearGroup (Fin 2) K

def helfTrace {K : Type} [CommRing K] (g : HelfSL K) : K :=
  Matrix.trace g.val

noncomputable def helfTraces {K : Type} [Field K] (A : Finset (HelfSL K)) : Finset K := by
  classical
  exact A.image helfTrace

noncomputable def helfConjugacyClasses {G : Type} [Group G] (A : Finset G) :
    Finset (ConjClasses G) := by
  classical
  exact A.image ConjClasses.mk

def helfCentralizing {G : Type} [Group G] [DecidableEq G] (A : Finset G) (g : G) : Finset G :=
  A.filter (fun h => h*g = g*h)

def claim_24 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
    ∃ g ∈ A, ((helfConjugacyClasses A).card : ℝ) * A.card / (A*A*A⁻¹).card ≤
      ((helfCentralizing (A⁻¹*A) g).card : ℝ)

theorem prove_claim_24 : claim_24 := by
  classical
  intro G _ _ A hA
  let I := helfConjugacyClasses A
  have hr (c : I) : ∃ g ∈ A, ConjClasses.mk g = c.val :=
    Finset.mem_image.mp c.property
  let rep (c : I) := (hr c).choose
  have hrep (c : I) : rep c ∈ A ∧ ConjClasses.mk (rep c) = c.val := (hr c).choose_spec
  let S := A*A*A⁻¹
  let F (x : G × I) := x.1 * rep x.2 * x.1⁻¹
  let pairs := A.product I.attach
  obtain ⟨g,hg,hmaximum⟩ := Finset.exists_max_image A
    (fun g => (helfCentralizing (A⁻¹*A) g).card) hA
  let M := (helfCentralizing (A⁻¹*A) g).card
  have hmap (x : G × I) (hx : x ∈ pairs) : F x ∈ S := by
    have hx₁ := (Finset.mem_product.mp hx).1
    exact Finset.mul_mem_mul (Finset.mul_mem_mul hx₁ (hrep x.2).1) (Finset.mem_inv'.mpr (by simpa))
  have hclass (x : G × I) : ConjClasses.mk (F x) = x.2.val := by
    rw [← (hrep x.2).2]
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    apply IsConj.symm
    refine ⟨⟨x.1,x.1⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩, ?_⟩
    change x.1 * rep x.2 = F x * x.1
    dsimp [F]
    group
  have hfiber (z : G) : ((pairs.filter (fun x => F x = z)).card) ≤ M := by
    let fiber := pairs.filter (fun x => F x = z)
    rcases fiber.eq_empty_or_nonempty with hf | hf
    · change fiber.card ≤ M
      simp [hf]
    obtain ⟨x₀,hx₀⟩ := hf
    have h₀ := Finset.mem_filter.mp hx₀
    have ha₀ := (Finset.mem_product.mp h₀.1).1
    have hv (x : G × I) (hx : x ∈ fiber) : x.2 = x₀.2 := by
      have hxF := (Finset.mem_filter.mp hx).2
      apply Subtype.ext
      rw [← hclass x, ← hclass x₀, hxF, h₀.2]
    have hinj : fiber.card ≤ (helfCentralizing (A⁻¹*A) (rep x₀.2)).card := by
      apply Finset.card_le_card_of_injOn (fun x : G × I => x₀.1⁻¹ * x.1)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxA := (Finset.mem_product.mp hx'.1).1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mul_mem_mul (Finset.mem_inv'.mpr (by simpa using ha₀)) hxA, ?_⟩
        have hxg := hv x hx
        have hconj : x.1 * rep x₀.2 * x.1⁻¹ = x₀.1 * rep x₀.2 * x₀.1⁻¹ := by
          have hp := hx'.2.trans h₀.2.symm
          simpa only [F,hxg] using hp
        calc
          _ = x₀.1⁻¹ * (x.1 * rep x₀.2 * x.1⁻¹) * x.1 := by group
          _ = _ := by rw [hconj]; group
      · intro x hx y hy hxy
        exact Prod.ext (mul_left_cancel hxy) ((hv x hx).trans (hv y hy).symm)
    exact hinj.trans (hmaximum _ (hrep x₀.2).1)
  have hc : A.card * I.card ≤ S.card * M := calc
    _ = pairs.card := by simp [pairs]
    _ = ∑ z ∈ S, (pairs.filter (fun x => F x = z)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _z ∈ S, M := Finset.sum_le_sum (fun z _ => hfiber z)
    _ = _ := by simp
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast ((hA.mul hA).mul hA.inv).card_pos
  refine ⟨g,hg,(div_le_iff₀ hs).2 ?_⟩
  rw [mul_comm (I.card : ℝ), mul_comm (M : ℝ)]
  exact_mod_cast hc

noncomputable def helfRegularTrace {K : Type} [Field K] (A : Finset (HelfSL K)) :
    Finset (HelfSL K) := by
  classical
  exact A.filter (fun g => helfTrace g ≠ 2 ∧ helfTrace g ≠ -2)

def claim_25 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
    Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
    (A.card : ℝ)/4-1 ≤ ((helfRegularTrace (helfWords A 2)).card : ℝ)

abbrev HelfClosureVectors (K : Type) [Field K] := Fin 2 → AlgebraicClosure K

noncomputable def helfVectorAction {K : Type} [Field K] (g : HelfSL K)
    (v : HelfClosureVectors K) : HelfClosureVectors K :=
  ((Matrix.SpecialLinearGroup.map (algebraMap K (AlgebraicClosure K)) g).val).mulVec v

def helfEigenvector {K : Type} [Field K] (g : HelfSL K) (v : HelfClosureVectors K) : Prop :=
  v ≠ 0 ∧ ∃ a : AlgebraicClosure K, helfVectorAction g v = a • v

def helfCommonEigenbasis {K : Type} [Field K] (V : Finset (HelfSL K))
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)) : Prop :=
  ∀ g ∈ V, ∀ i, helfEigenvector g (b i)

noncomputable def helfDiagonalFamilyBound {K : Type} [Field K] [DecidableEq (HelfSL K)]
    (A : Finset (HelfSL K)) : ℝ :=
  (((helfTraces A).card : ℝ)-2) * ((A.card : ℝ)/4-1) / (helfWords A 6).card

def claim_26 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
    A.Nonempty → Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
    2 ≤ (helfTraces A).card → 4 ≤ A.card →
    ∃ V ⊆ helfWords A 4, helfDiagonalFamilyBound A ≤ (V.card : ℝ) ∧
      ∃ b, helfCommonEigenbasis V b

noncomputable def helfOrbitPoint {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* (V ≃ₗ[K] V)) (A : Finset G) (x : V) : Set V :=
  {y | ∃ g ∈ Subgroup.closure (A : Set G), ρ g x = y}

def claim_27 : Prop :=
  ∀ n d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ m : ℕ,
    ∀ (G K V : Type) [Group G] [DecidableEq G] [Field K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V], Module.finrank K V = d →
      ∀ (ρ : G →* (V ≃ₗ[K] V)) (W : Fin n → Submodule K V),
        (∀ i, W i ≠ ⊤) →
        ∀ (A : Finset G) (x : V),
          (∃ y ∈ helfOrbitPoint ρ A x, ∀ i, y ∉ W i) →
          ∀ z ∈ helfOrbitPoint ρ A x,
            ∃ S ⊆ helfWords A m, max 1 (η*A.card) ≤ (S.card : ℝ) ∧
              ∀ g ∈ S, ∀ i, ρ g z ∉ W i

def helfAvoidBasisLines {K : Type} [Field K] (g : HelfSL K)
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)) : Prop :=
  ∀ i j : Fin 2, ∀ a : AlgebraicClosure K, helfVectorAction g (b i) ≠ a • b j

def claim_28 : Prop :=
  ∃ k : ℕ, ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
    Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
    (∃ f : Fin 4 → K, Function.Injective f) →
    ∀ b, ∃ g ∈ helfWords A k, helfAvoidBasisLines g b

def claim_30 : Prop :=
  ∃ k : ℕ, ∃ c : ℝ, 0 < k ∧ 0 < c ∧
    ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
      Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
      ∀ v₁ v₂ : HelfClosureVectors K, v₁ ≠ 0 → v₂ ≠ 0 →
        ∃ S ⊆ helfWords A k, c * (A.card : ℝ) < (S.card : ℝ) ∧
          ∀ g ∈ S, ¬ helfEigenvector g v₁ ∧ ¬ helfEigenvector g v₂

def claim_31 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (V : Finset (HelfSL K)),
    ∀ (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)),
      helfCommonEigenbasis V b → ∀ g, helfAvoidBasisLines g b →
      1/2 * ((V.card : ℝ)/4-5) * (V.card : ℝ)^2 ≤
        ((V * {g} * V * {g⁻¹} * V).card : ℝ)

def claim_32 : Prop :=
  ∃ k : ℕ, ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
    Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
    2 ≤ (helfTraces A).card → 4 ≤ A.card →
    (∃ f : Fin 4 → K, Function.Injective f) →
    let d := helfDiagonalFamilyBound A
    (1/2 : ℝ)*(d/4-5)*d^2 ≤ ((helfWords A k).card : ℝ)

noncomputable def helfCoordinate {K : Type} [Field K]
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K))
    (g : HelfSL K) (i j : Fin 2) : AlgebraicClosure K :=
  b.repr (helfVectorAction g (b j)) i

noncomputable def helfDiagonalPairs {K : Type} [Field K]
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K))
    (A : Finset (HelfSL K)) : Finset (AlgebraicClosure K × AlgebraicClosure K) := by
  classical
  exact A.image (fun g => (helfCoordinate b g 0 0, helfCoordinate b g 1 1))

def claim_33 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
    ∀ (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)),
      A.Nonempty → (∀ g ∈ A, helfCoordinate b g 0 1 * helfCoordinate b g 1 0 ≠ 0) →
      (A.card : ℝ) / (2*(helfDiagonalPairs b A).card) ≤ ((helfTraces (A*A⁻¹)).card : ℝ)

def claim_34 : Prop :=
  ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (K : Type) [Field K] [DecidableEq (HelfSL K)] (A : Finset (HelfSL K)),
      Subgroup.closure (A : Set (HelfSL K)) = ⊤ →
      c * (A.card : ℝ)^(1/3 : ℝ) ≤ ((helfTraces (helfWords A k)).card : ℝ)

def claim_35 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (v : Fin 2 → ZMod p), v ≠ 0 →
    ∀ A : Finset (HelfGroup p),
      (∀ g ∈ A, ∃ a : ZMod p, g.val.mulVec v = a • v) →
      2*(p : ℝ)^(5/3 : ℝ)+1 < (A.card : ℝ) →
      ∀ g : HelfGroup p, (∃ a : ZMod p, g.val.mulVec v = a • v) →
        helfTrace g = 2 → g ∈ helfWords A 8

open scoped BigOperators Pointwise

def helfWalk {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (start : G) : ℕ → G → ℝ
  | 0 => fun x => if x = start then 1 else 0
  | n+1 => helfTransition weight (helfWalk weight start n)

def claim_40 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (weight : G → ℝ),
    (∀ g, 0 ≤ weight g) → (∑ g, weight g) = 1 → ∀ (start : G) (n : ℕ),
      (∀ x, 0 ≤ helfWalk weight start n x) ∧ (∑ x, helfWalk weight start n x) = 1

theorem prove_claim_40 : claim_40 := by
  intro G _ _ _ weight hw htotal start n
  induction n with
  | zero =>
      constructor
      · intro x
        simp only [helfWalk]
        split <;> norm_num
      · simp [helfWalk]
  | succ n ih =>
      constructor
      · intro x
        exact Finset.sum_nonneg (fun y _ => mul_nonneg (hw _) (ih.1 y))
      · change (∑ x, ∑ y, weight (y⁻¹*x) * helfWalk weight start n y) = 1
        have hc (y : G) : (∑ x, weight (y⁻¹*x)) = 1 :=
          (Equiv.sum_comp (Equiv.mulLeft y⁻¹) weight).trans htotal
        calc
          _ = ∑ y, (∑ x, weight (y⁻¹*x)) * helfWalk weight start n y := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_mul]
          _ = 1 := by simp [hc,ih.2]

noncomputable def helfUniformDistance {G : Type} [Fintype G] (distribution : G → ℝ) : ℝ :=
  ∑ x, |distribution x - 1/(Fintype.card G : ℝ)|

noncomputable def helfMixingTime {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (start : G) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ helfUniformDistance (helfWalk weight start n) ≤ 1/2}

lemma helfWalk_shift {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (start : G) (n : ℕ) (x : G) :
    helfWalk weight start n (start*x) = helfWalk weight 1 n x := by
  induction n generalizing x with
  | zero => simp [helfWalk]
  | succ n ih =>
      change (∑ y, weight (y⁻¹*(start*x)) * helfWalk weight start n y) =
        ∑ y, weight (y⁻¹*x) * helfWalk weight 1 n y
      calc
        _ = ∑ y, weight ((start*y)⁻¹*(start*x)) * helfWalk weight start n (start*y) := by
          exact (Equiv.sum_comp (Equiv.mulLeft start)
            (fun y => weight (y⁻¹*(start*x)) * helfWalk weight start n y)).symm
        _ = _ := by simp [ih, mul_assoc]

def claim_41 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (weight : G → ℝ) (start : G),
    helfMixingTime weight start = helfMixingTime weight 1

theorem prove_claim_41 : claim_41 := by
  intro G _ _ _ weight start
  have hdist (n : ℕ) : helfUniformDistance (helfWalk weight start n) =
      helfUniformDistance (helfWalk weight 1 n) := by
    unfold helfUniformDistance
    calc
      _ = ∑ x, |helfWalk weight start n (start*x) - 1/(Fintype.card G : ℝ)| := by
        exact (Equiv.sum_comp (Equiv.mulLeft start)
          (fun x => |helfWalk weight start n x - 1/(Fintype.card G : ℝ)|)).symm
      _ = _ := by simp only [helfWalk_shift]
  simp only [helfMixingTime, hdist]

noncomputable def helfCayleyWalkWeight {G : Type} [Group G] [DecidableEq G]
    (A : Finset G) (g : G) : ℝ :=
  (if g ∈ A then 1/(2*(A.card : ℝ)) else 0) + if g = 1 then 1/2 else 0

def claim_44 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset G),
    A.Nonempty → A⁻¹ = A → ∀ a : ℝ, helfEigenvalue (helfCayleyWalkWeight A) a → 0 ≤ a

theorem prove_claim_44 : claim_44 := by
  intro G _ _ _ A hA _ a ha
  let u : G → ℝ := fun g => if g ∈ A then 1/(A.card:ℝ) else 0
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hu (g : G) : 0 ≤ u g := by
    unfold u
    split <;> positivity
  have hsum : (∑ g, u g) = 1 := by
    classical
    simp only [u, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const,
      nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hApos)]
  obtain ⟨f,hf,he⟩ := ha
  have htw : helfEigenvalue u (2*a-1) := by
    refine ⟨f,hf, ?_⟩
    intro x
    have hw (g : G) :
        helfCayleyWalkWeight A g = (1/2 : ℝ)*u g + if g = 1 then 1/2 else 0 := by
      unfold helfCayleyWalkWeight u
      split <;> ring
    have hx (y : G) : y⁻¹*x = 1 ↔ y = x := by
      rw [inv_mul_eq_iff_eq_mul, mul_one]
      exact eq_comm
    have hv := he x
    simp only [helfTransition, hw, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, hx,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum] at hv
    change (∑ y, u (y⁻¹*x) * f y) = (2*a-1)*f x
    linear_combination 2 * hv
  have hb := (abs_le.mp (helfEigenvalue_modulus u hu hsum (2*a-1) htw)).1
  linarith

def claim_43 : Prop :=
  ∃ C c : ℝ, 0 < C ∧
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ A : Finset (HelfGroup p), A⁻¹ = A → Subgroup.closure (A : Set (HelfGroup p)) = ⊤ →
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C*A.card*(Real.log (p : ℝ))^(2*c+1) ∧
          helfUniformDistance (helfWalk (helfCayleyWalkWeight A) 1 n) ≤ 1/2

noncomputable def helfGeneratingPairs (p : ℕ) [NeZero p] : Finset (HelfGroup p × HelfGroup p) := by
  classical
  exact Finset.univ.filter (fun x : HelfGroup p × HelfGroup p =>
    Subgroup.closure (insert x.1 ({x.2} : Set (HelfGroup p))) = ⊤)

def helfReduced (w : List (Fin 2 × Bool)) : Prop :=
  ∀ i a b, w[i]? = some a → w[i+1]? = some b → a.1 = b.1 → a.2 = b.2

def helfEvaluateWord {G : Type} [Group G] (g h : G) (w : List (Fin 2 × Bool)) : G :=
  (w.map (fun (s,positive) =>
    let x := if s = 0 then g else h
    if positive then x else x⁻¹)).prod

def helfShortLoop {G : Type} [Group G] (g h : G) (bound : ℝ) : Prop :=
  ∃ w : List (Fin 2 × Bool), w ≠ [] ∧ helfReduced w ∧
    (w.length : ℝ) ≤ bound ∧ helfEvaluateWord g h w = 1

def claim_47 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      P ≤ p →
      ((helfGeneratingPairs p).filter (fun x : HelfGroup p × HelfGroup p =>
        helfShortLoop x.1 x.2 (c*Real.log (p : ℝ)))
        |>.card : ℝ) ≤ ε * (helfGeneratingPairs p).card

def claim_48 : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      P ≤ p →
      ((helfGeneratingPairs p).filter (fun x : HelfGroup p × HelfGroup p =>
        ¬ helfWordDiameterBound (insert x.1 ({x.2} : Set (HelfGroup p))) (C*Real.log (p : ℝ)))
        |>.card : ℝ) ≤ ε * (helfGeneratingPairs p).card

open scoped BigOperators Pointwise

private lemma helfQuadraticRoots_le_two {K : Type} [Field K] [DecidableEq K]
    (X : Finset K) (a b c : K) (ha : a ≠ 0)
    (h : ∀ x ∈ X, a*x^2+b*x+c = 0) : X.card ≤ 2 := by
  by_cases hc : 1 < X.card
  · obtain ⟨u,v,hu,hv,huv⟩ := Finset.one_lt_card_iff.mp hc
    have hsum {x y : K} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) : a*(x+y)+b = 0 := by
      have hz : (x-y)*(a*(x+y)+b) = 0 := by linear_combination h x hx - h y hy
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    have hsub : X ⊆ {u,v} := by
      intro x hx
      by_cases hxu : x = u
      · simp [hxu]
      · have h₁ := hsum hu hx (Ne.symm hxu)
        have h₂ := hsum hu hv huv
        have hmul : a*(u+x) = a*(u+v) := by linear_combination h₁ - h₂
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (add_left_cancel (mul_left_cancel₀ ha hmul)))
    exact (Finset.card_le_card hsub).trans (by simp [huv])
  · omega

private lemma helfTrace_mul_inv {K : Type} [Field K] (g h : HelfSL K) :
    helfTrace (g*h⁻¹) = g.val 0 0*h.val 1 1 + g.val 1 1*h.val 0 0 -
      g.val 0 1*h.val 1 0 - g.val 1 0*h.val 0 1 := by
  simp [helfTrace, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def helfDiagonal {K : Type} [Field K] (g : HelfSL K) : K × K :=
  (g.val 0 0,g.val 1 1)

private noncomputable def helfDiagonalValues {K : Type} [Field K] (A : Finset (HelfSL K)) : Finset (K × K) := by
  classical
  exact A.image helfDiagonal

private lemma helfMatrix_21_injective {K : Type} [Field K] (g h : HelfSL K)
    (hdiag : helfDiagonal g = helfDiagonal h) (h21 : g.val 1 0 = h.val 1 0)
    (hg : g.val 1 0 ≠ 0) : g = h := by
  have hgdet := g.property
  have hhdet := h.property
  rw [Matrix.det_fin_two] at hgdet hhdet
  have h00 := congrArg Prod.fst hdiag
  have h11 := congrArg Prod.snd hdiag
  change g.val 0 0 = h.val 0 0 at h00
  change g.val 1 1 = h.val 1 1 at h11
  have hh01 : g.val 0 1 = h.val 0 1 := by
    apply mul_right_cancel₀ hg
    rw [← h00,← h11,← h21] at hhdet
    linear_combination hhdet - hgdet
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact hh01
  · exact h21
  · exact h11

private lemma helfTraceFiber_le_two {K : Type} [Field K] [DecidableEq K] [DecidableEq (HelfSL K)]
    (B : Finset (HelfSL K)) (g : HelfSL K) (t : K)
    (hg : g.val 0 1 ≠ 0)
    (hdiag : ∀ h ∈ B, helfDiagonal h = helfDiagonal g)
    (h21 : ∀ h ∈ B, h.val 1 0 ≠ 0) :
    (B.filter (fun h => helfTrace (g*h⁻¹) = t)).card ≤ 2 := by
  let fiber := B.filter (fun h => helfTrace (g*h⁻¹) = t)
  let X := fiber.image (fun h => h.val 1 0)
  have hX : X.card = fiber.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxB := (Finset.mem_filter.mp hx).1
    have hyB := (Finset.mem_filter.mp hy).1
    exact helfMatrix_21_injective x y ((hdiag x hxB).trans (hdiag y hyB).symm) hxy (h21 x hxB)
  rw [← hX]
  refine helfQuadraticRoots_le_two X (g.val 0 1)
    (t-g.val 0 0*g.val 1 1-g.val 1 1*g.val 0 0) (g.val 1 0*(g.val 0 0*g.val 1 1-1)) hg ?_
  intro b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  have hx' := Finset.mem_filter.mp hx
  have hdet := x.property
  have ht := hx'.2
  have h0 := congrArg Prod.fst (hdiag x hx'.1)
  have h1 := congrArg Prod.snd (hdiag x hx'.1)
  change x.val 0 0 = g.val 0 0 at h0
  change x.val 1 1 = g.val 1 1 at h1
  rw [Matrix.det_fin_two,h0,h1] at hdet
  rw [helfTrace_mul_inv,h0,h1] at ht
  linear_combination -x.val 1 0 * ht + g.val 1 0 * hdet

lemma helfTraceStandardCoordinateEstimate {K : Type} [Field K] [DecidableEq (HelfSL K)]
    (A : Finset (HelfSL K)) (hA : A.Nonempty)
    (ha : ∀ g ∈ A, g.val 0 1 * g.val 1 0 ≠ 0) :
    (A.card : ℝ)/(2*(helfDiagonalValues A).card) ≤ ((helfTraces (A*A⁻¹)).card : ℝ) := by
  classical
  let D := A.image helfDiagonal
  let B d := A.filter (fun g => helfDiagonal g = d)
  have hD : D.Nonempty := hA.image _
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image D (fun d => (B d).card) hD
  have hb : (B d).Nonempty := Finset.fiber_nonempty_iff_mem_image.mpr hd
  obtain ⟨g,hg⟩ := hb
  have hg' := Finset.mem_filter.mp hg
  have h₁ : A.card ≤ D.card*(B d).card := calc
    _ = ∑ d ∈ D, (B d).card := Finset.card_eq_sum_card_image helfDiagonal A
    _ ≤ ∑ _d ∈ D, (B d).card := Finset.sum_le_sum (fun d' hd' => hmax d' hd')
    _ = _ := by simp
  let T := helfTraces (A*A⁻¹)
  have ht (x : HelfSL K) (hx : x ∈ B d) : helfTrace (g*x⁻¹) ∈ T := by
    have hx' := (Finset.mem_filter.mp hx).1
    exact Finset.mem_image.mpr ⟨_,Finset.mul_mem_mul hg'.1 (Finset.mem_inv'.mpr (by simpa)),rfl⟩
  have h₂ : (B d).card ≤ T.card*2 := calc
    _ = ∑ t ∈ T, ((B d).filter (fun h => helfTrace (g*h⁻¹) = t)).card :=
      Finset.card_eq_sum_card_fiberwise ht
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum (fun t _ =>
      @helfTraceFiber_le_two K _ (Classical.decEq K) _ (B d) g t (fun h => ha g hg'.1 (by rw [h,zero_mul]))
        (fun h hh => (Finset.mem_filter.mp hh).2.trans hg'.2.symm)
        (fun h hh hz => ha h (Finset.mem_filter.mp hh).1 (by rw [hz,mul_zero])))
    _ = _ := by simp
  apply (div_le_iff₀ (show 0 < 2*(D.card : ℝ) by positivity)).2
  have hfinal := h₁.trans (Nat.mul_le_mul_left D.card h₂)
  exact_mod_cast (show A.card ≤ T.card*(2*D.card) by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hfinal)

private noncomputable def helfBasisMatrixEquiv {L : Type} [Field L]
    (b : Module.Basis (Fin 2) L (Fin 2 → L)) :
    Matrix (Fin 2) (Fin 2) L ≃ₐ[L] Matrix (Fin 2) (Fin 2) L :=
  Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)

private lemma helfBasisMatrixEquiv_det {L : Type} [Field L]
    (b : Module.Basis (Fin 2) L (Fin 2 → L)) (M : Matrix (Fin 2) (Fin 2) L) :
    (helfBasisMatrixEquiv b M).det = M.det := by
  change (LinearMap.toMatrix b b (Matrix.toLin' M)).det = M.det
  rw [LinearMap.det_toMatrix, LinearMap.det_toLin']

private lemma helfBasisMatrixEquiv_trace {L : Type} [Field L]
    (b : Module.Basis (Fin 2) L (Fin 2 → L)) (M : Matrix (Fin 2) (Fin 2) L) :
    Matrix.trace (helfBasisMatrixEquiv b M) = Matrix.trace M := by
  change Matrix.trace (LinearMap.toMatrix b b (Matrix.toLin' M)) = Matrix.trace M
  rw [← LinearMap.trace_eq_matrix_trace L b, Matrix.trace_toLin'_eq]

private noncomputable def helfBasisTransform {K : Type} [Field K]
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)) :
    HelfSL K →* HelfSL (AlgebraicClosure K) := by
  let e := helfBasisMatrixEquiv b
  let s : HelfSL K →* HelfSL (AlgebraicClosure K) :=
    Matrix.SpecialLinearGroup.map (algebraMap K (AlgebraicClosure K))
  exact {
    toFun := fun g => ⟨e (s g).val, (helfBasisMatrixEquiv_det b _).trans (s g).property⟩
    map_one' := by apply Subtype.ext; simpa [e,s] using (map_one e)
    map_mul' := fun g h => by
      apply Subtype.ext
      change e (s (g*h)).val = e (s g).val * e (s h).val
      rw [s.map_mul, Matrix.SpecialLinearGroup.coe_mul]
      exact e.map_mul (s g).val (s h).val
  }

private lemma helfBasisTransform_inj {K : Type} [Field K]
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)) :
    Function.Injective (helfBasisTransform b) := by
  intro g h he
  have hh := (helfBasisMatrixEquiv b).injective (congrArg Subtype.val he)
  apply Subtype.ext
  ext i j
  exact (algebraMap K (AlgebraicClosure K)).injective (congrFun (congrFun hh i) j)

private lemma helfBasisTransform_trace {K : Type} [Field K]
    (b : Module.Basis (Fin 2) (AlgebraicClosure K) (HelfClosureVectors K)) (g : HelfSL K) :
    helfTrace (helfBasisTransform b g) = algebraMap K (AlgebraicClosure K) (helfTrace g) := by
  change Matrix.trace (helfBasisMatrixEquiv b _ ) = _
  rw [helfBasisMatrixEquiv_trace]
  simp [helfTrace,Matrix.trace_fin_two,Matrix.SpecialLinearGroup.map]

theorem prove_claim_33 : claim_33 := by
  classical
  intro K _ _ A b hA hAoff
  let φ := helfBasisTransform b
  let A' := A.image φ
  have hcard : A'.card = A.card := Finset.card_image_of_injective _ (helfBasisTransform_inj b)
  have hcoord (g : HelfSL K) (i j : Fin 2) : (φ g).val i j = helfCoordinate b g i j := by
    change LinearMap.toMatrix b b (Matrix.toLin'
      (Matrix.SpecialLinearGroup.map (algebraMap K (AlgebraicClosure K)) g).val) i j =
      helfCoordinate b g i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    rfl
  have hoff (g : HelfSL (AlgebraicClosure K)) (hg : g ∈ A') : g.val 0 1 * g.val 1 0 ≠ 0 := by
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
    simpa [hcoord] using hAoff h hh
  have hD : helfDiagonalValues A' = helfDiagonalPairs b A := by
    unfold A' helfDiagonalPairs helfDiagonalValues
    rw [Finset.image_image]
    apply Finset.image_congr
    intro g _
    simp [helfDiagonal,hcoord]
  have hT : helfTraces (A'*A'⁻¹) =
      (helfTraces (A*A⁻¹)).image (algebraMap K (AlgebraicClosure K)) := by
    unfold A'
    rw [← Finset.image_inv φ, ← Finset.image_mul φ]
    unfold helfTraces
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun g _ => helfBasisTransform_trace b g)
  have h := helfTraceStandardCoordinateEstimate A' (hA.image φ) hoff
  rw [hcard,hD,hT,Finset.card_image_of_injective _ (algebraMap K (AlgebraicClosure K)).injective] at h
  exact h

open scoped Pointwise

private lemma helfSignedWord {G : Type} [AddCommGroup G] (g : G) (w : List G)
    (h : ∀ x ∈ w, x = g ∨ x = -g) :
    ∃ k : ℤ, w.sum = k • g ∧ |k| ≤ (w.length : ℤ) := by
  induction w with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x w ih =>
      obtain ⟨k,hk,hsize⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x (List.mem_cons_self)
      rcases hx with rfl | rfl
      · refine ⟨1+k, ?_, ?_⟩
        · simp [List.sum_cons, hk, add_zsmul]
        · have hb := abs_add_le (1:ℤ) k
          norm_num at hb
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
          omega
      · refine ⟨-1+k, ?_, ?_⟩
        · simp [List.sum_cons, hk, add_zsmul]
        · have hb := abs_add_le (-1:ℤ) k
          simp only [abs_neg,abs_one] at hb
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
          omega

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) (g : G),
    Nat.card G = 2*n+1 → (∀ x : G, ∃ k : ℤ, k • g = x) → addOrderOf g = 2*n+1 →
    ∀ w : List G, (∀ x ∈ w, x = g ∨ x = -g) → w.sum = n • g → n ≤ w.length

theorem prove_claim_1 : claim_1 := by
  intro G _ _ n g _ _ hord w hw hsum
  obtain ⟨k,hk,hsize⟩ := helfSignedWord g w hw
  by_contra! hshort
  have habs := abs_le.mp hsize
  have hpos : 0 < (n:ℤ)-k := by omega
  have htop : (n:ℤ)-k < 2*(n:ℤ)+1 := by omega
  have hz : ((n:ℤ)-k) • g = 0 := by rw [sub_zsmul, natCast_zsmul, ← hk, hsum]; simp
  have hd := (addOrderOf_dvd_iff_zsmul_eq_zero (x := g)).2 hz
  rw [hord, Nat.cast_add, Nat.cast_mul] at hd
  have hle := Int.le_of_dvd hpos hd
  norm_num at hle
  omega

def helfGenUpper : HelfSL ℤ := ⟨!![1,1;0,1], by norm_num [Matrix.det_fin_two_of]⟩

def helfGenLower : HelfSL ℤ := ⟨!![1,0;1,1], by norm_num [Matrix.det_fin_two_of]⟩

def claim_6 : Prop :=
  IsFreeGroup (Subgroup.closure (insert helfGenUpper ({helfGenLower} : Set (HelfSL ℤ))))

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let S := Subgroup.closure (insert helfGenUpper ({helfGenLower} : Set (HelfSL ℤ)))
  let z : S := ⟨helfGenUpper * helfGenLower⁻¹,
    S.mul_mem (Subgroup.subset_closure (by simp)) (S.inv_mem (Subgroup.subset_closure (by simp)))⟩
  letI : IsFreeGroup S := h
  have hz6 : z^6 = 1 := by
    apply Subtype.ext
    change (helfGenUpper * helfGenLower⁻¹)^6 = 1
    decide
  have hz1 : z ≠ 1 := by
    intro h1
    have hval := congrArg Subtype.val h1
    change helfGenUpper * helfGenLower⁻¹ = 1 at hval
    exact (by decide : helfGenUpper * helfGenLower⁻¹ ≠ 1) hval
  let e := IsFreeGroup.toFreeGroup S
  have hp : (e z)^6 = (e 1)^6 := by rw [← map_pow, ← map_pow, hz6, one_pow]
  have he := pow_left_injective (n := 6) (by decide) hp
  exact hz1 (e.injective he)

noncomputable def helfPrimeFieldImage {p : ℕ} [NeZero p] {K : Type} [Field K]
    (i : ZMod p →+* K) : Finset K := by
  classical
  exact ((Finset.univ : Finset (ZMod p)).erase 0).image i

def claim_19 : Prop := by
  classical
  exact ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (K : Type) [Field K] (i : ZMod p →+* K),
      let A := helfPrimeFieldImage i
      A.card = p-1 ∧ A*A = A

theorem prove_claim_19 : claim_19 := by
  classical
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  intro K _ i
  let A := helfPrimeFieldImage i
  change A.card = p-1 ∧ A*A = A
  have hmem (x : K) : x ∈ A ↔ ∃ z : ZMod p, z ≠ 0 ∧ i z = x := by
    simp [A,helfPrimeFieldImage,Finset.mem_image]
  refine ⟨by simp [A,helfPrimeFieldImage,Finset.card_image_of_injective _ i.injective], ?_⟩
  have h1 : (1 : K) ∈ A := (hmem 1).2 ⟨1,one_ne_zero,i.map_one⟩
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨r,hr,rfl⟩ := (hmem u).1 hu
    obtain ⟨s,hs,rfl⟩ := (hmem v).1 hv
    exact (hmem _).2 ⟨r*s,mul_ne_zero hr hs,i.map_mul _ _⟩
  · intro x hx
    simpa only [mul_one] using Finset.mul_mem_mul hx h1

def claim_29 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    Nat.card (HelfSL K) = (Fintype.card K)*(Fintype.card K ^ 2 - 1)

theorem prove_claim_29 : claim_29 := by
  intro K _ _
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hn : 0 < q-1 := Nat.sub_pos_of_lt hq
  rw [Matrix.card_SL_field (n := 2),Fin.prod_univ_two]
  change (q^2-q^0)*(q^2-q^1)/(q-1) = q*(q^2-1)
  rw [pow_zero,pow_one]
  have hproduct : q^2-q = q*(q-1) := by rw [Nat.mul_sub,pow_two,Nat.mul_one]
  rw [hproduct, ← mul_assoc, Nat.mul_div_cancel _ hn]
  exact Nat.mul_comm _ _

def helfUpper {K : Type} [Field K] (x : K) : HelfSL K :=
  ⟨!![1,x;0,1], by simp [Matrix.det_fin_two_of]⟩

def helfLower {K : Type} [Field K] (y : K) : HelfSL K :=
  ⟨!![1,0;y,1], by simp [Matrix.det_fin_two_of]⟩

private lemma helfFourWordMatrix {K : Type} [Field K] (x y z w : K) :
    (helfLower y * helfUpper x * helfLower z * helfUpper w).val =
      !![1+x*z, x+(1+x*z)*w; y*(1+x*z)+z, 1+y*x+(y*(1+x*z)+z)*w] := by
  change (!![1,0;y,1] : Matrix (Fin 2) (Fin 2) K) * !![1,x;0,1] *
    !![1,0;z,1] * !![1,w;0,1] = _
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

def claim_36 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
    ∀ g : HelfGroup p, ∃ x y z w : ZMod p,
      g = helfLower y * helfUpper x * helfLower z * helfUpper w

theorem prove_claim_36 : claim_36 := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  intro g
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have hg : a*d-b*c = 1 := by
    have h := g.property
    change Matrix.det g.val = 1 at h
    rw [Matrix.det_fin_two] at h
    exact h
  by_cases hzero : a = 0
  · have hbc : b*c = -1 := by rw [hzero,zero_mul] at hg; linear_combination -hg
    have hc : c ≠ 0 := by
      intro hc
      simp [hc] at hbc
    refine ⟨b,0,c,(d-1)/c,?_⟩
    apply Subtype.ext
    rw [helfFourWordMatrix]
    ext i j
    fin_cases i <;> fin_cases j
    · change a = 1+b*c
      rw [hzero,hbc]
      ring
    · change b = b+(1+b*c)*((d-1)/c)
      rw [hbc]
      ring
    · change c = 0*(1+b*c)+c
      ring
    · change d = 1+0*b+(0*(1+b*c)+c)*((d-1)/c)
      field_simp <;> ring
  · let x : ZMod p := 1
    let z : ZMod p := a-1
    let y : ZMod p := (c-z)/a
    let w : ZMod p := (b-x)/a
    let M := helfLower y * helfUpper x * helfLower z * helfUpper w
    have hm : M.val = !![1+x*z,x+(1+x*z)*w;y*(1+x*z)+z,1+y*x+(y*(1+x*z)+z)*w] :=
      helfFourWordMatrix x y z w
    have h00 : M.val 0 0 = a := by
      rw [hm]
      change 1+x*z = a
      dsimp [x,z]
      ring
    have h01 : M.val 0 1 = b := by
      rw [hm]
      change x+(1+x*z)*w = b
      rw [show 1+x*z = a by simpa [hm] using h00]
      dsimp [w]
      field_simp <;> ring
    have h10 : M.val 1 0 = c := by
      rw [hm]
      change y*(1+x*z)+z = c
      rw [show 1+x*z = a by simpa [hm] using h00]
      dsimp [y]
      field_simp <;> ring
    have h11 : M.val 1 1 = d := by
      have h := M.property
      rw [Matrix.det_fin_two,h00,h01,h10] at h
      apply mul_left_cancel₀ hzero
      linear_combination h - hg
    refine ⟨x,y,z,w,?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · exact h01.symm
    · exact h10.symm
    · exact h11.symm

open scoped BigOperators Pointwise

noncomputable def helfDilationEnergy {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (ξ : ZMod p) : ℝ :=
  ∑ x, ‖helfConvolution (helfIndicator A) (helfIndicator (A.image fun a => ξ*a)) x‖^2

lemma helfDftDilation {p : ℕ} [Fact p.Prime] [NeZero p] (A : Finset (ZMod p))
    {ξ : ZMod p} (hξ : ξ ≠ 0) (x : ZMod p) :
    ZMod.dft (helfIndicator (A.image fun a => ξ*a)) x = ZMod.dft (helfIndicator A) (ξ*x) := by
  let u : (ZMod p)ˣ := Units.mk0 ξ hξ
  have hfun : helfIndicator (A.image fun a => ξ*a) = fun z => helfIndicator A (u⁻¹.val*z) := by
    funext z
    unfold helfIndicator
    congr 1
    apply propext
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      change u⁻¹.val*(u.val*a) ∈ A
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using ha
    · intro h
      refine ⟨_,h,?_⟩
      change u.val*(u⁻¹.val*z) = z
      rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [hfun]
  change ZMod.dft (fun j => helfIndicator A (u⁻¹.val*j)) x =
    ZMod.dft (helfIndicator A) (u.val*x)
  simpa only [inv_inv] using ZMod.dft_comp_unitMul (helfIndicator A) u⁻¹ x

set_option maxHeartbeats 1200000 in
lemma helfDilationEnergy_sum {p : ℕ} (hp : p.Prime) [NeZero p] (A S : Finset (ZMod p))
    (hS : ∀ ξ ∈ S, ξ ≠ 0) :
    (∑ ξ ∈ S, helfDilationEnergy A ξ) ≤
      (S.card : ℝ)*(A.card : ℝ)^4/(p : ℝ)+(p : ℝ)*(A.card : ℝ)^2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let I := (Finset.univ : Finset (ZMod p)).erase 0
  let r : ZMod p → ℝ := fun x => ‖ZMod.dft (helfIndicator A) x‖^2
  have hr (x : ZMod p) : 0 ≤ r x := sq_nonneg _
  have hr₀ : r 0 = (A.card : ℝ)^2 := by simp [r,helfIndicator_dft_zero]
  have he (ξ : ZMod p) (hξ : ξ ∈ S) :
      (p : ℝ) * helfDilationEnergy A ξ = ∑ x, r x * r (ξ*x) := by
    have hi := prove_claim_8 p hp
      (helfConvolution (helfIndicator A) (helfIndicator (A.image fun a => ξ*a)))
    rw [helfDilationEnergy, ← hi]
    apply Finset.sum_congr rfl
    intro x _
    rw [prove_claim_9 p hp, helfDftDilation A (hS ξ hξ), norm_mul, mul_pow]
  have hs (x : ZMod p) (hx : x ∈ I) : (∑ ξ ∈ S, r (ξ*x)) ≤ ∑ y ∈ I, r y := by
    have hx₀ := Finset.ne_of_mem_erase hx
    have hinj : Set.InjOn (fun ξ : ZMod p => ξ*x) S :=
      fun _ _ _ _ eq => mul_right_cancel₀ hx₀ eq
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hr y)
    intro y hy
    obtain ⟨ξ,hξ,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨mul_ne_zero (hS ξ hξ) hx₀,Finset.mem_univ _⟩
  have hpartial : (∑ x ∈ I, r x) ≤ (p : ℝ)*A.card := by
    change (∑ x ∈ (Finset.univ.erase 0 : Finset (ZMod p)), ‖ZMod.dft (helfIndicator A) x‖^2) ≤ _
    rw [helfIndicator_nonzero_mass hp]
    nlinarith [sq_nonneg (A.card : ℝ)]
  have hbound : (∑ ξ ∈ S, (p : ℝ)*helfDilationEnergy A ξ) ≤
      (S.card : ℝ)*(A.card : ℝ)^4 + (p : ℝ)^2*(A.card : ℝ)^2 := by
    have hsplit (ξ : ZMod p) :
        (∑ x, r x*r (ξ*x)) = (∑ x ∈ I, r x*r (ξ*x)) + (A.card : ℝ)^4 := by
      have h := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
        (f := fun x => r x*r (ξ*x)) (Finset.mem_univ (0 : ZMod p))
      rw [mul_zero,hr₀,← pow_add] at h
      exact h.symm
    calc
      _ = ∑ ξ ∈ S, ((∑ x ∈ I, r x*r (ξ*x)) + (A.card : ℝ)^4) :=
        Finset.sum_congr rfl (fun ξ hξ => (he ξ hξ).trans (hsplit ξ))
      _ = (∑ ξ ∈ S, (∑ x ∈ I, r x*r (ξ*x))) + (S.card : ℝ)*(A.card : ℝ)^4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ x ∈ I, r x * ∑ ξ ∈ S, r (ξ*x)) + (S.card : ℝ)*(A.card : ℝ)^4 := by
        congr 1
        calc
          _ = ∑ x ∈ I, ∑ ξ ∈ S, r x*r (ξ*x) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ (∑ x ∈ I, r x * ∑ y ∈ I, r y) + (S.card : ℝ)*(A.card : ℝ)^4 := by
        have hx : (∑ x ∈ I, r x * (∑ ξ ∈ S, r (ξ*x))) ≤
            ∑ x ∈ I, r x * (∑ y ∈ I, r y) :=
          Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hs x hx) (hr x))
        exact add_le_add hx le_rfl
      _ ≤ _ := by
        have hnonneg : 0 ≤ (∑ x ∈ I, r x) := Finset.sum_nonneg (fun x _ => hr x)
        have hh := pow_le_pow_left₀ hnonneg hpartial 2
        have hval : (∑ x ∈ I, r x * (∑ y ∈ I, r y)) ≤ (p : ℝ)^2*(A.card : ℝ)^2 := by
          rwa [← Finset.sum_mul, ← pow_two, ← mul_pow]
        exact (add_le_add hval (le_refl ((S.card : ℝ)*(A.card : ℝ)^4))).trans_eq (add_comm _ _)
  rw [← Finset.mul_sum] at hbound
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hdiv : (∑ ξ ∈ S, helfDilationEnergy A ξ) ≤
      ((S.card : ℝ)*(A.card : ℝ)^4+(p : ℝ)^2*(A.card : ℝ)^2)/(p : ℝ) :=
    (le_div_iff₀ hpR).2 (by simpa [mul_comm] using hbound)
  have haux : ((S.card : ℝ)*(A.card : ℝ)^4+(p : ℝ)^2*(A.card : ℝ)^2)/(p : ℝ) =
      (S.card : ℝ)*(A.card : ℝ)^4/(p : ℝ)+(p : ℝ)*(A.card : ℝ)^2 := by
    field_simp
  rw [haux] at hdiv
  exact hdiv

private def helfNatConvolution {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) (x : ZMod p) : ℕ :=
  helfConvolution (fun y => if y ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0) x

private lemma helfIndicator_convolution_norm {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) (x : ZMod p) :
    ‖helfConvolution (helfIndicator A) (helfIndicator B) x‖ =
      (helfNatConvolution A B x : ℝ) := by
  have h (C : Finset (ZMod p)) (x : ZMod p) :
      helfIndicator C x = ((if x ∈ C then 1 else 0 : ℕ) : ℂ) := by
    by_cases hx : x ∈ C <;> simp [helfIndicator,hx]
  unfold helfNatConvolution helfConvolution
  simp only [h,← Nat.cast_mul,← Nat.cast_sum,Complex.norm_natCast]

lemma helfDilationEnergy_cauchy {p : ℕ} (hp : p.Prime) [NeZero p]
    (A : Finset (ZMod p)) (ξ : ZMod p) (hξ : ξ ≠ 0) :
    (A.card : ℝ)^4 ≤ (helfDilationCard A ξ : ℝ) * helfDilationEnergy A ξ := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let B := A.image (fun a => ξ*a)
  let f x := ‖helfConvolution (helfIndicator A) (helfIndicator B) x‖
  have hcard : B.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hξ h)
  have hzero (x : ZMod p) (hx : x ∉ A+B) : f x = 0 := by
    change ‖helfConvolution (helfIndicator A) (helfIndicator B) x‖ = 0
    rw [helfIndicator_convolution_norm, Nat.cast_eq_zero]
    unfold helfNatConvolution helfConvolution
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y ∈ A
    · have hz : x-y ∉ B := fun hz => hx (Finset.mem_add.mpr ⟨y,hy,x-y,hz,by abel⟩)
      simp [hy,hz]
    · simp [hy]
  have hs : (∑ x ∈ A+B, f x) = (A.card : ℝ)^2 := by
    rw [Finset.sum_subset (Finset.subset_univ (A+B)) (fun x _ hx => hzero x hx)]
    have hm : (∑ x, helfNatConvolution A B x) = A.card*B.card :=
      prove_claim_10 p hp A B
    simp only [f,helfIndicator_convolution_norm,← Nat.cast_sum,hm,hcard,Nat.cast_mul,pow_two]
  have hsq := sq_sum_le_card_mul_sum_sq (s := A+B) (f := f)
  rw [hs, Finset.sum_subset (Finset.subset_univ (A+B))
    (fun x _ hx => by simp [hzero x hx])] at hsq
  change (A.card : ℝ)^4 ≤ ((A+B).card : ℝ) * ∑ x, (f x)^2
  simpa only [← pow_mul] using hsq

set_option maxHeartbeats 1200000 in
theorem prove_claim_20 : claim_20 := by
  classical
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro A S hA hS hnz
  let a : ℝ := A.card
  let s : ℝ := S.card
  let q : ℝ := p
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hS.card_pos
  have hq : 0 < q := by dsimp [q]; exact_mod_cast hp.pos
  let E (x : ZMod p) := helfDilationEnergy A x
  let M := a^4/q + q*a^2/s
  have hM : 0 < M := by dsimp [M]; positivity
  have hsum : (∑ x ∈ S, E x) ≤ s*M := by
    have he := helfDilationEnergy_sum hp A S hnz
    change (∑ x ∈ S, E x) ≤ s*a^4/q+q*a^2 at he
    have hr : s*a^4/q+q*a^2 = s*M := by dsimp [M]; field_simp
    rwa [hr] at he
  have hshape : helfDilationShape p A.card S.card = a^4/M := by
    change (1/q+1/(s*a^2/q))⁻¹ = a^4/(a^4/q+q*a^2/s)
    field_simp
    <;> ring
  have hle (c : ℝ) (hc : 0 < c) (ξ : ZMod p) (hξ : ξ ∈ S)
      (hE : E ξ ≤ M/c) : c*helfDilationShape p A.card S.card ≤ (helfDilationCard A ξ : ℝ) := by
    have hD := helfDilationEnergy_cauchy hp A ξ (hnz ξ hξ)
    change a^4 ≤ (helfDilationCard A ξ : ℝ)*E ξ at hD
    have ht := hD.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
    have ht' := (le_div_iff₀ hc).mp (show a^4 ≤ (helfDilationCard A ξ : ℝ)*M/c by
      simpa only [mul_div_assoc] using ht)
    rw [hshape, ← mul_div_assoc]
    exact (div_le_iff₀ hM).2 (by simpa only [mul_comm a] using (by nlinarith only [ht'] :
      c*a^4 ≤ (helfDilationCard A ξ : ℝ)*M))
  obtain ⟨ξ,hξ,hmin⟩ := Finset.exists_min_image S E hS
  have hmin' : E ξ ≤ M := by
    have hss : (∑ _x ∈ S, E ξ) ≤ ∑ x ∈ S, E x := Finset.sum_le_sum hmin
    have hprod : s*E ξ ≤ s*M := by simpa [s] using hss.trans hsum
    exact le_of_mul_le_mul_left hprod hs
  refine ⟨⟨ξ,hξ,?_⟩,?_,?_⟩
  · simpa using hle 1 (by norm_num) ξ hξ (by simpa using hmin')
  · let v := s*a^2/q
    have hv : 0 < v := by dsimp [v]; positivity
    change (1/2 : ℝ)*min q v ≤ (1/q+1/v)⁻¹
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1/q+1/v)).2
    have h₁ : min q v / q ≤ 1 := (div_le_iff₀ hq).2 (by simpa using min_le_left q v)
    have h₂ : min q v / v ≤ 1 := (div_le_iff₀ hv).2 (by simpa using min_le_right q v)
    calc
      _ = (min q v/q+min q v/v)/2 := by ring
      _ ≤ 1 := by linarith
  · intro c hc _
    let bad := S.filter (fun x => M/c < E x)
    have hsub : bad ⊆ S := Finset.filter_subset _ _
    have hb : (bad.card : ℝ)*(M/c) ≤ s*M := by
      have hsum₀ : (∑ _x ∈ bad, M/c) ≤ ∑ x ∈ bad, E x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
      have hsum₁ : (∑ x ∈ bad, E x) ≤ ∑ x ∈ S, E x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [E,helfDilationEnergy]; positivity)
      simpa only [Finset.sum_const,nsmul_eq_mul] using hsum₀.trans (hsum₁.trans hsum)
    have hbad : (bad.card : ℝ) ≤ c*s := by
      rw [← mul_div_assoc] at hb
      have he := (div_le_iff₀ hc).1 hb
      apply le_of_mul_le_mul_right _ hM
      nlinarith only [he]
    have hgood : S \ bad ⊆ S.filter (fun ξ => c*helfDilationShape p A.card S.card ≤ (helfDilationCard A ξ : ℝ)) := by
      intro x hx
      have hxs := (Finset.mem_sdiff.mp hx).1
      have hxE : E x ≤ M/c := by
        exact le_of_not_gt (fun hh => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxs,hh⟩))
      exact Finset.mem_filter.mpr ⟨hxs,hle c hc x hxs hxE⟩
    have hgoodcard := Finset.card_le_card hgood
    rw [Finset.card_sdiff_of_subset hsub] at hgoodcard
    have hreal : ((S.card-bad.card : ℕ) : ℝ) ≤
        ((S.filter (fun ξ => c*helfDilationShape p A.card S.card ≤ (helfDilationCard A ξ : ℝ))).card : ℝ) :=
      Nat.cast_le.mpr hgoodcard
    rw [Nat.cast_sub (Finset.card_le_card hsub)] at hreal
    change (1-c)*s ≤ _
    nlinarith only [hbad,hreal]

open scoped BigOperators Pointwise

private lemma helfSumOfMajority {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : Fintype.card G < 2*A.card) : A+A = Finset.univ := by
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  intro z _
  let B := A.image (fun t => z-t)
  have hB : B.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hn : (A ∩ B).Nonempty := by
    by_contra! hempty
    have hu : (A ∪ B).card = A.card + B.card := by
      rw [← Nat.add_zero ((A ∪ B).card), ← Finset.card_empty (α := G), ← hempty]
      exact Finset.card_union_add_card_inter _ _
    have hcard := Finset.card_le_univ (A ∪ B)
    rw [hu,hB] at hcard
    omega
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
  exact Finset.mem_add.mpr ⟨_,(Finset.mem_inter.mp hx).1,_,hy,by abel⟩

private lemma helfNegSquares_card {K : Type} [Field K] [DecidableEq K] (T : Finset K) :
    T.card ≤ 2*(T.image (fun t => -t^2)).card := by
  let f (t : K) := -t^2
  have hfiber (s : K) (hs : s ∈ T.image f) : (T.filter (fun t => f t = s)).card ≤ 2 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    have hsub : T.filter (fun u => f u = f t) ⊆ {t,-t} := by
      intro u hu
      have h := (Finset.mem_filter.mp hu).2
      have h' : u^2 = t^2 := neg_injective h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with rfl | rfl <;> simp
    calc
      _ ≤ (insert t ({-t} : Finset K)).card := Finset.card_le_card hsub
      _ ≤ ({-t} : Finset K).card + 1 := Finset.card_insert_le t _
      _ = 2 := by simp
  calc
    T.card = ∑ s ∈ T.image f, (T.filter (fun t => f t = s)).card :=
      Finset.card_eq_sum_card_image f T
    _ ≤ ∑ _s ∈ T.image f, 2 := Finset.sum_le_sum hfiber
    _ = _ := by simp [f,Nat.mul_comm]

private def helfTriangular {K : Type} [Field K] (r x : K) (hr : r ≠ 0) : HelfSL K :=
  ⟨!![r,x;0,r⁻¹], by simp [Matrix.det_fin_two_of,hr]⟩

private lemma helfTriangularCoordinates {K : Type} [Field K] (g : HelfSL K)
    (hg : g.val 1 0 = 0) :
    ∃ (r x : K) (hr : r ≠ 0), r = g.val 0 0 ∧ x = g.val 0 1 ∧ g = helfTriangular r x hr := by
  have hd := g.property
  change Matrix.det g.val = 1 at hd
  rw [Matrix.det_fin_two,hg,mul_zero,sub_zero] at hd
  have hr : g.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  refine ⟨_,_,hr,rfl,rfl,?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact hg
  · change g.val 1 1 = (g.val 0 0)⁻¹
    apply mul_left_cancel₀ hr
    rw [hd,mul_inv_cancel₀ hr]

private lemma helfTriangular_trace_two {K : Type} [Field K] (g : HelfSL K)
    (hg : g.val 1 0 = 0) (ht : helfTrace g = 2) : ∃ x, g = helfUpper x := by
  obtain ⟨r,x,hr,_,_,rfl⟩ := helfTriangularCoordinates g hg
  have ht' : r+r⁻¹ = 2 := by simpa [helfTrace,helfTriangular,Matrix.trace_fin_two] using ht
  have hs := congrArg (fun x : K => r*x) ht'
  rw [mul_add,mul_inv_cancel₀ hr] at hs
  have hc : (r-1)^2 = 0 := by linear_combination hs
  rw [pow_two] at hc
  have h1 : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc).elim id id)
  subst r
  refine ⟨x,?_⟩
  apply Subtype.ext
  simp [helfTriangular,helfUpper]

private lemma helfTriangular_four {K : Type} [Field K] (r t x x' u : K) (hr : r ≠ 0) (ht : t ≠ 0) :
    helfTriangular t u ht * helfTriangular r x hr *
      (helfTriangular t u ht)⁻¹ * (helfTriangular r x' hr)⁻¹ =
      helfUpper (r*(-x'+t^2*x)+(1-r^2)*u*t) := by
  have hInv (a v : K) (ha : a ≠ 0) :
      (helfTriangular a v ha)⁻¹ = helfTriangular a⁻¹ (-v) (inv_ne_zero ha) := by
    apply Subtype.ext
    change Matrix.adjugate (!![a,v;0,a⁻¹] : Matrix (Fin 2) (Fin 2) K) = _
    simp [Matrix.adjugate_fin_two_of,helfTriangular]
  rw [hInv,hInv]
  apply Subtype.ext
  change (!![t,u;0,t⁻¹] : Matrix (Fin 2) (Fin 2) K) * !![r,x;0,r⁻¹] *
      !![t⁻¹,-u;0,(t⁻¹)⁻¹] * !![r⁻¹,-x';0,(r⁻¹)⁻¹] = _
  simp only [helfUpper,inv_inv,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

private lemma helfUpper_add {K : Type} [Field K] (x y : K) :
    helfUpper (x+y) = helfUpper x * helfUpper y := by
  apply Subtype.ext
  change (!![1,x+y;0,1] : Matrix (Fin 2) (Fin 2) K) = !![1,x;0,1]*!![1,y;0,1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma helfWordFour {G : Type} [Group G] [DecidableEq G] (A : Finset G)
    (g h g' h' : G) (hg : g ∈ A) (hh : h ∈ A) (hg' : g' ∈ A) (hh' : h' ∈ A) :
    g*h*g'⁻¹*h'⁻¹ ∈ helfWords A 4 := by
  unfold helfWords
  rw [show (4:ℕ) = 3+1 by decide, pow_succ, show (3:ℕ) = 2+1 by decide, pow_succ,
    show (2:ℕ) = 1+1 by decide, pow_succ, pow_one]
  exact Finset.mul_mem_mul
    (Finset.mul_mem_mul
      (Finset.mul_mem_mul (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hh)))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inv'.mpr (by simpa)))))
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inv'.mpr (by simpa))))

set_option maxHeartbeats 1300000 in
private lemma helfBorelUpper_proved (p : ℕ) (hp : p.Prime) [Fact p.Prime] (A : Finset (HelfGroup p))
    (hA : ∀ g ∈ A, g.val 1 0 = 0) (hlarge : 2*(p : ℝ)^(5/3 : ℝ)+1 < (A.card : ℝ)) :
    ∀ x : ZMod p, helfUpper x ∈ helfWords A 8 := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let q : ℝ := (p : ℝ)^(2/3 : ℝ)
  let diag (g : HelfGroup p) := g.val 0 0
  let off (g : HelfGroup p) := g.val 0 1
  let F (t : ZMod p) := A.filter (fun g => diag g = t)
  let T := A.image diag
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq : 0 < q := Real.rpow_pos_of_pos hpR _
  have hpq : (p : ℝ)*q = (p : ℝ)^(5/3 : ℝ) := by
    calc
      _ = (p : ℝ)^(1:ℝ)*(p : ℝ)^(2/3 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hpR]; norm_num
  have hA₀ : A.Nonempty := Finset.card_pos.mp (by
    have ht : 0 < (A.card : ℝ) := lt_trans (by positivity) hlarge
    exact_mod_cast ht)
  have hT : T.Nonempty := hA₀.image _
  have hrep (g : HelfGroup p) (hg : g ∈ A) :
      ∃ h : diag g ≠ 0, g = helfTriangular (diag g) (off g) h := by
    obtain ⟨r,x,hr,h₁,h₂,hg'⟩ := helfTriangularCoordinates g (hA g hg)
    subst r
    subst x
    exact ⟨hr,hg'⟩
  have hoff_inj (t : ZMod p) : Set.InjOn off (F t : Set (HelfGroup p)) := by
    intro g hg h hh hsame
    have hg' := Finset.mem_filter.mp hg
    have hh' := Finset.mem_filter.mp hh
    obtain ⟨hgn,sg⟩ := hrep g hg'.1
    obtain ⟨hhn,sh⟩ := hrep h hh'.1
    have hdiag := hg'.2.trans hh'.2.symm
    apply Subtype.ext
    have hh₁ := congrArg Subtype.val sg
    have hh₂ := congrArg Subtype.val sh
    change g.val = !![diag g,off g;0,(diag g)⁻¹] at hh₁
    change h.val = !![diag h,off h;0,(diag h)⁻¹] at hh₂
    rw [hh₁,hh₂,hdiag,hsame]
  have hf (t : ZMod p) : (F t).card ≤ p := by
    rw [← Finset.card_image_of_injOn (hoff_inj t)]
    simpa using Finset.card_le_univ ((F t).image off)
  have hac : A.card = ∑ t ∈ T, (F t).card := Finset.card_eq_sum_card_image diag A
  have hcount (D : ℕ) (hD : ∀ t ∈ T, (F t).card ≤ D) : A.card ≤ T.card*D := by
    rw [hac]
    simpa using (Finset.sum_le_sum hD : (∑ t ∈ T, (F t).card) ≤ ∑ _t ∈ T, D)
  have hTbig : 2*q < (T.card : ℝ) := by
    have hk : (A.card : ℝ) ≤ (T.card : ℝ)*p := by exact_mod_cast hcount p (fun t _ => hf t)
    have he : 2*q*(p : ℝ) < (T.card : ℝ)*(p : ℝ) := by nlinarith only [hlarge,hpq,hk]
    exact lt_of_mul_lt_mul_right he hpR.le
  obtain ⟨r,hrT,hmax⟩ := Finset.exists_max_image T (fun t => (F t).card) hT
  have hr₀ : r ≠ 0 := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hrT
    exact (hrep g hg).choose
  have hrbig : 2*q < ((F r).card : ℝ) := by
    have hca : (A.card : ℝ) ≤ (T.card : ℝ)*(F r).card := by exact_mod_cast hcount _ hmax
    have hTle : (T.card : ℝ) ≤ p := by exact_mod_cast ((Finset.card_le_univ T).trans (by simp))
    have hb := hca.trans (mul_le_mul_of_nonneg_right hTle (Nat.cast_nonneg _))
    have he : 2*q*(p : ℝ) < ((F r).card : ℝ)*(p : ℝ) := by nlinarith only [hlarge,hpq,hb]
    exact lt_of_mul_lt_mul_right he hpR.le
  let P := (F r).image off
  let S := T.image (fun t => -t^2)
  have hPbig : 2*q < (P.card : ℝ) := by simpa [P, Finset.card_image_of_injOn (hoff_inj r)] using hrbig
  have hSbig : q < (S.card : ℝ) := by
    have h := helfNegSquares_card T
    have hs : (T.card : ℝ) ≤ 2*(S.card : ℝ) := by exact_mod_cast h
    linarith
  have hP₀ : P.Nonempty := Finset.card_pos.mp (by
    have h := lt_trans (by positivity : 0 < 2*q) hPbig
    exact_mod_cast h)
  have hS₀ : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hq.trans hSbig)
  have hSn (z : ZMod p) (hz : z ∈ S) : z ≠ 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    exact neg_ne_zero.mpr (pow_ne_zero _ (hrep g hg).choose)
  obtain ⟨⟨ξ,hξ,hξshape⟩,_,_⟩ := prove_claim_20 p hp P S hP₀ hS₀ hSn
  let D := P + P.image (fun x => ξ*x)
  have hp2 : q^3 = (p : ℝ)^2 := by
    dsimp [q]
    calc
      _ = ((p : ℝ)^(2/3 : ℝ))^(3 : ℝ) := (Real.rpow_natCast _ 3).symm
      _ = (p : ℝ)^((2/3 : ℝ)*3) := by rw [← Real.rpow_mul hpR.le]
      _ = _ := by norm_num [Real.rpow_natCast]
  have hpD : (p : ℝ) < 2*(D.card : ℝ) := by
    have hPq : q ≤ (P.card : ℝ) := by linarith
    have hm : q^3 < (S.card : ℝ)*(P.card : ℝ)^2 := calc
      _ = q*q^2 := by ring
      _ < (S.card : ℝ)*q^2 := mul_lt_mul_of_pos_right hSbig (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hPq 2) (Nat.cast_nonneg _)
    rw [hp2] at hm
    have hfrac : (p : ℝ) < (S.card : ℝ)*(P.card : ℝ)^2/(p : ℝ) :=
      (lt_div_iff₀ hpR).2 (by simpa [pow_two] using hm)
    have hi := one_div_lt_one_div_of_lt hpR hfrac
    have hval : (1/(p : ℝ)+1/((S.card : ℝ)*(P.card : ℝ)^2/(p : ℝ))) < 2/(p : ℝ) := calc
      _ < 1/(p : ℝ)+1/(p : ℝ) := add_lt_add_right hi _
      _ = _ := by ring
    have hf := one_div_lt_one_div_of_lt (by positivity) hval
    have he : 1/(2/(p : ℝ)) = (p : ℝ)/2 := by rw [one_div, inv_div]
    rw [he] at hf
    have hd : helfDilationShape p P.card S.card ≤ (D.card : ℝ) := hξshape
    change (1/(p : ℝ)+1/((S.card : ℝ)*(P.card : ℝ)^2/(p : ℝ)))⁻¹ ≤ (D.card : ℝ) at hd
    rw [← one_div] at hd
    linarith only [hf.trans_le hd]
  obtain ⟨t,ht,hξt⟩ := Finset.mem_image.mp hξ
  obtain ⟨v,hv,hvdiag⟩ := Finset.mem_image.mp ht
  have ht₀ : t ≠ 0 := hvdiag ▸ (hrep v hv).choose
  let u := off v
  have hvrep : v = helfTriangular t u ht₀ := by
    obtain ⟨hn,he⟩ := hrep v hv
    apply Subtype.ext
    have hv' := congrArg Subtype.val he
    change v.val = !![diag v,off v;0,(diag v)⁻¹] at hv'
    simpa [u,hvdiag,helfTriangular] using hv'
  let J := D.image (fun z => -r*z+(1-r^2)*u*t)
  have hJD : J.card = D.card := Finset.card_image_of_injective _ (fun x y eq => by
    have e := add_right_cancel eq
    exact mul_left_cancel₀ (neg_ne_zero.mpr hr₀) e)
  have hJ : J+J = Finset.univ := helfSumOfMajority J (by
    rw [hJD, ZMod.card]
    have h := hpD
    exact_mod_cast h)
  have hunip (x : ZMod p) (hx : x ∈ J) : helfUpper x ∈ helfWords A 4 := by
    change x ∈ D.image (fun z => -r*z+(1-r^2)*u*t) at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    change z ∈ P + P.image (fun x => ξ*x) at hz
    obtain ⟨x',hx',w,hw,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hxP,rfl⟩ := Finset.mem_image.mp hw
    change x ∈ (F r).image off at hxP
    change x' ∈ (F r).image off at hx'
    obtain ⟨g,hg,hgx⟩ := Finset.mem_image.mp hxP
    obtain ⟨g',hg',hg'x⟩ := Finset.mem_image.mp hx'
    have hgF := Finset.mem_filter.mp hg
    have hg'F := Finset.mem_filter.mp hg'
    have hgrepr : g = helfTriangular r x hr₀ := by
      obtain ⟨_,he⟩ := hrep g hgF.1
      apply Subtype.ext
      have h' := congrArg Subtype.val he
      change g.val = !![diag g,off g;0,(diag g)⁻¹] at h'
      simpa [hgF.2,hgx,helfTriangular] using h'
    have hgrepr' : g' = helfTriangular r x' hr₀ := by
      obtain ⟨_,he⟩ := hrep g' hg'F.1
      apply Subtype.ext
      have h' := congrArg Subtype.val he
      change g'.val = !![diag g',off g';0,(diag g')⁻¹] at h'
      simpa [hg'F.2,hg'x,helfTriangular] using h'
    have h := helfWordFour A v g v g' hv hgF.1 hv hg'F.1
    rw [hvrep,hgrepr,hgrepr',helfTriangular_four] at h
    convert h using 2
    rw [← hξt]
    ring
  intro x
  have hx : x ∈ J+J := hJ.symm ▸ Finset.mem_univ x
  obtain ⟨u₁,hu₁,u₂,hu₂,rfl⟩ := Finset.mem_add.mp hx
  rw [helfUpper_add,helfWords,show (8:ℕ) = 4+4 by decide,pow_add]
  exact Finset.mul_mem_mul (hunip u₁ hu₁) (hunip u₂ hu₂)

private lemma helfMoveFirstVector {K : Type} [Field K] (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ P : HelfSL K, P.val.mulVec (Pi.single 0 1) = v := by
  let a := v 0
  let c := v 1
  by_cases ha : a = 0
  · have hc : c ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i
      · exact ha
      · exact h
    let P : HelfSL K := ⟨!![a,-c⁻¹;c,0], by
      rw [Matrix.det_fin_two_of]
      simp [ha,hc]⟩
    refine ⟨P,?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> rfl
  · let P : HelfSL K := ⟨!![a,0;c,a⁻¹], by
      rw [Matrix.det_fin_two_of]
      simp [ha]⟩
    refine ⟨P,?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> rfl

private lemma helfWordImage {G H : Type} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (φ : G →* H) (A : Finset G) (n : ℕ) :
    (helfWords A n).image φ = helfWords (A.image φ) n := by
  simp [helfWords,Finset.image_pow,Finset.image_union,Finset.image_inv]

set_option maxHeartbeats 1200000 in
theorem prove_claim_35 : claim_35 := by
  classical
  intro p hp v hv A hA hlarge g hg htrace
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := helfMoveFirstVector v hv
  let e : Fin 2 → ZMod p := Pi.single 0 1
  let φ : HelfGroup p ≃* HelfGroup p := MulAut.conj P⁻¹
  let A' := A.image φ
  have hmat (h : HelfGroup p) : (φ h).val = P⁻¹.val*h.val*P.val := by
    change ((MulAut.conj P⁻¹) h).val = _
    rw [MulAut.conj_apply,inv_inv]
    rfl
  have hInv : P⁻¹.val.mulVec v = e := by
    rw [← hP,Matrix.mulVec_mulVec]
    change (P⁻¹*P).val.mulVec e = e
    rw [inv_mul_cancel]
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec e = e
    exact Matrix.one_mulVec _
  have ht (h : HelfGroup p) (hh : ∃ t : ZMod p, h.val.mulVec v = t • v) :
      (φ h).val 1 0 = 0 := by
    obtain ⟨t,ht⟩ := hh
    have hvec : (φ h).val.mulVec e = t • e := by
      rw [hmat,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      change P⁻¹.val.mulVec (h.val.mulVec (P.val.mulVec (Pi.single 0 1))) = t • e
      rw [hP,ht,Matrix.mulVec_smul,hInv]
    have hz := congrFun hvec (1 : Fin 2)
    simpa [e,Matrix.mulVec_single_one] using hz
  have hA' (h : HelfGroup p) (hh : h ∈ A') : h.val 1 0 = 0 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
    exact ht a (hA a ha)
  have hA'large : 2*(p : ℝ)^(5/3 : ℝ)+1 < (A'.card : ℝ) := by
    simpa [A', Finset.card_image_of_injective _ φ.injective] using hlarge
  have hctrace : helfTrace (φ g) = helfTrace g := by
    unfold helfTrace
    rw [hmat,Matrix.trace_mul_comm,← Matrix.mul_assoc]
    change Matrix.trace ((P*P⁻¹).val*g.val) = _
    rw [mul_inv_cancel]
    change Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) (ZMod p))*g.val) = _
    rw [one_mul]
  obtain ⟨x,hx⟩ := helfTriangular_trace_two (φ g) (ht g hg) (hctrace.trans htrace)
  have hf : φ g ∈ helfWords A' 8 := by
    rw [hx]
    exact helfBorelUpper_proved p hp A' hA' hA'large x
  have himg := helfWordImage φ.toMonoidHom A 8
  change φ g ∈ helfWords (A.image φ.toMonoidHom) 8 at hf
  rw [← himg] at hf
  obtain ⟨g',hg',hgg⟩ := Finset.mem_image.mp hf
  exact (φ.injective hgg) ▸ hg'

private lemma helfWords_add {G : Type} [Group G] [DecidableEq G] (A : Finset G) (a b : ℕ) :
    helfWords A (a+b) = helfWords A a * helfWords A b := by
  simp [helfWords,pow_add]

private lemma helfOneWord {G : Type} [Group G] [DecidableEq G] (A : Finset G) (n : ℕ) :
    (1 : G) ∈ helfWords A n := Finset.one_mem_pow (Finset.mem_insert_self _ _)

private lemma helfWordMono {G : Type} [Group G] [DecidableEq G] (A : Finset G) :
    Monotone (helfWords A) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [helfWords_add]
  simpa using Finset.mul_mem_mul hx (helfOneWord A 1)

private lemma helfOrbitSpan {G K V : Type} [Group G] [DecidableEq G] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (D : ℕ) (hD : Module.finrank K V ≤ D)
    (A : Finset G) (f : V) (ρ : G → V →ₗ[K] V)
    (hmAll : ∀ g h v, (ρ (g*h)) v = (ρ h) ((ρ g) v))
    (hone : ∀ v, ρ 1 v = v) :
    ∃ B ⊆ helfWords A D, B.card ≤ D ∧
      ∀ g ∈ Subgroup.closure (A : Set G),
        ρ g f ∈ Submodule.span K ((fun b => ρ b f) '' (B : Set G)) := by
  classical
  let E (n : ℕ) := (fun b => ρ b f) '' (helfWords A n : Set G)
  let U (n : ℕ) := Submodule.span K (E n)
  have hmono : Monotone U := fun a b hab =>
    Submodule.span_mono (Set.image_mono (helfWordMono A hab))
  have hstable : ∃ i ≤ D, U i = U (i+1) := by
    by_contra! h
    have hdim : ∀ n ≤ D+1, n ≤ Module.finrank K (U n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        have hlt : U n < U (n+1) :=
          lt_of_le_of_ne (hmono (Nat.le_succ _)) (h n (by omega))
        exact (Nat.succ_le_succ (ih (by omega))).trans (Submodule.finrank_lt_finrank_of_lt hlt)
    have hb := (hdim (D+1) le_rfl).trans ((U (D+1)).finrank_le.trans hD)
    omega
  obtain ⟨i,hi,hU⟩ := hstable
  have hs (a : G) (ha : a ∈ helfWords A 1) (v : V) (hv : v ∈ U i) :
      ρ a v ∈ U i := by
    have incl : U i ≤ (U i).comap (ρ a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      change ρ a (ρ g f) ∈ U i
      rw [← hmAll,hU]
      apply Submodule.subset_span
      exact ⟨g*a, by rw [helfWords_add]; exact Finset.mul_mem_mul hg ha, rfl⟩
    exact incl hv
  have ha (a : G) (h : a ∈ A) : a ∈ helfWords A 1 := by
    simpa [helfWords] using Finset.mem_insert_of_mem (Finset.mem_union_left A⁻¹ h)
  have hainv (a : G) (h : a ∈ A) : a⁻¹ ∈ helfWords A 1 := by
    have hi : a⁻¹ ∈ A⁻¹ := Finset.mem_inv.mpr ⟨a,h,rfl⟩
    rw [helfWords,pow_one]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right A hi)
  let H : Subgroup G :=
    { carrier := {g | ∀ v ∈ U i, ρ g v ∈ U i ∧ ρ g⁻¹ v ∈ U i}
      one_mem' := by
        intro v hv
        simpa [hone] using hv
      mul_mem' := by
        intro g h hg hh v hv
        rw [hmAll,mul_inv_rev,hmAll]
        exact ⟨(hh _ (hg _ hv).1).1,(hg _ (hh _ hv).2).2⟩
      inv_mem' := by
        intro g hg v hv
        simpa using (hg v hv).symm }
  have hAH : Subgroup.closure (A : Set G) ≤ H := (Subgroup.closure_le H).mpr
    (fun g hg v hv => ⟨hs g (ha g hg) v hv,hs _ (hainv g hg) v hv⟩)
  have hf : f ∈ U i := Submodule.subset_span ⟨1,helfOneWord A i,hone f⟩
  obtain ⟨C,hC,hCd,hCs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (E i)
  let rep (c : C) : G := (hC c.property).choose
  have hrep (c : C) : rep c ∈ helfWords A i ∧ ρ (rep c) f = c := (hC c.property).choose_spec
  let B := C.attach.image rep
  have hBC : (fun b => ρ b f) '' (B : Set G) = (C : Set V) := by
    ext c
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
      change ρ (rep c) f ∈ (C : Set V)
      rw [(hrep c).2]
      exact c.property
    · intro hc
      exact ⟨rep ⟨c,hc⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),(hrep ⟨c,hc⟩).2⟩
  refine ⟨B, ?_, ?_, fun g hg => ?_⟩
  · intro b hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
    exact helfWordMono A hi (hrep c).1
  · calc
      B.card ≤ C.card := Finset.card_image_le.trans_eq Finset.card_attach
      _ = Module.finrank K (U i) := hCd
      _ ≤ D := (U i).finrank_le.trans hD
  · rw [hBC,hCs]
    exact ((hAH hg) f hf).1

private noncomputable def helfMultiBasis {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) :
    Module.Basis ((Fin n → Fin (Module.finrank K V)) × Unit) K
      ((Fin n → V) →ₘₗ[K] K) :=
  Basis.multilinearMap (fun _ => Module.finBasis K V)
    (Module.basisUnique Unit (by simp : Module.finrank K K = 1))

set_option maxHeartbeats 1400000 in
theorem prove_claim_27 : claim_27 := by
  classical
  intro n d
  let D := max 1 (d^n)
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_left 1 (d^n)))
  refine ⟨1/(D : ℝ),by positivity,D+1,?_⟩
  intro G K V _ _ _ _ _ _ hd ρ W _ A x hgood z hz
  obtain ⟨y,⟨g,hg,rfl⟩,hy⟩ := hgood
  obtain ⟨h,hh,rfl⟩ := hz
  let y := ρ g x
  let z := ρ h x
  have hsep (i : Fin n) : ∃ f : V →ₗ[K] K, (∀ w ∈ W i, f w = 0) ∧ f y ≠ 0 := by
    have hn : (W i).mkQ y ≠ 0 := by
      simpa [Submodule.Quotient.mk_eq_zero] using hy i
    let b := Module.finBasis K (V ⧸ W i)
    have hbn : b.repr ((W i).mkQ y) ≠ 0 := fun he => hn (b.repr.map_eq_zero_iff.mp he)
    have hex : ∃ j, b.repr ((W i).mkQ y) j ≠ 0 := by
      by_contra! he
      exact hbn (Finsupp.ext fun j => by simpa using he j)
    obtain ⟨j,hj⟩ := hex
    exact ⟨(b.coord j).comp (W i).mkQ,fun w hw => by
      have hq : (W i).mkQ w = 0 := (Submodule.Quotient.mk_eq_zero (p := W i)).mpr hw
      simp [LinearMap.comp_apply,hq],hj⟩
  let F := (MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap (fun i => (hsep i).choose)
  let act (g : G) : ((Fin n → V) →ₘₗ[K] K) →ₗ[K] ((Fin n → V) →ₘₗ[K] K) :=
    (MultilinearMap.compLinearMapₗ (N₃ := K)
    (fun _ : Fin n => (ρ g).toLinearMap))
  have hm (g h : G) (u : (Fin n → V) →ₘₗ[K] K) :
      act (g*h) u = act h (act g u) := by
    apply MultilinearMap.ext
    intro v
    simp [act, map_mul, LinearEquiv.mul_apply]
  have h1 (u : (Fin n → V) →ₘₗ[K] K) : act 1 u = u := by
    apply MultilinearMap.ext
    intro v
    simp [act]
  letI : FiniteDimensional K ((Fin n → V) →ₘₗ[K] K) := Module.Finite.of_basis (helfMultiBasis n)
  have hDF : Module.finrank K ((Fin n → V) →ₘₗ[K] K) ≤ D := by
    rw [Module.finrank_eq_card_basis (helfMultiBasis n)]
    simpa [Fintype.card_fun,hd,D] using le_max_right 1 (d^n)
  obtain ⟨B,hB,hBd,hBs⟩ := helfOrbitSpan D hDF A F act hm h1
  have ev (t : V) : (∃ k ∈ Subgroup.closure (A : Set G), (act k F) (fun _ => t) ≠ 0) →
      ∃ b ∈ B, ∀ i, ρ b t ∉ W i := by
    rintro ⟨k,hk,hgood⟩
    by_contra! h
    let L : ((Fin n → V) →ₘₗ[K] K) →ₗ[K] K :=
      { toFun := fun f => f (fun _ => t)
        map_add' := by simp
        map_smul' := by simp }
    have incl : Submodule.span K ((fun b => act b F) '' (B : Set G)) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨i,hi⟩ := h b hb
      apply LinearMap.mem_ker.mpr
      change (∏ i, (hsep i).choose (ρ b t)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hsep i).choose_spec.1 _ hi)
    exact hgood (LinearMap.mem_ker.mp (incl (hBs k hk)))
  have he (a : G) (ha : a ∈ Subgroup.closure (A : Set G)) :
      ∃ b ∈ B, ∀ i, ρ b (ρ a x) ∉ W i := by
    apply ev
    refine ⟨g*a⁻¹,(Subgroup.closure _).mul_mem hg ((Subgroup.closure _).inv_mem ha),?_⟩
    change (∏ i, (hsep i).choose (ρ (g*a⁻¹) (ρ a x))) ≠ 0
    have hh' : ρ (g*a⁻¹) (ρ a x) = y := by
      rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right]
    rw [hh']
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hsep i).choose_spec.2)
  let S := (helfWords A (D+1)).filter (fun b => ∀ i, ρ b z ∉ W i)
  have hSpos : S.Nonempty := by
    obtain ⟨b,hb,hs⟩ := he h hh
    exact ⟨b,Finset.mem_filter.mpr ⟨helfWordMono A (Nat.le_succ _) (hB hb),hs⟩⟩
  have hAS : A ⊆ B⁻¹ * S := by
    intro a ha
    obtain ⟨b,hb,hc⟩ := he (a*h) ((Subgroup.closure _).mul_mem (Subgroup.subset_closure ha) hh)
    have hba : b*a ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨?_,?_⟩
      · rw [helfWords_add]
        have hwa : a ∈ helfWords A 1 := by
          rw [helfWords,pow_one]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left A⁻¹ ha)
        exact Finset.mul_mem_mul (hB hb) hwa
      · intro i
        simpa only [z,map_mul,LinearEquiv.mul_apply] using hc i
    have hinv : b⁻¹ ∈ B⁻¹ := Finset.mem_inv.mpr ⟨b,hb,rfl⟩
    exact Finset.mem_mul.mpr ⟨b⁻¹,hinv,b*a,hba,inv_mul_cancel_left b a⟩
  have hcard : A.card ≤ D*S.card :=
    (Finset.card_le_card hAS).trans (Finset.card_mul_le.trans
      (by simpa using Nat.mul_le_mul_right S.card hBd))
  refine ⟨S,Finset.filter_subset _ _, max_le ?_ ?_,fun a ha => (Finset.mem_filter.mp ha).2⟩
  · exact_mod_cast hSpos.card_pos
  · rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hD).mpr
    have hmul : A.card ≤ S.card*D := by simpa [Nat.mul_comm] using hcard
    exact_mod_cast hmul

private noncomputable def helfSLAction {K : Type} [Field K] :
    HelfSL K →* HelfClosureVectors K ≃ₗ[AlgebraicClosure K] HelfClosureVectors K :=
  Matrix.SpecialLinearGroup.toLin'.comp (Matrix.SpecialLinearGroup.map (algebraMap K (AlgebraicClosure K)))

private lemma helfSLAction_apply {K : Type} [Field K] (g : HelfSL K) (v : HelfClosureVectors K) :
    helfSLAction g v = helfVectorAction g v := rfl

private lemma helfLineEq {K : Type} [Field K] (v u : Fin 2 → K) (hv : v ≠ 0) :
    v 0*u 1-v 1*u 0 = 0 ↔ ∃ a : K, u = a • v := by
  constructor
  · intro h
    have he := sub_eq_zero.mp h
    by_cases hv₀ : v 0 = 0
    · have hv₁ : v 1 ≠ 0 := by
        intro h₁
        apply hv
        funext j
        fin_cases j
        · exact hv₀
        · exact h₁
      have hu₀ : u 0 = 0 := by
        rw [hv₀,zero_mul] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hv₁
      refine ⟨u 1/v 1,?_⟩
      funext j
      fin_cases j
      · change u 0 = u 1/v 1*v 0
        simp [hu₀,hv₀]
      · change u 1 = u 1/v 1*v 1
        rw [div_mul_cancel₀ _ hv₁]
    · refine ⟨u 0/v 0,?_⟩
      funext j
      fin_cases j
      · change u 0 = u 0/v 0*v 0
        rw [div_mul_cancel₀ _ hv₀]
      · change u 1 = u 0/v 0*v 1
        apply mul_left_cancel₀ hv₀
        rw [← mul_assoc, mul_div_cancel₀ _ hv₀,he,mul_comm]
  · rintro ⟨a,rfl⟩
    change v 0*(a*v 1)-v 1*(a*v 0) = 0
    ring

private def helfFixesLine {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* V ≃ₗ[K] V) (v : V) (hv : v ≠ 0) : Subgroup G where
  carrier := {g | ∃ a : K, ρ g v = a • v}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a,by simp [map_mul,LinearEquiv.mul_apply,hb,ha,smul_smul]⟩
  inv_mem' := by
    rintro x ⟨a,ha⟩
    have ha₀ : a ≠ 0 := by
      intro he
      apply hv
      apply (ρ x).injective
      simp [ha,he]
    exact ⟨a⁻¹,by
      apply (ρ x).injective
      calc
        _ = (ρ (x*x⁻¹)) v := by rw [map_mul,LinearEquiv.mul_apply]
        _ = v := by simp
        _ = _ := by rw [map_smul,ha,smul_smul,inv_mul_cancel₀ ha₀,one_smul]⟩

private lemma helfLineMoves {K : Type} [Field K] (v : HelfClosureVectors K) (hv : v ≠ 0) :
    ∃ g : HelfSL K, ¬ ∃ a : AlgebraicClosure K, helfSLAction g v = a • v := by
  let U : HelfSL K := ⟨!![1,1;0,1],by rw [Matrix.det_fin_two_of]; simp⟩
  let L : HelfSL K := ⟨!![1,0;1,1],by rw [Matrix.det_fin_two_of]; simp⟩
  have hu : helfSLAction U v = ![v 0+v 1,v 1] := by
    rw [helfSLAction_apply]
    change (U.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = _
    funext i
    fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hl : helfSLAction L v = ![v 0,v 0+v 1] := by
    rw [helfSLAction_apply]
    change (L.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = _
    funext i
    fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases h₁ : v 1 = 0
  · refine ⟨L,fun ha => ?_⟩
    have h := (helfLineEq v _ hv).mpr ha
    have h₀ : v 0 ≠ 0 := by
      intro he
      apply hv
      funext i
      fin_cases i
      · exact he
      · exact h₁
    rw [hl] at h
    exact (mul_ne_zero h₀ h₀) (by simpa [h₁] using h)
  · refine ⟨U,fun ha => ?_⟩
    have h := (helfLineEq v _ hv).mpr ha
    rw [hu] at h
    have hsq : v 1*v 1 = 0 := by
      change v 0*v 1-v 1*(v 0+v 1) = 0 at h
      linear_combination -h
    exact mul_ne_zero h₁ h₁ hsq

private lemma helfOutsidePair {G : Type} [Group G] (H J : Subgroup G)
    (hH : ∃ a, a ∉ H) (hJ : ∃ a, a ∉ J) : ∃ a, a ∉ H ∧ a ∉ J := by
  classical
  obtain ⟨a,ha⟩ := hH
  obtain ⟨b,hb⟩ := hJ
  by_cases ha' : a ∈ J
  · by_cases hb' : b ∈ H
    · refine ⟨a*b,fun h => ha ?_,fun h => hb ?_⟩
      · simpa using H.mul_mem h (H.inv_mem hb')
      · simpa using J.mul_mem (J.inv_mem ha') h
    · exact ⟨b,hb',hb⟩
  · exact ⟨a,ha,ha'⟩

set_option maxHeartbeats 1400000 in
theorem prove_claim_30 : claim_30 := by
  obtain ⟨η,hη,k,he⟩ := prove_claim_27 2 4
  refine ⟨k+1,η/2,by omega,by positivity,?_⟩
  intro K _ _ A hA v₁ v₂ hv₁ hv₂
  classical
  let L := AlgebraicClosure K
  let v : Fin 2 → HelfClosureVectors K := ![v₁,v₂]
  have hv (i : Fin 2) : v i ≠ 0 := by
    fin_cases i
    · exact hv₁
    · exact hv₂
  let ρ : HelfSL K →* (Fin 2 → HelfClosureVectors K) ≃ₗ[L] (Fin 2 → HelfClosureVectors K) :=
    { toFun := fun g => LinearEquiv.piCongrRight (fun _ => helfSLAction g)
      map_one' := by ext u i j; simp
      map_mul' := by intro a b; ext u i j; simp [LinearEquiv.mul_apply] }
  let ell (i : Fin 2) : (Fin 2 → HelfClosureVectors K) →ₗ[L] L :=
    { toFun := fun q => v i 0*q i 1-v i 1*q i 0
      map_add' := by intro x y; change _ = _; dsimp; ring
      map_smul' := by intro a q; change _ = _; dsimp; ring }
  let W (i : Fin 2) := (ell i).ker
  have hchar (i : Fin 2) (g : HelfSL K) :
      ρ g v ∈ W i ↔ g ∈ helfFixesLine helfSLAction (v i) (hv i) :=
    (helfLineEq (v i) _ (hv i))
  have hpr (i : Fin 2) : W i ≠ ⊤ := by
    obtain ⟨g,hg⟩ := helfLineMoves (v i) (hv i)
    intro he
    apply hg
    exact (hchar i g).mp (by rw [he]; exact Submodule.mem_top)
  obtain ⟨g,hg,hg'⟩ := helfOutsidePair (helfFixesLine helfSLAction (v 0) (hv 0))
    (helfFixesLine helfSLAction (v 1) (hv 1)) (helfLineMoves _ (hv 0))
    (helfLineMoves _ (hv 1))
  have hgo : ∃ y ∈ helfOrbitPoint ρ A v, ∀ i, y ∉ W i := by
    refine ⟨ρ g v,⟨g,by rw [hA]; exact Subgroup.mem_top _,rfl⟩,?_⟩
    intro i hi
    fin_cases i
    · exact hg ((hchar _ _).mp hi)
    · exact hg' ((hchar _ _).mp hi)
  have hd : Module.finrank L (Fin 2 → HelfClosureVectors K) = 4 := by
    change Module.finrank (AlgebraicClosure K) (Fin 2 → Fin 2 → AlgebraicClosure K) = 4
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  have hvo : v ∈ helfOrbitPoint ρ A v := ⟨1,one_mem _,by simp⟩
  obtain ⟨S,hS,hcard,hgood⟩ := he _ _ _ hd ρ W hpr A v hgo v hvo
  refine ⟨S,hS.trans (helfWordMono A (Nat.le_succ _)),?_,?_⟩
  · have h₁ := le_trans (le_max_left 1 (η*(A.card:ℝ))) hcard
    have h₂ := le_trans (le_max_right 1 (η*(A.card:ℝ))) hcard
    nlinarith only [h₁,h₂]
  · intro a ha
    constructor
    · rintro ⟨_,h⟩
      exact hgood a ha 0 ((hchar 0 a).mpr h)
    · rintro ⟨_,h⟩
      exact hgood a ha 1 ((hchar 1 a).mpr h)

private lemma helfUpperAction {K : Type} [Field K] (t : K) (v : HelfClosureVectors K) :
    helfSLAction (helfUpper t) v = ![v 0+(algebraMap K (AlgebraicClosure K) t)*v 1,v 1] := by
  rw [helfSLAction_apply]
  change (((helfUpper t).val).map (algebraMap K (AlgebraicClosure K))).mulVec v = _
  funext i
  fin_cases i <;> simp [helfUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma helfLowerAction {K : Type} [Field K] (t : K) (v : HelfClosureVectors K) :
    helfSLAction (helfLower t) v = ![v 0,(algebraMap K (AlgebraicClosure K) t)*v 0+v 1] := by
  rw [helfSLAction_apply]
  change (((helfLower t).val).map (algebraMap K (AlgebraicClosure K))).mulVec v = _
  funext i
  fin_cases i <;> simp [helfLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma helfFourCosets {K : Type} [Field K] (s : Fin 4 → K)
    (hs : Function.Injective s) (v : HelfClosureVectors K) (hv : v ≠ 0) :
    (helfFixesLine helfSLAction v hv).index = 0 ∨ 4 ≤ (helfFixesLine helfSLAction v hv).index := by
  classical
  let H := helfFixesLine helfSLAction v hv
  by_cases hfin : H.index = 0
  · exact .inl hfin
  right
  letI : Finite (HelfSL K ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp hfin
  letI : Fintype (HelfSL K ⧸ H) := Fintype.ofFinite _
  have aux (f : Fin 4 → HelfSL K)
      (hf : ∀ i j, (∃ a : AlgebraicClosure K, helfSLAction (f j) v = a • helfSLAction (f i) v) → j = i) :
      4 ≤ H.index := by
    let F (i : Fin 4) : HelfSL K ⧸ H := f i
    have hF : Function.Injective F := by
      intro i j he
      have hp : (f i)⁻¹ * f j ∈ H := QuotientGroup.eq.mp he
      obtain ⟨a,ha⟩ := hp
      refine (hf i j ⟨a,?_⟩).symm
      have heq := congrArg ((helfSLAction (f i)) : HelfClosureVectors K → HelfClosureVectors K) ha
      simpa only [map_smul,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] using heq
    have hc := Fintype.card_le_of_injective F hF
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card] at hc
  by_cases hv₁ : v 1 = 0
  · have hv₀ : v 0 ≠ 0 := by
      intro he
      apply hv
      funext i
      fin_cases i
      · exact he
      · exact hv₁
    apply aux (fun i => helfLower (s i))
    rintro i j ⟨a,ha⟩
    rw [helfLowerAction,helfLowerAction] at ha
    have ha₁ : a = 1 := by
      have h := congrFun ha (0 : Fin 2)
      exact mul_right_cancel₀ hv₀ (by simpa using h.symm)
    apply hs
    apply (algebraMap K (AlgebraicClosure K)).injective
    apply mul_right_cancel₀ hv₀
    have h := congrFun ha (1 : Fin 2)
    simpa [ha₁,hv₁] using h
  · apply aux (fun i => helfUpper (s i))
    rintro i j ⟨a,ha⟩
    rw [helfUpperAction,helfUpperAction] at ha
    have ha₁ : a = 1 := by
      have h := congrFun ha (1 : Fin 2)
      exact mul_right_cancel₀ hv₁ (by simpa using h.symm)
    apply hs
    apply (algebraMap K (AlgebraicClosure K)).injective
    apply mul_right_cancel₀ hv₁
    have h := congrFun ha (0 : Fin 2)
    simpa [ha₁] using h

private lemma helfSimultaneousAvoidance {K : Type} [Field K] (s : Fin 4 → K)
    (hs : Function.Injective s) (v : Fin 2 → HelfClosureVectors K) (hv : ∀ i, v i ≠ 0) :
    ∃ g : HelfSL K, ∀ i j, ¬ ∃ a : AlgebraicClosure K, helfSLAction g (v i) = a • v j := by
  classical
  by_contra! h
  let ρ : HelfSL K →* _ := helfSLAction (K := K)
  let H (p : Fin 2 × Fin 2) := helfFixesLine ρ (v p.1) (hv p.1)
  let Q (p : Fin 2 × Fin 2) (a : HelfSL K) := ∃ c : AlgebraicClosure K, ρ a (v p.1) = c • v p.2
  let rep (p : Fin 2 × Fin 2) : HelfSL K :=
    if p.1 = p.2 then 1 else if he : ∃ a, Q p a then he.choose else 1
  have hr (p : Fin 2 × Fin 2) (he : ∃ a, Q p a) : Q p (rep p) := by
    by_cases hd : p.1 = p.2
    · refine ⟨1,?_⟩
      simp [rep,hd]
    · simpa [rep,hd,he] using he.choose_spec
  have hin (p : Fin 2 × Fin 2) (a : HelfSL K) (ha : Q p a) :
      a ∈ rep p • (H p : Set (HelfSL K)) := by
    obtain ⟨c,hc⟩ := ha
    obtain ⟨e,he⟩ := hr p ⟨a,c,hc⟩
    have hne : e ≠ 0 := by
      intro hz
      apply hv p.1
      apply (ρ (rep p)).injective
      simp [he,hz]
    have ht : (rep p)⁻¹*a ∈ H p := by
      refine ⟨c/e,?_⟩
      apply (ρ (rep p)).injective
      have heq : ρ (rep p) (ρ ((rep p)⁻¹*a) (v p.1)) = ρ a (v p.1) := by
        rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]
      rw [heq,hc,map_smul,he,smul_smul,div_mul_cancel₀ _ hne]
    exact ⟨_,ht,mul_inv_cancel_left _ _⟩
  have hcover : ⋃ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), rep p • (H p : Set (HelfSL K)) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_univ, iff_true]
    obtain ⟨i,j,c,hc⟩ := h a
    exact ⟨(i,j),hin (i,j) a ⟨c,hc⟩⟩
  have low := Subgroup.one_le_sum_inv_index_of_leftCoset_cover hcover
  let weight (p : Fin 2 × Fin 2) := ((H p).index : ℚ)⁻¹
  have hb (p : Fin 2 × Fin 2) : weight p ≤ (4 : ℚ)⁻¹ := by
    rcases helfFourCosets s hs (v p.1) (hv p.1) with he | he
    · simp [weight,H,ρ,he]
    · have h : (4 : ℚ) ≤ (H p).index := by exact_mod_cast he
      simpa [weight,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 4) h
  have hsum : ∑ p : Fin 2 × Fin 2, weight p = 1 := by
    apply le_antisymm _ low
    calc
      _ ≤ ∑ _p : Fin 2 × Fin 2, (4 : ℚ)⁻¹ := Finset.sum_le_sum (fun p _ => hb p)
      _ = _ := by norm_num
  have hfinite (p : Fin 2 × Fin 2) : (H p).FiniteIndex := by
    constructor
    intro hz
    have hp : weight p < (4 : ℚ)⁻¹ := by norm_num [weight,hz]
    have hs' : ∑ q : Fin 2 × Fin 2, weight q < ∑ _q : Fin 2 × Fin 2, (4 : ℚ)⁻¹ :=
      Finset.sum_lt_sum (fun q _ => hb q) ⟨p,Finset.mem_univ _,hp⟩
    norm_num [hsum] at hs'
  have hd := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one hcover hsum
  let p : Fin 2 × Fin 2 := (0,0)
  let q : Fin 2 × Fin 2 := (1,1)
  have hp : p ∈ (Finset.univ.filter (fun i => (H i).FiniteIndex) : Finset (Fin 2 × Fin 2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfinite p⟩
  have hq : q ∈ (Finset.univ.filter (fun i => (H i).FiniteIndex) : Finset (Fin 2 × Fin 2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfinite q⟩
  have hn : p ≠ q := by decide
  have hd' := hd hp hq hn
  exact Set.disjoint_left.mp hd' (hin p 1 ⟨1,by simp [p]⟩) (hin q 1 ⟨1,by simp [q]⟩)

set_option maxHeartbeats 1300000 in
theorem prove_claim_28 : claim_28 := by
  obtain ⟨η,hη,k,he⟩ := prove_claim_27 4 4
  refine ⟨k,?_⟩
  intro K _ _ A hA hs b
  classical
  obtain ⟨s,hs⟩ := hs
  let L := AlgebraicClosure K
  let v : Fin 2 → HelfClosureVectors K := b
  have hv (i : Fin 2) : v i ≠ 0 := b.ne_zero i
  let ρ : HelfSL K →* (Fin 2 → HelfClosureVectors K) ≃ₗ[L] (Fin 2 → HelfClosureVectors K) :=
    { toFun := fun g => LinearEquiv.piCongrRight (fun _ => helfSLAction g)
      map_one' := by ext u i j; simp
      map_mul' := by intro a c; ext u i j; simp }
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let W (t : Fin 4) : Submodule L (Fin 2 → HelfClosureVectors K) :=
    (show (Fin 2 → HelfClosureVectors K) →ₗ[L] L from
      { toFun := fun q => v (e t).2 0*q (e t).1 1-v (e t).2 1*q (e t).1 0
        map_add' := by intro x y; dsimp; ring
        map_smul' := by intro a q; dsimp; ring }).ker
  have hchar (t : Fin 4) (g : HelfSL K) :
      ρ g v ∈ W t ↔ ∃ a : L, helfSLAction g (v (e t).1) = a • v (e t).2 :=
    helfLineEq (v (e t).2) _ (hv (e t).2)
  obtain ⟨g,hg⟩ := helfSimultaneousAvoidance s hs v hv
  have hpr (t : Fin 4) : W t ≠ ⊤ := by
    intro heq
    exact hg _ _ ((hchar t g).mp (by simp [heq]))
  have hgo : ∃ y ∈ helfOrbitPoint ρ A v, ∀ t, y ∉ W t := by
    refine ⟨ρ g v,⟨g,by simp [hA],rfl⟩,fun t ht => hg _ _ ((hchar t g).mp ht)⟩
  have hd : Module.finrank L (Fin 2 → HelfClosureVectors K) = 4 := by
    change Module.finrank (AlgebraicClosure K) (Fin 2 → Fin 2 → AlgebraicClosure K) = 4
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  have hvo : v ∈ helfOrbitPoint ρ A v := ⟨1,one_mem _,by simp⟩
  obtain ⟨S,hS,hcard,hSgood⟩ := he _ _ _ hd ρ W hpr A v hgo v hvo
  have hone := le_trans (le_max_left 1 (η*(A.card:ℝ))) hcard
  have hSpos : 0 < S.card := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hone)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hSpos
  refine ⟨a,hS ha,fun i j c hc => ?_⟩
  apply hSgood a ha (e.symm (i,j))
  apply (hchar _ _).mpr
  refine ⟨c,?_⟩
  simpa [v,helfSLAction_apply] using hc

def claim_42 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset G),
      A.Nonempty → A⁻¹ = A → Subgroup.closure (A : Set G) = ⊤ →
      ∀ n : ℕ, 0 < n →
        helfUniformDistance (helfWalk (helfCayleyWalkWeight A) 1 n) ≤ 1/2 →
        ∃ m : ℕ, 0 < m ∧ m ≤ C*n ∧
          helfUniformDistance (helfWalk (helfCayleyWalkWeight A) 1 m) ≤ 1/1000000

private lemma helfWalk_convolution {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (w : G → ℝ) (m n : ℕ) (x : G) :
    helfWalk w 1 (m+n) x = ∑ y, helfWalk w 1 m (y⁻¹*x) * helfWalk w 1 n y := by
  induction m generalizing x with
  | zero =>
    have h (y : G) : y⁻¹*x = 1 ↔ y = x := by
      rw [inv_mul_eq_iff_eq_mul,mul_one]
      exact eq_comm
    simp [helfWalk, h, ite_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change (∑ v, w (v⁻¹*x)*helfWalk w 1 (m+n) v) =
      ∑ y, (∑ z, w (z⁻¹*(y⁻¹*x))*helfWalk w 1 m z) * helfWalk w 1 n y
    simp_rw [ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp_rw [Finset.sum_mul]
    exact (Equiv.sum_comp (Equiv.mulLeft y)
      (fun z => w (z⁻¹*x)*(helfWalk w 1 m (y⁻¹*z)*helfWalk w 1 n y))).symm.trans
      (by simp [mul_assoc])

private lemma helfUniformDistance_mul {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) (ht : (∑ g, w g) = 1) (m n : ℕ) :
    helfUniformDistance (helfWalk w 1 (m+n)) ≤
      helfUniformDistance (helfWalk w 1 m)*helfUniformDistance (helfWalk w 1 n) := by
  let u := 1/(Fintype.card G : ℝ)
  let f := helfWalk w 1 m
  let g := helfWalk w 1 n
  have hf : (∑ x, f x) = 1 := (prove_claim_40 G w hw ht 1 m).2
  have hg : (∑ x, g x) = 1 := (prove_claim_40 G w hw ht 1 n).2
  have hq : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu : (∑ _x : G, u) = 1 := by simp [u,hq]
  have hperm (x : G) : (∑ y, f (y⁻¹*x)) = 1 :=
    (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight x)) f).trans hf
  have hc (x : G) : helfWalk w 1 (m+n) x - u =
      ∑ y, (f (y⁻¹*x)-u)*(g y-u) := by
    rw [helfWalk_convolution]
    change (∑ y, f (y⁻¹*x)*g y) - u = _
    simp only [sub_mul,mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hperm,hg,hu]
    ring
  unfold helfUniformDistance
  change (∑ x, |helfWalk w 1 (m+n) x-u|) ≤ (∑ x, |f x-u|)*(∑ y, |g y-u|)
  simp only [hc]
  calc
    _ ≤ ∑ x, ∑ y, |(f (y⁻¹*x)-u)*(g y-u)| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      simp only [abs_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hper (y : G) : (∑ x, |f (y⁻¹*x)-u|) = ∑ x, |f x-u| :=
        Equiv.sum_comp (Equiv.mulLeft y⁻¹) (fun x => |f x-u|)
      simp_rw [hper,Finset.mul_sum]

theorem prove_claim_42 : claim_42 := by
  classical
  refine ⟨20,by decide,?_⟩
  intro G _ _ _ A hA _ _ n hn hn'
  let w := helfCayleyWalkWeight A
  have hApos : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hw (x : G) : 0 ≤ w x := by
    dsimp [w,helfCayleyWalkWeight]
    split <;> split <;> positivity
  have hsum : (∑ x, w x) = 1 := by
    simp only [w,helfCayleyWalkWeight,Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter (fun g : G => g = 1)) = {1} by ext x; simp]
    rw [Finset.card_singleton,Nat.cast_one,one_mul]
    field_simp
    ring
  have powBound (k : ℕ) (hk : 0 < k) :
      helfUniformDistance (helfWalk w 1 (k*n)) ≤ (1/2 : ℝ)^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk₀ : k = 0
      · subst k
        simpa using hn'
      rw [Nat.succ_mul,pow_succ]
      apply (helfUniformDistance_mul w hw hsum _ _).trans
      exact mul_le_mul (ih (Nat.pos_of_ne_zero hk₀)) hn'
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  exact ⟨20*n, by positivity,le_rfl,(powBound 20 (by decide)).trans (by norm_num)⟩

abbrev HelfProjective (p : ℕ) :=
  HelfGroup p ⧸ Subgroup.center (HelfGroup p)

def claim_2 : Prop := by
  let SL (p : {p : ℕ // p.Prime}) := HelfGroup p.val
  let PSL (p : {p : ℕ // p.Prime}) := HelfProjective p.val
  letI (p : {p : ℕ // p.Prime}) : NeZero p.val := ⟨p.property.ne_zero⟩
  exact (∃ C c : ℝ, 0 < C ∧ ∀ p : {p : ℕ // p.Prime}, ∀ A : Set (SL p),
      Subgroup.closure A = ⊤ →
        helfWordDiameterBound A (C * (Real.log (Nat.card (SL p) : ℝ))^c)) ↔
    (∃ C c : ℝ, 0 < C ∧ ∀ p : {p : ℕ // p.Prime}, ∀ A : Set (PSL p),
      Subgroup.closure A = ⊤ →
        helfWordDiameterBound A (C * (Real.log (Nat.card (PSL p) : ℝ))^c))

private def helfIntegralUpper (a : ℤ) : HelfSL ℤ :=
  ⟨!![1,a;0,1],by simp [Matrix.det_fin_two_of]⟩

private def helfIntegralLower (a : ℤ) : HelfSL ℤ :=
  ⟨!![1,0;a,1],by simp [Matrix.det_fin_two_of]⟩

private def helfPairReduction (p : ℕ) (a : ℤ) : Set (HelfGroup p) :=
  helfReduction p '' (insert (helfIntegralUpper a) ({helfIntegralLower a} : Set (HelfSL ℤ)))

def claim_46 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    IsFreeGroup (Subgroup.closure (helfPairReduction p 1)) ∧
    IsFreeGroup (Subgroup.closure (helfPairReduction p 3))

private lemma helfUpper_zero {K : Type} [Field K] : helfUpper (0 : K) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [helfUpper]

private lemma helfUpper_pow {K : Type} [Field K] (x : K) (n : ℕ) :
    (helfUpper x)^n = helfUpper (n • x) := by
  induction n with
  | zero => simp [helfUpper_zero]
  | succ n ih => rw [pow_succ,ih,succ_nsmul,helfUpper_add]

set_option maxHeartbeats 1600000 in
theorem refute_claim_46 : ¬ claim_46 := by
  intro h
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S := Subgroup.closure (helfPairReduction 5 1)
  letI : IsFreeGroup S := (h 5 (by decide) (by decide)).1
  let u : S := ⟨helfReduction 5 (helfIntegralUpper 1),
    Subgroup.subset_closure ⟨_, Set.mem_insert _ _, rfl⟩⟩
  let f := IsFreeGroup.toFreeGroup S
  have hu : u.val = helfUpper (1 : ZMod 5) := by
    apply Subtype.ext
    change (helfIntegralUpper 1).val.map (Int.castRingHom (ZMod 5)) = (helfUpper (1 : ZMod 5)).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [helfIntegralUpper,helfUpper]
  have hPow : u^5 = 1 := by
    apply Subtype.ext
    change u.val^5 = 1
    have hz : 5 • (1 : ZMod 5) = 0 := by decide
    rw [hu,helfUpper_pow,hz,helfUpper_zero]
  have hOne : u ≠ 1 := by
    intro he
    have he := congrArg (fun g : S => g.val.val 0 1) he
    change u.val.val 0 1 = (1 : HelfGroup 5).val 0 1 at he
    rw [hu] at he
    exact (one_ne_zero : (1 : ZMod 5) ≠ 0) (by simpa [helfUpper] using he)
  have hp : (f u)^5 = (f 1)^5 := by rw [←map_pow,←map_pow,hPow,one_pow]
  exact hOne (f.injective (pow_left_injective (by decide : 5 ≠ 0) hp))

def claim_7 : Prop :=
  ∀ A : Set (HelfSL ℤ), IsFreeGroup (Subgroup.closure A) →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
      let B := helfReduction p '' A
      Subgroup.closure B = ⊤ → helfWordDiameterBound B (C * Real.log (p : ℝ))

open scoped Pointwise

private abbrev HelfPerm (n : ℕ) := Equiv.Perm (Fin (n+2))

private def helfFixesZero (n : ℕ) : Subgroup (HelfPerm n) where
  carrier := {f | f 0 = 0}
  one_mem' := rfl
  mul_mem' := fun h₁ h₂ => by simp only [Set.mem_setOf_eq,Equiv.Perm.mul_apply] at *; rw [h₂,h₁]
  inv_mem' := fun {f} hf => by
    change f 0 = 0 at hf
    exact (Equiv.symm_apply_eq f).2 hf.symm

private noncomputable def helfPointStabilizer (n : ℕ) : Finset (HelfPerm n) := by
  classical
  exact Finset.univ.filter (fun g => g ∈ helfFixesZero n)

private def helfSwap01 (n : ℕ) : HelfPerm n := Equiv.swap 0 1

private lemma helfPointStabilizer_mem {n : ℕ} (g : HelfPerm n) :
    g ∈ helfPointStabilizer n ↔ g 0 = 0 := by
  classical
  rw [helfPointStabilizer, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

private lemma helfDoubleCosetLarge (n : ℕ) :
    (n+1)*(helfPointStabilizer n).card ≤
      (helfPointStabilizer n * {helfSwap01 n} * helfPointStabilizer n).card := by
  classical
  let H := helfPointStabilizer n
  let q := helfSwap01 n
  let I := (Finset.univ : Finset (Fin (n+2))).erase 0
  let f (x : Fin (n+2) × HelfPerm n) : HelfPerm n := Equiv.swap 1 x.1 * q * x.2
  have hmap : Set.MapsTo f (↑(I.product H) : Set _) (↑(H*{q}*H) : Set _) := by
    intro x hx
    have hx' := Finset.mem_product.mp hx
    have hi := Finset.ne_of_mem_erase hx'.1
    have hswap : Equiv.swap 1 x.1 ∈ H := by
      apply (helfPointStabilizer_mem _).2
      exact Equiv.swap_apply_of_ne_of_ne (by simp) hi.symm
    exact Finset.mul_mem_mul (Finset.mul_mem_mul hswap (Finset.mem_singleton_self q)) hx'.2
  have hzero (x : Fin (n+2) × HelfPerm n) (hx : x ∈ I.product H) : f x 0 = x.1 := by
    have hfix := (helfPointStabilizer_mem x.2).1 (Finset.mem_product.mp hx).2
    simp [f,Equiv.Perm.mul_apply,hfix,q,helfSwap01]
  have hinj : Set.InjOn f (↑(I.product H) : Set _) := by
    intro x hx y hy h
    have hxy : x.1 = y.1 := by rw [← hzero x hx,← hzero y hy,h]
    apply Prod.ext hxy
    apply mul_left_cancel (a := Equiv.swap 1 x.1 * q)
    simpa [f, hxy] using h
  have h := Finset.card_le_card_of_injOn f hmap hinj
  have hi : I.card = n+1 := by simp [I]
  change (I ×ˢ H).card ≤ (H * {q} * H).card at h
  rw [Finset.card_product,hi] at h
  exact h

private lemma helfCoset_self_distance {G : Type} [Group G] [DecidableEq G]
    (H : Subgroup G) (B : Finset G) (hB : (B : Set G) = H) (g : G) :
    let A := B.image (fun h => g*h)
    helfRuzsaDistance A A = 0 := by
  intro A
  have hm (x : G) : x ∈ B ↔ x ∈ H := by
    change x ∈ (B : Set G) ↔ _
    rw [hB]
    rfl
  have heq : A/A = B.image (fun h => g*h*g⁻¹) := by
    ext x
    rw [Finset.mem_div,Finset.mem_image]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨r*s⁻¹,(hm _).2 (H.mul_mem ((hm _).1 hr) (H.inv_mem ((hm _).1 hs))),
        by rw [div_eq_mul_inv]; group⟩
    · rintro ⟨r,hr,rfl⟩
      refine ⟨g*r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,g,?_,?_⟩
      · exact Finset.mem_image.mpr ⟨1,(hm _).2 H.one_mem,by simp⟩
      · exact div_eq_mul_inv _ _
  have hi : A.card = B.card := Finset.card_image_of_injective _ (mul_right_injective g)
  have hj : (A/A).card = B.card := by
    rw [heq]
    exact Finset.card_image_of_injective _ (fun x y e => mul_left_cancel (mul_right_cancel e))
  have hb : 0 < (B.card : ℝ) := by
    exact_mod_cast (show B.Nonempty from ⟨1, (hm _).2 H.one_mem⟩).card_pos
  simp [helfRuzsaDistance,hi,hj,Real.sqrt_mul_self hb.le,ne_of_gt hb]

def claim_14 : Prop := by
  classical
  exact ∀ R : ℝ, ∃ n : ℕ,
    let H := helfPointStabilizer n
    let g := helfSwap01 n
    let A := H.image (fun h => g*h)
    helfRuzsaDistance A A = 0 ∧ R < helfRuzsaDistance A A⁻¹

theorem prove_claim_14 : claim_14 := by
  classical
  intro R
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp R)
  refine ⟨n, ?_, ?_⟩
  · exact helfCoset_self_distance (helfFixesZero n) (helfPointStabilizer n)
      (by ext; simp [helfPointStabilizer,helfFixesZero]) (helfSwap01 n)
  let H := helfPointStabilizer n
  let g := helfSwap01 n
  let A := H.image (fun h => g*h)
  have hcard : A.card = H.card := Finset.card_image_of_injective _ (mul_right_injective g)
  have heq : A*A = (H*{g}*H).image (fun x => g*x) := by
    ext y
    rw [Finset.mem_mul,Finset.mem_image]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨r*g*s, Finset.mul_mem_mul (Finset.mul_mem_mul hr (Finset.mem_singleton_self g)) hs, by group⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,s,hs,rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨r,hr,v,hv,rfl⟩ := Finset.mem_mul.mp hu
      have hv' := Finset.mem_singleton.mp hv
      subst v
      exact ⟨g*r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,g*s,Finset.mem_image.mpr ⟨s,hs,rfl⟩,by group⟩
  have hlower : (n+1)*A.card ≤ (A*A).card := by
    rw [hcard,heq,Finset.card_image_of_injective _ (mul_right_injective g)]
    exact helfDoubleCosetLarge n
  have hA : 0 < (A.card : ℝ) := by
    rw [hcard]
    exact_mod_cast (show H.Nonempty from ⟨1,(helfPointStabilizer_mem 1).2 rfl⟩).card_pos
  have hn' : Real.exp R < (n:ℝ)+1 := by linarith
  have hle : (n:ℝ)+1 ≤ ((A*A).card : ℝ) / A.card :=
    (le_div_iff₀ hA).2 (by exact_mod_cast hlower)
  change R < helfRuzsaDistance A A⁻¹
  simp only [helfRuzsaDistance,Finset.card_inv,div_eq_mul_inv A A⁻¹,inv_inv,Real.sqrt_mul_self hA.le]
  calc
    R = Real.log (Real.exp R) := (Real.log_exp _).symm
    _ < Real.log (((A*A).card : ℝ) / A.card) :=
      Real.strictMonoOn_log (Real.exp_pos R) ((Real.exp_pos R).trans (hn'.trans_le hle)) (hn'.trans_le hle)

def helfNotAbelian (G : Type) [Group G] : Prop := ∃ u v : G, u*v ≠ v*u

def helfIsSubgroup {G : Type} [Group G] (H : Finset G) : Prop :=
  1 ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u*v ∈ H) ∧ (∀ u ∈ H, u⁻¹ ∈ H)

def helfLargeTripling : Prop := by
  classical
  exact ∀ m : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : DecidableEq G),
    helfNotAbelian G ∧ ∃ (H : Finset G) (g : G), helfIsSubgroup H ∧ m ≤ H.card ∧ g ∉ H ∧
      let A := insert g H
      m*A.card ≤ (H*{g}*H).card ∧ H*{g}*H ⊆ A*A*A

def claim_15 : Prop := by
  classical
  exact (∃ B : ℕ, ∀ (G : Type) [Group G], helfNotAbelian G →
    ∀ (H : Finset G) (g : G), helfIsSubgroup H → B ≤ H.card →
    let A := insert g H
    (A*A).card ≤ 3*H.card+1 ∧ 3*H.card+1 < 3*A.card ∧ H*{g}*H ⊆ A*A*A) ∧
    helfLargeTripling

theorem helfOutsideBound {G : Type} [Group G] [DecidableEq G]
    (H : Finset G) (g : G) (hH : helfIsSubgroup H) (hg : g ∉ H) :
    let A := insert g H
    (A*A).card ≤ 3*H.card+1 ∧ 3*H.card+1 < 3*A.card ∧ H*{g}*H ⊆ A*A*A := by
  let A := insert g H
  have hclosed := hH.2.1
  let U := insert (g*g) ((H ∪ H.image (fun h => g*h)) ∪ H.image (fun h => h*g))
  have hdouble : A*A ⊆ U := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
    rcases Finset.mem_insert.mp hu with huv | hu
    · subst u
      rcases Finset.mem_insert.mp hv with hvg | hv
      · subst v
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
    · rcases Finset.mem_insert.mp hv with hvg | hv
      · subst v
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (hclosed u hu v hv)))
  have hU : U.card ≤ 3*H.card+1 := by
    unfold U
    have h₁ := Finset.card_insert_le (a := g*g)
      (s := (H ∪ H.image (fun h => g*h)) ∪ H.image (fun h => h*g))
    have h₂ := Finset.card_union_le (H ∪ H.image (fun h => g*h)) (H.image (fun h => h*g))
    have h₃ := Finset.card_union_le H (H.image (fun h => g*h))
    rw [Finset.card_image_of_injective _ (mul_right_injective g)] at h₃
    rw [Finset.card_image_of_injective _ (mul_left_injective g)] at h₂
    omega
  have htriple : H*{g}*H ⊆ A*A*A := by
    have hH : H ⊆ A := Finset.subset_insert _ _
    have hgA : ({g} : Finset G) ⊆ A :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    exact Finset.mul_subset_mul (Finset.mul_subset_mul hH hgA) hH
  refine ⟨(Finset.card_le_card hdouble).trans hU, ?_, htriple⟩
  · change 3*H.card+1 < 3*A.card
    unfold A
    rw [Finset.card_insert_of_notMem hg]
    omega

theorem helfLargeTriplingProof : helfLargeTripling := by
  classical
  intro m
  let n := 2*m+1
  let H := helfPointStabilizer n
  let g := helfSwap01 n
  have hH : helfIsSubgroup H := by
    have hm (u : HelfPerm n) : u ∈ H ↔ u ∈ helfFixesZero n :=
      helfPointStabilizer_mem u
    exact ⟨(hm 1).2 (helfFixesZero n).one_mem,
      fun x hx y hy => (hm _).2 ((helfFixesZero n).mul_mem ((hm _).1 hx) ((hm _).1 hy)),
      fun x hx => (hm _).2 ((helfFixesZero n).inv_mem ((hm _).1 hx))⟩
  have hg : g ∉ H := by
    rw [helfPointStabilizer_mem]
    simp [g,helfSwap01]
  have hl : n+1 ≤ H.card := by
    let f (i : Fin (n+1)) : HelfPerm n := Equiv.swap 1 i.succ
    have hi : Function.Injective f := by
      intro x y h
      have he := congrArg (fun a : HelfPerm n => a 1) h
      simpa [f] using he
    have hs : Finset.univ.image f ⊆ H := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (helfPointStabilizer_mem _).2 (Equiv.swap_apply_of_ne_of_ne
        (by simp) (Fin.succ_ne_zero i).symm)
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hs
  have hbig : m*(insert g H).card ≤ (H*{g}*H).card := by
    rw [Finset.card_insert_of_notMem hg]
    apply le_trans _ (helfDoubleCosetLarge n)
    dsimp [n] at *
    nlinarith
  have hnc : helfNotAbelian (HelfPerm n) := by
    let b : Fin (n+2) := ⟨2,by unfold n; omega⟩
    have hb : b ≠ 0 := fun h => by have hh := congrArg Fin.val h; simp [b] at hh
    have hb' : b ≠ 1 := fun h => by have hh := congrArg Fin.val h; simp [b] at hh
    refine ⟨g, Equiv.swap 1 b, ?_⟩
    intro he
    have h := congrArg (fun u : HelfPerm n => u 0) he
    simp [g, helfSwap01, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (show (0 : Fin (n+2)) ≠ 1 by simp) hb.symm, hb'.symm] at h
  refine ⟨HelfPerm n, inferInstance, inferInstance, inferInstance, hnc, H, g, hH, ?_, hg, hbig,
    (helfOutsideBound H g hH hg).2.2⟩
  unfold n at hl
  omega

theorem refute_claim_15 : ¬ claim_15 := by
  classical
  rintro ⟨⟨B, bound⟩, _⟩
  obtain ⟨G, inst, fin, dec, hn, H, g, hH, hB, _⟩ := helfLargeTriplingProof B
  have heq : dec = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst dec
  have h := (bound G hn H 1 hH hB).2.1
  change 3*H.card+1 < 3*(insert (1 : G) H).card at h
  rw [Finset.insert_eq_of_mem hH.1] at h
  omega

def claim_37 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), A.Nonempty →
    (¬ ∃ H : Subgroup G, (A : Set G) = H) → A.card+1 ≤ (A ∪ A*A).card

theorem prove_claim_37 : claim_37 := by
  intro G _ _ A hA hproper
  by_contra! h
  have hsub : A ⊆ A ∪ A*A := Finset.subset_union_left
  have heq : A = A ∪ A*A := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmul (x y : G) (hx : x ∈ A) (hy : y ∈ A) : x*y ∈ A := by
    rw [heq]
    exact Finset.mem_union_right _ (Finset.mul_mem_mul hx hy)
  have htranslate (x : G) (hx : x ∈ A) : A.image (fun y => x*y) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact hmul x y hx hy
    · rw [Finset.card_image_of_injective _ (mul_right_injective x)]
  obtain ⟨x,hx⟩ := hA
  have h1 : (1 : G) ∈ A := by
    have hmem := hx
    rw [← htranslate x hx] at hmem
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hmem
    have e : y = 1 := mul_left_cancel (he.trans (mul_one x).symm)
    exact e ▸ hy
  have hinv (x : G) (hx : x ∈ A) : x⁻¹ ∈ A := by
    have hmem := h1
    rw [← htranslate x hx] at hmem
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hmem
    have e : y = x⁻¹ := mul_left_cancel (he.trans (mul_inv_cancel x).symm)
    exact e ▸ hy
  exact hproper ⟨{
    carrier := A
    mul_mem' := fun hx hy => hmul _ _ hx hy
    inv_mem' := fun hx => hinv _ hx
    one_mem' := h1
  },rfl⟩

open Finset

open scoped Pointwise

lemma helfBSG_double_markov_refinement {α β : Type*}
    (X : Finset α) (Y : Finset β) (f : α → β → ℝ) (M θ : ℝ) :
    0 ≤ M → 0 ≤ θ → θ ≤ 1 → X.Nonempty → Y.Nonempty →
    (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ f x y) →
    (∀ x ∈ X, ∀ y ∈ Y, f x y ≤ M) →
    θ * M * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ x ∈ X, ∑ y ∈ Y, f x y →
    ∃ Xs : Finset α, ∃ Ys : Finset β, Xs ⊆ X ∧ Ys ⊆ Y ∧
      (θ / 2) * (X.card : ℝ) ≤ (Xs.card : ℝ) ∧
      (θ / 4) * (Y.card : ℝ) ≤ (Ys.card : ℝ) ∧
      (θ / 4) * M * (X.card : ℝ) * (Y.card : ℝ) ≤
        ∑ x ∈ Xs, ∑ y ∈ Ys, f x y := by
  classical
  intro hM hθ hθ1 hX hY hf_nn hf_ub hlower

  set rowSum : α → ℝ := fun x ↦ ∑ y ∈ Y, f x y with hrowSum_def
  set X' : Finset α := X.filter (fun x ↦ (θ / 2) * M * (Y.card : ℝ) ≤ rowSum x)
    with hX'_def
  have hX'_sub : X' ⊆ X := Finset.filter_subset _ _

  have hrowSum_le : ∀ x ∈ X, rowSum x ≤ M * (Y.card : ℝ) := by
    intro x hx
    have : ∑ y ∈ Y, f x y ≤ ∑ _y ∈ Y, M := by
      refine Finset.sum_le_sum fun y hy ↦ hf_ub x hx y hy
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at this
    exact this

  have hXR_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hYR_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hXR_nn : (0 : ℝ) ≤ (X.card : ℝ) := le_of_lt hXR_pos
  have hYR_nn : (0 : ℝ) ≤ (Y.card : ℝ) := le_of_lt hYR_pos

  have hSplit_X :
      ∑ x ∈ X, rowSum x = (∑ x ∈ X', rowSum x) + ∑ x ∈ X \ X', rowSum x := by
    rw [← Finset.sum_sdiff hX'_sub]; ring

  have hRare_X : ∑ x ∈ X \ X', rowSum x ≤
      ((X \ X').card : ℝ) * ((θ / 2) * M * (Y.card : ℝ)) := by
    rw [show ((X \ X').card : ℝ) * ((θ / 2) * M * (Y.card : ℝ)) =
              ∑ _x ∈ X \ X', ((θ / 2) * M * (Y.card : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.mem_sdiff, hX'_def, Finset.mem_filter] at hx
    by_contra hgt
    push Not at hgt
    exact hx.2 ⟨hx.1, le_of_lt hgt⟩

  have hPop_X_le : ∑ x ∈ X', rowSum x ≤ (X'.card : ℝ) * (M * (Y.card : ℝ)) := by
    rw [show (X'.card : ℝ) * (M * (Y.card : ℝ)) =
              ∑ _x ∈ X', (M * (Y.card : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun x hx ↦ hrowSum_le x (hX'_sub hx)

  have hTotal_lb : θ * M * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ x ∈ X, rowSum x := by
    simpa [rowSum] using hlower

  have hMass_X' :
      (θ / 2) * M * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ x ∈ X', rowSum x := by
    have hsdiff_le_X : ((X \ X').card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h_θM_nn : (0 : ℝ) ≤ (θ / 2) * M * (Y.card : ℝ) := by
      have : 0 ≤ θ / 2 := by linarith
      have : 0 ≤ θ / 2 * M := mul_nonneg this hM
      nlinarith [this, hYR_nn]
    have hRare_X' : ∑ x ∈ X \ X', rowSum x ≤ (X.card : ℝ) * ((θ / 2) * M * (Y.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hsdiff_le_X h_θM_nn
      linarith [hRare_X]
    nlinarith [hSplit_X, hTotal_lb, hRare_X']

  by_cases hM0 : M = 0
  ·
    refine ⟨X, Y, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_⟩
    ·
      nlinarith [hXR_nn, hθ, hθ1]
    ·
      nlinarith [hYR_nn, hθ, hθ1]
    ·
      have hzero : ∑ x ∈ X, ∑ y ∈ Y, f x y = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        refine Finset.sum_eq_zero ?_
        intro y hy
        have h1 := hf_nn x hx y hy
        have h2 := hf_ub x hx y hy
        rw [hM0] at h2
        linarith
      rw [hzero, hM0]
      ring_nf
      exact le_refl 0
  ·
    have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hMY_pos : 0 < M * (Y.card : ℝ) := mul_pos hMpos hYR_pos

    have hX'_card_lb : (θ / 2) * (X.card : ℝ) ≤ (X'.card : ℝ) := by
      have h1 : (θ / 2) * M * (X.card : ℝ) * (Y.card : ℝ) ≤
                (X'.card : ℝ) * (M * (Y.card : ℝ)) := le_trans hMass_X' hPop_X_le
      have hMY_ne : M * (Y.card : ℝ) ≠ 0 := ne_of_gt hMY_pos

      have heq : (θ / 2) * M * (X.card : ℝ) * (Y.card : ℝ) =
                 ((θ / 2) * (X.card : ℝ)) * (M * (Y.card : ℝ)) := by ring
      rw [heq] at h1
      exact le_of_mul_le_mul_right h1 hMY_pos

    set colSum : β → ℝ := fun y ↦ ∑ x ∈ X', f x y with hcolSum_def
    set Y' : Finset β := Y.filter (fun y ↦ (θ / 4) * M * (X.card : ℝ) ≤ colSum y)
      with hY'_def
    have hY'_sub : Y' ⊆ Y := Finset.filter_subset _ _

    have hcolSum_le : ∀ y ∈ Y, colSum y ≤ M * (X.card : ℝ) := by
      intro y hy
      have : ∑ x ∈ X', f x y ≤ ∑ _x ∈ X', M := by
        refine Finset.sum_le_sum fun x hx ↦ hf_ub x (hX'_sub hx) y hy
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at this
      have hX'_le_X : (X'.card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hX'_sub
      have hMnn : 0 ≤ M := hM
      have hbound : M * (X'.card : ℝ) ≤ M * (X.card : ℝ) :=
        mul_le_mul_of_nonneg_left hX'_le_X hMnn
      linarith [this]

    have hSumCol : ∑ y ∈ Y, colSum y = ∑ x ∈ X', rowSum x := by
      simp only [colSum, rowSum]
      rw [Finset.sum_comm]

    have hCol_total_lb :
        (θ / 2) * M * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ y ∈ Y, colSum y := by
      rw [hSumCol]; exact hMass_X'

    have hSplit_Y :
        ∑ y ∈ Y, colSum y = (∑ y ∈ Y', colSum y) + ∑ y ∈ Y \ Y', colSum y := by
      rw [← Finset.sum_sdiff hY'_sub]; ring

    have hRare_Y : ∑ y ∈ Y \ Y', colSum y ≤
        ((Y \ Y').card : ℝ) * ((θ / 4) * M * (X.card : ℝ)) := by
      rw [show ((Y \ Y').card : ℝ) * ((θ / 4) * M * (X.card : ℝ)) =
                ∑ _y ∈ Y \ Y', ((θ / 4) * M * (X.card : ℝ)) by
        rw [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [Finset.mem_sdiff, hY'_def, Finset.mem_filter] at hy
      by_contra hgt
      push Not at hgt
      exact hy.2 ⟨hy.1, le_of_lt hgt⟩

    have hPop_Y_le : ∑ y ∈ Y', colSum y ≤ (Y'.card : ℝ) * (M * (X.card : ℝ)) := by
      rw [show (Y'.card : ℝ) * (M * (X.card : ℝ)) =
                ∑ _y ∈ Y', (M * (X.card : ℝ)) by
        rw [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun y hy ↦ hcolSum_le y (hY'_sub hy)

    have hMX_pos : 0 < M * (X.card : ℝ) := mul_pos hMpos hXR_pos
    have hY'_card_lb : (θ / 4) * (Y.card : ℝ) ≤ (Y'.card : ℝ) := by
      have hsdiff_le_Y : ((Y \ Y').card : ℝ) ≤ (Y.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have h_θM_nn : (0 : ℝ) ≤ (θ / 4) * M * (X.card : ℝ) := by
        have h1 : 0 ≤ θ / 4 := by linarith
        nlinarith [h1, hM, hXR_nn]
      have hRare_Y' : ∑ y ∈ Y \ Y', colSum y ≤ (Y.card : ℝ) * ((θ / 4) * M * (X.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hsdiff_le_Y h_θM_nn
        linarith [hRare_Y]

      have hcombined : (θ / 4) * M * (X.card : ℝ) * (Y.card : ℝ) ≤
                       (Y'.card : ℝ) * (M * (X.card : ℝ)) := by
        nlinarith [hSplit_Y, hCol_total_lb, hPop_Y_le, hRare_Y']
      have heq : (θ / 4) * M * (X.card : ℝ) * (Y.card : ℝ) =
                 ((θ / 4) * (Y.card : ℝ)) * (M * (X.card : ℝ)) := by ring
      rw [heq] at hcombined
      exact le_of_mul_le_mul_right hcombined hMX_pos

    have hMass_rect :
        (θ / 4) * M * (X.card : ℝ) * (Y.card : ℝ) ≤
          ∑ x ∈ X', ∑ y ∈ Y', f x y := by

      have hSwap : ∑ x ∈ X', ∑ y ∈ Y', f x y = ∑ y ∈ Y', colSum y :=
        Finset.sum_comm

      have hY'_eq : ∑ y ∈ Y', colSum y =
                    (∑ y ∈ Y, colSum y) - ∑ y ∈ Y \ Y', colSum y := by
        rw [hSplit_Y]; ring

      have hRare_Y'' : ∑ y ∈ Y \ Y', colSum y ≤
          (Y.card : ℝ) * ((θ / 4) * M * (X.card : ℝ)) := by
        have hsdiff_le_Y : ((Y \ Y').card : ℝ) ≤ (Y.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have h_θ4_nn : (0 : ℝ) ≤ θ / 4 := by linarith
        have h_θ4M_nn : (0 : ℝ) ≤ (θ / 4) * M := mul_nonneg h_θ4_nn hM
        have h_θMnX_nn : (0 : ℝ) ≤ (θ / 4) * M * (X.card : ℝ) :=
          mul_nonneg h_θ4M_nn hXR_nn
        have := mul_le_mul_of_nonneg_right hsdiff_le_Y h_θMnX_nn
        linarith [hRare_Y]
      rw [hSwap, hY'_eq]
      linarith [hCol_total_lb, hRare_Y'']

    refine ⟨X', Y', hX'_sub, hY'_sub, hX'_card_lb, hY'_card_lb, hMass_rect⟩

lemma helfBSG_path3_count_le_triple_rep_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B S : Finset G) (E : Finset (G × G)) (hSdef : ∀ p ∈ E, p.1 + p.2 ∈ S)
    (a b : G) :
    (((B ×ˢ A).filter fun q : G × G ↦
        (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℕ)
    ≤ ((S ×ˢ S ×ˢ S).filter
        fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card := by

  set f : G × G → G × G × G := fun q ↦ (a + q.1, q.2 + q.1, q.2 + b) with hf_def
  set src : Finset (G × G) :=
    (B ×ˢ A).filter (fun q : G × G ↦
      (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E) with hsrc_def
  set tgt : Finset (G × G × G) :=
    (S ×ˢ S ×ˢ S).filter (fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b)
    with htgt_def
  apply Finset.card_le_card_of_injOn f
  ·
    intro q hq
    simp only [hsrc_def, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_product] at hq
    obtain ⟨⟨_hq1B, _hq2A⟩, hEab1, hEa1b1, hEa1b⟩ := hq
    have hs1 : a + q.1 ∈ S := hSdef (a, q.1) hEab1
    have hs2 : q.2 + q.1 ∈ S := hSdef (q.2, q.1) hEa1b1
    have hs3 : q.2 + b ∈ S := hSdef (q.2, b) hEa1b
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨hs1, Finset.mem_product.mpr ⟨hs2, hs3⟩⟩
    ·
      show (a + q.1) - (q.2 + q.1) + (q.2 + b) = a + b
      abel
  ·
    intro q₁ _hq₁ q₂ _hq₂ hfeq

    have h1 : a + q₁.1 = a + q₂.1 := by
      have := congrArg Prod.fst hfeq
      simpa [hf_def] using this
    have h3 : q₁.2 + b = q₂.2 + b := by
      have := congrArg (fun p : G × G × G ↦ p.2.2) hfeq
      simpa [hf_def] using this
    have hq1eq : q₁.1 = q₂.1 := add_left_cancel h1
    have hq2eq : q₁.2 = q₂.2 := add_right_cancel h3
    exact Prod.ext hq1eq hq2eq

lemma helfBSG_restricted_sumset_via_multiplicity {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B S : Finset G) (M : ℕ) :
    (∀ a ∈ A, ∀ b ∈ B,
        M ≤ ((S ×ˢ S ×ˢ S).filter
          (fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b)).card) →
    M * (A + B).card ≤ S.card ^ 3 := by
  intro hcover

  set T : G → Finset (G × G × G) :=
    fun v ↦ (S ×ˢ S ×ˢ S).filter (fun p ↦ p.1 - p.2.1 + p.2.2 = v) with hT_def

  have hMle : ∀ v ∈ A + B, M ≤ (T v).card := by
    intro v hv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hv

    have hM_at := hcover a ha b hb

    set T_ab : Finset (G × G × G) :=
      (S ×ˢ S ×ˢ S).filter
        (fun p ↦ p.1 - p.2.1 + p.2.2 = a + b) with hTab_def
    have hT_ab_eq : T_ab = T v := by
      apply Finset.filter_congr
      intro p _
      constructor
      · intro h; rw [h, hab]
      · intro h; rw [h, ← hab]
    have : M ≤ T_ab.card := hM_at
    rw [hT_ab_eq] at this
    exact this

  have hdisj : ((A + B : Finset G) : Set G).PairwiseDisjoint T := by
    intro v _ w _ hvw
    refine Finset.disjoint_filter.mpr ?_
    intro p _ hpv hpw
    exact hvw (hpv ▸ hpw)
  have hSubset : ∀ v ∈ A + B, T v ⊆ S ×ˢ S ×ˢ S := by
    intro v _ p hp
    exact (Finset.mem_filter.mp hp).1

  have hSumCard :
      ∑ v ∈ A + B, (T v).card = ((A + B).biUnion T).card := by
    rw [Finset.card_biUnion]
    intro v hv w hw hvw
    have hpw : ((A + B : Finset G) : Set G).PairwiseDisjoint T := hdisj
    have hv' : v ∈ ((A + B : Finset G) : Set G) := hv
    have hw' : w ∈ ((A + B : Finset G) : Set G) := hw
    exact hpw hv' hw' hvw
  have hSumLeS3 : ∑ v ∈ A + B, (T v).card ≤ (S ×ˢ S ×ˢ S).card := by
    rw [hSumCard]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨v, hv, hpv⟩ := hp
    exact hSubset v hv hpv

  have hML : M * (A + B).card ≤ ∑ v ∈ A + B, (T v).card := by
    have hsum_le : ∑ _v ∈ A + B, M ≤ ∑ v ∈ A + B, (T v).card :=
      Finset.sum_le_sum (fun v hv ↦ hMle v hv)
    have hconst : ∑ _v ∈ A + B, M = (A + B).card * M := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [hconst, mul_comm] at hsum_le
    exact hsum_le

  have hCard_S3 : (S ×ˢ S ×ˢ S).card = S.card ^ 3 := by
    rw [Finset.card_product, Finset.card_product, pow_succ, pow_succ, pow_one]
    ring
  calc M * (A + B).card
      ≤ ∑ v ∈ A + B, (T v).card := hML
    _ ≤ (S ×ˢ S ×ˢ S).card := hSumLeS3
    _ = S.card ^ 3 := hCard_S3

lemma helfBSG_ruzsa_sumset_to_difference {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ K c : ℝ, 0 < K → 0 < c → ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      ((A + B).card : ℝ) ≤ K * A.card →
      c * (A.card : ℝ) ≤ (B.card : ℝ) →
      ((A - B).card : ℝ) ≤ K ^ 3 / c * A.card := by
  intro K c hK hc A B hA hB hAB hcB

  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAne : (A.card : ℝ) ≠ 0 := ne_of_gt hApos
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hcne : c ≠ 0 := ne_of_gt hc

  have hPR : ((2 • B).card : ℚ≥0)
      ≤ (((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ 2 * (A.card : ℚ≥0) :=
    Finset.pluennecke_ruzsa_inequality_nsmul_add hA B 2
  have h2B : (2 : ℕ) • B = B + B := two_nsmul B
  rw [h2B] at hPR

  have hPR_real : ((B + B).card : ℝ)
      ≤ (((A + B).card : ℝ) / (A.card : ℝ)) ^ 2 * (A.card : ℝ) := by
    have hQ : ((B + B).card : ℝ)
        ≤ ((((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ 2 * (A.card : ℚ≥0) : ℝ) := by
      exact_mod_cast hPR
    simpa using hQ
  have hAB_div : ((A + B).card : ℝ) / (A.card : ℝ) ≤ K :=
    (div_le_iff₀ hApos).mpr hAB
  have hAB_div_nn : 0 ≤ ((A + B).card : ℝ) / (A.card : ℝ) :=
    div_nonneg (by positivity) (le_of_lt hApos)
  have hBB_le : ((B + B).card : ℝ) ≤ K ^ 2 * (A.card : ℝ) := by
    refine hPR_real.trans ?_
    have hsq : (((A + B).card : ℝ) / (A.card : ℝ)) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ hAB_div_nn hAB_div 2
    exact mul_le_mul_of_nonneg_right hsq (le_of_lt hApos)

  have hRTℕ : (A - B).card * B.card ≤ (A + B).card * (B + B).card :=
    Finset.ruzsa_triangle_inequality_sub_add_add A B B
  have hRT : ((A - B).card : ℝ) * (B.card : ℝ)
      ≤ ((A + B).card : ℝ) * ((B + B).card : ℝ) := by exact_mod_cast hRTℕ

  have hBBnn : 0 ≤ ((B + B).card : ℝ) := by positivity
  have hKA_nn : 0 ≤ K * (A.card : ℝ) := mul_nonneg (le_of_lt hK) (le_of_lt hApos)
  have hChain : ((A + B).card : ℝ) * ((B + B).card : ℝ)
      ≤ (K * A.card) * (K ^ 2 * A.card) :=
    mul_le_mul hAB hBB_le hBBnn hKA_nn
  have hKcube : (K * (A.card : ℝ)) * (K ^ 2 * A.card) = K ^ 3 * (A.card : ℝ) ^ 2 := by
    ring
  have hdiff_mul_B : ((A - B).card : ℝ) * (B.card : ℝ)
      ≤ K ^ 3 * (A.card : ℝ) ^ 2 := by
    rw [← hKcube]; exact hRT.trans hChain

  have hdiff_nn : 0 ≤ ((A - B).card : ℝ) := by positivity
  have hdiff_mul_cA : ((A - B).card : ℝ) * (c * A.card)
      ≤ K ^ 3 * (A.card : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hcB hdiff_nn).trans hdiff_mul_B

  have hcA_pos : (0 : ℝ) < c * A.card := mul_pos hc hApos
  rw [show K ^ 3 / c * (A.card : ℝ) = K ^ 3 * (A.card : ℝ) ^ 2 / (c * A.card) by
        field_simp]
  rw [le_div_iff₀ hcA_pos]
  linarith [hdiff_mul_cA]

lemma helfBSG_length_three_path_count_lower_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B) :
    (E.card : ℝ) ^ 4 ≤ ((A.card : ℝ) * B.card) ^ 2 *
      ∑ p ∈ A ×ˢ B,
        (((B ×ˢ A).filter fun q : G × G ↦
          (p.1, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, p.2) ∈ E).card : ℝ) := by

  by_cases hAB : A = ∅ ∨ B = ∅
  · have hE0 : E = ∅ := by
      rcases hAB with hA | hB
      · subst hA
        refine Finset.subset_empty.mp ?_
        intro p hp; have := hE_sub hp; simp at this
      · subst hB
        refine Finset.subset_empty.mp ?_
        intro p hp; have := hE_sub hp; simp at this
    subst hE0
    simp
  push Not at hAB
  obtain ⟨hA_ne, hB_ne⟩ := hAB
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
  have hB_pos : 0 < B.card := Finset.card_pos.mpr hB_ne
  have hA_real : (0 : ℝ) < A.card := by exact_mod_cast hA_pos
  have hB_real : (0 : ℝ) < B.card := by exact_mod_cast hB_pos

  set M : G → G → ℝ := fun a b ↦ if (a, b) ∈ E then 1 else 0 with hM_def
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    simp only [M]; split_ifs <;> norm_num
  have hM_le_one : ∀ a b, M a b ≤ 1 := fun a b ↦ by
    simp only [M]; split_ifs <;> norm_num

  set r : G → ℝ := fun a ↦ ∑ b ∈ B, M a b with hr_def
  set c : G → ℝ := fun b ↦ ∑ a ∈ A, M a b with hc_def
  have hr_nn : ∀ a, 0 ≤ r a := fun a ↦ Finset.sum_nonneg fun b _ ↦ hM_nn a b
  have hc_nn : ∀ b, 0 ≤ c b := fun b ↦ Finset.sum_nonneg fun a _ ↦ hM_nn a b
  have hr_le_B : ∀ a, r a ≤ (B.card : ℝ) := fun a ↦ by
    simp only [r]
    calc ∑ b ∈ B, M a b ≤ ∑ _b ∈ B, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ hM_le_one a b
      _ = (B.card : ℝ) := by simp

  have hSum_AB_M : ∑ p ∈ A ×ˢ B, M p.1 p.2 = (E.card : ℝ) := by
    simp only [M]
    rw [← Finset.sum_filter]
    have heq : (A ×ˢ B).filter (fun p ↦ p ∈ E) = E := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE_sub h, h⟩⟩
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSum_r : ∑ a ∈ A, r a = (E.card : ℝ) := by
    simp only [r]
    rw [← Finset.sum_product']
    exact hSum_AB_M

  have hCS_row : (E.card : ℝ) ^ 2 ≤ (A.card : ℝ) * ∑ a ∈ A, r a ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ : G ↦ (1 : ℝ)) r
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hSum_r] at h; exact h

  set S : G → ℝ := fun b ↦ ∑ a ∈ A, M a b * r a with hS_def
  have hS_nn : ∀ b, 0 ≤ S b := fun b ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hM_nn a b) (hr_nn a)

  have hSumS_eq : ∑ b ∈ B, S b = ∑ a ∈ A, r a ^ 2 := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul]
    have : ∑ b ∈ B, M a b = r a := rfl
    rw [this, sq]

  have hS_le : ∀ b, S b ≤ (B.card : ℝ) * c b := fun b ↦ by
    simp only [S]
    calc ∑ a ∈ A, M a b * r a
        ≤ ∑ a ∈ A, M a b * (B.card : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hr_le_B a) (hM_nn a b)
      _ = (∑ a ∈ A, M a b) * (B.card : ℝ) := by rw [Finset.sum_mul]
      _ = c b * (B.card : ℝ) := rfl
      _ = (B.card : ℝ) * c b := mul_comm _ _

  set T : ℝ := ∑ p ∈ A ×ˢ B,
        (((B ×ˢ A).filter fun q : G × G ↦
          (p.1, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, p.2) ∈ E).card : ℝ) with hT_def

  have hT_eq : T = ∑ b ∈ B, c b * S b := by

    have hP : ∀ a b, (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) =
        ∑ q ∈ B ×ˢ A, M a q.1 * M q.2 q.1 * M q.2 b := by
      intro a b
      have hcard :
        ((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card =
          ∑ q ∈ B ×ˢ A,
            (if (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E then 1 else 0) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hh : ((((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℕ) : ℝ) =
            ((∑ q ∈ B ×ˢ A,
              (if (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E then 1 else 0) : ℕ) : ℝ) := by
        exact_mod_cast hcard
      push_cast at hh
      rw [hh]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [M]
      by_cases h1 : (a, q.1) ∈ E <;> by_cases h2 : (q.2, q.1) ∈ E <;>
        by_cases h3 : (q.2, b) ∈ E <;> simp [h1, h2, h3]

    have hT_pair : T = ∑ p ∈ A ×ˢ B, ∑ q ∈ B ×ˢ A,
        M p.1 q.1 * M q.2 q.1 * M q.2 p.2 := by
      rw [hT_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact hP p.1 p.2

    rw [hT_pair]
    rw [Finset.sum_comm]

    have hinner : ∀ q : G × G, ∑ p ∈ A ×ˢ B, M p.1 q.1 * M q.2 q.1 * M q.2 p.2 =
        M q.2 q.1 * c q.1 * r q.2 := by
      intro q
      rw [Finset.sum_product]

      calc ∑ a ∈ A, ∑ b ∈ B, M a q.1 * M q.2 q.1 * M q.2 b
          = ∑ a ∈ A, M a q.1 * M q.2 q.1 * ∑ b ∈ B, M q.2 b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
        _ = ∑ a ∈ A, M a q.1 * M q.2 q.1 * r q.2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rfl
        _ = (∑ a ∈ A, M a q.1) * (M q.2 q.1 * r q.2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
        _ = c q.1 * (M q.2 q.1 * r q.2) := rfl
        _ = M q.2 q.1 * c q.1 * r q.2 := by ring
    simp_rw [hinner]

    rw [Finset.sum_product]

    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    calc ∑ a₁ ∈ A, M a₁ b₁ * c b₁ * r a₁
        = c b₁ * ∑ a₁ ∈ A, M a₁ b₁ * r a₁ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          ring
      _ = c b₁ * S b₁ := rfl

  have hStepA : (1 / (B.card : ℝ)) * ∑ b ∈ B, S b ^ 2 ≤ T := by
    rw [hT_eq]
    rw [show (1 / (B.card : ℝ)) * ∑ b ∈ B, S b ^ 2 =
        ∑ b ∈ B, S b ^ 2 / (B.card : ℝ) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have h1 : S b * S b ≤ (B.card : ℝ) * c b * S b :=
      mul_le_mul_of_nonneg_right (hS_le b) (hS_nn b)
    rw [div_le_iff₀ hB_real]
    calc S b ^ 2 = S b * S b := sq (S b)
      _ ≤ (B.card : ℝ) * c b * S b := h1
      _ = c b * S b * (B.card : ℝ) := by ring

  have hStepB : (∑ b ∈ B, S b) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, S b ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ : G ↦ (1 : ℝ)) S
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h

  have hSumS_lb : (E.card : ℝ) ^ 2 ≤ (A.card : ℝ) * ∑ b ∈ B, S b := by
    rw [hSumS_eq]; exact hCS_row

  have hStepA_mul : ∑ b ∈ B, S b ^ 2 ≤ (B.card : ℝ) * T := by
    have h := hStepA
    have : (B.card : ℝ) * ((1 / (B.card : ℝ)) * ∑ b ∈ B, S b ^ 2) ≤ (B.card : ℝ) * T :=
      mul_le_mul_of_nonneg_left h (le_of_lt hB_real)
    rw [show (B.card : ℝ) * ((1 / (B.card : ℝ)) * ∑ b ∈ B, S b ^ 2) =
        ∑ b ∈ B, S b ^ 2 from by field_simp] at this
    exact this

  have hE2_nn : (0 : ℝ) ≤ (E.card : ℝ) ^ 2 := sq_nonneg _
  have hD : (E.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 2 * (∑ b ∈ B, S b) ^ 2 := by
    have h := mul_self_le_mul_self hE2_nn hSumS_lb
    have heq1 : (E.card : ℝ) ^ 2 * (E.card : ℝ) ^ 2 = (E.card : ℝ) ^ 4 := by ring
    have heq2 : ((A.card : ℝ) * ∑ b ∈ B, S b) * ((A.card : ℝ) * ∑ b ∈ B, S b) =
        (A.card : ℝ) ^ 2 * (∑ b ∈ B, S b) ^ 2 := by ring
    rw [heq1, heq2] at h; exact h
  have hE_chain : (A.card : ℝ) ^ 2 * (∑ b ∈ B, S b) ^ 2 ≤
      (A.card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ b ∈ B, S b ^ 2) :=
    mul_le_mul_of_nonneg_left hStepB (sq_nonneg _)
  have hF_chain : (A.card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ b ∈ B, S b ^ 2) ≤
      ((A.card : ℝ) * (B.card : ℝ)) ^ 2 * T := by
    have hAB_sq_nn : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 * (B.card : ℝ) :=
      mul_nonneg (sq_nonneg _) (le_of_lt hB_real)
    calc (A.card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ b ∈ B, S b ^ 2)
        = ((A.card : ℝ) ^ 2 * (B.card : ℝ)) * ∑ b ∈ B, S b ^ 2 := by ring
      _ ≤ ((A.card : ℝ) ^ 2 * (B.card : ℝ)) * ((B.card : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hStepA_mul hAB_sq_nn
      _ = ((A.card : ℝ) * (B.card : ℝ)) ^ 2 * T := by ring
  linarith

lemma helfBSG_graph_pair_dependentRandomChoice {G : Type*} [DecidableEq G]
    (X Y : Finset G) (hX : X.Nonempty) (hY : Y.Nonempty)
    (F : Finset (G × G)) (hF_sub : F ⊆ X ×ˢ Y)
    (c : ℝ) (hc_pos : 0 < c) (_hc_le : c ≤ 1)
    (hF_dense : c * (X.card : ℝ) * (Y.card : ℝ) ≤ (F.card : ℝ))
    (ε : ℝ) (hε_pos : 0 < ε) (_hε_le : ε ≤ 1) :
    ∃ U : Finset G, U ⊆ X ∧
      (c / 2) * (X.card : ℝ) ≤ (U.card : ℝ) ∧
      (((U ×ˢ U).filter fun p : G × G ↦
        (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
          (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
        (ε * c ^ 2 / 2) * (Y.card : ℝ)).card : ℝ) ≤
      ε * (U.card : ℝ) ^ 2 := by
  have hX_real_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hY_real_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hX_nn : (0 : ℝ) ≤ (X.card : ℝ) := le_of_lt hX_real_pos
  have hY_nn : (0 : ℝ) ≤ (Y.card : ℝ) := le_of_lt hY_real_pos

  set U : G → Finset G := fun v ↦ X.filter (fun x ↦ (x, v) ∈ F) with hU_def

  set Bad : Finset (G × G) := (X ×ˢ X).filter fun p : G × G ↦
    (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
      (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
    (ε * c ^ 2 / 2) * (Y.card : ℝ) with hBad_def

  set BadInV : G → Finset (G × G) := fun v ↦
    (U v ×ˢ U v).filter fun p : G × G ↦
      (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
        (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) <
      (ε * c ^ 2 / 2) * (Y.card : ℝ) with hBadInV_def

  have hSum_U_card : ∑ v ∈ Y, ((U v).card : ℝ) = (F.card : ℝ) := by
    have hF_filter : F = (X ×ˢ Y).filter (fun p : G × G ↦ p ∈ F) := by
      ext p
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · exact Finset.mem_filter.mpr ⟨hF_sub hp, hp⟩
      · exact (Finset.mem_filter.mp hp).2
    have hF_card_eq : (F.card : ℝ) = ∑ v ∈ Y, ((U v).card : ℝ) := by
      conv_lhs => rw [hF_filter]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      push_cast
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [U, Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      rfl
    linarith

  set codeg : G × G → ℝ := fun p : G × G ↦
    (((Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩
      (Y.filter (fun y ↦ (p.2, y) ∈ F))).card : ℝ) with hcodeg_def
  have hcodeg_nn : ∀ p, 0 ≤ codeg p := fun p ↦ Nat.cast_nonneg _
  have hSum_U_sq : ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 = ∑ p ∈ X ×ˢ X, codeg p := by
    have hStep : ∀ v ∈ Y,
        ((U v).card : ℝ) ^ 2 = ((U v ×ˢ U v).card : ℝ) := by
      intro v _
      rw [Finset.card_product]
      push_cast; ring
    rw [Finset.sum_congr rfl hStep]

    have hStep2 : ∀ v ∈ Y, ((U v ×ˢ U v).card : ℝ) =
        (((X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F)).card : ℝ) := by
      intro v _
      have hSet : U v ×ˢ U v =
          (X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F) := by
        ext p
        simp only [Finset.mem_product, Finset.mem_filter, U]
        tauto
      rw [hSet]
    rw [Finset.sum_congr rfl hStep2]

    rw [show (∑ v ∈ Y,
        (((X ×ˢ X).filter (fun p : G × G ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F)).card : ℝ)) =
        ∑ v ∈ Y, ∑ p ∈ X ×ˢ X,
          (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) from by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast; rfl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_

    have hcodeg_eq : codeg p =
        ∑ v ∈ Y, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
      simp only [codeg]
      rw [show (Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩ (Y.filter (fun y ↦ (p.2, y) ∈ F))
          = Y.filter (fun y ↦ (p.1, y) ∈ F ∧ (p.2, y) ∈ F) from by
        ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast; rfl
    rw [hcodeg_eq]

  have hCS : (F.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ : G ↦ (1 : ℝ))
      (fun v ↦ ((U v).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hSum_U_card] at h
    exact h

  have hSum_U_sq_lb : c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤
      ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 := by
    have hc_nn : 0 ≤ c := le_of_lt hc_pos
    have hF_dense_nn : 0 ≤ c * (X.card : ℝ) * (Y.card : ℝ) :=
      mul_nonneg (mul_nonneg hc_nn hX_nn) hY_nn
    have hF_sq : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤ (F.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ hF_dense_nn hF_dense 2
    have hY_pos : 0 < (Y.card : ℝ) := hY_real_pos
    have h := le_trans hF_sq hCS
    have hrw : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 =
        (Y.card : ℝ) * (c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) := by ring
    rw [hrw] at h
    exact le_of_mul_le_mul_left h hY_pos

  have hSum_BadInV_le : ∑ v ∈ Y, ((BadInV v).card : ℝ) ≤
      (ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by

    have hSwap : ∑ v ∈ Y, ((BadInV v).card : ℝ) = ∑ p ∈ Bad, codeg p := by

      have hStep : ∀ v ∈ Y, ((BadInV v).card : ℝ) =
          ∑ p ∈ Bad, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
        intro v _

        have hBadInV_eq : BadInV v =
            Bad.filter (fun p ↦ (p.1, v) ∈ F ∧ (p.2, v) ∈ F) := by
          ext p
          simp only [BadInV, Bad, Finset.mem_filter, Finset.mem_product, U,
            Finset.mem_filter]
          tauto
        rw [hBadInV_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast; rfl
      rw [Finset.sum_congr rfl hStep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hcodeg_eq : codeg p =
          ∑ v ∈ Y, (if (p.1, v) ∈ F ∧ (p.2, v) ∈ F then (1 : ℝ) else 0) := by
        simp only [codeg]
        rw [show (Y.filter (fun y ↦ (p.1, y) ∈ F)) ∩ (Y.filter (fun y ↦ (p.2, y) ∈ F))
            = Y.filter (fun y ↦ (p.1, y) ∈ F ∧ (p.2, y) ∈ F) from by
          ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast; rfl
      rw [hcodeg_eq]
    rw [hSwap]

    have hBad_sub : Bad ⊆ X ×ˢ X := Finset.filter_subset _ _
    have hBad_card_le : (Bad.card : ℝ) ≤ ((X ×ˢ X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hBad_sub
    have hXX_card : ((X ×ˢ X).card : ℝ) = (X.card : ℝ) ^ 2 := by
      rw [Finset.card_product]; push_cast; ring
    have hBad_card_le_X_sq : (Bad.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
      rw [← hXX_card]; exact hBad_card_le
    have hτ_nn : 0 ≤ (ε * c ^ 2 / 2) * (Y.card : ℝ) := by positivity
    have hPointwise : ∀ p ∈ Bad, codeg p ≤ (ε * c ^ 2 / 2) * (Y.card : ℝ) := by
      intro p hp
      simp only [Bad, Finset.mem_filter] at hp
      exact le_of_lt hp.2
    calc ∑ p ∈ Bad, codeg p
        ≤ ∑ _p ∈ Bad, (ε * c ^ 2 / 2) * (Y.card : ℝ) :=
          Finset.sum_le_sum hPointwise
      _ = (Bad.card : ℝ) * ((ε * c ^ 2 / 2) * (Y.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ) ^ 2 * ((ε * c ^ 2 / 2) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hBad_card_le_X_sq hτ_nn
      _ = (ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by ring

  set Φ : G → ℝ := fun v ↦
    ((U v).card : ℝ) ^ 2 - (1 / ε) * ((BadInV v).card : ℝ) with hΦ_def
  have hε_inv_pos : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε_pos
  have hε_inv_nn : (0 : ℝ) ≤ 1 / ε := le_of_lt hε_inv_pos
  have hSum_Φ_lb : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ ∑ v ∈ Y, Φ v := by
    have hSplit : ∑ v ∈ Y, Φ v =
        (∑ v ∈ Y, ((U v).card : ℝ) ^ 2) - (1 / ε) * ∑ v ∈ Y, ((BadInV v).card : ℝ) := by
      simp only [Φ]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hSplit]
    have h1 : c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ ∑ v ∈ Y, ((U v).card : ℝ) ^ 2 :=
      hSum_U_sq_lb
    have h2 : (1 / ε) * ∑ v ∈ Y, ((BadInV v).card : ℝ) ≤
        (1 / ε) * ((ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hSum_BadInV_le hε_inv_nn
    have h2' : (1 / ε) * ((ε * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) =
        (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by
      field_simp
    rw [h2'] at h2
    linarith

  have hSum_Φ_const : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) =
      ∑ _v ∈ Y, (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hSum_Φ_const] at hSum_Φ_lb
  obtain ⟨v, _hvY, hΦv⟩ := Finset.exists_le_of_sum_le hY hSum_Φ_lb

  have hU_card_nn : (0 : ℝ) ≤ ((U v).card : ℝ) := Nat.cast_nonneg _
  have hBadInV_nn : (0 : ℝ) ≤ ((BadInV v).card : ℝ) := Nat.cast_nonneg _
  have hU_sq_lb : (c ^ 2 / 2) * (X.card : ℝ) ^ 2 ≤ ((U v).card : ℝ) ^ 2 := by
    have h1 : (1 / ε) * ((BadInV v).card : ℝ) ≥ 0 :=
      mul_nonneg hε_inv_nn hBadInV_nn
    linarith
  have hc_sq_half_ge_c_half_sq : (c / 2) ^ 2 ≤ c ^ 2 / 2 := by
    have hc_nn : 0 ≤ c := le_of_lt hc_pos
    have : (c / 2) ^ 2 = c ^ 2 / 4 := by ring
    rw [this]

    nlinarith [sq_nonneg c]
  have hU_card_lb : (c / 2) * (X.card : ℝ) ≤ ((U v).card : ℝ) := by
    have hc_half_X_nn : (0 : ℝ) ≤ (c / 2) * (X.card : ℝ) :=
      mul_nonneg (by linarith) hX_nn
    have hsq_chain : ((c / 2) * (X.card : ℝ)) ^ 2 ≤ ((U v).card : ℝ) ^ 2 := by
      calc ((c / 2) * (X.card : ℝ)) ^ 2
          = (c / 2) ^ 2 * (X.card : ℝ) ^ 2 := by ring
        _ ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hc_sq_half_ge_c_half_sq (sq_nonneg _)
        _ ≤ ((U v).card : ℝ) ^ 2 := hU_sq_lb
    have hsqrt := Real.sqrt_le_sqrt hsq_chain
    rwa [Real.sqrt_sq hc_half_X_nn, Real.sqrt_sq hU_card_nn] at hsqrt

  have hBadInV_le : ((BadInV v).card : ℝ) ≤ ε * ((U v).card : ℝ) ^ 2 := by

    have h1 : (1 / ε) * ((BadInV v).card : ℝ) ≤ ((U v).card : ℝ) ^ 2 := by
      have hX_sq_nn : 0 ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by positivity
      linarith
    have h2 : ((BadInV v).card : ℝ) ≤ ε * ((U v).card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      have heq : ε * ((1 / ε) * ((BadInV v).card : ℝ)) = ((BadInV v).card : ℝ) := by
        field_simp
      rw [heq] at this
      exact this
    exact h2

  refine ⟨U v, ?_, hU_card_lb, ?_⟩
  · simp only [U]; exact Finset.filter_subset _ _
  · exact hBadInV_le

lemma helfBSG_graph_high_degree_subset_lb {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    (δ / 2) * (A.card : ℝ) ≤
      ((A.filter (fun a ↦
        (δ / 2) * (B.card : ℝ) ≤
          ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ))).card : ℝ) ∧
    (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤
      ((E.filter (fun p : G × G ↦
        (δ / 2) * (B.card : ℝ) ≤
          ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ))).card : ℝ) := by
  classical
  set rowDeg : G → ℕ := fun a ↦ (B.filter (fun b ↦ (a, b) ∈ E)).card with hrowDeg_def
  set Apop : Finset G := A.filter (fun a ↦ (δ / 2) * (B.card : ℝ) ≤ (rowDeg a : ℝ))
    with hApop_def
  set Epop : Finset (G × G) := E.filter (fun p : G × G ↦
    (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ))
    with hEpop_def
  have hApop_sub : Apop ⊆ A := Finset.filter_subset _ _
  have hEpop_sub : Epop ⊆ E := Finset.filter_subset _ _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := le_of_lt hA_pos
  have hBcard_eq : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAB.symm
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by rw [hBcard_eq]; exact hA_pos
  have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := le_of_lt hB_pos
  have hrowDeg_le : ∀ a, rowDeg a ≤ B.card := fun a ↦
    Finset.card_le_card (Finset.filter_subset _ _)
  have hrowDeg_le_R : ∀ a, (rowDeg a : ℝ) ≤ (B.card : ℝ) := fun a ↦ by
    exact_mod_cast hrowDeg_le a
  have hSumRow : ∑ a ∈ A, (rowDeg a : ℕ) = E.card := by
    have step1 : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have step2 : ∑ a ∈ A, rowDeg a = ∑ p ∈ A ×ˢ B, (if p ∈ E then 1 else 0) := by
      simp_rw [step1, Finset.sum_product]
    have step3 :
        ∑ p ∈ A ×ˢ B, (if p ∈ E then 1 else 0) = ((A ×ˢ B).filter (· ∈ E)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have step4 : (A ×ˢ B).filter (· ∈ E) = E := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE_sub h, h⟩⟩
    rw [step2, step3, step4]
  have hSumRow_real : ∑ a ∈ A, (rowDeg a : ℝ) = (E.card : ℝ) := by
    have h := hSumRow
    have hcast : ((∑ a ∈ A, rowDeg a : ℕ) : ℝ) = (E.card : ℝ) := by exact_mod_cast h
    push_cast at hcast; exact hcast
  have hsplit_A : ∑ a ∈ A, (rowDeg a : ℝ) =
      (∑ a ∈ Apop, (rowDeg a : ℝ)) + ∑ a ∈ A \ Apop, (rowDeg a : ℝ) := by
    rw [← Finset.sum_sdiff hApop_sub]; ring
  have hrare : ∑ a ∈ A \ Apop, (rowDeg a : ℝ) ≤
      ((A \ Apop).card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
    rw [show ((A \ Apop).card : ℝ) * ((δ / 2) * (B.card : ℝ)) =
              ∑ _a ∈ A \ Apop, ((δ / 2) * (B.card : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_sdiff, hApop_def, Finset.mem_filter] at ha
    have hnot := ha.2
    by_contra hgt
    push Not at hgt
    exact hnot ⟨ha.1, le_of_lt hgt⟩
  have hAdiff_le_A : ((A \ Apop).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := A) (t := Apop))
  have hδ2B_nn : 0 ≤ (δ / 2) * (B.card : ℝ) := by positivity
  have hrare' : ∑ a ∈ A \ Apop, (rowDeg a : ℝ) ≤ (A.card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hAdiff_le_A hδ2B_nn
    linarith [hrare]
  have hSumApop : ∑ a ∈ Apop, (rowDeg a : ℕ) = Epop.card := by
    have step1 : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have step2 : ∑ a ∈ Apop, rowDeg a = ∑ p ∈ Apop ×ˢ B, (if p ∈ E then 1 else 0) := by
      simp_rw [step1, Finset.sum_product]
    have step3 : ∑ p ∈ Apop ×ˢ B, (if p ∈ E then 1 else 0) =
        ((Apop ×ˢ B).filter (· ∈ E)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have step4 : (Apop ×ˢ B).filter (· ∈ E) = Epop := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, hEpop_def, hApop_def, hrowDeg_def]
      constructor
      · rintro ⟨⟨⟨hp1A, hp1pop⟩, _hp2⟩, hpE⟩
        exact ⟨hpE, hp1pop⟩
      · rintro ⟨hpE, hpop⟩
        have hpAB := hE_sub hpE
        rw [Finset.mem_product] at hpAB
        exact ⟨⟨⟨hpAB.1, hpop⟩, hpAB.2⟩, hpE⟩
    rw [step2, step3, step4]
  have hSumApop_real : ∑ a ∈ Apop, (rowDeg a : ℝ) = (Epop.card : ℝ) := by
    have h := hSumApop
    have hcast : ((∑ a ∈ Apop, rowDeg a : ℕ) : ℝ) = (Epop.card : ℝ) := by exact_mod_cast h
    push_cast at hcast; exact hcast
  have hE_dense' : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ A, (rowDeg a : ℝ) := by
    rw [hSumRow_real]; exact hE_dense
  have hEpop_lb : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Epop.card : ℝ) := by
    have : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ Apop, (rowDeg a : ℝ) := by
      have hδ_split : δ * (A.card : ℝ) * (B.card : ℝ) =
          (δ / 2) * (A.card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * ((δ / 2) * (B.card : ℝ)) := by
        ring
      linarith [hE_dense', hsplit_A, hrare', hδ_split]
    linarith [this, hSumApop_real]
  have hApop_sum_ub : ∑ a ∈ Apop, (rowDeg a : ℝ) ≤ (Apop.card : ℝ) * (B.card : ℝ) := by
    rw [show (Apop.card : ℝ) * (B.card : ℝ) = ∑ _a ∈ Apop, (B.card : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a _ ↦ hrowDeg_le_R a
  have hApop_lb : (δ / 2) * (A.card : ℝ) ≤ (Apop.card : ℝ) := by
    have h1 : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Apop.card : ℝ) * (B.card : ℝ) := by
      calc (δ / 2) * (A.card : ℝ) * (B.card : ℝ)
          ≤ (Epop.card : ℝ) := hEpop_lb
        _ = ∑ a ∈ Apop, (rowDeg a : ℝ) := hSumApop_real.symm
        _ ≤ (Apop.card : ℝ) * (B.card : ℝ) := hApop_sum_ub
    exact le_of_mul_le_mul_right h1 hB_pos
  exact ⟨hApop_lb, hEpop_lb⟩

private lemma helfBSG_graph_dependentRandomChoice_markov_refinement {G : Type*} [DecidableEq G]
    (B U : Finset G) (E : Finset (G × G)) (τ : ℝ) (κ : ℝ)
    (hκ_pos : 0 < κ) (hUpos : (0 : ℝ) < (U.card : ℝ))
    (hbadCount : (((U ×ˢ U).filter fun p : G × G ↦
        ((B.filter fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
      ≤ κ * (U.card : ℝ) ^ 2) :
    ∃ A' : Finset G, A' ⊆ U ∧
      (1 - 1 / 2) * (U.card : ℝ) ≤ (A'.card : ℝ) ∧
      (∀ a ∈ A',
        ((U.filter fun a₁ ↦
          ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
          ≤ 2 * κ * (U.card : ℝ)) := by
  classical

  set badPartner : G → Finset G := fun a ↦
    U.filter (fun a₁ ↦
      ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) < τ)
    with hbadPartner_def
  set A' : Finset G := U.filter (fun a ↦
    ((badPartner a).card : ℝ) ≤ 2 * κ * (U.card : ℝ)) with hA'_def
  have hA'_sub : A' ⊆ U := Finset.filter_subset _ _

  set badPairs : Finset (G × G) := (U ×ˢ U).filter (fun p : G × G ↦
    ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ)
    with hbadPairs_def
  have hbadSum : (badPairs.card : ℝ) = ∑ a ∈ U, ((badPartner a).card : ℝ) := by
    have hN : badPairs.card = ∑ a ∈ U, (badPartner a).card := by
      rw [hbadPairs_def, hbadPartner_def]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcast : ((∑ a ∈ U, (badPartner a).card : ℕ) : ℝ) = (badPairs.card : ℝ) := by
      exact_mod_cast hN.symm
    push_cast at hcast; linarith

  have hsum_split :
      ∑ a ∈ U, ((badPartner a).card : ℝ) =
        (∑ a ∈ A', ((badPartner a).card : ℝ)) +
        ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := by
    rw [← Finset.sum_sdiff hA'_sub]; ring
  have hsum_diff_ge :
      ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
        ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := by
    rw [show ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) =
            ∑ _a ∈ U \ A', (2 * κ * (U.card : ℝ)) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_sdiff, hA'_def, Finset.mem_filter] at ha
    have hnot := ha.2
    by_contra hge
    push Not at hge
    exact hnot ⟨ha.1, le_of_lt hge⟩
  have hpartner_nn : ∀ a, 0 ≤ ((badPartner a).card : ℝ) := fun a ↦ Nat.cast_nonneg _
  have hsum_A'_nn : 0 ≤ ∑ a ∈ A', ((badPartner a).card : ℝ) :=
    Finset.sum_nonneg fun a _ ↦ hpartner_nn a

  have hdiff_card_le : ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
      κ * (U.card : ℝ) ^ 2 := by
    calc ((U \ A').card : ℝ) * (2 * κ * (U.card : ℝ))
        ≤ ∑ a ∈ U \ A', ((badPartner a).card : ℝ) := hsum_diff_ge
      _ ≤ ∑ a ∈ U, ((badPartner a).card : ℝ) := by linarith
      _ = (badPairs.card : ℝ) := hbadSum.symm
      _ ≤ κ * (U.card : ℝ) ^ 2 := hbadCount
  have hcoeff_pos : 0 < 2 * κ * (U.card : ℝ) := by positivity
  have hdiff_le_half : ((U \ A').card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have heq : κ * (U.card : ℝ) ^ 2 = ((U.card : ℝ) / 2) * (2 * κ * (U.card : ℝ)) := by ring
    rw [heq] at hdiff_card_le
    exact le_of_mul_le_mul_right hdiff_card_le hcoeff_pos
  have hA'_card_real : ((U \ A').card : ℝ) + (A'.card : ℝ) = (U.card : ℝ) := by
    have h : (U \ A').card + A'.card = U.card := Finset.card_sdiff_add_card_eq_card hA'_sub
    exact_mod_cast h
  have hA'_lb : (U.card : ℝ) / 2 ≤ (A'.card : ℝ) := by linarith
  refine ⟨A', hA'_sub, ?_, ?_⟩
  · linarith
  · intro a ha
    rw [hA'_def, Finset.mem_filter] at ha
    exact ha.2

private lemma helfBSG_graph_dependentRandomChoice_popular_columns {G : Type*} [DecidableEq G]
    (A B : Finset G) (hAB : A.card = B.card)
    (E : Finset (G × G)) (_hE_sub : E ⊆ A ×ˢ B)
    (U : Finset G) (hU_sub : U ⊆ A)
    (hU_pos : (0 : ℝ) < (U.card : ℝ))
    (ρ : ℝ) (hρ_pos : 0 < ρ) (_hρ_le_one : ρ ≤ 1)
    (hrowDeg_lb : ∀ a ∈ U, ρ * (B.card : ℝ) ≤
      ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ)) :
    ∃ B' : Finset G, B' ⊆ B ∧
      (ρ / 2) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      (∀ b ∈ B', (ρ / 2) * (U.card : ℝ) ≤
        ((U.filter fun a ↦ (a, b) ∈ E).card : ℝ)) := by
  classical

  have hBcard_nat : B.card = A.card := hAB.symm
  have hUcard_le_A : (U.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hU_sub
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hU_pos hUcard_le_A
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hBcard_nat
    rw [this]; exact hA_pos

  set colCount : G → ℕ := fun b ↦ (U.filter (fun a ↦ (a, b) ∈ E)).card with hcolCount_def
  set B' : Finset G := B.filter (fun b ↦ (ρ / 2) * (U.card : ℝ) ≤ (colCount b : ℝ)) with hB'_def
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _

  set rowDeg : G → ℕ := fun a ↦ (B.filter (fun b ↦ (a, b) ∈ E)).card with hrowDeg_def

  have hSwap : ∑ a ∈ U, (rowDeg a : ℕ) = ∑ b ∈ B, (colCount b : ℕ) := by
    have hrowDeg_eq : ∀ a, rowDeg a = ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) := fun a ↦ by
      simp only [rowDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcolCount_eq : ∀ b, colCount b = ∑ a ∈ U, (if (a, b) ∈ E then 1 else 0) := fun b ↦ by
      simp only [colCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [hrowDeg_eq, hcolCount_eq]
    rw [Finset.sum_comm]
  have hSwap_real :
      ∑ a ∈ U, (rowDeg a : ℝ) = ∑ b ∈ B, (colCount b : ℝ) := by
    have : ((∑ a ∈ U, rowDeg a : ℕ) : ℝ) = ((∑ b ∈ B, colCount b : ℕ) : ℝ) := by
      exact_mod_cast hSwap
    push_cast at this; exact this

  have hrow_sum_lb : ρ * (U.card : ℝ) * (B.card : ℝ) ≤ ∑ a ∈ U, (rowDeg a : ℝ) := by
    have hsum : ∑ _a ∈ U, ρ * (B.card : ℝ) ≤ ∑ a ∈ U, (rowDeg a : ℝ) :=
      Finset.sum_le_sum fun a haU ↦ hrowDeg_lb a haU
    have hconst : ∑ _a ∈ U, ρ * (B.card : ℝ) = (U.card : ℝ) * (ρ * (B.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    linarith
  have hcol_sum_lb : ρ * (U.card : ℝ) * (B.card : ℝ) ≤ ∑ b ∈ B, (colCount b : ℝ) := by
    rw [← hSwap_real]; exact hrow_sum_lb

  have hrare_col : ∑ b ∈ B \ B', (colCount b : ℝ) ≤
      ((B \ B').card : ℝ) * ((ρ / 2) * (U.card : ℝ)) := by
    rw [show ((B \ B').card : ℝ) * ((ρ / 2) * (U.card : ℝ)) =
            ∑ _b ∈ B \ B', ((ρ / 2) * (U.card : ℝ)) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [Finset.mem_sdiff, hB'_def, Finset.mem_filter] at hb
    have hnot := hb.2
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hb.1, le_of_lt hgt⟩
  have hrare_col' : ∑ b ∈ B \ B', (colCount b : ℝ) ≤
      (B.card : ℝ) * ((ρ / 2) * (U.card : ℝ)) := by
    have h : ((B \ B').card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := B) (t := B'))
    have hnn : 0 ≤ (ρ / 2) * (U.card : ℝ) := by
      have : 0 ≤ ρ / 2 := by linarith
      exact mul_nonneg this (le_of_lt hU_pos)
    have := mul_le_mul_of_nonneg_right h hnn
    linarith

  have hcol_split : ∑ b ∈ B, (colCount b : ℝ) =
      (∑ b ∈ B', (colCount b : ℝ)) + ∑ b ∈ B \ B', (colCount b : ℝ) := by
    rw [← Finset.sum_sdiff hB'_sub]; ring
  have hpop_col_lb : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) ≤
      ∑ b ∈ B', (colCount b : ℝ) := by
    nlinarith [hcol_split, hcol_sum_lb, hrare_col']

  have hcolCount_le : ∀ b, (colCount b : ℝ) ≤ (U.card : ℝ) := fun b ↦ by
    have h : (colCount b : ℕ) ≤ U.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast h
  have hpop_col_ub : ∑ b ∈ B', (colCount b : ℝ) ≤ (B'.card : ℝ) * (U.card : ℝ) := by
    rw [show (B'.card : ℝ) * (U.card : ℝ) = ∑ _b ∈ B', (U.card : ℝ) from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun b _ ↦ hcolCount_le b

  have hB'_lb : (ρ / 2) * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    have hchain : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) ≤
        (B'.card : ℝ) * (U.card : ℝ) := le_trans hpop_col_lb hpop_col_ub
    have hrew : (ρ / 2) * (U.card : ℝ) * (B.card : ℝ) =
        ((ρ / 2) * (B.card : ℝ)) * (U.card : ℝ) := by ring
    rw [hrew] at hchain
    exact le_of_mul_le_mul_right hchain hU_pos
  have hpop_col_prop : ∀ b ∈ B', (ρ / 2) * (U.card : ℝ) ≤ (colCount b : ℝ) := by
    intro b hb
    rw [hB'_def, Finset.mem_filter] at hb
    exact hb.2
  exact ⟨B', hB'_sub, hB'_lb, hpop_col_prop⟩

private lemma helfBSG_graph_dependentRandomChoice_payoff_pointwise_witness {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ U A' B' : Finset G, ∃ τ : ℝ,
      U ⊆ A ∧ A' ⊆ U ∧ B' ⊆ B ∧
      0 ≤ τ ∧
      (δ / 4) * (A.card : ℝ) ≤ (U.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ ∧
      (∀ a ∈ A',
        ((U.filter fun a₁ ↦
          ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
          ≤ (δ / 8) * (U.card : ℝ)) ∧
      (∀ b ∈ B',
        (δ / 4) * (U.card : ℝ) ≤
          ((U.filter fun a₁ ↦ (a₁, b) ∈ E).card : ℝ)) := by
  classical

  have hApos : 0 < A.card := hA.card_pos
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := le_of_lt hA_real_pos
  have hBcard_nat : B.card = A.card := hAB.symm
  have hB_real_eq : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hBcard_nat
  have hB_real_pos : (0 : ℝ) < (B.card : ℝ) := by rw [hB_real_eq]; exact hA_real_pos
  have hB : B.Nonempty := by
    rw [← Finset.card_pos]; rw [hBcard_nat]; exact hApos

  have hδ_nn : 0 ≤ δ := le_of_lt hδ_pos

  obtain ⟨hApop_lb, hEpop_lb⟩ :=
    helfBSG_graph_high_degree_subset_lb δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense

  set A₁ : Finset G := A.filter (fun a ↦
    (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ)) with hA₁_def
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _

  have hA₁_card_pos : (0 : ℝ) < (A₁.card : ℝ) := by
    have : 0 < (δ / 2) * (A.card : ℝ) := by positivity
    linarith
  have hA₁_card_pos_nat : 0 < A₁.card := by exact_mod_cast hA₁_card_pos
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp hA₁_card_pos_nat
  set E₁ : Finset (G × G) := E.filter (fun p ↦ p.1 ∈ A₁) with hE₁_def
  have hE₁_sub_E : E₁ ⊆ E := Finset.filter_subset _ _

  have hE₁_iff : ∀ p, p ∈ E₁ ↔ p ∈ E ∧ p.1 ∈ A₁ := fun p ↦ by
    simp [E₁, Finset.mem_filter]

  have hE₁_sub : E₁ ⊆ A₁ ×ˢ B := by
    intro p hp
    rw [hE₁_iff] at hp
    obtain ⟨hpE, hpA₁⟩ := hp
    have hpAB := hE_sub hpE
    rw [Finset.mem_product] at hpAB ⊢
    exact ⟨hpA₁, hpAB.2⟩

  have hE₁_card_lb : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (E₁.card : ℝ) := by

    have hfilter_eq :
        E.filter (fun p : G × G ↦
          (δ / 2) * (B.card : ℝ) ≤ ((B.filter (fun b ↦ (p.1, b) ∈ E)).card : ℝ)) = E₁ := by
      ext p
      simp only [E₁, Finset.mem_filter, hA₁_def]
      constructor
      · rintro ⟨hpE, hpop⟩
        have hpAB := hE_sub hpE
        rw [Finset.mem_product] at hpAB
        exact ⟨hpE, hpAB.1, hpop⟩
      · rintro ⟨hpE, _, hpop⟩
        exact ⟨hpE, hpop⟩
    rw [← hfilter_eq]; exact hEpop_lb

  set m : ℝ := (A₁.card : ℝ) with hm_def
  have hm_pos : 0 < m := hA₁_card_pos
  have hm_le_A : m ≤ (A.card : ℝ) := by
    have : (A₁.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA₁_sub
    exact this

  set c₀ : ℝ := (δ / 2) * (A.card : ℝ) / m with hc₀_def
  have hc₀_pos : 0 < c₀ := by
    have hnum : 0 < (δ / 2) * (A.card : ℝ) := by positivity
    exact div_pos hnum hm_pos

  have hc₀_le_one : c₀ ≤ 1 := by
    rw [hc₀_def]
    rw [div_le_one hm_pos]
    exact hApop_lb

  have hc₀_mul_m : c₀ * m = (δ / 2) * (A.card : ℝ) := by
    rw [hc₀_def]; field_simp

  have hF_dense_drc : c₀ * (A₁.card : ℝ) * (B.card : ℝ) ≤ (E₁.card : ℝ) := by
    have : c₀ * (A₁.card : ℝ) * (B.card : ℝ) = (δ / 2) * (A.card : ℝ) * (B.card : ℝ) := by
      rw [show (A₁.card : ℝ) = m from rfl]; rw [hc₀_mul_m]
    rw [this]; exact hE₁_card_lb

  set ε : ℝ := δ / 16 with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_le_one : ε ≤ 1 := by
    rw [hε_def]; linarith

  obtain ⟨U, hU_sub_A₁, hU_card_lb_drc, hbad_card_le⟩ :=
    helfBSG_graph_pair_dependentRandomChoice A₁ B hA₁_ne hB E₁ hE₁_sub c₀ hc₀_pos hc₀_le_one hF_dense_drc
      ε hε_pos hε_le_one
  have hU_sub : U ⊆ A := hU_sub_A₁.trans hA₁_sub

  have hU_card_lb : (δ / 4) * (A.card : ℝ) ≤ (U.card : ℝ) := by
    have heq : c₀ / 2 * (A₁.card : ℝ) = (δ / 4) * (A.card : ℝ) := by
      have := hc₀_mul_m
      rw [show (A₁.card : ℝ) = m from rfl]
      linarith
    linarith [hU_card_lb_drc, heq]
  have hU_card_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < (δ / 4) * (A.card : ℝ) := by positivity
    linarith
  have hU_card_pos_nat : 0 < U.card := by exact_mod_cast hU_card_pos
  have hU_ne : U.Nonempty := Finset.card_pos.mp hU_card_pos_nat

  set τ : ℝ := (ε * c₀ ^ 2 / 2) * (B.card : ℝ) with hτ_def
  have hτ_nn : 0 ≤ τ := by
    rw [hτ_def]
    have h1 : 0 ≤ ε * c₀ ^ 2 / 2 := by positivity
    have h2 : (0 : ℝ) ≤ (B.card : ℝ) := le_of_lt hB_real_pos
    exact mul_nonneg h1 h2

  have hτ_lb : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) ≤ τ := by

    have hc₀sq : c₀ ^ 2 * m ^ 2 = ((δ / 2) * (A.card : ℝ)) ^ 2 := by
      have h := hc₀_mul_m
      calc c₀ ^ 2 * m ^ 2 = (c₀ * m) ^ 2 := by ring
        _ = ((δ / 2) * (A.card : ℝ)) ^ 2 := by rw [h]
    have hm_sq_pos : 0 < m ^ 2 := by positivity
    have hm_sq_le : m ^ 2 ≤ (A.card : ℝ) ^ 2 := by
      have hm_nn : 0 ≤ m := le_of_lt hm_pos
      exact pow_le_pow_left₀ hm_nn hm_le_A 2

    have hτ_m_sq : τ * m ^ 2 = δ ^ 3 / 128 * (A.card : ℝ) ^ 3 := by
      have : τ = (ε * c₀ ^ 2 / 2) * (B.card : ℝ) := hτ_def
      rw [this, hB_real_eq, hε_def]
      have : (δ / 16 * c₀ ^ 2 / 2) * (A.card : ℝ) * m ^ 2
          = (δ / 32) * (c₀ ^ 2 * m ^ 2) * (A.card : ℝ) := by ring
      rw [this, hc₀sq]
      ring

    have hineq : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * m ^ 2 ≤ τ * m ^ 2 := by
      rw [hτ_m_sq]
      have : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * m ^ 2 ≤
            (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * (A.card : ℝ) ^ 2 := by
        have hLcoeff_nn : 0 ≤ (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hm_sq_le hLcoeff_nn
      have heq2 : (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) * (A.card : ℝ) ^ 2 =
          δ ^ 3 / 128 * (A.card : ℝ) ^ 3 := by ring
      linarith
    exact le_of_mul_le_mul_right hineq hm_sq_pos

  have hUτ_bound : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ := by
    have h1 : (δ / 8) * ((δ / 4) * (A.card : ℝ)) ≤ (δ / 8) * (U.card : ℝ) := by
      have h8 : (0 : ℝ) ≤ δ / 8 := by linarith
      exact mul_le_mul_of_nonneg_left hU_card_lb h8
    have h2 : (δ / 8) * ((δ / 4) * (A.card : ℝ)) * ((δ ^ 3 / 2 ^ 7) * (A.card : ℝ)) ≤
        (δ / 8) * (U.card : ℝ) * τ := by
      have hLHS_nn : 0 ≤ (δ / 8) * ((δ / 4) * (A.card : ℝ)) := by positivity
      have hLHS_nn' : 0 ≤ (δ ^ 3 / 2 ^ 7) * (A.card : ℝ) := by positivity
      exact mul_le_mul h1 hτ_lb hLHS_nn' (le_trans hLHS_nn h1)
    have hrew : (δ / 8) * ((δ / 4) * (A.card : ℝ)) * ((δ ^ 3 / 2 ^ 7) * (A.card : ℝ)) =
        (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 := by ring
    linarith

  have hbadCountE : (((U ×ˢ U).filter fun p : G × G ↦
      ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ).card : ℝ)
    ≤ ε * (U.card : ℝ) ^ 2 := by

    have hbadE_sub : ((U ×ˢ U).filter fun p : G × G ↦
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ) ⊆
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hsub : (B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
                  (B.filter (fun y ↦ (p.2, y) ∈ E₁)) ⊆
                  B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E) := by
        intro y hy
        simp only [Finset.mem_inter, Finset.mem_filter] at hy
        simp only [Finset.mem_filter]
        exact ⟨hy.1.1, hE₁_sub_E hy.1.2, hE₁_sub_E hy.2.2⟩
      have hcard : (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
          (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) ≤
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith [hp.2]
    have h := Finset.card_le_card hbadE_sub
    have hreal : (((U ×ˢ U).filter fun p : G × G ↦
          ((B.filter (fun b₁ ↦ (p.1, b₁) ∈ E ∧ (p.2, b₁) ∈ E)).card : ℝ) < τ).card : ℝ) ≤
        (((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ).card : ℝ) := by
      exact_mod_cast h

    have hfilter_eq :
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) < τ) =
        ((U ×ˢ U).filter fun p : G × G ↦
          (((B.filter (fun y ↦ (p.1, y) ∈ E₁)) ∩
            (B.filter (fun y ↦ (p.2, y) ∈ E₁))).card : ℝ) <
          (ε * c₀ ^ 2 / 2) * (B.card : ℝ)) := by rfl
    rw [hfilter_eq] at hreal
    linarith

  obtain ⟨A', hA'_sub_U, hA'_half, hA'_prop⟩ :=
    helfBSG_graph_dependentRandomChoice_markov_refinement (G := G) B U E τ ε hε_pos hU_card_pos hbadCountE

  have htwo_eps : (2 : ℝ) * ε = δ / 8 := by rw [hε_def]; ring
  have hA'_prop_clean : ∀ a ∈ A',
      ((U.filter fun a₁ ↦
        ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
        ≤ (δ / 8) * (U.card : ℝ) := by
    intro a ha
    have h := hA'_prop a ha
    have hrew : (2 * ε * (U.card : ℝ)) = (δ / 8) * (U.card : ℝ) := by
      rw [show (2 * ε * (U.card : ℝ)) = 2 * ε * (U.card : ℝ) from rfl, htwo_eps]
    linarith [hrew]

  have hA'_card_lb : (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have h1 : (δ / 8) * (A.card : ℝ) ≤ (U.card : ℝ) / 2 := by linarith [hU_card_lb]
    have : (1 - 1 / 2) * (U.card : ℝ) = (U.card : ℝ) / 2 := by ring
    linarith [hA'_half, this]

  have hrowDeg_lb : ∀ a ∈ U, (δ / 2) * (B.card : ℝ) ≤
      ((B.filter (fun b ↦ (a, b) ∈ E)).card : ℝ) := by
    intro a haU
    have haA₁ : a ∈ A₁ := hU_sub_A₁ haU
    rw [hA₁_def, Finset.mem_filter] at haA₁
    exact haA₁.2

  have hρ_pos : (0 : ℝ) < δ / 2 := by positivity
  have hρ_le : δ / 2 ≤ 1 := by linarith
  obtain ⟨B', hB'_sub, hB'_lb_drc, hpopCol⟩ :=
    helfBSG_graph_dependentRandomChoice_popular_columns (G := G) A B hAB E hE_sub U hU_sub hU_card_pos
      (δ / 2) hρ_pos hρ_le hrowDeg_lb

  have hB'_card_lb : (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) := by
    have h3 : (δ / 8) * (A.card : ℝ) ≤ (δ / 4) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hA_nn
    have hquarter_eq : (δ / 2) / 2 * (B.card : ℝ) = (δ / 4) * (A.card : ℝ) := by
      rw [hB_real_eq]; ring
    linarith [hB'_lb_drc, hquarter_eq]

  have hpopCol_clean : ∀ b ∈ B', (δ / 4) * (U.card : ℝ) ≤
      ((U.filter fun a ↦ (a, b) ∈ E).card : ℝ) := by
    intro b hb
    have h := hpopCol b hb
    have hrew : (δ / 2) / 2 * (U.card : ℝ) = (δ / 4) * (U.card : ℝ) := by ring
    linarith [hrew]
  refine ⟨U, A', B', τ, hU_sub, hA'_sub_U, hB'_sub, hτ_nn, hU_card_lb,
    hA'_card_lb, hB'_card_lb, hUτ_bound, hA'_prop_clean, hpopCol_clean⟩

private lemma helfBSG_graph_dependentRandomChoice_payoff_pointwise_count {G : Type*} [DecidableEq G]
    (δ : ℝ) (A B : Finset G) (E : Finset (G × G)) (U A' B' : Finset G) (τ : ℝ)
    (hU_sub : U ⊆ A) (_hA'_sub_U : A' ⊆ U) (_hB'_sub : B' ⊆ B)
    (hτ_nn : 0 ≤ τ)
    (hUτ_bound : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤ (δ / 8) * (U.card : ℝ) * τ)
    (hbadPartner : ∀ a ∈ A',
      ((U.filter fun a₁ ↦
        ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) < τ).card : ℝ)
        ≤ (δ / 8) * (U.card : ℝ))
    (hpopCol : ∀ b ∈ B',
      (δ / 4) * (U.card : ℝ) ≤
        ((U.filter fun a₁ ↦ (a₁, b) ∈ E).card : ℝ))
    (a : G) (ha : a ∈ A') (b : G) (hb : b ∈ B') :
    (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
      (((B ×ˢ A).filter fun q : G × G ↦
        (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical

  set Nb : Finset G := U.filter (fun a₁ ↦ (a₁, b) ∈ E) with hNb_def
  set Bad : Finset G := U.filter (fun a₁ ↦
    ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) < τ) with hBad_def
  have hNb_lb : (δ / 4) * (U.card : ℝ) ≤ (Nb.card : ℝ) := hpopCol b hb
  have hBad_ub : (Bad.card : ℝ) ≤ (δ / 8) * (U.card : ℝ) := hbadPartner a ha

  set Good : Finset G := Nb \ Bad with hGood_def
  have hGood_sub_Nb : Good ⊆ Nb := Finset.sdiff_subset
  have hNb_sub_U : Nb ⊆ U := Finset.filter_subset _ _
  have hGood_sub_U : Good ⊆ U := hGood_sub_Nb.trans hNb_sub_U
  have hGood_card_lb : (δ / 8) * (U.card : ℝ) ≤ (Good.card : ℝ) := by

    have hUnion : Nb ⊆ (Nb \ Bad) ∪ Bad := by
      intro x hx
      by_cases hxBad : x ∈ Bad
      · exact Finset.mem_union_right _ hxBad
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxBad⟩)
    have h1 : Nb.card ≤ ((Nb \ Bad) ∪ Bad).card := Finset.card_le_card hUnion
    have h2 : ((Nb \ Bad) ∪ Bad).card ≤ (Nb \ Bad).card + Bad.card :=
      Finset.card_union_le _ _
    have hreal : (Nb.card : ℝ) ≤ ((Nb \ Bad).card : ℝ) + (Bad.card : ℝ) := by
      have : (Nb.card : ℕ) ≤ (Nb \ Bad).card + Bad.card := le_trans h1 h2
      exact_mod_cast this
    have hGood_card_eq : ((Nb \ Bad).card : ℝ) = (Good.card : ℝ) := by
      rw [hGood_def]
    linarith [hreal, hNb_lb, hBad_ub, hGood_card_eq]

  have hGood_codeg : ∀ a₁ ∈ Good,
      τ ≤ ((B.filter fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E).card : ℝ) ∧ (a₁, b) ∈ E := by
    intro a₁ ha₁
    rw [hGood_def, Finset.mem_sdiff, hNb_def, Finset.mem_filter, hBad_def,
      Finset.mem_filter] at ha₁
    obtain ⟨⟨ha₁U, ha₁bE⟩, hnotBad⟩ := ha₁
    refine ⟨?_, ha₁bE⟩
    by_contra hlt
    push Not at hlt
    exact hnotBad ⟨ha₁U, hlt⟩

  set paths : Finset (G × G) := (B ×ˢ A).filter fun q : G × G ↦
    (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E with hpaths_def

  set fiber : G → Finset (G × G) := fun a₁ ↦
    (B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).image (fun b₁ ↦ (b₁, a₁))
    with hfiber_def

  have hfiber_card : ∀ a₁,
      (fiber a₁).card = (B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card := by
    intro a₁
    rw [hfiber_def]
    apply Finset.card_image_of_injective
    intro x y hxy
    exact (Prod.mk.injEq _ _ _ _).mp hxy |>.1

  have hfiber_sub : ∀ a₁ ∈ Good, fiber a₁ ⊆ paths := by
    intro a₁ ha₁ p hp
    rw [hfiber_def, Finset.mem_image] at hp
    obtain ⟨b₁, hb₁, hpeq⟩ := hp
    rw [Finset.mem_filter] at hb₁
    obtain ⟨hb₁B, habE, ha₁b₁E⟩ := hb₁
    have ha₁U : a₁ ∈ U := hGood_sub_U ha₁
    have ha₁A : a₁ ∈ A := hU_sub ha₁U
    obtain ⟨_, ha₁bE⟩ := hGood_codeg a₁ ha₁
    rw [hpaths_def, Finset.mem_filter, Finset.mem_product]
    rw [← hpeq]
    exact ⟨⟨hb₁B, ha₁A⟩, habE, ha₁b₁E, ha₁bE⟩

  have hfiber_disjoint : (Good : Set G).PairwiseDisjoint fiber := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro p hpx hpy
    rw [hfiber_def, Finset.mem_image] at hpx hpy
    obtain ⟨bx, _, hpx_eq⟩ := hpx
    obtain ⟨by_, _, hpy_eq⟩ := hpy
    have hsnd : p.2 = x := by rw [← hpx_eq]
    have hsnd' : p.2 = y := by rw [← hpy_eq]
    exact hxy (hsnd.symm.trans hsnd')

  have hbiUnion_card : (Good.biUnion fiber).card = ∑ a₁ ∈ Good, (fiber a₁).card := by
    exact Finset.card_biUnion (fun x hx y hy hxy ↦ hfiber_disjoint hx hy hxy)

  have hbiUnion_sub : Good.biUnion fiber ⊆ paths := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨a₁, ha₁, hp⟩ := hp
    exact hfiber_sub a₁ ha₁ hp
  have hcard_path_lb : (∑ a₁ ∈ Good, (fiber a₁).card : ℕ) ≤ paths.card := by
    calc (∑ a₁ ∈ Good, (fiber a₁).card : ℕ)
        = (Good.biUnion fiber).card := hbiUnion_card.symm
      _ ≤ paths.card := Finset.card_le_card hbiUnion_sub
  have hcard_path_lb_real : (∑ a₁ ∈ Good, ((fiber a₁).card : ℝ)) ≤ (paths.card : ℝ) := by
    have h : ((∑ a₁ ∈ Good, (fiber a₁).card : ℕ) : ℝ) ≤ (paths.card : ℝ) := by
      exact_mod_cast hcard_path_lb
    push_cast at h; exact h

  have hsum_lb : (Good.card : ℝ) * τ ≤ ∑ a₁ ∈ Good, ((fiber a₁).card : ℝ) := by
    rw [show (Good.card : ℝ) * τ = ∑ _a₁ ∈ Good, τ from by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun a₁ ha₁ ↦ ?_
    have hcard := hfiber_card a₁
    have hcodeg := (hGood_codeg a₁ ha₁).1
    have : ((fiber a₁).card : ℝ) =
        ((B.filter (fun b₁ ↦ (a, b₁) ∈ E ∧ (a₁, b₁) ∈ E)).card : ℝ) := by
      exact_mod_cast hcard
    rw [this]
    exact hcodeg

  have hGood_τ : (δ / 8) * (U.card : ℝ) * τ ≤ (Good.card : ℝ) * τ :=
    mul_le_mul_of_nonneg_right hGood_card_lb hτ_nn
  linarith [hUτ_bound, hGood_τ, hsum_lb, hcard_path_lb_real]

lemma helfBSG_graph_dependentRandomChoice_payoff_pointwise {G : Type*} [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical
  obtain ⟨U, A', B', τ, hU_sub, hA'_sub_U, hB'_sub, hτ_nn, _hU_card, hA'_card,
    hB'_card, hUτ_bound, hbadPartner, hpopCol⟩ :=
    helfBSG_graph_dependentRandomChoice_payoff_pointwise_witness δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense
  refine ⟨A', B', hA'_sub_U.trans hU_sub, hB'_sub, hA'_card, hB'_card, ?_⟩
  intro a ha b hb
  exact helfBSG_graph_dependentRandomChoice_payoff_pointwise_count δ A B E U A' B' τ hU_sub hA'_sub_U hB'_sub
    hτ_nn hUτ_bound hbadPartner hpopCol a ha b hb

lemma helfBSG_dense_bipartite_has_path3_rectangle {G : Type*} [AddCommGroup G] [DecidableEq G]
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_dense : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ)) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ^5 / 2^12) * (A.card : ℝ)^2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
  classical

  exact helfBSG_graph_dependentRandomChoice_payoff_pointwise δ hδ_pos hδ_le A B hA hAB E hE_sub hE_dense

lemma helfBSG_graph_balogSzemerediGowers_restricted_sumset {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ δ K : ℝ, 0 < δ → 0 < K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ A B : Finset G, A.Nonempty → B.Nonempty → A.card = B.card →
        ∀ E : Finset (G × G), E ⊆ A ×ˢ B →
          δ * (A.card : ℝ) ^ 2 ≤ (E.card : ℝ) →
          ((E.image (fun p ↦ p.1 + p.2)).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
            c * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
            c * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
            ((A' + B').card : ℝ) ≤ C * (A.card : ℝ) := by

  intro δ K hδ hK
  refine ⟨δ / 8, 2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5,
    by positivity, by positivity, ?_⟩
  intro A B hA hB hAB E hE_sub hE_lb hS_ub

  set n : ℕ := A.card with hn_def
  have hn_pos : 0 < n := hA.card_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_real_pos
  have hBcard_nat : B.card = n := hAB.symm
  have hBcard : (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hBcard_nat

  by_cases hδ_le : δ ≤ 1
  ·

    set S : Finset G := E.image (fun p ↦ p.1 + p.2) with hS_def
    have hSdef : ∀ p ∈ E, p.1 + p.2 ∈ S := by
      intro p hp; exact Finset.mem_image_of_mem _ hp

    have hE_lb_rect : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ) := by
      have hsq : δ * (A.card : ℝ) ^ 2 = δ * (A.card : ℝ) * (B.card : ℝ) := by
        rw [hBcard, hn_def]; ring
      linarith [hE_lb, hsq.le, hsq.symm.le]

    obtain ⟨A', B', hA'_sub, hB'_sub, hA'_card, hB'_card, hP_lb⟩ :=
      helfBSG_dense_bipartite_has_path3_rectangle δ hδ hδ_le A B hA hAB E hE_sub hE_lb_rect

    set M : ℕ := Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) with hM_def
    have hM_arg_nn : 0 ≤ (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 := by positivity
    have hM_floor_le : (M : ℝ) ≤ (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 :=
      Nat.floor_le hM_arg_nn
    have hM_floor_ge : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 - 1 < (M : ℝ) := by
      have h : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 <
          (Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2)
      have hMeq : (M : ℝ) = (Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) : ℝ) := by
        rfl
      rw [hMeq]; linarith

    have hM_cover : ∀ a ∈ A', ∀ b ∈ B',
        M ≤ ((S ×ˢ S ×ˢ S).filter
              (fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b)).card := by
      intro a ha b hb
      have hP : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) :=
        hP_lb a ha b hb
      have hP_n : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
        rw [hn_def]; exact hP
      have hbridge : (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℕ)
          ≤ ((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card :=
        helfBSG_path3_count_le_triple_rep_count A B S E hSdef a b
      have hbridge_R : (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ)
          ≤ (((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card : ℝ) := by
        exact_mod_cast hbridge
      have hMR : (M : ℝ) ≤ (((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card : ℝ) :=
        le_trans hM_floor_le (le_trans hP_n hbridge_R)
      exact_mod_cast hMR

    have hMS3 : M * (A' + B').card ≤ S.card ^ 3 :=
      helfBSG_restricted_sumset_via_multiplicity A' B' S M hM_cover
    have hMS3_R : (M : ℝ) * ((A' + B').card : ℝ) ≤ ((S.card : ℝ)) ^ 3 := by
      have h := hMS3
      have hh : ((M * (A' + B').card : ℕ) : ℝ) ≤ ((S.card ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hh; exact hh

    have hS_card_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hSn_ub : (S.card : ℝ) ≤ K * (n : ℝ) := by
      have := hS_ub; rw [hn_def]; exact this
    have hSn_cube_ub : (S.card : ℝ) ^ 3 ≤ K ^ 3 * (n : ℝ) ^ 3 := by
      have h2 : (S.card : ℝ) ^ 3 ≤ (K * (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hS_card_nn hSn_ub 3
      have heq : (K * (n : ℝ)) ^ 3 = K ^ 3 * (n : ℝ) ^ 3 := by ring
      rw [heq] at h2; exact h2

    have hMSc : (M : ℝ) * ((A' + B').card : ℝ) ≤ K ^ 3 * (n : ℝ) ^ 3 :=
      le_trans hMS3_R hSn_cube_ub

    refine ⟨A', B', hA'_sub, hB'_sub, ?_, ?_, ?_⟩
    ·
      have h := hA'_card
      rw [hn_def]; exact h
    ·
      have h := hB'_card
      rw [hn_def]; exact h
    ·

      have hδ5_pos : (0 : ℝ) < δ ^ 5 := by positivity
      have h2pow12_pos : (0 : ℝ) < (2 : ℝ) ^ 12 := by positivity
      have h2pow13_pos : (0 : ℝ) < (2 : ℝ) ^ 13 := by positivity
      have hK3_pos : (0 : ℝ) < K ^ 3 := by positivity
      have h_AplusB_nn : (0 : ℝ) ≤ ((A' + B').card : ℝ) := Nat.cast_nonneg _
      have hConstC_nn : (0 : ℝ) ≤ 2 ^ 12 / δ ^ 5 := by positivity
      have hConstC1_nn : (0 : ℝ) ≤ 2 ^ 13 * K ^ 3 / δ ^ 5 := by positivity
      by_cases hM_zero : M = 0
      ·
        have hM0R : (M : ℝ) = 0 := by exact_mod_cast hM_zero
        have hsmall : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 < 1 := by
          have h := hM_floor_ge; rw [hM0R] at h; linarith
        have hn2_ub : (n : ℝ) ^ 2 < 2 ^ 12 / δ ^ 5 := by
          have hpow_inv : (0 : ℝ) < 2 ^ 12 / δ ^ 5 := by positivity
          have hh : (n : ℝ) ^ 2 = ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) * (2 ^ 12 / δ ^ 5) := by
            field_simp
          rw [hh]
          have h_ineq : ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) * (2 ^ 12 / δ ^ 5) <
              1 * (2 ^ 12 / δ ^ 5) :=
            mul_lt_mul_of_pos_right hsmall hpow_inv
          linarith

        have hAplusB_le_prod : (A' + B').card ≤ A'.card * B'.card :=
          Finset.card_add_le
        have hA'_le_n : A'.card ≤ n := by
          have := Finset.card_le_card hA'_sub
          rw [← hn_def] at this; exact this
        have hB'_le_n : B'.card ≤ n := by
          have := Finset.card_le_card hB'_sub
          rw [hBcard_nat] at this; exact this
        have hA'B'_le_n2_nat : A'.card * B'.card ≤ n * n := by
          exact Nat.mul_le_mul hA'_le_n hB'_le_n
        have hAplusB_le_n2 : (A' + B').card ≤ n * n :=
          le_trans hAplusB_le_prod hA'B'_le_n2_nat
        have hAplusB_le_n2R : ((A' + B').card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h : ((A' + B').card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hAplusB_le_n2
          push_cast at h
          have heq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
          linarith
        have hAplusB_lt_const : ((A' + B').card : ℝ) < 2 ^ 12 / δ ^ 5 :=
          lt_of_le_of_lt hAplusB_le_n2R hn2_ub

        have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hconst_le : 2 ^ 12 / δ ^ 5 ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn_ge_one hConstC_nn
          simpa using this
        have hAplusB_le_constn : ((A' + B').card : ℝ) ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) :=
          le_trans (le_of_lt hAplusB_lt_const) hconst_le

        have hsum_expand : (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) =
            (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) + (2 ^ 12 / δ ^ 5) * (n : ℝ) := by ring
        have hC1n_nn : 0 ≤ (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) :=
          mul_nonneg hConstC1_nn hn_nn
        have hcomb : (2 ^ 12 / δ ^ 5) * (n : ℝ) ≤
            (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          rw [hsum_expand]; linarith
        linarith
      ·
        have hM_ge_one : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_zero
        have hM_geR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_one
        have hM_pos_R : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_geR
        have h_two_M : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
          have h1 := hM_floor_ge
          linarith
        have h_M_lower : (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 ≤ (M : ℝ) := by
          have h_div : (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 =
              ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) / 2 := by ring
          rw [h_div]; linarith

        have h_mul1 : ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((A' + B').card : ℝ) ≤
            (M : ℝ) * ((A' + B').card : ℝ) := by
          exact mul_le_mul_of_nonneg_right h_M_lower h_AplusB_nn
        have h_chain : ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((A' + B').card : ℝ) ≤
            K ^ 3 * (n : ℝ) ^ 3 := le_trans h_mul1 hMSc

        have h_div_pos : (0 : ℝ) < (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 := by positivity
        have hδ5_ne : (δ ^ 5 : ℝ) ≠ 0 := ne_of_gt hδ5_pos
        have h_target_eq : K ^ 3 * (n : ℝ) ^ 3 =
            ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ)) := by
          rw [show ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ)) =
              (δ ^ 5 / δ ^ 5) * (K ^ 3 * (n : ℝ) ^ 3) by ring]
          rw [div_self hδ5_ne, one_mul]
        rw [h_target_eq] at h_chain
        have h_AplusB_le_lin : ((A' + B').card : ℝ) ≤ (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) :=
          le_of_mul_le_mul_left h_chain h_div_pos

        have hC2n_nn : 0 ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) := mul_nonneg hConstC_nn hn_nn
        have h_final_const_ineq :
            (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) ≤
              (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          have hexpand : (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) =
              (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) + (2 ^ 12 / δ ^ 5) * (n : ℝ) := by ring
          rw [hexpand]; linarith
        linarith
  ·
    exfalso
    push Not at hδ_le
    have hE_le_AB : E.card ≤ (A ×ˢ B).card := Finset.card_le_card hE_sub
    have hAB_card : (A ×ˢ B).card = n * n := by
      rw [Finset.card_product, ← hn_def, hBcard_nat]
    have hE_le_n2_nat : E.card ≤ n * n := by rw [← hAB_card]; exact hE_le_AB
    have hE_le_n2 : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : ((E.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hE_le_n2_nat
      push_cast at h
      have heq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      linarith
    have hδn2 : δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
      have h := hE_lb; rw [hn_def]; exact h

    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hδ_le_one : δ ≤ 1 := by
      have h1 : δ * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := le_trans hδn2 hE_le_n2
      have h2 : δ * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right h2 hn2_pos
    linarith

lemma helfBSG_graph_balogSzemerediGowers_restricted_sumset_explicit {G : Type*} [AddCommGroup G] [DecidableEq G]
    (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K)
    (A B : Finset G) (hA : A.Nonempty) (_hB : B.Nonempty) (hAB : A.card = B.card)
    (E : Finset (G × G)) (hE_sub : E ⊆ A ×ˢ B)
    (hE_lb : δ * (A.card : ℝ) ^ 2 ≤ (E.card : ℝ))
    (hS_ub : ((E.image (fun p ↦ p.1 + p.2)).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧
      (δ / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (δ / 8) * (A.card : ℝ) ≤ (B'.card : ℝ) ∧
      ((A' + B').card : ℝ) ≤ (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (A.card : ℝ) := by

  set n : ℕ := A.card with hn_def
  have hn_pos : 0 < n := hA.card_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_real_pos
  have hBcard_nat : B.card = n := hAB.symm
  have hBcard : (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hBcard_nat
  by_cases hδ_le : δ ≤ 1
  ·
    set S : Finset G := E.image (fun p ↦ p.1 + p.2) with hS_def
    have hSdef : ∀ p ∈ E, p.1 + p.2 ∈ S := by
      intro p hp; exact Finset.mem_image_of_mem _ hp
    have hE_lb_rect : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (E.card : ℝ) := by
      have hsq : δ * (A.card : ℝ) ^ 2 = δ * (A.card : ℝ) * (B.card : ℝ) := by
        rw [hBcard, hn_def]; ring
      linarith [hE_lb, hsq.le, hsq.symm.le]
    obtain ⟨A', B', hA'_sub, hB'_sub, hA'_card, hB'_card, hP_lb⟩ :=
      helfBSG_dense_bipartite_has_path3_rectangle δ hδ hδ_le A B hA hAB E hE_sub hE_lb_rect
    set M : ℕ := Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) with hM_def
    have hM_arg_nn : 0 ≤ (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 := by positivity
    have hM_floor_le : (M : ℝ) ≤ (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 :=
      Nat.floor_le hM_arg_nn
    have hM_floor_ge : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 - 1 < (M : ℝ) := by
      have h : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 <
          (Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2)
      have hMeq : (M : ℝ) = (Nat.floor ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) : ℝ) := by
        rfl
      rw [hMeq]; linarith
    have hM_cover : ∀ a ∈ A', ∀ b ∈ B',
        M ≤ ((S ×ˢ S ×ˢ S).filter
              (fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b)).card := by
      intro a ha b hb
      have hP : (δ ^ 5 / 2 ^ 12) * (A.card : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) :=
        hP_lb a ha b hb
      have hP_n : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 ≤
          (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ) := by
        rw [hn_def]; exact hP
      have hbridge : (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℕ)
          ≤ ((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card :=
        helfBSG_path3_count_le_triple_rep_count A B S E hSdef a b
      have hbridge_R : (((B ×ˢ A).filter fun q : G × G ↦
            (a, q.1) ∈ E ∧ (q.2, q.1) ∈ E ∧ (q.2, b) ∈ E).card : ℝ)
          ≤ (((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card : ℝ) := by
        exact_mod_cast hbridge
      have hMR : (M : ℝ) ≤ (((S ×ˢ S ×ˢ S).filter
              fun p : G × G × G ↦ p.1 - p.2.1 + p.2.2 = a + b).card : ℝ) :=
        le_trans hM_floor_le (le_trans hP_n hbridge_R)
      exact_mod_cast hMR
    have hMS3 : M * (A' + B').card ≤ S.card ^ 3 :=
      helfBSG_restricted_sumset_via_multiplicity A' B' S M hM_cover
    have hMS3_R : (M : ℝ) * ((A' + B').card : ℝ) ≤ ((S.card : ℝ)) ^ 3 := by
      have h := hMS3
      have hh : ((M * (A' + B').card : ℕ) : ℝ) ≤ ((S.card ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hh; exact hh
    have hS_card_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hSn_ub : (S.card : ℝ) ≤ K * (n : ℝ) := by
      have := hS_ub; rw [hn_def]; exact this
    have hSn_cube_ub : (S.card : ℝ) ^ 3 ≤ K ^ 3 * (n : ℝ) ^ 3 := by
      have h2 : (S.card : ℝ) ^ 3 ≤ (K * (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hS_card_nn hSn_ub 3
      have heq : (K * (n : ℝ)) ^ 3 = K ^ 3 * (n : ℝ) ^ 3 := by ring
      rw [heq] at h2; exact h2
    have hMSc : (M : ℝ) * ((A' + B').card : ℝ) ≤ K ^ 3 * (n : ℝ) ^ 3 :=
      le_trans hMS3_R hSn_cube_ub
    refine ⟨A', B', hA'_sub, hB'_sub, ?_, ?_, ?_⟩
    ·
      have h := hA'_card
      rw [hn_def]; exact h
    ·
      have h := hB'_card
      rw [hn_def]; exact h
    ·
      have hδ5_pos : (0 : ℝ) < δ ^ 5 := by positivity
      have h_AplusB_nn : (0 : ℝ) ≤ ((A' + B').card : ℝ) := Nat.cast_nonneg _
      have hConstC_nn : (0 : ℝ) ≤ 2 ^ 12 / δ ^ 5 := by positivity
      have hConstC1_nn : (0 : ℝ) ≤ 2 ^ 13 * K ^ 3 / δ ^ 5 := by positivity
      by_cases hM_zero : M = 0
      · have hM0R : (M : ℝ) = 0 := by exact_mod_cast hM_zero
        have hsmall : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 < 1 := by
          have h := hM_floor_ge; rw [hM0R] at h; linarith
        have hn2_ub : (n : ℝ) ^ 2 < 2 ^ 12 / δ ^ 5 := by
          have hpow_inv : (0 : ℝ) < 2 ^ 12 / δ ^ 5 := by positivity
          have hh : (n : ℝ) ^ 2 = ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) * (2 ^ 12 / δ ^ 5) := by
            field_simp
          rw [hh]
          have h_ineq : ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) * (2 ^ 12 / δ ^ 5) <
              1 * (2 ^ 12 / δ ^ 5) :=
            mul_lt_mul_of_pos_right hsmall hpow_inv
          linarith
        have hAplusB_le_prod : (A' + B').card ≤ A'.card * B'.card :=
          Finset.card_add_le
        have hA'_le_n : A'.card ≤ n := by
          have := Finset.card_le_card hA'_sub
          rw [← hn_def] at this; exact this
        have hB'_le_n : B'.card ≤ n := by
          have := Finset.card_le_card hB'_sub
          rw [hBcard_nat] at this; exact this
        have hA'B'_le_n2_nat : A'.card * B'.card ≤ n * n := by
          exact Nat.mul_le_mul hA'_le_n hB'_le_n
        have hAplusB_le_n2 : (A' + B').card ≤ n * n :=
          le_trans hAplusB_le_prod hA'B'_le_n2_nat
        have hAplusB_le_n2R : ((A' + B').card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h : ((A' + B').card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hAplusB_le_n2
          push_cast at h
          have heq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
          linarith
        have hAplusB_lt_const : ((A' + B').card : ℝ) < 2 ^ 12 / δ ^ 5 :=
          lt_of_le_of_lt hAplusB_le_n2R hn2_ub
        have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hconst_le : 2 ^ 12 / δ ^ 5 ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn_ge_one hConstC_nn
          simpa using this
        have hAplusB_le_constn : ((A' + B').card : ℝ) ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) :=
          le_trans (le_of_lt hAplusB_lt_const) hconst_le
        have hsum_expand : (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) =
            (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) + (2 ^ 12 / δ ^ 5) * (n : ℝ) := by ring
        have hC1n_nn : 0 ≤ (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) :=
          mul_nonneg hConstC1_nn hn_nn
        have hcomb : (2 ^ 12 / δ ^ 5) * (n : ℝ) ≤
            (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          rw [hsum_expand]; linarith
        linarith
      · have hM_ge_one : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_zero
        have hM_geR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_one
        have h_two_M : (δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
          have h1 := hM_floor_ge; linarith
        have h_M_lower : (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 ≤ (M : ℝ) := by
          have h_div : (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 =
              ((δ ^ 5 / 2 ^ 12) * (n : ℝ) ^ 2) / 2 := by ring
          rw [h_div]; linarith
        have h_mul1 : ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((A' + B').card : ℝ) ≤
            (M : ℝ) * ((A' + B').card : ℝ) := by
          exact mul_le_mul_of_nonneg_right h_M_lower h_AplusB_nn
        have h_chain : ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((A' + B').card : ℝ) ≤
            K ^ 3 * (n : ℝ) ^ 3 := le_trans h_mul1 hMSc
        have h_div_pos : (0 : ℝ) < (δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2 := by positivity
        have hδ5_ne : (δ ^ 5 : ℝ) ≠ 0 := ne_of_gt hδ5_pos
        have h_target_eq : K ^ 3 * (n : ℝ) ^ 3 =
            ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ)) := by
          rw [show ((δ ^ 5 / 2 ^ 13) * (n : ℝ) ^ 2) * ((2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ)) =
              (δ ^ 5 / δ ^ 5) * (K ^ 3 * (n : ℝ) ^ 3) by ring]
          rw [div_self hδ5_ne, one_mul]
        rw [h_target_eq] at h_chain
        have h_AplusB_le_lin : ((A' + B').card : ℝ) ≤ (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) :=
          le_of_mul_le_mul_left h_chain h_div_pos
        have hC2n_nn : 0 ≤ (2 ^ 12 / δ ^ 5) * (n : ℝ) := mul_nonneg hConstC_nn hn_nn
        have h_final_const_ineq :
            (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) ≤
              (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) := by
          have hexpand : (2 ^ 13 * K ^ 3 / δ ^ 5 + 2 ^ 12 / δ ^ 5) * (n : ℝ) =
              (2 ^ 13 * K ^ 3 / δ ^ 5) * (n : ℝ) + (2 ^ 12 / δ ^ 5) * (n : ℝ) := by ring
          rw [hexpand]; linarith
        linarith
  ·
    exfalso
    push Not at hδ_le
    have hE_le_AB : E.card ≤ (A ×ˢ B).card := Finset.card_le_card hE_sub
    have hAB_card : (A ×ˢ B).card = n * n := by
      rw [Finset.card_product, ← hn_def, hBcard_nat]
    have hE_le_n2_nat : E.card ≤ n * n := by rw [← hAB_card]; exact hE_le_AB
    have hE_le_n2 : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : ((E.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hE_le_n2_nat
      push_cast at h
      have heq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      linarith
    have hδn2 : δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
      have h := hE_lb; rw [hn_def]; exact h
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hδ_le_one : δ ≤ 1 := by
      have h1 : δ * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := le_trans hδn2 hE_le_n2
      have h2 : δ * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right h2 hn2_pos
    linarith

open scoped Pointwise

set_option maxHeartbeats 1200000 in
theorem prove_claim_17 : claim_17 := by
  let C : ℝ := 2^32
  refine ⟨1/8,C,by norm_num,by norm_num [C],?_⟩
  intro G _ _ A S K hK hS hsizes hsum
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅,by simp,by simp,by simp⟩
  let a : ℝ := A.card
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hs : (S.card : ℝ) ≤ a^2 := by
    have hs := Finset.card_le_card hS
    change S.card ≤ (A ×ˢ A).card at hs
    rw [Finset.card_product, ← pow_two] at hs
    change (S.card : ℝ) ≤ (A.card : ℝ)^2
    exact_mod_cast hs
  have hK₁ : 1 ≤ K := by
    have hh := (div_le_iff₀ hK).1 (hsizes.trans hs)
    have hp : 0 < a^2 := by positivity
    exact le_of_mul_le_mul_left (by simpa using hh) hp
  obtain ⟨X,Y,hX,hY,hXcard,hYcard,hXY⟩ :=
    helfBSG_graph_balogSzemerediGowers_restricted_sumset_explicit
      (1/K) K (by positivity) hK A A hA hA rfl S hS
      (by convert hsizes using 1 <;> ring)
      (by simpa only [helfRestrictedSums] using hsum)
  change (1/K/8)*a ≤ (X.card : ℝ) at hXcard
  change (1/K/8)*a ≤ (Y.card : ℝ) at hYcard
  have heq : (1/K/8)*a = a/(8*K) := by field_simp
  have hXlow : a/(8*K) ≤ (X.card : ℝ) := heq ▸ hXcard
  have hYlow : a/(8*K) ≤ (Y.card : ℝ) := heq ▸ hYcard
  have hCross : ((X+Y).card : ℝ) ≤ ((2:ℝ)^14 * K^8)*a := by
    have he : (2:ℝ)^13*K^3/(1/K)^5+2^12/(1/K)^5 =
        2^13*K^8+2^12*K^5 := by field_simp <;> ring
    rw [he] at hXY
    have hpow : K^5 ≤ K^8 := pow_le_pow_right₀ hK₁ (by decide)
    have hnonneg : 0 ≤ K^8 := by positivity
    exact hXY.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hpow,hnonneg]) ha.le)
  have htri : ((X+X).card : ℝ)*(Y.card : ℝ) ≤ ((X+Y).card : ℝ)^2 := by
    have hi := Finset.ruzsa_triangle_inequality_add_add_add X Y X
    rw [add_comm Y X, ← pow_two] at hi
    exact_mod_cast hi
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (X+Y).card) hCross 2
  have hn : ((X+X).card : ℝ) * (a/(8*K)) ≤ (((2:ℝ)^14*K^8)*a)^2 :=
    (mul_le_mul_of_nonneg_left hYlow (Nat.cast_nonneg _)).trans (htri.trans hsq)
  have hD : 0 < a/(8*K) := by positivity
  have hsmall : ((X+X).card : ℝ) ≤ (2:ℝ)^31*K^17*a := by
    calc
      _ ≤ (((2:ℝ)^14*K^8)*a)^2 / (a/(8*K)) := (le_div_iff₀ hD).2 hn
      _ = _ := by field_simp <;> ring
  have hCexp : (17:ℝ) ≤ C := by norm_num [C]
  have hkexp : K^17 ≤ K^C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK₁ hCexp
  have hKinv : K^(-C) ≤ 1/K := by
    have h := Real.rpow_le_rpow_of_exponent_le hK₁ (show -C ≤ (-1:ℝ) by linarith)
    simpa [Real.rpow_neg_one,one_div] using h
  refine ⟨X,hX,?_,?_⟩
  · have hl : (1/8:ℝ)*(1/K)*a = a/(8*K) := by field_simp <;> ring
    rw [← hl] at hXlow
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKinv (by norm_num)) ha.le).trans hXlow
  · refine hsmall.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num [C]) hkexp (by positivity) (by norm_num [C])) ha.le

end Audit.A6050
