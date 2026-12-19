import Mathlib
import Audit.A6953

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7592

open BigOperators Finset Classical

noncomputable def quadRadical {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : Submodule (ZMod p) V :=
  LinearMap.ker (QuadraticMap.polarBilin Q)

noncomputable def quadRank {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : ℕ :=
  Module.finrank (ZMod p) V - Module.finrank (ZMod p) (quadRadical Q)

lemma quadRank_le {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) : quadRank Q ≤ Module.finrank (ZMod p) V :=
  Nat.sub_le _ _

def nuFn (p : ℕ) (ζ : ZMod p) : ℤ :=
  if ζ = 0 then (p : ℤ) - 1 else -1

noncomputable def BForm (p m : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 * j ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => ∑ i : Fin j, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩)
    (fun a x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun x x' y => by
      simp only [QuadraticMap.polar, Pi.add_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun a x y => by
      simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

@[simp]
lemma BForm_apply (p m : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 * j ≤ m) (x : Fin m → ZMod p) :
    BForm p m j hj x = ∑ i : Fin j, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ := rfl

noncomputable def singleSqForm (p m : ℕ) [Fact p.Prime] (k : Fin m) (μ : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => μ * (x k) ^ 2)
    (fun a x => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y => by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
    (fun a x y => by simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma singleSqForm_apply (p m : ℕ) [Fact p.Prime] (k : Fin m) (μ : ZMod p) (x : Fin m → ZMod p) :
    singleSqForm p m k μ x = μ * (x k) ^ 2 := rfl

noncomputable def typeIForm (p m r : ℕ) [Fact p.Prime] (hr : Even r) (hrm : r ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m (r / 2) (by obtain ⟨k, rfl⟩ := hr; omega)

noncomputable def typeIIForm (p m r : ℕ) [Fact p.Prime] (hr : Odd r) (hrm : r ≤ m) (μ : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m ((r - 1) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    singleSqForm p m ⟨m - 1, by obtain ⟨k, rfl⟩ := hr; omega⟩ μ

noncomputable def typeIIIForm (p m r : ℕ) [Fact p.Prime] (hr : Even r) (hr2 : 2 ≤ r)
    (hrm : r ≤ m) (ς : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m ((r - 2) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    singleSqForm p m ⟨r - 2, by omega⟩ 1 +
    singleSqForm p m ⟨r - 1, by omega⟩ (-ς)

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def walshTransform {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) (lam : F) : ℂ :=
  ∑ x : F, omegaP p ^ (f x - Algebra.trace (ZMod p) F (lam * x)).val

def IsBent (p m : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) : Prop :=
  ∀ lam : F, ‖walshTransform f lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (ς : ZMod p), ¬ IsSquare ς →
  ∀ (Q : QuadraticForm (ZMod p) (Fin m → ZMod p)),
  let r := quadRank Q
  have hrm : r ≤ m := by
    simpa [r, Module.finrank_fin_fun] using quadRank_le Q
  (∃ (hr : Even r), Q.Equivalent (typeIForm p m r hr hrm) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1)) ∨
  (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧
    Q.Equivalent (typeIIForm p m r hr hrm μ) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2)) ∨
  (∃ (hr : Even r) (hr2 : 2 ≤ r),
    Q.Equivalent (typeIIIForm p m r hr hr2 hrm ς) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1))

def claim_2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  quadRank Q = m →
  ∀ lam : F, ‖walshTransform Q lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

lemma odd_prime_ge_three {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.out.two_le
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma odd_prime_ne_two {p : ℕ} [Fact p.Prime] (hodd : Odd p) : p ≠ 2 := by
  have := odd_prime_ge_three hodd
  omega

lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact odd_prime_ne_two hodd

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have h3 := odd_prime_ge_three hodd
  have := Nat.le_of_dvd (by omega) h2
  omega

noncomputable def invertibleTwoZMod {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    Invertible (2 : ZMod p) :=
  invertibleOfNonzero (two_ne_zero_zmod hodd)

lemma nuFn_sum_zero {p : ℕ} [Fact p.Prime] : ∑ a : ZMod p, nuFn p a = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : nuFn p 0 = (p : ℤ) - 1 := by simp [nuFn]
  have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p), nuFn p x = -((p : ℤ) - 1) := by
    have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), nuFn p x = (-1 : ℤ) := by
      intro x hx
      have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [nuFn, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    omega
  rw [h0, hrest]
  ring

lemma nuFn_conv {p : ℕ} [Fact p.Prime] (ζ : ZMod p) :
    ∑ a : ZMod p, nuFn p a * nuFn p (ζ - a) = (p : ℤ) * nuFn p ζ := by
  have hrewrite : ∀ x : ZMod p, nuFn p x = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x; by_cases hx : x = 0 <;> simp [nuFn, hx]
  calc ∑ a : ZMod p, nuFn p a * nuFn p (ζ - a)
      = ∑ a : ZMod p, nuFn p a * ((if ζ - a = 0 then (p : ℤ) else 0) - 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [hrewrite (ζ - a)]
    _ = (∑ a : ZMod p, nuFn p a * (if ζ - a = 0 then (p : ℤ) else 0)) -
          ∑ a : ZMod p, nuFn p a := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a : ZMod p, if a = ζ then nuFn p a * (p : ℤ) else 0) - 0 := by
          rw [nuFn_sum_zero]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a = ζ
          · subst h; simp
          · have hne : ζ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
    _ = (p : ℤ) * nuFn p ζ := by
          simp [mul_comm]

lemma eta_nuFn_conv {p : ℕ} [Fact p.Prime] (hodd : Odd p) (μ ζ : ZMod p) :
    ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a) =
      (p : ℤ) * quadraticChar (ZMod p) (μ * ζ) := by
  have hrewrite : ∀ x : ZMod p, nuFn p x = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x; by_cases hx : x = 0 <;> simp [nuFn, hx]
  have hsum0 : ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) = 0 := by
    simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd),
      mul_zero]
  calc ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a)
      = ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * ((if ζ - a = 0 then (p : ℤ) else 0) - 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [hrewrite (ζ - a)]
    _ = (∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * (if ζ - a = 0 then (p : ℤ) else 0)) -
          ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a : ZMod p, if a = ζ then quadraticChar (ZMod p) (μ * a) * (p : ℤ) else 0) - 0 := by
          rw [hsum0]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a = ζ
          · subst h; simp
          · have hne : ζ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
    _ = (p : ℤ) * quadraticChar (ZMod p) (μ * ζ) := by
          simp [mul_comm]

lemma card_sq_mul_eq {p : ℕ} [Fact p.Prime] (hodd : Odd p) {μ : ZMod p} (hμ : μ ≠ 0)
    (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => μ * x ^ 2 = ζ)).card : ℤ) =
      1 + quadraticChar (ZMod p) (μ * ζ) := by
  have hfilt : Finset.univ.filter (fun x : ZMod p => μ * x ^ 2 = ζ) =
      {x : ZMod p | x ^ 2 = μ⁻¹ * ζ}.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · intro h; rw [← h, inv_mul_cancel_left₀ hμ]
    · intro h; rw [h, mul_inv_cancel_left₀ hμ]
  rw [hfilt, quadraticChar_card_sqrts (ringChar_zmod_ne_two hodd)]
  have hchar : quadraticChar (ZMod p) (μ⁻¹ * ζ) = quadraticChar (ZMod p) (μ * ζ) := by
    have h1 : μ⁻¹ * ζ = (μ⁻¹) ^ 2 * (μ * ζ) := by
      field_simp [hμ]
    rw [h1, map_mul, quadraticChar_sq_one' (inv_ne_zero hμ), one_mul]
  rw [hchar]
  ring

lemma card_mul_pair_eq {p : ℕ} [Fact p.Prime] (ζ : ZMod p) :
    ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ)).card : ℤ) =
      (p : ℤ) + nuFn p ζ := by
  by_cases hζ : ζ = 0
  · subst hζ
    have hfilt : Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = 0) =
        (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y))) ∪
        (Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, mul_eq_zero, Prod.mk.injEq]
      constructor
      · rintro (rfl | rfl)
        · left; exact ⟨y, rfl, rfl⟩
        · right; exact ⟨x, rfl, rfl⟩
      · rintro (⟨y', rfl, rfl⟩ | ⟨x', rfl, rfl⟩)
        · left; rfl
        · right; rfl
    rw [hfilt, Finset.card_union]
    have h1 : (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y))).card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ,
        ZMod.card]
    have h2 : (Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))).card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
        ZMod.card]
    have hinter : (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y)) ∩
        Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))) = {((0 : ZMod p), (0 : ZMod p))} := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h1, h2, hinter, Finset.card_singleton]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp only [nuFn, ↓reduceIte]
    omega
  · have hbij : Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ) =
        (Finset.univ.filter (fun x : ZMod p => x ≠ 0)).image (fun x => (x, x⁻¹ * ζ)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have hx : x ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact hζ h.symm
        refine ⟨x, hx, Prod.ext rfl ?_⟩
        rw [← h, inv_mul_cancel_left₀ hx]
      · rintro ⟨x', hx', hxy⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact mul_inv_cancel_left₀ hx' ζ
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hcard : (Finset.univ.filter (fun x : ZMod p => x ≠ 0)).card = p - 1 := by
      have : Finset.univ.filter (fun x : ZMod p => x ≠ 0) = Finset.univ \ {(0 : ZMod p)} := by
        ext x; simp
      rw [this, Finset.card_sdiff]
      simp [ZMod.card]
    rw [hcard]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp only [nuFn, hζ, ↓reduceIte]
    omega

lemma exists_rep_two_squares {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :
    ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 = c := by
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => a * x ^ 2)
  let S₂ : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => c - b * y ^ 2)
  have hcard_sq : ∀ (d : ZMod p), d ≠ 0 → ∀ (shift : ZMod p),
      p + 1 ≤ 2 * (Finset.univ.image (fun x : ZMod p => shift + d * x ^ 2)).card := by
    intro d hd shift
    let f : ZMod p → ZMod p := fun x => shift + d * x ^ 2
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ.image f) (fun x hx => Finset.mem_image_of_mem f hx)
    rw [Finset.card_univ, ZMod.card] at hsum
    have h0mem : shift ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
    have hfib0 : (Finset.univ.filter (fun x : ZMod p => f x = shift)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod p => f x = shift) = {0} := by
        ext x
        simp [f, hd]
      rw [this, Finset.card_singleton]
    have hfible : ∀ t ∈ Finset.univ.image f, (Finset.univ.filter (fun x : ZMod p => f x = t)).card ≤ 2 := by
      intro t _
      have hsub : Finset.univ.filter (fun x : ZMod p => f x = t) =
          Finset.univ.filter (fun x : ZMod p => d * x ^ 2 = t - shift) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      rw [hsub]
      have hcard := card_sq_mul_eq hodd hd (t - shift)
      have hle : quadraticChar (ZMod p) (d * (t - shift)) ≤ 1 := by
        by_cases hz : d * (t - shift) = 0
        · rw [hz, quadraticChar_zero]; omega
        · rcases quadraticChar_dichotomy hz with h | h <;> omega
      omega
    rw [← Finset.add_sum_erase _ _ h0mem, hfib0] at hsum
    have hsum_le : ∑ t ∈ (Finset.univ.image f).erase shift,
        (Finset.univ.filter (fun x : ZMod p => f x = t)).card ≤
        2 * ((Finset.univ.image f).erase shift).card := by
      calc ∑ t ∈ (Finset.univ.image f).erase shift,
            (Finset.univ.filter (fun x : ZMod p => f x = t)).card
          ≤ ∑ _t ∈ (Finset.univ.image f).erase shift, 2 :=
            Finset.sum_le_sum fun t ht => hfible t (Finset.mem_of_mem_erase ht)
        _ = 2 * ((Finset.univ.image f).erase shift).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdiff : ((Finset.univ.image f).erase shift).card + 1 = (Finset.univ.image f).card := by
      rw [Finset.card_erase_of_mem h0mem]
      have : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨shift, h0mem⟩
      omega
    have hsum' : p = 1 + ∑ t ∈ (Finset.univ.image f).erase shift,
        (Finset.univ.filter (fun x : ZMod p => f x = t)).card := hsum
    change p + 1 ≤ 2 * (Finset.univ.image f).card
    omega
  have hS1 : p + 1 ≤ 2 * S₁.card := by
    have h := hcard_sq a ha 0
    simpa [S₁] using h
  have hS2 : p + 1 ≤ 2 * S₂.card := by
    have h := hcard_sq (-b) (neg_ne_zero.mpr hb) c
    have heq : Finset.univ.image (fun x : ZMod p => c + -b * x ^ 2) = S₂ := by
      ext t; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by ring⟩
    rwa [heq] at h
  have hgt : Fintype.card (ZMod p) < S₁.card + S₂.card := by
    rw [ZMod.card]; omega
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨t, ht1, ht2⟩
  rcases Finset.mem_image.mp ht1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨y, _, hy⟩
  refine ⟨x, y, ?_⟩
  linear_combination -hy

lemma card_norm_pair_eq {p : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) (ζ : ZMod p) :
    ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = ζ)).card : ℤ) =
      (p : ℤ) - nuFn p ζ := by
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  let S : ZMod p → Finset (ZMod p × ZMod p) :=
    fun a => Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = a)
  have hS0 : (S 0).card = 1 := by
    have : S 0 = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hy : y = 0
        · subst hy; simp at h; exact ⟨h, rfl⟩
        · exfalso; apply hς
          refine ⟨x * y⁻¹, ?_⟩
          have h1 : x ^ 2 = ς * y ^ 2 := sub_eq_zero.mp h
          have : (x * y⁻¹) * (x * y⁻¹) = x ^ 2 * (y ^ 2)⁻¹ := by ring
          rw [this, h1]
          field_simp [hy]
      · rintro ⟨rfl, rfl⟩; ring
    rw [this, Finset.card_singleton]
  have hSa : ∀ a : ZMod p, a ≠ 0 → (S a).card = (S 1).card := by
    intro a ha
    obtain ⟨x0, y0, hxy0⟩ := exists_rep_two_squares hodd one_ne_zero (neg_ne_zero.mpr hς0) a
    have hnorm0 : x0 ^ 2 - ς * y0 ^ 2 = a := by linear_combination hxy0
    symm
    refine Finset.card_bij (fun uv _ => (x0 * uv.1 + ς * y0 * uv.2, y0 * uv.1 + x0 * uv.2))
      ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      calc (x0 * u + ς * y0 * v) ^ 2 - ς * (y0 * u + x0 * v) ^ 2
          = (x0 ^ 2 - ς * y0 ^ 2) * (u ^ 2 - ς * v ^ 2) := by ring
        _ = a * 1 := by rw [hnorm0, huv]
        _ = a := mul_one a
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hu : a * (u1 - u2) = 0 := by
        calc a * (u1 - u2) = (x0 ^ 2 - ς * y0 ^ 2) * (u1 - u2) := by rw [hnorm0]
          _ = x0 * ((x0 * u1 + ς * y0 * v1) - (x0 * u2 + ς * y0 * v2)) -
              ς * y0 * ((y0 * u1 + x0 * v1) - (y0 * u2 + x0 * v2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hv : a * (v1 - v2) = 0 := by
        calc a * (v1 - v2) = (x0 ^ 2 - ς * y0 ^ 2) * (v1 - v2) := by rw [hnorm0]
          _ = -y0 * ((x0 * u1 + ς * y0 * v1) - (x0 * u2 + ς * y0 * v2)) +
              x0 * ((y0 * u1 + x0 * v1) - (y0 * u2 + x0 * v2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hu' : u1 = u2 := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ha)
      have hv' : v1 = v2 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left ha)
      exact Prod.ext hu' hv'
    · rintro ⟨x, y⟩ hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(a⁻¹ * (x0 * x - ς * y0 * y), a⁻¹ * (-y0 * x + x0 * y)), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcalc : (x0 * x - ς * y0 * y) ^ 2 - ς * (-y0 * x + x0 * y) ^ 2 =
            (x0 ^ 2 - ς * y0 ^ 2) * (x ^ 2 - ς * y ^ 2) := by ring
        calc (a⁻¹ * (x0 * x - ς * y0 * y)) ^ 2 - ς * (a⁻¹ * (-y0 * x + x0 * y)) ^ 2
            = (a⁻¹) ^ 2 * ((x0 * x - ς * y0 * y) ^ 2 - ς * (-y0 * x + x0 * y) ^ 2) := by ring
          _ = (a⁻¹) ^ 2 * (a * a) := by rw [hcalc, hnorm0, hxy]
          _ = 1 := by field_simp [ha]
      · refine Prod.ext ?_ ?_
        · calc x0 * (a⁻¹ * (x0 * x - ς * y0 * y)) + ς * y0 * (a⁻¹ * (-y0 * x + x0 * y))
              = a⁻¹ * ((x0 ^ 2 - ς * y0 ^ 2) * x) := by ring
            _ = a⁻¹ * (a * x) := by rw [hnorm0]
            _ = x := inv_mul_cancel_left₀ ha x
        · calc y0 * (a⁻¹ * (x0 * x - ς * y0 * y)) + x0 * (a⁻¹ * (-y0 * x + x0 * y))
              = a⁻¹ * ((x0 ^ 2 - ς * y0 ^ 2) * y) := by ring
            _ = a⁻¹ * (a * y) := by rw [hnorm0]
            _ = y := inv_mul_cancel_left₀ ha y
  have hS1 : (S 1).card = p + 1 := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card] at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hsum
    change p * p = (S 0).card + ∑ a ∈ Finset.univ.erase (0 : ZMod p), (S a).card at hsum
    rw [hS0] at hsum
    have hconst : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (S a).card = (p - 1) * (S 1).card := by
      rw [Finset.sum_congr rfl (fun a ha => hSa a (Finset.mem_erase.mp ha).1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [hconst] at hsum
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hmul : (p - 1) * (S 1).card = (p - 1) * (p + 1) := by
      zify [hp.le] at hsum ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  by_cases hζ : ζ = 0
  · subst hζ
    change ((S 0).card : ℤ) = (p : ℤ) - nuFn p 0
    rw [hS0]; simp [nuFn]
  · change ((S ζ).card : ℤ) = (p : ℤ) - nuFn p ζ
    rw [hSa ζ hζ, hS1]; simp [nuFn, hζ]



lemma card_add_prod_eq {α β : Type*} [Fintype α] [Fintype β] {p : ℕ} [Fact p.Prime]
    (f : α → ZMod p) (g : β → ZMod p) (ζ : ZMod p) :
    ((Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)).card : ℤ) =
      ∑ a : ZMod p,
        ((Finset.univ.filter (fun x : α => f x = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : β => g y = ζ - a)).card : ℤ) := by
  have h1 : (Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)).card =
      ∑ a : ZMod p,
        ((Finset.univ.filter (fun x : α => f x = a)).card *
         (Finset.univ.filter (fun y : β => g y = ζ - a)).card) := by
    have hdisj : (Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)) =
        Finset.biUnion Finset.univ (fun a : ZMod p =>
          (Finset.univ.filter (fun x : α => f x = a)) ×ˢ
          (Finset.univ.filter (fun y : β => g y = ζ - a))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro h; exact ⟨f x, rfl, by linear_combination h⟩
      · rintro ⟨a, rfl, hy⟩; linear_combination hy
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.card_product _ _
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hy
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hab (hx.1.symm.trans hy.1)
  rw [h1]
  simp only [Nat.cast_sum, Nat.cast_mul]

lemma card_BForm_eq {p : ℕ} [Fact p.Prime] :
    ∀ (j m : ℕ) (hm : 0 < m) (hj : 2 * j ≤ m) (ζ : ZMod p),
    ((Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m j hj x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - j - 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm hj ζ
    have h0 : ∀ x : Fin m → ZMod p, BForm p m 0 hj x = 0 := fun x => by simp
    simp_rw [h0]
    by_cases hζ : ζ = 0
    · subst hζ
      simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nuFn, Nat.sub_zero]
      have hpow : (p : ℤ) ^ m = (p : ℤ) ^ (m - 1) * (p : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      push_cast
      rw [hpow]
      ring
    · have hne : (0 : ZMod p) ≠ ζ := Ne.symm hζ
      simp only [hne, Finset.filter_false, Finset.card_empty, Nat.cast_zero, nuFn, hζ, ↓reduceIte,
        Nat.sub_zero]
      ring
  | succ j ih =>
    intro m hm hj ζ
    cases j with
    | zero =>
      
      let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
        { toFun := fun x => ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun k => x ⟨k.1 + 2, by omega⟩)
          invFun := fun z i =>
            if h0 : i.1 = 0 then z.1.1
            else if h1 : i.1 = 1 then z.1.2
            else z.2 ⟨i.1 - 2, by omega⟩
          left_inv := fun x => by
            ext i
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
            · by_cases h1 : i.1 = 1
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          right_inv := fun ⟨⟨a, b⟩, y⟩ => by
            ext
            · simp
            · simp
            · simp }
      have hval : ∀ x : Fin m → ZMod p, BForm p m 1 hj x = (e x).1.1 * (e x).1.2 := by
        intro x
        simp [BForm_apply, e]
      have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m 1 hj x = ζ)).card =
          (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 = ζ)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [← hval x]
        · intro x1 _ x2 _ h; exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hval, e.apply_symm_apply]
          exact hz
      rw [hcard]
      have hprod : (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 = ζ)) =
          (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ)) ×ˢ Finset.univ := by
        ext ⟨xy, y⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      push_cast
      rw [card_mul_pair_eq ζ]
      have hpow : (p : ℤ) * (p : ℤ) ^ (m - 2) = (p : ℤ) ^ (m - 1) := by
        rw [mul_comm, ← pow_succ]
        congr 1; omega
      have hexp : m - 1 - 1 = m - 2 := by omega
      rw [hexp]
      linear_combination (p : ℤ) ^ (m - 2) * 0 + hpow
    | succ j' =>
      
      have hm2 : 0 < m - 2 := by omega
      have hj2 : 2 * (j' + 1) ≤ m - 2 := by omega
      let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
        { toFun := fun x => ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun k => x ⟨k.1 + 2, by omega⟩)
          invFun := fun z i =>
            if h0 : i.1 = 0 then z.1.1
            else if h1 : i.1 = 1 then z.1.2
            else z.2 ⟨i.1 - 2, by omega⟩
          left_inv := fun x => by
            ext i
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
            · by_cases h1 : i.1 = 1
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          right_inv := fun ⟨⟨a, b⟩, y⟩ => by
            ext
            · simp
            · simp
            · simp }
      have hval : ∀ x : Fin m → ZMod p,
          BForm p m (j' + 2) hj x = (e x).1.1 * (e x).1.2 + BForm p (m - 2) (j' + 1) hj2 (e x).2 := by
        intro x
        simp only [BForm_apply, e, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) rfl ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ]
        have h1 : x ⟨2 * (i.1 + 1), by omega⟩ = x ⟨2 * i.1 + 2, by omega⟩ :=
          congrArg x (Fin.ext (by dsimp; omega))
        have h2 : x ⟨2 * (i.1 + 1) + 1, by omega⟩ = x ⟨2 * i.1 + 1 + 2, by omega⟩ :=
          congrArg x (Fin.ext (by dsimp; omega))
        rw [h1, h2]
      have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m (j' + 2) hj x = ζ)).card =
          (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 + BForm p (m - 2) (j' + 1) hj2 z.2 = ζ)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [← hval x]
        · intro x1 _ x2 _ h; exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hval, e.apply_symm_apply]
          exact hz
      rw [hcard, card_add_prod_eq (fun xy : ZMod p × ZMod p => xy.1 * xy.2)
        (fun y => BForm p (m - 2) (j' + 1) hj2 y)]
      have hstep : ∀ a : ZMod p,
          ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = a)).card : ℤ) *
          ((Finset.univ.filter (fun y : Fin (m - 2) → ZMod p =>
            BForm p (m - 2) (j' + 1) hj2 y = ζ - a)).card : ℤ) =
          ((p : ℤ) + nuFn p a) * ((p : ℤ) ^ (m - 2 - 1) +
            nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) := by
        intro a
        rw [card_mul_pair_eq a, ih (m - 2) hm2 hj2 (ζ - a)]
      simp_rw [hstep]
      have hexpand : ∀ a : ZMod p,
          ((p : ℤ) + nuFn p a) *
            ((p : ℤ) ^ (m - 2 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) =
          (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) +
          ((p : ℤ) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) * nuFn p (ζ - a) +
          (p : ℤ) ^ (m - 2 - 1) * nuFn p a +
          (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (nuFn p a * nuFn p (ζ - a)) := by
        intro a; ring
      simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
        have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
        simpa [nuFn_sum_zero] using this
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift,
        nuFn_sum_zero, nuFn_conv]
      have hp1 : (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) = (p : ℤ) ^ (m - 1) := by
        have h : (p : ℤ) ^ (m - 2 - 1) * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ (m - 1) := by
          rw [← pow_succ, ← pow_succ]; congr 1; omega
        linarith
      have hp2 : (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (p : ℤ) = (p : ℤ) ^ (m - (j' + 2) - 1) := by
        rw [← pow_succ]; congr 1; omega
      calc (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
            (p : ℤ) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * 0 +
            (p : ℤ) ^ (m - 2 - 1) * 0 +
            (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * ((p : ℤ) * nuFn p ζ)
          = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
            nuFn p ζ * ((p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (p : ℤ)) := by ring
        _ = (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - (j' + 2) - 1) := by rw [hp1, hp2]

lemma card_typeIForm_eq {p m r : ℕ} [Fact p.Prime] (hm : 0 < m) (hr : Even r) (hrm : r ≤ m)
    (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIForm p m r hr hrm x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) :=
  card_BForm_eq (r / 2) m hm (by obtain ⟨k, rfl⟩ := hr; omega) ζ

lemma card_typeIIForm_eq {p m r : ℕ} [Fact p.Prime] (hodd : Odd p) (hm : 0 < m)
    (hr : Odd r) (hrm : r ≤ m) {μ : ZMod p} (hμ : μ ≠ 0) (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m r hr hrm μ x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2) := by
  by_cases hr1 : r = 1
  · subst hr1
    let e : (Fin m → ZMod p) ≃ ZMod p × (Fin (m - 1) → ZMod p) :=
      { toFun := fun x => (x ⟨m - 1, by omega⟩, fun k => x ⟨k.1, by omega⟩)
        invFun := fun z i => if h : i.1 = m - 1 then z.1 else z.2 ⟨i.1, by omega⟩
        left_inv := fun x => by
          ext i
          by_cases h : i.1 = m - 1
          · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [h, ↓reduceDIte]
        right_inv := fun ⟨a, y⟩ => by
          ext
          · simp
          · rename_i k
            simp [Nat.ne_of_lt k.2] }
    have hval : ∀ x : Fin m → ZMod p, typeIIForm p m 1 hr hrm μ x = μ * (e x).1 ^ 2 := by
      intro x
      simp [typeIIForm, e]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m 1 hr hrm μ x = ζ)).card =
        (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) => μ * z.1 ^ 2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard]
    have hprod : (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) => μ * z.1 ^ 2 = ζ)) =
        (Finset.univ.filter (fun a : ZMod p => μ * a ^ 2 = ζ)) ×ˢ Finset.univ := by
      ext ⟨a, y⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [card_sq_mul_eq hodd hμ ζ]
    ring
  · have hr3 : 3 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
    have hm1 : 0 < m - 1 := by omega
    have hj : 2 * ((r - 1) / 2) ≤ m - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    let e : (Fin m → ZMod p) ≃ ZMod p × (Fin (m - 1) → ZMod p) :=
      { toFun := fun x => (x ⟨m - 1, by omega⟩, fun k => x ⟨k.1, by omega⟩)
        invFun := fun z i => if h : i.1 = m - 1 then z.1 else z.2 ⟨i.1, by omega⟩
        left_inv := fun x => by
          ext i
          by_cases h : i.1 = m - 1
          · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [h, ↓reduceDIte]
        right_inv := fun ⟨a, y⟩ => by
          ext
          · simp
          · rename_i k
            simp [Nat.ne_of_lt k.2] }
    have hval : ∀ x : Fin m → ZMod p,
        typeIIForm p m r hr hrm μ x =
          μ * (e x).1 ^ 2 + BForm p (m - 1) ((r - 1) / 2) hj (e x).2 := by
      intro x
      simp only [typeIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk, add_comm]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m r hr hrm μ x = ζ)).card =
        (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) =>
          μ * z.1 ^ 2 + BForm p (m - 1) ((r - 1) / 2) hj z.2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard, card_add_prod_eq (fun t : ZMod p => μ * t ^ 2)
      (fun y => BForm p (m - 1) ((r - 1) / 2) hj y)]
    have hstep : ∀ a : ZMod p,
        ((Finset.univ.filter (fun t : ZMod p => μ * t ^ 2 = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : Fin (m - 1) → ZMod p =>
          BForm p (m - 1) ((r - 1) / 2) hj y = ζ - a)).card : ℤ) =
        (1 + quadraticChar (ZMod p) (μ * a)) *
          ((p : ℤ) ^ (m - 1 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1)) := by
      intro a
      rw [card_sq_mul_eq hodd hμ a, card_BForm_eq ((r - 1) / 2) (m - 1) hm1 hj (ζ - a)]
    simp_rw [hstep]
    have hexpand : ∀ a : ZMod p,
        (1 + quadraticChar (ZMod p) (μ * a)) *
          ((p : ℤ) ^ (m - 1 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1)) =
        (p : ℤ) ^ (m - 1 - 1) +
        (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * nuFn p (ζ - a) +
        (p : ℤ) ^ (m - 1 - 1) * quadraticChar (ZMod p) (μ * a) +
        (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a)) := by
      intro a; ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
      have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
      simpa [nuFn_sum_zero] using this
    have hsum_eta : ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) = 0 := by
      simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd), mul_zero]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift, hsum_eta,
      eta_nuFn_conv hodd μ ζ]
    have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) = (p : ℤ) ^ (m - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hp2 : (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (p : ℤ) = (p : ℤ) ^ (m - (r + 1) / 2) := by
      rw [← pow_succ]; congr 1; obtain ⟨k, rfl⟩ := hr; omega
    calc (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) +
          (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * 0 +
          (p : ℤ) ^ (m - 1 - 1) * 0 +
          (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * ((p : ℤ) * quadraticChar (ZMod p) (μ * ζ))
        = (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) +
          quadraticChar (ZMod p) (μ * ζ) * ((p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (p : ℤ)) := by ring
      _ = (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2) := by
          rw [hp1, hp2]

lemma card_typeIIIForm_eq {p m r : ℕ} [Fact p.Prime] (hodd : Odd p) (hm : 0 < m)
    (hr : Even r) (hr2 : 2 ≤ r) (hrm : r ≤ m) {ς : ZMod p} (hς : ¬ IsSquare ς) (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIIIForm p m r hr hr2 hrm ς x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) := by
  let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
    { toFun := fun x =>
        ((x ⟨r - 2, by omega⟩, x ⟨r - 1, by omega⟩),
         fun k => if hk : k.1 < r - 2 then x ⟨k.1, by omega⟩ else x ⟨k.1 + 2, by omega⟩)
      invFun := fun z i =>
        if h1 : i.1 = r - 2 then z.1.1
        else if h2 : i.1 = r - 1 then z.1.2
        else if h3 : i.1 < r - 2 then z.2 ⟨i.1, by omega⟩
        else z.2 ⟨i.1 - 2, by omega⟩
      left_inv := fun x => by
        ext i
        by_cases h1 : i.1 = r - 2
        · simp only [dif_pos h1]; exact congrArg x (Fin.ext (by dsimp; omega))
        · by_cases h2 : i.1 = r - 1
          · simp only [dif_neg h1, dif_pos h2]; exact congrArg x (Fin.ext (by dsimp; omega))
          · by_cases h3 : i.1 < r - 2
            · simp only [dif_neg h1, dif_neg h2, dif_pos h3]
            · simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg (show ¬ i.1 - 2 < r - 2 by omega)]
              exact congrArg x (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨a, b⟩, y⟩ => by
        ext
        · simp
        · simp [show r - 1 ≠ r - 2 by omega]
        · rename_i k
          by_cases hk : k.1 < r - 2
          · simp [hk, Nat.ne_of_lt hk, Nat.ne_of_lt (by omega : k.1 < r - 1)]
          · simp [hk, show k.1 + 2 ≠ r - 2 by omega, show k.1 + 2 ≠ r - 1 by omega,
              show ¬ k.1 + 2 < r - 2 by omega] }
  by_cases hreq2 : r = 2
  · subst hreq2
    have hval : ∀ x : Fin m → ZMod p,
        typeIIIForm p m 2 hr hr2 hrm ς x = (e x).1.1 ^ 2 - ς * (e x).1.2 ^ 2 := by
      intro x
      simp only [typeIIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk]
      simp [sub_eq_add_neg]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p =>
          typeIIIForm p m 2 hr hr2 hrm ς x = ζ)).card =
        (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          z.1.1 ^ 2 - ς * z.1.2 ^ 2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard]
    have hprod : (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          z.1.1 ^ 2 - ς * z.1.2 ^ 2 = ζ)) =
        (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = ζ)) ×ˢ Finset.univ := by
      ext ⟨xy, y⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [card_norm_pair_eq hodd hς ζ]
    have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 2) = (p : ℤ) ^ (m - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hexp : m - 2 / 2 - 1 = m - 2 := by omega
    rw [hexp]
    linear_combination hp1
  · have hr4 : 4 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
    have hm2 : 0 < m - 2 := by omega
    have hj : 2 * ((r - 2) / 2) ≤ m - 2 := by obtain ⟨k, rfl⟩ := hr; omega
    have hval : ∀ x : Fin m → ZMod p,
        typeIIIForm p m r hr hr2 hrm ς x =
          ((e x).1.1 ^ 2 - ς * (e x).1.2 ^ 2) + BForm p (m - 2) ((r - 2) / 2) hj (e x).2 := by
      intro x
      simp only [typeIIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk]
      have hsum : ∑ i : Fin ((r - 2) / 2),
          x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ =
          ∑ i : Fin ((r - 2) / 2),
            (if hk : 2 * i.1 < r - 2 then x ⟨2 * i.1, by omega⟩ else x ⟨2 * i.1 + 2, by omega⟩) *
            (if hk : 2 * i.1 + 1 < r - 2 then x ⟨2 * i.1 + 1, by omega⟩ else x ⟨2 * i.1 + 1 + 2, by omega⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : 2 * i.1 < r - 2 := by obtain ⟨k, rfl⟩ := hr; omega
        have h2 : 2 * i.1 + 1 < r - 2 := by obtain ⟨k, rfl⟩ := hr; omega
        simp [h1, h2]
      rw [hsum]
      ring
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p =>
          typeIIIForm p m r hr hr2 hrm ς x = ζ)).card =
        (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          (z.1.1 ^ 2 - ς * z.1.2 ^ 2) + BForm p (m - 2) ((r - 2) / 2) hj z.2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard, card_add_prod_eq (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2)
      (fun y => BForm p (m - 2) ((r - 2) / 2) hj y)]
    have hstep : ∀ a : ZMod p,
        ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : Fin (m - 2) → ZMod p =>
          BForm p (m - 2) ((r - 2) / 2) hj y = ζ - a)).card : ℤ) =
        ((p : ℤ) - nuFn p a) * ((p : ℤ) ^ (m - 2 - 1) +
          nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) := by
      intro a
      rw [card_norm_pair_eq hodd hς a, card_BForm_eq ((r - 2) / 2) (m - 2) hm2 hj (ζ - a)]
    simp_rw [hstep]
    have hexpand : ∀ a : ZMod p,
        ((p : ℤ) - nuFn p a) *
          ((p : ℤ) ^ (m - 2 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) =
        (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) +
        ((p : ℤ) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) * nuFn p (ζ - a) -
        (p : ℤ) ^ (m - 2 - 1) * nuFn p a -
        (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (nuFn p a * nuFn p (ζ - a)) := by
      intro a; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
      have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
      simpa [nuFn_sum_zero] using this
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift,
      nuFn_sum_zero, nuFn_conv]
    have hp1 : (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) = (p : ℤ) ^ (m - 1) := by
      have h : (p : ℤ) ^ (m - 2 - 1) * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ (m - 1) := by
        rw [← pow_succ, ← pow_succ]; congr 1; omega
      linarith
    have hp2 : (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (p : ℤ) = (p : ℤ) ^ (m - r / 2 - 1) := by
      rw [← pow_succ]; congr 1; obtain ⟨k, rfl⟩ := hr; omega
    calc (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
          (p : ℤ) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * 0 -
          (p : ℤ) ^ (m - 2 - 1) * 0 -
          (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * ((p : ℤ) * nuFn p ζ)
        = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) -
          nuFn p ζ * ((p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (p : ℤ)) := by ring
      _ = (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) := by rw [hp1, hp2]



lemma mem_quadRadical_iff {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) (y : V) :
    y ∈ quadRadical Q ↔ ∀ x : V, QuadraticMap.polar Q x y = 0 := by
  simp only [quadRadical, LinearMap.mem_ker, LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply,
    LinearMap.zero_apply]
  constructor
  · intro h x; rw [QuadraticMap.polar_comm]; exact h x
  · intro h x; rw [QuadraticMap.polar_comm]; exact h x

lemma quad_eq_zero_of_mem_quadRadical {p : ℕ} [Fact p.Prime] (hodd : Odd p) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) {y : V}
    (hy : y ∈ quadRadical Q) : Q y = 0 := by
  have hpol : QuadraticMap.polar Q y y = 0 := (mem_quadRadical_iff Q y).mp hy y
  have h2 : (2 : ZMod p) * Q y = 0 := by
    have hq : QuadraticMap.polar Q y y = 2 * Q y := by
      rw [QuadraticMap.polar_self, two_smul, two_mul]
    rw [← hq]
    exact hpol
  exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hodd)

lemma card_filter_eq_of_isometryEquiv {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    {Q₁ : QuadraticForm (ZMod p) V} {Q₂ : QuadraticForm (ZMod p) W}
    (e : Q₁.IsometryEquiv Q₂) (ζ : ZMod p) :
    (Finset.univ.filter (fun x : V => Q₁ x = ζ)).card =
      (Finset.univ.filter (fun y : W => Q₂ y = ζ)).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [e.map_app, hx]
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← e.map_app, e.apply_symm_apply, hy]

lemma card_filter_eq_of_equivalent {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    {Q₁ : QuadraticForm (ZMod p) V} {Q₂ : QuadraticForm (ZMod p) W}
    (h : Q₁.Equivalent Q₂) (ζ : ZMod p) :
    (Finset.univ.filter (fun x : V => Q₁ x = ζ)).card =
      (Finset.univ.filter (fun y : W => Q₂ y = ζ)).card := by
  obtain ⟨e⟩ := h
  exact card_filter_eq_of_isometryEquiv e ζ

lemma separatingLeft_associated_of_radical_bot {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥) :
    letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
    (QuadraticMap.associated (R := ZMod p) Q).SeparatingLeft := by
  letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
  intro x hx
  have hmem : x ∈ quadRadical Q := by
    rw [mem_quadRadical_iff]
    intro y
    have h0 := hx y
    rw [QuadraticMap.associated_apply] at h0
    have h2 : (2 : ZMod p) * (⅟(2 : ZMod p) * QuadraticMap.polar Q x y) = 0 := by
      have : (⅟(2 : ZMod p) : ZMod p) • QuadraticMap.polar Q x y = 0 := h0
      rw [smul_eq_mul] at this
      rw [this, mul_zero]
    rw [← mul_assoc, mul_invOf_self, one_mul] at h2
    rw [QuadraticMap.polar_comm]
    exact h2
  rw [hnd, Submodule.mem_bot] at hmem
  exact hmem

lemma quad_add {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) (x y : V) :
    Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  unfold QuadraticMap.polar
  ring


noncomputable def hyperbolicSplit {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V)
    {v u' : V} (hv : Q v = 0) (hu' : Q u' = 0) (hvu : QuadraticMap.polar Q v u' = 1) :
    let W : Submodule (ZMod p) V :=
      LinearMap.ker (QuadraticMap.polarBilin Q v) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q u')
    Q.IsometryEquiv ((BForm p 2 1 (by omega)).prod (Q.comp W.subtype)) := by
  intro W
  have huv : QuadraticMap.polar Q u' v = 1 := by rw [QuadraticMap.polar_comm]; exact hvu
  have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv, smul_zero]
  have huu : QuadraticMap.polar Q u' u' = 0 := by rw [QuadraticMap.polar_self, hu', smul_zero]
  let projW : V →ₗ[ZMod p] W :=
    { toFun := fun x =>
        ⟨x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u', by
          refine ⟨?_, ?_⟩
          · change QuadraticMap.polar Q v
              (x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u') = 0
            have h1 := QuadraticMap.polar_sub_right Q v (x - QuadraticMap.polar Q u' x • v)
              (QuadraticMap.polar Q v x • u')
            have h2 := QuadraticMap.polar_sub_right Q v x (QuadraticMap.polar Q u' x • v)
            rw [h1, h2, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, hvv, hvu]
            change QuadraticMap.polar Q v x - QuadraticMap.polar Q u' x * 0 -
              QuadraticMap.polar Q v x * 1 = 0
            ring
          · change QuadraticMap.polar Q u'
              (x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u') = 0
            have h1 := QuadraticMap.polar_sub_right Q u' (x - QuadraticMap.polar Q u' x • v)
              (QuadraticMap.polar Q v x • u')
            have h2 := QuadraticMap.polar_sub_right Q u' x (QuadraticMap.polar Q u' x • v)
            rw [h1, h2, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, huv, huu]
            change QuadraticMap.polar Q u' x - QuadraticMap.polar Q u' x * 1 -
              QuadraticMap.polar Q v x * 0 = 0
            ring⟩
      map_add' := fun x y => by
        ext
        simp only [Submodule.coe_add, QuadraticMap.polar_add_right, add_smul]
        abel
      map_smul' := fun a x => by
        ext
        simp only [SetLike.val_smul, RingHom.id_apply, QuadraticMap.polar_smul_right, smul_eq_mul,
          smul_sub, mul_smul] }
  let toFunLin : V →ₗ[ZMod p] (Fin 2 → ZMod p) × W :=
    { toFun := fun x => (![QuadraticMap.polar Q u' x, QuadraticMap.polar Q v x], projW x)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [QuadraticMap.polar_add_right]
        · exact projW.map_add x y
      map_smul' := fun a x => by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [QuadraticMap.polar_smul_right]
        · exact projW.map_smul a x }
  let invFunLin : (Fin 2 → ZMod p) × W →ₗ[ZMod p] V :=
    { toFun := fun z => z.1 0 • v + z.1 1 • u' + z.2.1
      map_add' := fun z1 z2 => by
        simp only [Prod.fst_add, Pi.add_apply, add_smul, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun a z => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, SetLike.val_smul,
          RingHom.id_apply, smul_add, mul_smul] }
  let linEq : V ≃ₗ[ZMod p] (Fin 2 → ZMod p) × W :=
    LinearEquiv.ofLinear toFunLin invFunLin
      (by
        apply LinearMap.ext
        rintro ⟨ab, ⟨w, hwv, hwu⟩⟩
        have hwv' : QuadraticMap.polar Q v w = 0 := by simpa [QuadraticMap.polarBilin_apply_apply] using hwv
        have hwu' : QuadraticMap.polar Q u' w = 0 := by simpa [QuadraticMap.polarBilin_apply_apply] using hwu
        refine Prod.ext ?_ ?_
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext i
          fin_cases i
          · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, huv, huu, hwu']
          · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hvv, hvu, hwv']
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin, projW,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext
          simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, huv, huu, hvv,
            hvu, hwv', hwu', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          abel)
      (by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin, projW,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        abel)
  refine ⟨linEq, fun x => ?_⟩
  have hx : x = QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u' + (projW x).1 := by
    simp [projW]
  have hpol_w : QuadraticMap.polar Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u')
      (projW x).1 = 0 := by
    have hwv : QuadraticMap.polar Q v (projW x).1 = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using (projW x).2.1
    have hwu : QuadraticMap.polar Q u' (projW x).1 = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using (projW x).2.2
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hwv, hwu]
    simp
  have hq_ab : Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u') =
      QuadraticMap.polar Q u' x * QuadraticMap.polar Q v x := by
    rw [quad_add Q, Q.map_smul, Q.map_smul, hv, hu',
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hvu]
    simp
  calc ((BForm p 2 1 (by omega)).prod (Q.comp W.subtype)) (linEq x)
      = QuadraticMap.polar Q u' x * QuadraticMap.polar Q v x + Q (projW x).1 := by
        simp [QuadraticMap.prod_apply, BForm_apply, linEq, toFunLin]
    _ = Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u') + Q (projW x).1 +
          QuadraticMap.polar Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u')
            (projW x).1 := by rw [hq_ab, hpol_w, add_zero]
    _ = Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u' + (projW x).1) := by
        rw [← quad_add Q]
    _ = Q x := by rw [← hx]

lemma quadRadical_prod_bot_right {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {Q₁ : QuadraticForm (ZMod p) V₁} {Q₂ : QuadraticForm (ZMod p) V₂}
    (hnd : quadRadical (Q₁.prod Q₂) = ⊥) :
    quadRadical Q₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hmem : ((0 : V₁), y) ∈ quadRadical (Q₁.prod Q₂) := by
    rw [mem_quadRadical_iff]
    intro ⟨x₁, x₂⟩
    have hpol : QuadraticMap.polar (Q₁.prod Q₂) (x₁, x₂) (0, y) =
        QuadraticMap.polar Q₁ x₁ 0 + QuadraticMap.polar Q₂ x₂ y := by
      simp only [QuadraticMap.polar, Prod.mk_add_mk, QuadraticMap.prod_apply]
      ring
    rw [hpol, QuadraticMap.polar_zero_right, (mem_quadRadical_iff Q₂ y).mp hy x₂, add_zero]
  rw [hnd, Submodule.mem_bot] at hmem
  exact (Prod.mk.inj hmem).2

lemma quadRadical_eq_bot_of_isometryEquiv {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {Q₁ : QuadraticForm (ZMod p) V₁} {Q₂ : QuadraticForm (ZMod p) V₂}
    (e : Q₁.IsometryEquiv Q₂) (hnd : quadRadical Q₁ = ⊥) :
    quadRadical Q₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hmem : e.symm y ∈ quadRadical Q₁ := by
    rw [mem_quadRadical_iff]
    intro x
    have hpol : QuadraticMap.polar Q₁ x (e.symm y) = QuadraticMap.polar Q₂ (e x) y := by
      simp only [QuadraticMap.polar, ← e.map_app, map_add, e.apply_symm_apply]
    rw [hpol]
    exact (mem_quadRadical_iff Q₂ y).mp hy (e x)
  rw [hnd, Submodule.mem_bot] at hmem
  simpa using congrArg e hmem


lemma prod_B2_typeI {p k : ℕ} [Fact p.Prime] (hk : Even k) :
    ((BForm p 2 1 (by omega)).prod (typeIForm p k k hk le_rfl)).Equivalent
      (typeIForm p (k + 2) (k + 2) (hk.add even_two) le_rfl) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hexp : (k + 2) / 2 = k / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIForm, BForm_apply, QuadraticMap.coe_mk, AddHom.coe_mk]
  have hsum : ∑ i : Fin ((k + 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin (k / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = k / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin (k / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  simpa using hsum

lemma prod_B2_typeII {p k : ℕ} [Fact p.Prime] (hk : Odd k) (μ : ZMod p) :
    ((BForm p 2 1 (by omega)).prod (typeIIForm p k k hk le_rfl μ)).Equivalent
      (typeIIForm p (k + 2) (k + 2) (by obtain ⟨t, rfl⟩ := hk; exact ⟨t + 1, by omega⟩) le_rfl μ) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
  have hexp : (k + 2 - 1) / 2 = (k - 1) / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply]
  have hsum : ∑ i : Fin ((k + 2 - 1) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin ((k - 1) / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = (k - 1) / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin ((k - 1) / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2 - 1) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  have hlast : lin (a, b) ⟨k + 2 - 1, by omega⟩ = b ⟨k - 1, by omega⟩ := by
    have h1 : ¬ k + 2 - 1 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  change (∑ i : Fin ((k + 2 - 1) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩) +
      μ * (lin (a, b) ⟨k + 2 - 1, by omega⟩) ^ 2 =
      (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) +
      ((∑ i : Fin ((k - 1) / 2),
      b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩) +
      μ * (b ⟨k - 1, by omega⟩) ^ 2)
  have h1 : (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) = a 0 * a 1 := by
    simp [Fin.sum_univ_one]
  rw [h1, hsum, hlast, add_assoc]

lemma prod_B2_typeIII {p k : ℕ} [Fact p.Prime] (hk : Even k) (hk2 : 2 ≤ k) (ς : ZMod p) :
    ((BForm p 2 1 (by omega)).prod (typeIIIForm p k k hk hk2 le_rfl ς)).Equivalent
      (typeIIIForm p (k + 2) (k + 2) (hk.add even_two) (by omega) le_rfl ς) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hexp : (k + 2 - 2) / 2 = (k - 2) / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply]
  have hsum : ∑ i : Fin ((k + 2 - 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin ((k - 2) / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = (k - 2) / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin ((k - 2) / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2 - 2) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  have hpen : lin (a, b) ⟨k + 2 - 2, by omega⟩ = b ⟨k - 2, by omega⟩ := by
    have h1 : ¬ k + 2 - 2 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  have hlast : lin (a, b) ⟨k + 2 - 1, by omega⟩ = b ⟨k - 1, by omega⟩ := by
    have h1 : ¬ k + 2 - 1 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  change ((∑ i : Fin ((k + 2 - 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩) +
      1 * (lin (a, b) ⟨k + 2 - 2, by omega⟩) ^ 2) +
      (-ς) * (lin (a, b) ⟨k + 2 - 1, by omega⟩) ^ 2 =
      (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) +
      (((∑ i : Fin ((k - 2) / 2),
      b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩) +
      1 * (b ⟨k - 2, by omega⟩) ^ 2) +
      (-ς) * (b ⟨k - 1, by omega⟩) ^ 2)
  have h1 : (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) = a 0 * a 1 := by
    simp [Fin.sum_univ_one]
  rw [h1, hsum, hpen, hlast]
  ring

lemma nonsquare_div_nonsquare_isSquare {p : ℕ} [Fact p.Prime] {a ς : ZMod p}
    (ha : ¬ IsSquare a) (hς : ¬ IsSquare ς) : IsSquare (a * ς⁻¹) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  have hca : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hcς : quadraticChar (ZMod p) ς = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hς
  have hcςinv : quadraticChar (ZMod p) ς⁻¹ = -1 := by
    have h1 : quadraticChar (ZMod p) ς * quadraticChar (ZMod p) ς⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hς0, map_one]
    rw [hcς] at h1; omega
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 (inv_ne_zero hς0)), map_mul, hca, hcςinv]
  ring

lemma equiv_weightedSumSquares_fin {p r : ℕ} [Fact p.Prime] (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hr_dim : Module.finrank (ZMod p) V = r)
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥) :
    ∃ w' : Fin r → (ZMod p)ˣ, Q.Equivalent (QuadraticMap.weightedSumSquares (ZMod p) w') := by
  letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
  have hsep := separatingLeft_associated_of_radical_bot hodd Q hnd
  obtain ⟨w, ⟨ew⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hsep
  let efin : (Fin (Module.finrank (ZMod p) V) → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hr_dim.symm)
  let w' : Fin r → (ZMod p)ˣ := fun i => w (finCongr hr_dim.symm i)
  refine ⟨w', ⟨ew.trans ⟨efin, fun x => ?_⟩⟩⟩
  simp only [QuadraticMap.weightedSumSquares_apply, efin, LinearEquiv.funCongrLeft_apply,
    w', Units.smul_def, smul_eq_mul]
  exact Equiv.sum_comp (finCongr hr_dim.symm) (fun i => (w i : ZMod p) * (x i * x i))


lemma classify_nondegenerate {p : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) :
    ∀ (r : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
      (hr_dim : Module.finrank (ZMod p) V = r)
      (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥),
      (∃ hr : Even r, Q.Equivalent (typeIForm p r r hr le_rfl)) ∨
      (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧
        Q.Equivalent (typeIIForm p r r hr le_rfl μ)) ∨
      (∃ (hr : Even r) (hr2 : 2 ≤ r), Q.Equivalent (typeIIIForm p r r hr hr2 le_rfl ς)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro V _ _ _ hr_dim Q hnd
    have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
    rcases r with _ | _ | _ | k
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      left
      refine ⟨Even.zero, ?_⟩
      obtain ⟨e0⟩ := hQw'
      refine ⟨e0.trans ⟨LinearEquiv.refl (ZMod p) (Fin 0 → ZMod p), fun x => ?_⟩⟩
      simp [typeIForm, BForm_apply, QuadraticMap.weightedSumSquares_apply]
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      right; left
      have ha0 : (w' 0 : ZMod p) ≠ 0 := (w' 0).ne_zero
      by_cases hsq : IsSquare (w' 0 : ZMod p)
      · rcases hsq with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha0] at hc
        refine ⟨odd_one, 1, Or.inl rfl, ?_⟩
        obtain ⟨e1⟩ := hQw'
        let lin : (Fin 1 → ZMod p) ≃ₗ[ZMod p] (Fin 1 → ZMod p) :=
          LinearEquiv.smulOfNeZero (ZMod p) _ c hc0
        refine ⟨e1.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, Units.smul_def, hc]
        ring
      · have hdiv := nonsquare_div_nonsquare_isSquare hsq hς
        rcases hdiv with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha0, hς0] at hc
        have hw0 : (w' 0 : ZMod p) = ς * (c * c) := by
          calc (w' 0 : ZMod p) = ς * ((w' 0 : ZMod p) * ς⁻¹) := by field_simp [hς0]
            _ = ς * (c * c) := by rw [hc]
        refine ⟨odd_one, ς, Or.inr rfl, ?_⟩
        obtain ⟨e1⟩ := hQw'
        let lin : (Fin 1 → ZMod p) ≃ₗ[ZMod p] (Fin 1 → ZMod p) :=
          LinearEquiv.smulOfNeZero (ZMod p) _ c hc0
        refine ⟨e1.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, Units.smul_def, hw0]
        ring
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      let a : ZMod p := w' 0
      let b : ZMod p := w' 1
      have ha : a ≠ 0 := (w' 0).ne_zero
      have hb : b ≠ 0 := (w' 1).ne_zero
      have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hodd
      by_cases hsq : IsSquare (-a * b)
      · left
        refine ⟨even_two, ?_⟩
        have hba : IsSquare (-b * a⁻¹) := by
          have : -b * a⁻¹ = (-a * b) * (a⁻¹ * a⁻¹) := by field_simp [ha]
          rw [this]
          exact hsq.mul ⟨a⁻¹, rfl⟩
        rcases hba with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha, hb] at hc
        have hbeq : b = -a * (c * c) := by
          have h1 : -b = a * (c * c) := by
            calc -b = a * (-b * a⁻¹) := by field_simp [ha]
              _ = a * (c * c) := by rw [hc]
          linear_combination -h1
        let toF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun x => ![a * (x 0 - c * x 1), x 0 + c * x 1]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let invF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun y =>
              ![(2 : ZMod p)⁻¹ * (a⁻¹ * y 0 + y 1), (2 * c)⁻¹ * (y 1 - a⁻¹ * y 0)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let lin : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          LinearEquiv.ofLinear toF invF
            (by
              apply LinearMap.ext; intro y; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring)
            (by
              apply LinearMap.ext; intro x; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring)
        obtain ⟨e2⟩ := hQw'
        refine ⟨e2.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIForm, BForm_apply, QuadraticMap.weightedSumSquares_apply, lin, toF,
          Fin.sum_univ_two, Units.smul_def]
        change a * (x 0 - c * x 1) * (x 0 + c * x 1) = a * (x 0 * x 0) + b * (x 1 * x 1)
        rw [hbeq]; ring
      · right; right
        refine ⟨even_two, le_rfl, ?_⟩
        have hba_nsq : ¬ IsSquare (-b * a⁻¹) := by
          intro h1
          apply hsq
          have : -a * b = (-b * a⁻¹) * (a * a) := by field_simp [ha]
          rw [this]
          exact h1.mul ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := nonsquare_div_nonsquare_isSquare hba_nsq hς
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha, hb, hς0] at hc
        have hbeq : b = -a * ς * (c * c) := by
          have h1 : -b = a * ς * (c * c) := by
            calc -b = a * ς * (-b * a⁻¹ * ς⁻¹) := by field_simp [ha, hς0]
              _ = a * ς * (c * c) := by rw [hc]
          linear_combination -h1
        obtain ⟨u, v, huv⟩ := exists_rep_two_squares hodd one_ne_zero (neg_ne_zero.mpr hς0) a
        have hnorm : u ^ 2 - ς * v ^ 2 = a := by linear_combination huv
        let toF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun x => ![u * x 0 + ς * v * (c * x 1), v * x 0 + u * (c * x 1)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let invF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun y =>
              ![a⁻¹ * (u * y 0 - ς * v * y 1), (a * c)⁻¹ * (-v * y 0 + u * y 1)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let lin : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          LinearEquiv.ofLinear toF invF
            (by
              apply LinearMap.ext; intro y; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination y 0 * hnorm
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination y 1 * hnorm)
            (by
              apply LinearMap.ext; intro x; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [ha]; linear_combination x 0 * hnorm
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination c * x 1 * hnorm)
        obtain ⟨e2⟩ := hQw'
        refine ⟨e2.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, toF, Fin.sum_univ_two, Units.smul_def]
        have hcalc : (u * x 0 + ς * v * (c * x 1)) ^ 2 - ς * (v * x 0 + u * (c * x 1)) ^ 2 =
            a * (x 0 * x 0) + b * (x 1 * x 1) := by
          rw [hbeq, ← hnorm]; ring
        linear_combination hcalc
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      
      obtain ⟨ew'⟩ := hQw'
      obtain ⟨x0, x1, hx01⟩ := exists_rep_two_squares hodd (w' ⟨0, by omega⟩).ne_zero
        (w' ⟨1, by omega⟩).ne_zero (-(w' ⟨2, by omega⟩ : ZMod p))
      let v0 : Fin (k + 3) → ZMod p := fun i =>
        if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then 1 else 0
      have hv0_ne : v0 ≠ 0 := by
        intro h
        have h2 := congrFun h ⟨2, by omega⟩
        simp [v0] at h2
      have hv0_iso : QuadraticMap.weightedSumSquares (ZMod p) w' v0 = 0 := by
        simp only [QuadraticMap.weightedSumSquares_apply, Units.smul_def, smul_eq_mul]
        have hsum : ∑ i : Fin (k + 3), (w' i : ZMod p) * (v0 i * v0 i) =
            (w' ⟨0, by omega⟩ : ZMod p) * (x0 * x0) +
            (w' ⟨1, by omega⟩ : ZMod p) * (x1 * x1) +
            (w' ⟨2, by omega⟩ : ZMod p) * (1 * 1) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have htail : ∑ i : Fin k, (w' i.succ.succ.succ : ZMod p) *
              (v0 i.succ.succ.succ * v0 i.succ.succ.succ) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have h0 : i.succ.succ.succ.1 ≠ 0 := by simp
            have h1 : i.succ.succ.succ.1 ≠ 1 := by simp
            have h2 : i.succ.succ.succ.1 ≠ 2 := by simp
            simp [v0, h0, h1, h2]
          rw [htail, add_zero]
          have hv00 : v0 0 = x0 := rfl
          have hv01 : v0 (Fin.succ 0) = x1 := rfl
          have hv02 : v0 (Fin.succ (Fin.succ 0)) = 1 := rfl
          rw [hv00, hv01, hv02, ← add_assoc]
          rfl
        rw [hsum]
        linear_combination hx01
      let v : V := ew'.symm v0
      have hv_ne : v ≠ 0 := by
        intro h
        apply hv0_ne
        simpa [v] using congrArg ew' h
      have hv_iso : Q v = 0 := by
        rw [← ew'.map_app]; simpa [v] using hv0_iso
      have hnotrad : v ∉ quadRadical Q := by
        rw [hnd, Submodule.mem_bot]; exact hv_ne
      rw [mem_quadRadical_iff] at hnotrad
      push Not at hnotrad
      obtain ⟨u0, hu0⟩ := hnotrad
      have hu0' : QuadraticMap.polar Q v u0 ≠ 0 := by
        rw [QuadraticMap.polar_comm]; exact hu0
      let u : V := (QuadraticMap.polar Q v u0)⁻¹ • u0
      have hvu1 : QuadraticMap.polar Q v u = 1 := by
        simp [u, QuadraticMap.polar_smul_right, inv_mul_cancel₀ hu0']
      let u' : V := u - Q u • v
      have hu'_iso : Q u' = 0 := by
        have h1 : u' = u + (-Q u) • v := by simp [u', sub_eq_add_neg]
        have hqsmul : Q ((-Q u) • v) = 0 := by rw [Q.map_smul, hv_iso, smul_zero]
        rw [h1, quad_add Q, hqsmul, add_zero, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_comm Q u v, hvu1]
        simp
      have hvu' : QuadraticMap.polar Q v u' = 1 := by
        have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv_iso, smul_zero]
        rw [QuadraticMap.polar_sub_right, hvu1, QuadraticMap.polar_smul_right, hvv]
        simp
      let esplit := hyperbolicSplit Q hv_iso hu'_iso hvu'
      let W : Submodule (ZMod p) V :=
        LinearMap.ker (QuadraticMap.polarBilin Q v) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q u')
      have hW_dim : Module.finrank (ZMod p) W = k + 1 := by
        have hdim_eq := LinearEquiv.finrank_eq esplit.toLinearEquiv
        rw [hr_dim, Module.finrank_prod, Module.finrank_fin_fun] at hdim_eq
        change Module.finrank (ZMod p) W = k + 1
        have : k + 3 = 2 + Module.finrank (ZMod p) W := hdim_eq
        omega
      have hW_nd : quadRadical (Q.comp W.subtype) = ⊥ :=
        quadRadical_prod_bot_right (quadRadical_eq_bot_of_isometryEquiv esplit hnd)
      rcases ih (k + 1) (by omega) W hW_dim (Q.comp W.subtype) hW_nd with
        ⟨hk_even, hW_eq⟩ | ⟨hk_odd, μ, hμ, hW_eq⟩ | ⟨hk_even, hk2, hW_eq⟩
      · left
        refine ⟨hk_even.add even_two, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeI hk_even))
      · right; left
        refine ⟨by rcases hk_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩, μ, hμ, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeII hk_odd μ))
      · right; right
        refine ⟨hk_even.add even_two, by omega, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeIII hk_even hk2 ς))


lemma extend_typeI {p m r : ℕ} [Fact p.Prime] (hr : Even r) (hrm : r ≤ m) :
    ((typeIForm p r r hr le_rfl).prod (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIForm p m r hr hrm) := by
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i => if h : i.1 < r then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - r, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + r, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + r < r by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIForm, BForm_apply, QuadraticMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 2 * i.1 < r := by obtain ⟨k, rfl⟩ := hr; omega
  have h2 : 2 * i.1 + 1 < r := by obtain ⟨k, rfl⟩ := hr; omega
  simp [lin, h1, h2]

lemma extend_typeII {p m r : ℕ} [Fact p.Prime] (hr : Odd r) (hrm : r ≤ m) (μ : ZMod p) :
    ((typeIIForm p r r hr le_rfl μ).prod
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIIForm p m r hr hrm μ) := by
  have hr1 : 1 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
  
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i =>
        if h1 : i.1 < r - 1 then z.1 ⟨i.1, by omega⟩
        else if h2 : i.1 = m - 1 then z.1 ⟨r - 1, by omega⟩
        else z.2 ⟨i.1 - (r - 1), by omega⟩
      invFun := fun x =>
        (fun i => if hi : i.1 < r - 1 then x ⟨i.1, by omega⟩ else x ⟨m - 1, by omega⟩,
         fun j => x ⟨j.1 + (r - 1), by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i.1 < r - 1
          · simp [hi]
          · have hieq : i.1 = r - 1 := by omega
            have hlt : ¬ m - 1 < r - 1 := by omega
            simp only [dif_neg hi, dif_neg hlt, ↓reduceDIte]
            exact congrArg a (Fin.ext (by dsimp; omega))
        · have h1 : ¬ j.1 + (r - 1) < r - 1 := by omega
          have h2 : j.1 + (r - 1) ≠ m - 1 := by omega
          simp [h1, h2]
      right_inv := fun x => by
        ext i
        by_cases h1 : i.1 < r - 1
        · simp only [dif_pos h1]
        · by_cases h2 : i.1 = m - 1
          · simp only [dif_neg h1, dif_pos h2, dif_neg (show ¬ r - 1 < r - 1 by omega)]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h1, dif_neg h2]
            exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply, QuadraticMap.zero_apply, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 2 * i.1 < r - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    have h2 : 2 * i.1 + 1 < r - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    simp [lin, h1, h2]
  · have hlt : ¬ m - 1 < r - 1 := by omega
    simp [lin, hlt]

lemma extend_typeIII {p m r : ℕ} [Fact p.Prime] (hr : Even r) (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (ς : ZMod p) :
    ((typeIIIForm p r r hr hr2 le_rfl ς).prod
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIIIForm p m r hr hr2 hrm ς) := by
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i => if h : i.1 < r then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - r, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + r, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + r < r by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply, QuadraticMap.zero_apply, add_zero]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : 2 * i.1 < r := by obtain ⟨k, rfl⟩ := hr; omega
      have h2 : 2 * i.1 + 1 < r := by obtain ⟨k, rfl⟩ := hr; omega
      simp [lin, h1, h2]
    · simp [lin, show r - 2 < r by omega]
  · simp [lin, show r - 1 < r by omega]


lemma classify_general {p m : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (hm_dim : Module.finrank (ZMod p) V = m)
    (Q : QuadraticForm (ZMod p) V) :
    let r := quadRank Q
    have hrm : r ≤ m := by rw [← hm_dim]; exact quadRank_le Q
    (∃ hr : Even r, Q.Equivalent (typeIForm p m r hr hrm)) ∨
    (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧ Q.Equivalent (typeIIForm p m r hr hrm μ)) ∨
    (∃ (hr : Even r) (hr2 : 2 ≤ r), Q.Equivalent (typeIIIForm p m r hr hr2 hrm ς)) := by
  intro r hrm
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (quadRadical Q)
  let esum : (W × quadRadical Q) ≃ₗ[ZMod p] V :=
    (Submodule.prodEquivOfIsCompl W (quadRadical Q) hcompl.symm)
  have hQ_split : Q.Equivalent
      ((Q.comp W.subtype).prod (0 : QuadraticForm (ZMod p) (quadRadical Q))) := by
    refine ⟨⟨esum.symm, fun x => ?_⟩⟩
    obtain ⟨⟨w, z⟩, rfl⟩ := esum.surjective x
    change Q (esum.symm (esum (w, z))).1.1 + 0 = Q (esum (w, z))
    rw [esum.symm_apply_apply, add_zero]
    have hesum : esum (w, z) = w.1 + z.1 := rfl
    rw [hesum]
    have hqz : Q z.1 = 0 := quad_eq_zero_of_mem_quadRadical hodd Q z.2
    have hpol : QuadraticMap.polar Q w.1 z.1 = 0 := (mem_quadRadical_iff Q z.1).mp z.2 w.1
    rw [quad_add Q, hqz, hpol, add_zero, add_zero]
  have hW_dim : Module.finrank (ZMod p) W = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl.symm
    have hle : Module.finrank (ZMod p) (quadRadical Q) ≤ Module.finrank (ZMod p) V :=
      Submodule.finrank_le _
    dsimp only [r, quadRank]
    omega
  have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl.symm
    rw [hW_dim, hm_dim] at h
    omega
  have hW_nd : quadRadical (Q.comp W.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_rad : w.1 ∈ quadRadical Q := by
      rw [mem_quadRadical_iff]
      intro x
      obtain ⟨⟨w', z'⟩, rfl⟩ := esum.surjective x
      change QuadraticMap.polar Q (w'.1 + z'.1) w.1 = 0
      rw [QuadraticMap.polar_add_left]
      have h1 : QuadraticMap.polar Q w'.1 w.1 = 0 := by
        simpa [QuadraticMap.polar] using (mem_quadRadical_iff (Q.comp W.subtype) w).mp hw w'
      have h2 : QuadraticMap.polar Q z'.1 w.1 = 0 := by
        rw [QuadraticMap.polar_comm]
        exact (mem_quadRadical_iff Q z'.1).mp z'.2 w.1
      rw [h1, h2, add_zero]
    have hbot : w.1 ∈ W ⊓ quadRadical Q := ⟨w.2, hw_rad⟩
    rw [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hrad_eq : (0 : QuadraticForm (ZMod p) (quadRadical Q)).Equivalent
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p)) := by
    let eR : quadRadical Q ≃ₗ[ZMod p] (Fin (m - r) → ZMod p) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hrad_dim, Module.finrank_fin_fun])
    exact ⟨⟨eR, fun _ => rfl⟩⟩
  rcases classify_nondegenerate hodd hς r W hW_dim (Q.comp W.subtype) hW_nd with
    ⟨hr_even, hW_eq⟩ | ⟨hr_odd, μ, hμ, hW_eq⟩ | ⟨hr_even, hr2, hW_eq⟩
  · left
    exact ⟨hr_even, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeI hr_even hrm))⟩
  · right; left
    exact ⟨hr_odd, μ, hμ, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeII hr_odd hrm μ))⟩
  · right; right
    exact ⟨hr_even, hr2, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeIII hr_even hr2 hrm ς))⟩

theorem a3140_prove_claim_1 : claim_1 := by
  intro p m hp hodd hm ς hς Q
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  have hm_dim : Module.finrank (ZMod p) (Fin m → ZMod p) = m := Module.finrank_fin_fun _
  rcases classify_general hodd hς hm_dim Q with
    ⟨hr_even, heq⟩ | ⟨hr_odd, μ, hμ, heq⟩ | ⟨hr_even, hr2, heq⟩
  · left
    refine ⟨hr_even, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIForm_eq hm hr_even _ ζ
  · right; left
    have hμ0 : μ ≠ 0 := by
      rcases hμ with rfl | rfl
      · exact one_ne_zero
      · exact hς0
    refine ⟨hr_odd, μ, hμ, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIIForm_eq hodd hm hr_odd _ hμ0 ζ
  · right; right
    refine ⟨hr_even, hr2, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIIIForm_eq hodd hm hr_even hr2 _ hς ζ



lemma omegaP_pow_p {p : ℕ} [Fact p.Prime] : omegaP p ^ p = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [omegaP, ← Complex.exp_nat_mul]
  have h : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [h, Complex.exp_two_pi_mul_I]

lemma omegaP_pow_mod {p : ℕ} [Fact p.Prime] (n : ℕ) :
    omegaP p ^ (n % p) = omegaP p ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, omegaP_pow_p, one_pow, one_mul]

lemma omegaP_pow_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    omegaP p ^ (a + b).val = omegaP p ^ a.val * omegaP p ^ b.val := by
  rw [ZMod.val_add, omegaP_pow_mod, pow_add]

lemma star_omegaP_pow {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (omegaP p ^ a.val) = omegaP p ^ (-a).val := by
  have hnorm : Complex.normSq (omegaP p ^ a.val) = 1 := by
    rw [map_pow, omegaP]
    have hre : (2 * Real.pi * Complex.I / (p : ℂ)) = ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hmul : omegaP p ^ a.val * omegaP p ^ (-a).val = 1 := by
    rw [← omegaP_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hconj : starRingEnd ℂ (omegaP p ^ a.val) * omegaP p ^ a.val = 1 := by
    rw [mul_comm, Complex.mul_conj, hnorm]; simp
  calc starRingEnd ℂ (omegaP p ^ a.val)
      = starRingEnd ℂ (omegaP p ^ a.val) * (omegaP p ^ a.val * omegaP p ^ (-a).val) := by
        rw [hmul, mul_one]
    _ = (starRingEnd ℂ (omegaP p ^ a.val) * omegaP p ^ a.val) * omegaP p ^ (-a).val := by ring
    _ = omegaP p ^ (-a).val := by rw [hconj, one_mul]

lemma sum_omegaP_linear_eq_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (L : V →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) :
    ∑ x : V, omegaP p ^ (L x).val = 0 := by
  have hne : ∃ v : V, L v ≠ 0 := by
    by_contra h; push Not at h; exact hL (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hne
  have hshift : omegaP p ^ (L v).val * ∑ x : V, omegaP p ^ (L x).val =
      ∑ x : V, omegaP p ^ (L x).val := by
    rw [Finset.mul_sum]
    have h1 : ∀ x : V, omegaP p ^ (L v).val * omegaP p ^ (L x).val =
        omegaP p ^ (L (v + x)).val := by
      intro x; rw [map_add, omegaP_pow_add]
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft v) (fun x : V => omegaP p ^ (L x).val)
  have hne1 : omegaP p ^ (L v).val ≠ 1 := by
    intro h1
    have hlt : (L v).val < p := ZMod.val_lt _
    have hpos : 0 < (L v).val := Nat.pos_of_ne_zero (fun h0 => hv ((ZMod.val_eq_zero _).mp h0))
    rw [omegaP, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have heq : ((L v).val : ℂ) = (k : ℂ) * (p : ℂ) := by
      have hmul := congrArg (fun z : ℂ => z * (p : ℂ) / (2 * Real.pi * Complex.I)) hk
      field_simp [hp0, hpi, hI, h2] at hmul
      rw [mul_comm]; exact hmul
    have heq' : ((L v).val : ℤ) = k * (p : ℤ) := by exact_mod_cast heq
    have hdvd : (p : ℤ) ∣ ((L v).val : ℤ) := ⟨k, by linarith⟩
    have hle := Int.le_of_dvd (by omega) hdvd
    omega
  have hsub : (omegaP p ^ (L v).val - 1) * ∑ x : V, omegaP p ^ (L x).val = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

lemma norm_sq_walshTransform_quad {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (lam : F) :
    ((‖walshTransform Q lam‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) *
        ∑ y ∈ Finset.univ.filter (fun y : F => y ∈ quadRadical Q),
          omegaP p ^ (-(Algebra.trace (ZMod p) F (lam * y))).val := by
  have hnormsq : ((‖walshTransform Q lam‖ ^ 2 : ℝ) : ℂ) =
      walshTransform Q lam * starRingEnd ℂ (walshTransform Q lam) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnormsq, walshTransform, map_sum, Finset.sum_mul_sum]
  have hchange : ∑ x : F, ∑ y : F,
      omegaP p ^ (Q x - Algebra.trace (ZMod p) F (lam * x)).val *
      starRingEnd ℂ (omegaP p ^ (Q y - Algebra.trace (ZMod p) F (lam * y)).val) =
      ∑ d : F, omegaP p ^ (Q d - Algebra.trace (ZMod p) F (lam * d)).val *
        ∑ y : F, omegaP p ^ (QuadraticMap.polar Q y d).val := by
    have hstep1 : ∀ y : F,
        ∑ x : F, omegaP p ^ (Q x - Algebra.trace (ZMod p) F (lam * x)).val *
          starRingEnd ℂ (omegaP p ^ (Q y - Algebra.trace (ZMod p) F (lam * y)).val) =
        ∑ d : F, omegaP p ^ (Q d - Algebra.trace (ZMod p) F (lam * d)).val *
          omegaP p ^ (QuadraticMap.polar Q y d).val := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [star_omegaP_pow, ← omegaP_pow_add, ← omegaP_pow_add]
      congr 2
      have hq : Q (y + d) = Q y + Q d + QuadraticMap.polar Q y d := quad_add Q y d
      have htr : Algebra.trace (ZMod p) F (lam * (y + d)) =
          Algebra.trace (ZMod p) F (lam * y) + Algebra.trace (ZMod p) F (lam * d) := by
        rw [mul_add, map_add]
      change Q (y + d) - Algebra.trace (ZMod p) F (lam * (y + d)) +
        -(Q y - Algebra.trace (ZMod p) F (lam * y)) =
        Q d - Algebra.trace (ZMod p) F (lam * d) + QuadraticMap.polar Q y d
      rw [hq, htr]
      ring
    rw [Finset.sum_comm]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  rw [hchange]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∈ quadRadical Q
  · simp only [hd, ↓reduceIte]
    have hqd : Q d = 0 := quad_eq_zero_of_mem_quadRadical hodd Q hd
    have hpol0 : ∀ y : F, QuadraticMap.polar Q y d = 0 := (mem_quadRadical_iff Q d).mp hd
    simp_rw [hpol0, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hqd, zero_sub]
    ring
  · simp only [hd, ↓reduceIte]
    have hLne : QuadraticMap.polarBilin Q d ≠ 0 := by
      intro h0
      exact hd (by simpa [quadRadical] using h0)
    have hsum0 : ∑ y : F, omegaP p ^ (QuadraticMap.polar Q y d).val = 0 := by
      have hpol_comm : ∀ y : F, QuadraticMap.polar Q y d = QuadraticMap.polarBilin Q d y := by
        intro y; simp [QuadraticMap.polar_comm]
      simp_rw [hpol_comm]
      exact sum_omegaP_linear_eq_zero (QuadraticMap.polarBilin Q d) hLne
    rw [hsum0, mul_zero]

lemma finrank_eq_of_card_eq_pow {p m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) : Module.finrank (ZMod p) F = m := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hcard] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt h).symm

lemma isBent_iff_quadRank_eq {p m : ℕ} [Fact p.Prime] (hodd : Odd p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F) :
    IsBent p m Q ↔ quadRank Q = m := by
  have hdim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrhs_sq : ((p : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (p : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hp_pos.le]
    have h2 : (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
  constructor
  · intro hbent
    have h0 := hbent 0
    have hsq := norm_sq_walshTransform_quad hodd Q 0
    rw [h0, hrhs_sq, hcard] at hsq
    have hsimp : ∑ y ∈ Finset.univ.filter (fun y : F => y ∈ quadRadical Q),
        omegaP p ^ (-(Algebra.trace (ZMod p) F (0 * y))).val =
        ((Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card : ℂ) := by
      simp
    rw [hsimp] at hsq
    have hpow_ne : ((p ^ m : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hcard_rad_c : ((Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card : ℂ) = 1 := by
      apply mul_left_cancel₀ hpow_ne
      rw [mul_one]
      push_cast at hsq ⊢
      exact hsq.symm
    have hcard_rad : (Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card = 1 := by
      exact_mod_cast hcard_rad_c
    have hrad_bot : quadRadical Q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have h0mem : (0 : F) ∈ Finset.univ.filter (fun z : F => z ∈ quadRadical Q) := by
        simp
      have hymem : y ∈ Finset.univ.filter (fun z : F => z ∈ quadRadical Q) := by
        simp [hy]
      exact Finset.card_le_one.mp hcard_rad.le y hymem 0 h0mem
    rw [quadRank, hdim, hrad_bot, finrank_bot, Nat.sub_zero]
  · intro hrank lam
    have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = 0 := by
      have hle : Module.finrank (ZMod p) (quadRadical Q) ≤ Module.finrank (ZMod p) F :=
        Submodule.finrank_le _
      dsimp only [quadRank] at hrank
      omega
    have hrad_bot : quadRadical Q = ⊥ := Submodule.finrank_eq_zero.mp hrad_dim
    have hsq := norm_sq_walshTransform_quad hodd Q lam
    have hfilt : Finset.univ.filter (fun y : F => y ∈ quadRadical Q) = {0} := by
      ext y; simp [hrad_bot]
    rw [hfilt] at hsq
    simp only [Finset.sum_singleton, mul_zero, map_zero, neg_zero, ZMod.val_zero, pow_zero,
      mul_one, hcard] at hsq
    have hsq_real : ‖walshTransform Q lam‖ ^ 2 = ((p : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
      rw [hrhs_sq]
      exact_mod_cast hsq
    have hnn1 : 0 ≤ ‖walshTransform Q lam‖ := norm_nonneg _
    have hnn2 : 0 ≤ (p : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg hp_pos.le _
    nlinarith

theorem a3140_prove_claim_2 : claim_2 := by
  intro p m hp hodd hm F _ _ _ hcard Q hrank lam
  exact (isBent_iff_quadRank_eq hodd hcard Q).mpr hrank lam



lemma trace_zmod_nondegenerate {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {a : F} (ha : a ≠ 0) :
    ∃ x : F, Algebra.trace (ZMod p) F (a * x) ≠ 0 := by
  have hnd := traceForm_nondegenerate (ZMod p) F
  by_contra h
  push Not at h
  have hzero : a = 0 := hnd.1 a (fun x => by
    simpa [Algebra.traceForm_apply] using h x)
  exact ha hzero

def IsHGParams (p m l s : ℕ) [Fact p.Prime] (b : ZMod m → ZMod p) : Prop :=
  m = 2 * l + 1 ∧ 1 ≤ s ∧ s ≤ 2 * l ∧ Nat.gcd s (2 * l + 1) = 1 ∧
  b 0 = 1 ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ l → b (((i * s : ℕ) : ZMod m)) = (-1 : ZMod p) ^ i) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ l → b (i : ZMod m) = b (((2 * l + 1 - i : ℕ) : ZMod m)))

noncomputable def hgFunc {p m l : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (b : ZMod m → ZMod p) (x : F) : ZMod p :=
  Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * x +
      ∑ i ∈ Finset.Icc 1 l,
        algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * x ^ ((p ^ (2 * i) + 1) / 2))



noncomputable def traceMonomialQuad {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (c : F) (j : ℕ) : QuadraticForm (ZMod p) F :=
  QuadraticMap.ofPolar
    (fun x => Algebra.trace (ZMod p) F (c * x ^ (p ^ j + 1)))
    (fun a x => by
      have ha : (algebraMap (ZMod p) F a) ^ (p ^ j) = algebraMap (ZMod p) F a := by
        rw [← map_pow]
        congr 1
        induction j with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
      have hsmul : c * (a • x) ^ (p ^ j + 1) = (a * a) • (c * x ^ (p ^ j + 1)) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_pow, pow_add, pow_one, ha, pow_add, pow_one]
        ring
      rw [hsmul, map_smul])
    (fun x x' y => by
      haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hpol : ∀ u v : F, QuadraticMap.polar (fun z => Algebra.trace (ZMod p) F (c * z ^ (p ^ j + 1))) u v =
          Algebra.trace (ZMod p) F (c * (u ^ (p ^ j) * v + u * v ^ (p ^ j))) := by
        intro u v
        unfold QuadraticMap.polar
        rw [← map_sub, ← map_sub]
        congr 1
        rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
        ring
      rw [hpol (x + x') y, hpol x y, hpol x' y, ← map_add]
      congr 1
      rw [add_pow_char_pow]
      ring)
    (fun a x y => by
      haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have ha : (algebraMap (ZMod p) F a) ^ (p ^ j) = algebraMap (ZMod p) F a := by
        rw [← map_pow]
        congr 1
        induction j with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
      have hpol : ∀ u v : F, QuadraticMap.polar (fun z => Algebra.trace (ZMod p) F (c * z ^ (p ^ j + 1))) u v =
          Algebra.trace (ZMod p) F (c * (u ^ (p ^ j) * v + u * v ^ (p ^ j))) := by
        intro u v
        unfold QuadraticMap.polar
        rw [← map_sub, ← map_sub]
        congr 1
        rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
        ring
      rw [hpol (a • x) y, hpol x y, ← map_smul]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ha]
      ring)

@[simp]
lemma traceMonomialQuad_apply {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (c : F) (j : ℕ) (x : F) :
    traceMonomialQuad c j x = Algebra.trace (ZMod p) F (c * x ^ (p ^ j + 1)) := rfl

lemma trace_pow_p_eq {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (x : F) :
    Algebra.trace (ZMod p) F (x ^ p) = Algebra.trace (ZMod p) F x := by
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  apply (algebraMap (ZMod p) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [Nat.card_eq_fintype_card, ZMod.card]
  let m := Module.finrank (ZMod p) F
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card F = p ^ m := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    simpa [ZMod.card] using this
  have hfrobm : ∀ z : F, z ^ (p ^ m) = z := by
    intro z
    rw [← hcard]
    exact FiniteField.pow_card z
  have hsum_eq : ∑ i ∈ Finset.range m, (x ^ p) ^ (p ^ i) = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
    have h1 : ∀ i : ℕ, (x ^ p) ^ (p ^ i) = x ^ (p ^ (i + 1)) := by
      intro i; rw [← pow_mul, pow_succ']
    simp_rw [h1]
    have hsucc : ∑ i ∈ Finset.range m, x ^ (p ^ (i + 1)) + x ^ (p ^ 0) =
        ∑ i ∈ Finset.range (m + 1), x ^ (p ^ i) := by
      rw [Finset.sum_range_succ', add_comm]
    have hlast : ∑ i ∈ Finset.range (m + 1), x ^ (p ^ i) =
        ∑ i ∈ Finset.range m, x ^ (p ^ i) + x ^ (p ^ m) := Finset.sum_range_succ _ _
    have h0 : x ^ (p ^ 0) = x := by simp
    rw [hfrobm x] at hlast
    rw [h0] at hsucc
    linear_combination hsucc + hlast
  exact hsum_eq

lemma trace_pow_p_pow_eq {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (k : ℕ) (x : F) :
    Algebra.trace (ZMod p) F (x ^ (p ^ k)) = Algebra.trace (ZMod p) F x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_pow_p_eq, ih]


def claim_13 : Prop :=
  ∀ (p m l s : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (b : ZMod m → ZMod p), IsHGParams p m l s b →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∃ Q : QuadraticForm (ZMod p) F, (∀ x : F, Q x = hgFunc (l := l) b (x ^ 2)) ∧ IsBent p m Q

theorem a3140_prove_claim_13 : claim_13 := by
  intro p m l s hp hodd hm_pos b hparams F _ _ _ hcard
  rcases hparams with ⟨hm_eq, hs1, hs2l, hgcd, hb0, hbis, hbsym⟩
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hm_dim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  have hfrobm : ∀ z : F, z ^ (p ^ m) = z := by
    intro z; rw [← hcard]; exact FiniteField.pow_card z
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  
  have hb_neg : ∀ k : ZMod m, b (-k) = b k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hlt : k.val < m := ZMod.val_lt k
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
      have hneg_eq : -k = ((2 * l + 1 - k.val : ℕ) : ZMod m) := by
        have h1 : ((2 * l + 1 - k.val : ℕ) : ZMod m) + k = 0 := by
          conv_lhs => rhs; rw [← ZMod.natCast_zmod_val k]
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : k.val ≤ 2 * l + 1),
            ← hm_eq, ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left h1).symm
      by_cases hkl : k.val ≤ l
      · rw [hneg_eq, ← hbsym k.val hpos hkl, ZMod.natCast_zmod_val]
      · have hi1 : 1 ≤ 2 * l + 1 - k.val := by omega
        have hil : 2 * l + 1 - k.val ≤ l := by omega
        have hsym := hbsym (2 * l + 1 - k.val) hi1 hil
        have hback : 2 * l + 1 - (2 * l + 1 - k.val) = k.val := by omega
        rw [hback, ZMod.natCast_zmod_val] at hsym
        rw [hneg_eq, hsym]
  let Qform : QuadraticForm (ZMod p) F :=
    traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0 +
    ∑ i ∈ Finset.Icc 1 l,
      traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)
  refine ⟨Qform, ?_, ?_⟩
  · intro x
    simp only [Qform, add_apply, QuadraticMap.sum_apply, traceMonomialQuad_apply, pow_zero,
      hgFunc, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; congr 1
    have heven : 2 ∣ p ^ (2 * i) + 1 := by
      obtain ⟨t, ht⟩ := Odd.pow (n := 2 * i) hodd
      exact ⟨t + 1, by omega⟩
    rw [← pow_mul, Nat.mul_div_cancel' heven]
  · rw [isBent_iff_quadRank_eq hodd hcard Qform]
    have hrad : quadRadical Qform = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [mem_quadRadical_iff] at hy
      
      let Ly : F := ∑ k : ZMod m, algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val)
      have hpol : ∀ x : F, QuadraticMap.polar Qform x y = Algebra.trace (ZMod p) F (x * Ly) := by
        intro x
        have h2u0 : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
          obtain ⟨k, rfl⟩ := hodd
          have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          rw [hdiv]
          have : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
              ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) := by push_cast; ring
          rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        have hterm0 : QuadraticMap.polar
            (traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0) x y =
            Algebra.trace (ZMod p) F (x * (algebraMap (ZMod p) F (b 0) * y ^ (p ^ (0 : ZMod m).val))) := by
          unfold QuadraticMap.polar
          simp only [traceMonomialQuad_apply, pow_zero, ZMod.val_zero, pow_one]
          rw [← map_sub, ← map_sub]
          congr 1
          have h2eq : (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) * ((x + y) ^ 2 - x ^ 2 - y ^ 2) =
              x * (algebraMap (ZMod p) F ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) * y) := by
            rw [map_mul, map_ofNat]; ring
          calc algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * (x + y) ^ (1 + 1) -
                algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * x ^ (1 + 1) -
                algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * y ^ (1 + 1)
              = algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * ((x + y) ^ 2 - x ^ 2 - y ^ 2) := by ring
            _ = x * (algebraMap (ZMod p) F ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) * y) := h2eq
            _ = x * (algebraMap (ZMod p) F (b 0) * y) := by rw [h2u0, hb0]
        have htermi : ∀ i ∈ Finset.Icc 1 l,
            QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)) x y =
            Algebra.trace (ZMod p) F
              (x * (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i)) +
                    algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i)))) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hil : i ≤ l := (Finset.mem_Icc.mp hi).2
          have h2ilt : 2 * i < m := by omega
          unfold QuadraticMap.polar
          simp only [traceMonomialQuad_apply]
          rw [← map_sub, ← map_sub]
          have hpol_raw :
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x + y) ^ (p ^ (2 * i) + 1) -
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * x ^ (p ^ (2 * i) + 1) -
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i) + 1) =
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x ^ (p ^ (2 * i)) * y) +
              x * (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i))) := by
            rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
            ring
          rw [hpol_raw, map_add]
          have hshift : Algebra.trace (ZMod p) F
              (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x ^ (p ^ (2 * i)) * y)) =
              Algebra.trace (ZMod p) F
                (x * (algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i)))) := by
            rw [← trace_pow_p_pow_eq (m - 2 * i)]
            have hcoef : (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) ^ (p ^ (m - 2 * i)) =
                algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) := by
              rw [hb_neg, ← map_pow]
              congr 1
              induction (m - 2 * i) with
              | zero => simp
              | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
            rw [mul_pow, mul_pow, hcoef, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h2ilt.le, hfrobm]
            congr 1; ring
          rw [hshift, ← map_add, ← mul_add, add_comm]
        have hpol_sum : QuadraticMap.polar Qform x y =
            QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0) x y +
            ∑ i ∈ Finset.Icc 1 l, QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)) x y := by
          unfold QuadraticMap.polar
          simp only [Qform, add_apply, QuadraticMap.sum_apply, Finset.sum_sub_distrib]
          ring
        rw [hpol_sum, hterm0, Finset.sum_congr rfl htermi, ← map_sum, ← map_add, ← Finset.mul_sum,
          ← mul_add]
        congr 2
        
        have hpair : ∑ i ∈ Finset.Icc 1 l,
            (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i)) +
             algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i))) =
            ∑ k ∈ Finset.univ.erase (0 : ZMod m),
              algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val) := by
          let f1 : ℕ → ZMod m := fun i => ((2 * i : ℕ) : ZMod m)
          let f2 : ℕ → ZMod m := fun i => (((m - 2 * i : ℕ) : ZMod m))
          have hf1_val : ∀ i ∈ Finset.Icc 1 l, (f1 i).val = 2 * i := by
            intro i hi; have := (Finset.mem_Icc.mp hi).2; exact ZMod.val_natCast_of_lt (by omega)
          have hf2_val : ∀ i ∈ Finset.Icc 1 l, (f2 i).val = m - 2 * i := by
            intro i hi; have := (Finset.mem_Icc.mp hi).1; exact ZMod.val_natCast_of_lt (by omega)
          have hf2_eq : ∀ i ∈ Finset.Icc 1 l, f2 i = -f1 i := by
            intro i hi
            have hlt : 2 * i ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
            have h0 : f2 i + f1 i = 0 := by
              dsimp only [f1, f2]
              rw [← Nat.cast_add, Nat.sub_add_cancel hlt, ZMod.natCast_self]
            exact eq_neg_of_add_eq_zero_left h0
          have hdisj : Disjoint ((Finset.Icc 1 l).image f1) ((Finset.Icc 1 l).image f2) := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j, hj, hij⟩
            have hv1 := congrArg ZMod.val hij
            rw [hf1_val i hi, hf2_val j hj] at hv1
            have := (Finset.mem_Icc.mp hi).2
            have := (Finset.mem_Icc.mp hj).2
            omega
          have hunion : (Finset.Icc 1 l).image f1 ∪ (Finset.Icc 1 l).image f2 =
              Finset.univ.erase (0 : ZMod m) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (⟨i, ⟨hi1, hil⟩, rfl⟩ | ⟨i, ⟨hi1, hil⟩, rfl⟩)
              · intro h0; have := congrArg ZMod.val h0; rw [hf1_val i (Finset.mem_Icc.mpr ⟨hi1, hil⟩), ZMod.val_zero] at this; omega
              · intro h0; have := congrArg ZMod.val h0; rw [hf2_val i (Finset.mem_Icc.mpr ⟨hi1, hil⟩), ZMod.val_zero] at this; omega
            · intro hk0
              have hlt : k.val < m := ZMod.val_lt k
              have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
              rcases Nat.even_or_odd k.val with ⟨t, ht⟩ | ⟨t, ht⟩
              · left; refine ⟨t, ⟨by omega, by omega⟩, ?_⟩
                apply ZMod.val_injective; rw [hf1_val t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
              · right; refine ⟨l - t, ⟨by omega, by omega⟩, ?_⟩
                apply ZMod.val_injective; rw [hf2_val (l - t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun i hi => by rw [hf1_val i hi]
            · intro i hi j hj hij
              have := congrArg ZMod.val hij; rw [hf1_val i hi, hf1_val j hj] at this; omega
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun i hi => by rw [hf2_val i hi, hf2_eq i hi]
            · intro i hi j hj hij
              have := congrArg ZMod.val hij
              rw [hf2_val i hi, hf2_val j hj] at this
              have := (Finset.mem_Icc.mp hi).2
              have := (Finset.mem_Icc.mp hj).2
              omega
        rw [hpair]
        exact Finset.add_sum_erase Finset.univ
          (fun k : ZMod m => algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val))
          (Finset.mem_univ (0 : ZMod m))
      have hLy0 : Ly = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := p) hne
        rw [mul_comm] at hx
        exact hx (by rw [← hpol x]; exact hy x)
      
      have hs_unit : IsUnit (s : ZMod m) := by
        rw [ZMod.isUnit_iff_coprime, hm_eq]; exact hgcd
      obtain ⟨su, hsu⟩ := hs_unit
      let eMul : ZMod m ≃ ZMod m :=
        { toFun := fun j => j * (s : ZMod m)
          invFun := fun k => k * ((su⁻¹ : (ZMod m)ˣ) : ZMod m)
          left_inv := fun j => by
            dsimp only
            rw [mul_assoc, ← hsu, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          right_inv := fun k => by
            dsimp only
            rw [mul_assoc, ← hsu, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] }
      have hLy_reidx : Ly = ∑ j : ZMod m,
          algebraMap (ZMod p) F (b (j * (s : ZMod m))) * y ^ (p ^ (j * (s : ZMod m)).val) :=
        (Equiv.sum_comp eMul (fun k => algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val))).symm
      have hfrob_mod : ∀ a : ℕ, y ^ (p ^ (a % m)) = y ^ (p ^ a) := by
        intro a
        have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul]
        have hpow_m : ∀ t : ℕ, y ^ (p ^ (m * t)) = y := by
          intro t
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, hfrobm]
        rw [hpow_m (a / m)]
      have hsum_frob : ∀ (S : Finset (ZMod m)) (f : ZMod m → F),
          (∑ j ∈ S, f j) ^ (p ^ s) = ∑ j ∈ S, (f j) ^ (p ^ s) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp [zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero)]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]
      have hLy_pow : Ly ^ (p ^ s) = ∑ j : ZMod m,
          algebraMap (ZMod p) F (b (j * (s : ZMod m))) * y ^ (p ^ ((j + 1) * (s : ZMod m)).val) := by
        rw [hLy_reidx, hsum_frob]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← map_pow]
        have hcoef : b (j * (s : ZMod m)) ^ (p ^ s) = b (j * (s : ZMod m)) := by
          have hzmod_frob : ∀ (a : ZMod p) (k : ℕ), a ^ (p ^ k) = a := by
            intro a k
            induction k with
            | zero => simp
            | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
          exact hzmod_frob _ s
        rw [hcoef, ← pow_mul, ← pow_add]
        have hval_add : ((j + 1) * (s : ZMod m)).val = ((j * (s : ZMod m)).val + s) % m := by
          rw [add_mul, one_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [hval_add, hfrob_mod]
      have hLy_pow_shift : Ly ^ (p ^ s) = ∑ r : ZMod m,
          algebraMap (ZMod p) F (b ((r - 1) * (s : ZMod m))) * y ^ (p ^ (r * (s : ZMod m)).val) := by
        rw [hLy_pow]
        have := Equiv.sum_comp (Equiv.subRight (1 : ZMod m))
          (fun j : ZMod m => algebraMap (ZMod p) F (b (j * (s : ZMod m))) *
            y ^ (p ^ ((j + 1) * (s : ZMod m)).val))
        simpa [sub_add_cancel] using this.symm
      have hsum_comb : Ly + Ly ^ (p ^ s) = ∑ r : ZMod m,
          algebraMap (ZMod p) F (b (r * (s : ZMod m)) + b ((r - 1) * (s : ZMod m))) *
            y ^ (p ^ (r * (s : ZMod m)).val) := by
        rw [hLy_pow_shift, hLy_reidx, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by rw [map_add]; ring
      
      have hb_rs : ∀ r : ZMod m,
          b (r * (s : ZMod m)) =
            if r.val = 0 then 1
            else if r.val ≤ l then (-1 : ZMod p) ^ r.val
            else (-1 : ZMod p) ^ (2 * l + 1 - r.val) := by
        intro r
        have hrlt : r.val < m := ZMod.val_lt r
        by_cases h0 : r.val = 0
        · have hr0 : r = 0 := (ZMod.val_eq_zero r).mp h0
          subst hr0; simp [hb0]
        · simp only [h0, ↓reduceIte]
          by_cases hle : r.val ≤ l
          · simp only [hle, ↓reduceIte]
            have hcast : r * (s : ZMod m) = ((r.val * s : ℕ) : ZMod m) := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [hcast]
            exact hbis r.val (by omega) hle
          · simp only [hle, ↓reduceIte]
            have hi1 : 1 ≤ 2 * l + 1 - r.val := by omega
            have hil : 2 * l + 1 - r.val ≤ l := by omega
            have hneg_r : -r = ((2 * l + 1 - r.val : ℕ) : ZMod m) := by
              have h1 : ((2 * l + 1 - r.val : ℕ) : ZMod m) + r = 0 := by
                conv_lhs => rhs; rw [← ZMod.natCast_zmod_val r]
                rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : r.val ≤ 2 * l + 1),
                  ← hm_eq, ZMod.natCast_self]
              exact (eq_neg_of_add_eq_zero_left h1).symm
            rw [← hb_neg (r * (s : ZMod m)), ← neg_mul, hneg_r, ← Nat.cast_mul]
            exact hbis (2 * l + 1 - r.val) hi1 hil
      let r0 : ZMod m := ((l + 1 : ℕ) : ZMod m)
      have hr0_val : r0.val = l + 1 := ZMod.val_natCast_of_lt (by omega)
      have hterm_zero : ∀ r : ZMod m, r ≠ r0 →
          b (r * (s : ZMod m)) + b ((r - 1) * (s : ZMod m)) = 0 := by
        intro r hne
        have hrlt : r.val < m := ZMod.val_lt r
        have hrne : r.val ≠ l + 1 := fun h => hne (ZMod.val_injective m (by rw [h, hr0_val]))
        rw [hb_rs r, hb_rs (r - 1)]
        by_cases h0 : r.val = 0
        · have hr0' : r = 0 := (ZMod.val_eq_zero r).mp h0
          subst hr0'
          have hm1 : (-1 : ZMod m).val = 2 * l := by
            have : (-1 : ZMod m) = ((2 * l : ℕ) : ZMod m) := by
              have h1 : ((2 * l : ℕ) : ZMod m) + 1 = 0 := by
                rw [← Nat.cast_one, ← Nat.cast_add, ← hm_eq, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left h1 |>.symm
            rw [this, ZMod.val_natCast_of_lt (by omega)]
          have hl1 : 1 ≤ l := by omega
          simp only [ZMod.val_zero, ↓reduceIte, zero_sub, hm1, show 2 * l ≠ 0 by omega,
            show ¬ 2 * l ≤ l by omega, show 2 * l + 1 - 2 * l = 1 by omega, pow_one, add_neg_cancel]
        · have hsub_val : (r - 1).val = r.val - 1 := by
            have h1 : r - 1 = ((r.val - 1 : ℕ) : ZMod m) := by
              symm
              apply eq_sub_of_add_eq
              rw [← (Nat.cast_one : ((1 : ℕ) : ZMod m) = 1), ← Nat.cast_add,
                Nat.sub_add_cancel (by omega : 1 ≤ r.val), ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast_of_lt (by omega)]
          simp only [h0, hsub_val, ↓reduceIte]
          by_cases hle : r.val ≤ l
          · simp only [hle, show r.val - 1 ≤ l by omega, ↓reduceIte]
            by_cases hr1 : r.val = 1
            · simp [hr1, neg_add_cancel]
            · simp only [show r.val - 1 ≠ 0 by omega, ↓reduceIte]
              have hr_eq : r.val = (r.val - 1) + 1 := by omega
              conv_lhs => arg 1; rw [hr_eq, pow_succ]
              ring
          · have hge2 : l + 2 ≤ r.val := by omega
            simp only [hle, show r.val - 1 ≠ 0 by omega, show ¬ r.val - 1 ≤ l by omega, ↓reduceIte]
            have hexp : 2 * l + 1 - (r.val - 1) = (2 * l + 1 - r.val) + 1 := by omega
            rw [hexp, pow_succ]
            ring
      have hr0_coeff : b (r0 * (s : ZMod m)) + b ((r0 - 1) * (s : ZMod m)) = 2 * (-1 : ZMod p) ^ l := by
        have hsub_val : (r0 - 1).val = l := by
          have h1 : r0 - 1 = (l : ZMod m) := by
            dsimp only [r0]; push_cast; ring
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        have hl1 : 1 ≤ l := by omega
        rw [hb_rs r0, hb_rs (r0 - 1), hr0_val, hsub_val]
        simp only [show l + 1 ≠ 0 by omega, show ¬ l + 1 ≤ l by omega,
          show 2 * l + 1 - (l + 1) = l by omega, show l ≠ 0 by omega, le_rfl, ↓reduceIte]
        ring
      rw [Finset.sum_eq_single r0 (fun r _ hne => by rw [hterm_zero r hne, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ r0) h), hr0_coeff] at hsum_comb
      rw [hLy0, zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero), add_zero] at hsum_comb
      have hcoef_ne : algebraMap (ZMod p) F (2 * (-1 : ZMod p) ^ l) ≠ 0 := by
        intro h0
        have h0' : (2 : ZMod p) * (-1 : ZMod p) ^ l = 0 :=
          (algebraMap (ZMod p) F).injective (by simpa using h0)
        rcases mul_eq_zero.mp h0' with h2 | hneg
        · exact two_ne_zero_zmod hodd h2
        · exact (pow_ne_zero l (neg_ne_zero.mpr one_ne_zero)) hneg
      have hy_pow0 : y ^ (p ^ (r0 * (s : ZMod m)).val) = 0 :=
        (mul_eq_zero.mp hsum_comb.symm).resolve_left hcoef_ne
      exact eq_zero_of_pow_eq_zero hy_pow0
    rw [quadRank, hm_dim, hrad, finrank_bot, Nat.sub_zero]

theorem prove_claim_1 : Audit.A6953.claim_1 := a3140_prove_claim_1
theorem prove_claim_2 : Audit.A6953.claim_2 := a3140_prove_claim_2
theorem prove_claim_5 : Audit.A6953.claim_5 := a3140_prove_claim_13

end Sub.S7592
