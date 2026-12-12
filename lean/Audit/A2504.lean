import Mathlib

set_option autoImplicit false

namespace Audit.A2504

def dcShift {r s : ℕ} [NeZero r] [NeZero s]
    (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : (Fin r → ZMod 4) × (Fin s → ZMod 4) :=
  (fun i => c.1 (i - 1), fun j => c.2 (j - 1))

def isDoubleCyclic {r s : ℕ} [NeZero r] [NeZero s]
    (C : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4))) : Prop :=
  ∀ c ∈ C, dcShift c ∈ C

def dcDot {r s : ℕ} (c c' : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ZMod 4 :=
  (∑ i : Fin r, c.1 i * c'.1 i) + (∑ j : Fin s, c.2 j * c'.2 j)

def dcDual {r s : ℕ} (C : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4))) :
    Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4)) where
  carrier := {c' | ∀ c ∈ C, dcDot c c' = 0}
  add_mem' := by
    intro a b ha hb c hc
    have h1 := ha c hc
    have h2 := hb c hc
    unfold dcDot at h1 h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2
  zero_mem' := by
    intro c _
    simp [dcDot]
  smul_mem' := by
    intro a x hx c hc
    have h1 := hx c hc
    unfold dcDot at h1 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
    linear_combination a * h1

abbrev cycRing (n : ℕ) := Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4)))

abbrev dcRing (r s : ℕ) := cycRing r × cycRing s

noncomputable def cycMk (n : ℕ) (p : Polynomial (ZMod 4)) : cycRing n :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4)))) p

@[simp] theorem cycMk_zero (n : ℕ) : cycMk n 0 = 0 := map_zero _
@[simp] theorem cycMk_add (n : ℕ) (p q : Polynomial (ZMod 4)) : cycMk n p + cycMk n q = cycMk n (p + q) := (map_add _ _ _).symm
@[simp] theorem cycMk_sub (n : ℕ) (p q : Polynomial (ZMod 4)) : cycMk n p - cycMk n q = cycMk n (p - q) := (map_sub _ _ _).symm
@[simp] theorem cycMk_smul (n : ℕ) (p q : Polynomial (ZMod 4)) : p • cycMk n q = cycMk n (p * q) := by
  change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ q = _
  exact (map_mul _ _ _).symm

noncomputable def dcMk (r s : ℕ) (p : Polynomial (ZMod 4)) (q : Polynomial (ZMod 4)) : dcRing r s :=
  (cycMk r p, cycMk s q)

noncomputable def dcSpan1 (r s : ℕ) (p q : Polynomial (ZMod 4)) : Submodule (Polynomial (ZMod 4)) (dcRing r s) :=
  Submodule.span (Polynomial (ZMod 4)) {dcMk r s p q}

noncomputable def dcSpan2 (r s : ℕ) (p1 q1 p2 q2 : Polynomial (ZMod 4)) :
    Submodule (Polynomial (ZMod 4)) (dcRing r s) :=
  Submodule.span (Polynomial (ZMod 4)) {dcMk r s p1 q1, dcMk r s p2 q2}

noncomputable def vecToPoly {n : ℕ} (v : Fin n → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val

noncomputable def tauMap (r s : ℕ) :
    ((Fin r → ZMod 4) × (Fin s → ZMod 4)) →ₗ[ZMod 4] dcRing r s where
  toFun c := dcMk r s (vecToPoly c.1) (vecToPoly c.2)
  map_add' c1 c2 := by
    ext <;> simp only [dcMk, cycMk, Prod.fst_add, Prod.snd_add, vecToPoly, Pi.add_apply,
      map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext
    · simp only [dcMk, cycMk, Prod.smul_fst, vecToPoly, Pi.smul_apply, smul_eq_mul,
        map_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      change Ideal.Quotient.mk _ (Polynomial.C a * ∑ i : Fin r, Polynomial.C (c.1 i) * Polynomial.X ^ i.val) = _
      rw [← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ (ZMod 4) _) a _
    · simp only [dcMk, cycMk, Prod.smul_snd, vecToPoly, Pi.smul_apply, smul_eq_mul,
        map_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      change Ideal.Quotient.mk _ (Polynomial.C a * ∑ i : Fin s, Polynomial.C (c.2 i) * Polynomial.X ^ i.val) = _
      rw [← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ (ZMod 4) _) a _

noncomputable def polyToVecCode (r s : ℕ) (C : Submodule (Polynomial (ZMod 4)) (dcRing r s)) :
    Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4)) :=
  Submodule.comap (tauMap r s) (C.restrictScalars (ZMod 4))

def isDualPolyCode (r s : ℕ) (C Cdual : Submodule (Polynomial (ZMod 4)) (dcRing r s)) : Prop :=
  polyToVecCode r s Cdual = dcDual (polyToVecCode r s C)

noncomputable def polyRecip {R : Type} [CommRing R] (f : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (f.natDegree - i)) * Polynomial.X ^ i

noncomputable def thetaPoly (m : ℕ) : Polynomial (ZMod 4) :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ i

noncomputable def phiMap (r s : ℕ) (c1 c2 : Polynomial (ZMod 4) × Polynomial (ZMod 4)) : cycRing (Nat.lcm r s) :=
  let k := Nat.lcm r s
  cycMk k (c1.1 * (thetaPoly (k / r)).comp (Polynomial.X ^ r) *
      Polynomial.X ^ (k - 1 - c2.1.natDegree) * polyRecip c2.1 +
    c1.2 * (thetaPoly (k / s)).comp (Polynomial.X ^ s) *
      Polynomial.X ^ (k - 1 - c2.2.natDegree) * polyRecip c2.2)

def leeWeight (x : ZMod 4) : ℕ :=
  if x = 0 then 0 else if x = 2 then 2 else 1

def dcLeeWt {r s : ℕ} (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ℕ :=
  (∑ i : Fin r, leeWeight (c.1 i)) + (∑ j : Fin s, leeWeight (c.2 j))

noncomputable def leeWeightEnum {r s : ℕ}
    (C : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4))) : MvPolynomial (Fin 2) ℕ :=
  letI : Fintype C := Fintype.ofFinite _
  ∑ c : C, MvPolynomial.X 0 ^ (2 * (r + s) - dcLeeWt c.1) * MvPolynomial.X 1 ^ (dcLeeWt c.1)

noncomputable def mod2Poly : Polynomial (ZMod 4) →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

def isPolyGcd {R : Type} [CommRing R] (a b d : Polynomial R) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ e : Polynomial R, e ∣ a → e ∣ b → e ∣ d

noncomputable def f2ToZ4Poly (p : Polynomial (ZMod 2)) : Polynomial (ZMod 4) :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff i).val : ZMod 4) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ (r s : ℕ) [NeZero r] [NeZero s], Odd r → Odd s →
    ∀ (C : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4))),
      isDoubleCyclic C → isDoubleCyclic (dcDual C)

def claim_2 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (C : Submodule (Polynomial (ZMod 4)) (dcRing r s)),
      ∃ (f1 g1 l f2 g2 : Polynomial (ZMod 4)),
        g1 ∣ f1 ∧ f1 ∣ (Polynomial.X ^ r - 1) ∧
        g2 ∣ f2 ∧ f2 ∣ (Polynomial.X ^ s - 1) ∧
        C = dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2)

def claim_3 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 l f2 g2 : Polynomial (ZMod 4)),
      f1.Monic → g1.Monic →
      g1 ∣ f1 → f1 ∣ (Polynomial.X ^ r - 1) →
      g2 ∣ f2 → f2 ∣ (Polynomial.X ^ s - 1) →
      ∃ l' : Polynomial (ZMod 4),
        dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2) =
          dcSpan2 r s (f1 + 2 * g1) 0 l' (f2 + 2 * g2) ∧
        l'.degree < (f1 + 2 * g1).degree

def claim_4 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 l f2 g2 q2 : Polynomial (ZMod 4)),
      g1 ∣ f1 → f1 ∣ (Polynomial.X ^ r - 1) →
      g2 ∣ f2 → g2 * q2 = Polynomial.X ^ s - 1 →
      (∀ p : Polynomial (ZMod 4), dcMk r s p 0 ∈ dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2) →
        ∃ m : Polynomial (ZMod 4), cycMk r p = cycMk r (m * (f1 + 2 * g1))) →
      ∃ m : Polynomial (ZMod 4), cycMk r (q2 * l) = cycMk r (m * (f1 + 2 * g1))

def claim_5 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (C : Submodule (Polynomial (ZMod 4)) (dcRing r s)),
      (∃ f1 g1 : Polynomial (ZMod 4),
        g1 ∣ f1 ∧ f1 ∣ (Polynomial.X ^ r - 1) ∧ C = dcSpan1 r s (f1 + 2 * g1) 0) ∨
      (∃ l f2 g2 q2 : Polynomial (ZMod 4),
        g2 ∣ f2 ∧ f2 ∣ (Polynomial.X ^ s - 1) ∧ g2 * q2 = Polynomial.X ^ s - 1 ∧
        (Polynomial.X ^ r - 1) ∣ (q2 * l) ∧ C = dcSpan1 r s l (f2 + 2 * g2)) ∨
      (∃ f1 g1 l f2 g2 q2 : Polynomial (ZMod 4),
        g1 ∣ f1 ∧ f1 ∣ (Polynomial.X ^ r - 1) ∧
        g2 ∣ f2 ∧ f2 ∣ (Polynomial.X ^ s - 1) ∧ g2 * q2 = Polynomial.X ^ s - 1 ∧
        l.degree < (f1 + 2 * g1).degree ∧
        (∃ m : Polynomial (ZMod 4), cycMk r (q2 * l) = cycMk r (m * (f1 + 2 * g1))) ∧
        C = dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2))

def claim_6 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 l f2 g2 h1 h2 q2 : Polynomial (ZMod 4)),
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      l.degree < (f1 + 2 * g1).degree →
      (f1 + 2 * g1) ∣ (q2 * l) →
      let C := dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2)
      let t1 := f1.natDegree
      let t2 := g1.natDegree
      let r1 := f2.natDegree
      let r2 := g2.natDegree
      Nat.card C = 4 ^ (r + s - t1 - r1) * 2 ^ (t1 + r1 - t2 - r2)

def claim_7 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 h1 : Polynomial (ZMod 4)),
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      let C := dcSpan1 r s (f1 + 2 * g1) 0
      let t1 := f1.natDegree
      let t2 := g1.natDegree
      Nat.card C = 4 ^ (r - t1) * 2 ^ (t1 - t2)

def claim_8 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (l f2 g2 h2 q2 : Polynomial (ZMod 4)),
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      (Polynomial.X ^ r - 1) ∣ (q2 * l) →
      let C := dcSpan1 r s l (f2 + 2 * g2)
      let r1 := f2.natDegree
      let r2 := g2.natDegree
      Nat.card C = 4 ^ (s - r1) * 2 ^ (r1 - r2)

def claim_9 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (l f2 g2 h2 q2 : Polynomial (ZMod 4)),
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      (Polynomial.X ^ r - 1) ∣ (q2 * l) →
      ∀ c ∈ dcSpan1 r s l (f2 + 2 * g2),
        ∃ (a : Polynomial (ZMod 4)) (b : Polynomial (ZMod 2)),
          a.natDegree ≤ s - f2.natDegree - 1 ∧
          b.natDegree ≤ f2.natDegree - g2.natDegree - 1 ∧
          (a = 0 ∨ f2.natDegree < s) ∧
          (b = 0 ∨ g2.natDegree < f2.natDegree) ∧
          c = a • dcMk r s l (f2 + 2 * g2) +
            (f2ToZ4Poly b) • dcMk r s (h2 * l) (2 * h2 * g2)

def claim_10 : Prop :=
  let f2 : Polynomial (ZMod 4) := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3
  let C := polyToVecCode 1 7 (dcSpan1 1 7 1 (f2 + 2 * f2))
  leeWeightEnum C =
    MvPolynomial.X 0 ^ 16 +
    112 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 6 +
    30 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 8 +
    112 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 10 +
    MvPolynomial.X 1 ^ 16

def claim_11 : Prop :=
  let f2 : Polynomial (ZMod 4) :=
    Polynomial.X ^ 11 + 3 * Polynomial.X ^ 10 + 2 * Polynomial.X ^ 7 +
    Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 3
  let C := dcSpan1 1 23 1 (f2 + 2 * f2)
  let S3 : Set (dcRing 1 23) := { c | ∃ i : Fin 12, c = ((Polynomial.X : Polynomial (ZMod 4)) ^ i.val) • dcMk 1 23 1 f2 }
  Submodule.span (ZMod 4) S3 = C.restrictScalars (ZMod 4)

def claim_12 : Prop :=
  let l : Polynomial (ZMod 4) := 1 + Polynomial.X + Polynomial.X ^ 2
  let f2 : Polynomial (ZMod 4) :=
    Polynomial.X ^ 56 + 2 * Polynomial.X ^ 55 + 3 * Polynomial.X ^ 54 + 2 * Polynomial.X ^ 53 +
    3 * Polynomial.X ^ 52 + 2 * Polynomial.X ^ 51 + 2 * Polynomial.X ^ 50 + 3 * Polynomial.X ^ 49 +
    Polynomial.X ^ 48 + Polynomial.X ^ 45 + 2 * Polynomial.X ^ 43 + Polynomial.X ^ 41 +
    2 * Polynomial.X ^ 40 + 2 * Polynomial.X ^ 39 + Polynomial.X ^ 38 + Polynomial.X ^ 36 +
    3 * Polynomial.X ^ 35 + 2 * Polynomial.X ^ 34 + 3 * Polynomial.X ^ 33 + Polynomial.X ^ 32 +
    2 * Polynomial.X ^ 31 + 3 * Polynomial.X ^ 28 + Polynomial.X ^ 27 + Polynomial.X ^ 26 +
    2 * Polynomial.X ^ 25 + Polynomial.X ^ 24 + 2 * Polynomial.X ^ 22 + 3 * Polynomial.X ^ 19 +
    3 * Polynomial.X ^ 18 + Polynomial.X ^ 16 + Polynomial.X ^ 14 + Polynomial.X ^ 13 +
    3 * Polynomial.X ^ 12 + 2 * Polynomial.X ^ 11 + 3 * Polynomial.X ^ 9 + 3 * Polynomial.X ^ 8 +
    3 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 +
    Polynomial.X ^ 2 + Polynomial.X + 1
  let C := polyToVecCode 3 63 (dcSpan1 3 63 l (f2 + 2 * f2))
  leeWeightEnum C =
    MvPolynomial.X 0 ^ 132 +
    1260 * MvPolynomial.X 0 ^ 76 * MvPolynomial.X 1 ^ 56 +
    2016 * MvPolynomial.X 0 ^ 74 * MvPolynomial.X 1 ^ 58 +
    756 * MvPolynomial.X 0 ^ 72 * MvPolynomial.X 1 ^ 60 +
    2079 * MvPolynomial.X 0 ^ 58 * MvPolynomial.X 1 ^ 64 +
    4160 * MvPolynomial.X 0 ^ 56 * MvPolynomial.X 1 ^ 66 +
    2079 * MvPolynomial.X 0 ^ 54 * MvPolynomial.X 1 ^ 68 +
    756 * MvPolynomial.X 0 ^ 50 * MvPolynomial.X 1 ^ 72 +
    2016 * MvPolynomial.X 0 ^ 48 * MvPolynomial.X 1 ^ 74 +
    1260 * MvPolynomial.X 0 ^ 46 * MvPolynomial.X 1 ^ 76 +
    MvPolynomial.X 1 ^ 132

def claim_13 : Prop :=
  let f2 : Polynomial (ZMod 4) :=
    1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 8 +
    Polynomial.X ^ 9 + Polynomial.X ^ 10
  let C := dcSpan1 1 15 1 (f2 + 2 * f2)
  let S3 : Set (dcRing 1 15) := { c | ∃ i : Fin 5, c = ((Polynomial.X : Polynomial (ZMod 4)) ^ i.val) • dcMk 1 15 1 f2 }
  Submodule.span (ZMod 4) S3 = C.restrictScalars (ZMod 4)

def claim_14 : Prop :=
  ∀ (r s : ℕ) [NeZero r] [NeZero s], Odd r → Odd s →
    ∀ (c1 c2 : (Fin r → ZMod 4) × (Fin s → ZMod 4)),
      (∀ i : ℕ, dcDot c1 ((dcShift)^[i] c2) = 0) ↔
      phiMap r s (vecToPoly c1.1, vecToPoly c1.2) (vecToPoly c2.1, vecToPoly c2.2) = 0

def claim_15 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    (∀ (F1 l F2 : Polynomial (ZMod 4)),
      l.natDegree < Nat.lcm r s →
      phiMap r s (F1, 0) (l, F2) = 0 →
      cycMk r (F1 * polyRecip l) = 0) ∧
    (∀ (D1 m D2 : Polynomial (ZMod 4)),
      D2.natDegree < Nat.lcm r s →
      phiMap r s (0, D1) (m, D2) = 0 →
      cycMk s (D1 * polyRecip D2) = 0)

def claim_16 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      isPolyGcd F1 l d →
      ∃ lam : Polynomial (ZMod 4), polyRecip Fh1 * d = lam * (Polynomial.X ^ r - 1)

def claim_17 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      isPolyGcd F2 l d2 →
      ∃ mu : Polynomial (ZMod 4), polyRecip Fh2 * F1 * F2 = mu * (Polynomial.X ^ s - 1) * d2

def claim_18 : Prop :=
  ∀ (r s : ℕ) [NeZero r] [NeZero s], Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 : Polynomial (ZMod 4)),
      lh.natDegree < r →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      ∃ nu : Polynomial (ZMod 4), polyRecip lh * F1 = nu * (Polynomial.X ^ r - 1)

def claim_19 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      (∀ p : Polynomial (ZMod 4), dcMk r s p 0 ∈ dcSpan2 r s Fh1 0 lh Fh2 →
        ∃ m : Polynomial (ZMod 4), cycMk r p = cycMk r (m * Fh1)) →
      (mod2Poly Fh1).natDegree = r - (EuclideanDomain.gcd (mod2Poly F1) (mod2Poly l)).natDegree ∧
      (mod2Poly Fh2).natDegree =
        s - (mod2Poly F2).natDegree - (mod2Poly F1).natDegree +
          (EuclideanDomain.gcd (mod2Poly F1) (mod2Poly l)).natDegree

def claim_20 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      mod2Poly (polyRecip Fh1) * EuclideanDomain.gcd (mod2Poly F1) (mod2Poly l) =
        Polynomial.X ^ r - 1 ∧
      mod2Poly (polyRecip Fh2) * mod2Poly F1 * mod2Poly F2 =
        (Polynomial.X ^ s - 1) * EuclideanDomain.gcd (mod2Poly F2) (mod2Poly l)

def claim_21 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      let C := polyToVecCode r s (dcSpan2 r s F1 0 l F2)
      let Cr : Set (Fin r → ZMod 4) := Prod.fst '' (C : Set ((Fin r → ZMod 4) × (Fin s → ZMod 4)))
      Module.Free (ZMod 4) C →
      ∃ eps : ℕ, Nat.card Cr = 4 ^ (r - F1.natDegree + eps)

def claim_22 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      Module.Free (ZMod 4) (polyToVecCode r s (dcSpan2 r s F1 0 l F2)) →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      (∀ p : Polynomial (ZMod 4), dcMk r s p 0 ∈ dcSpan2 r s Fh1 0 lh Fh2 →
        ∃ m : Polynomial (ZMod 4), cycMk r p = cycMk r (m * Fh1)) →
      (∀ q : Polynomial (ZMod 4), (∃ p : Polynomial (ZMod 4), dcMk r s p q ∈ dcSpan2 r s Fh1 0 lh Fh2) →
        ∃ m : Polynomial (ZMod 4), cycMk s q = cycMk s (m * Fh2)) →
      ∃ d : ℕ, Fh1.natDegree = r - d ∧ Fh2.natDegree = s - F2.natDegree - F1.natDegree + d

def claim_23 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d1 d2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      l.degree < F1.degree →
      Module.Free (ZMod 4) (polyToVecCode r s (dcSpan2 r s F1 0 l F2)) →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      isPolyGcd F1 l d1 → isPolyGcd F2 l d2 →
      polyRecip Fh1 * d1 = Polynomial.X ^ r - 1 ∧
      polyRecip Fh2 * F1 * F2 = (Polynomial.X ^ s - 1) * d2

def claim_24 : Prop :=
  claim_20 ∧ claim_23

def claim_25 : Prop :=
  let F1 : Polynomial (ZMod 4) := Polynomial.X ^ 2 + Polynomial.X + 1
  let l : Polynomial (ZMod 4) := Polynomial.X + 1
  let F2 : Polynomial (ZMod 4) := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
  isDualPolyCode 3 9 (dcSpan2 3 9 F1 0 l F2) (dcSpan1 3 9 (Polynomial.X ^ 2 - 1) (Polynomial.X - 1))

theorem prove_claim_1 : claim_1 := by
  intro r s _ _ _ _ C hC c' hc' c hc
  have hshift_adj : ∀ u v : (Fin r → ZMod 4) × (Fin s → ZMod 4),
      dcDot u (dcShift v) = dcDot (fun i => u.1 (i + 1), fun j => u.2 (j + 1)) v := by
    intro u v
    unfold dcDot dcShift
    congr 1
    · refine Fintype.sum_equiv (Equiv.subRight (1 : Fin r)) _ _ ?_
      intro i; simp
    · refine Fintype.sum_equiv (Equiv.subRight (1 : Fin s)) _ _ ?_
      intro j; simp
  have hpow : ∀ (k : ℕ) (u : (Fin r → ZMod 4) × (Fin s → ZMod 4)),
      u ∈ C → (dcShift)^[k] u ∈ C := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact hC _ (ih u hu)
  have hinv_mem : (fun i => c.1 (i + 1), fun j => c.2 (j + 1)) ∈ C := by
    have hofNat_succ : ∀ (n : ℕ) [NeZero n] (m : ℕ), Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
      intro n _ m
      apply Fin.ext
      simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one']
      rw [Nat.add_mod]
    have hiter : ∀ (k : ℕ) (u : (Fin r → ZMod 4) × (Fin s → ZMod 4)),
        (dcShift)^[k] u = (fun i => u.1 (i - Fin.ofNat r k), fun j => u.2 (j - Fin.ofNat s k)) := by
      intro k
      induction k with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [Function.iterate_succ_apply', ih u]
        ext i
        · simp only [dcShift, hofNat_succ, sub_sub, add_comm]
        · simp only [dcShift, hofNat_succ, sub_sub, add_comm]
    let k := Nat.lcm r s
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne r) (NeZero.ne s))
    have hmem := hpow (k - 1) c hc
    rw [hiter (k - 1) c] at hmem
    have hneg1 : ∀ (n : ℕ) [NeZero n], n ∣ k → Fin.ofNat n (k - 1) = -1 := by
      intro n _ hd
      have hn_pos : 0 < n := NeZero.pos n
      rcases hd with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hsum : Fin.ofNat n (k - 1) + 1 = 0 := by
        rw [← hofNat_succ, Nat.sub_add_cancel hk_pos, hm]
        apply Fin.ext
        simp [Fin.val_ofNat]
      exact eq_neg_of_add_eq_zero_left hsum
    have hkr : Fin.ofNat r (k - 1) = -1 := hneg1 r (Nat.dvd_lcm_left r s)
    have hks : Fin.ofNat s (k - 1) = -1 := hneg1 s (Nat.dvd_lcm_right r s)
    have heq : (fun i => c.1 (i - Fin.ofNat r (k - 1)), fun j => c.2 (j - Fin.ofNat s (k - 1))) =
        (fun i => c.1 (i + 1), fun j => c.2 (j + 1)) := by
      rw [hkr, hks]
      ext i <;> simp [sub_neg_eq_add]
    rw [heq] at hmem
    exact hmem
  rw [hshift_adj c c']
  exact hc' _ hinv_mem

theorem degree_C_mul_le_z4 (c : ZMod 4) (p : Polynomial (ZMod 4)) :
    (Polynomial.C c * p).degree ≤ p.degree := by
  apply le_trans (Polynomial.degree_mul_le _ _)
  have h1 : (Polynomial.C c).degree + p.degree ≤ 0 + p.degree :=
    add_le_add Polynomial.degree_C_le (le_refl p.degree)
  simpa using h1

theorem prove_claim_3 : claim_3 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro r s _ _ f1 g1 l f2 g2 hf1m hg1m hg1f1 _ _ _
  have hg1_le : g1.natDegree ≤ f1.natDegree := by
    rcases hg1f1 with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0; subst h0; simp at hq
      exact hf1m.ne_zero hq
    have hdeg := Polynomial.natDegree_mul' (p := g1) (q := q)
      (by rw [hg1m.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0)
    rw [← hq] at hdeg
    omega
  have hunit_u : ∃ u : ZMod 4, u * u = 1 ∧ (Polynomial.C u * (f1 + 2 * g1)).Monic ∧
      (Polynomial.C u * (f1 + 2 * g1)).degree = (f1 + 2 * g1).degree := by
    by_cases hlt : g1.natDegree < f1.natDegree
    · refine ⟨1, by decide, ?_, by simp⟩
      rw [map_one, one_mul]
      have hdeg2g : (2 * g1).degree < f1.degree := by
        have h1 : (2 * g1).degree ≤ g1.degree := by
          rw [show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 by rfl]
          exact degree_C_mul_le_z4 2 g1
        have h2 : g1.degree < f1.degree := by
          rw [Polynomial.degree_eq_natDegree hg1m.ne_zero, Polynomial.degree_eq_natDegree hf1m.ne_zero]
          exact_mod_cast hlt
        exact lt_of_le_of_lt h1 h2
      exact hf1m.add_of_left hdeg2g
    · have heq : g1.natDegree = f1.natDegree := by omega
      refine ⟨3, by decide, ?_, ?_⟩
      · have hdeg : (f1 + 2 * g1).natDegree ≤ f1.natDegree := by
          apply le_trans (Polynomial.natDegree_add_le _ _)
          have : (2 * g1).natDegree ≤ g1.natDegree := by
            rw [show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 by rfl]
            exact Polynomial.natDegree_C_mul_le 2 g1
          omega
        have hcoeff : (Polynomial.C (3 : ZMod 4) * (f1 + 2 * g1)).coeff f1.natDegree = 1 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_add,
            show (2 * g1 : Polynomial (ZMod 4)) = Polynomial.C 2 * g1 by rfl,
            Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hf1m.leadingCoeff,
            ← heq, ← Polynomial.leadingCoeff, hg1m.leadingCoeff]
          decide
        have hdeg_le : (Polynomial.C (3 : ZMod 4) * (f1 + 2 * g1)).natDegree ≤ f1.natDegree :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg
        have hdeg_ge : f1.natDegree ≤ (Polynomial.C (3 : ZMod 4) * (f1 + 2 * g1)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; decide)
        have hdeg_eq : (Polynomial.C (3 : ZMod 4) * (f1 + 2 * g1)).natDegree = f1.natDegree := by omega
        unfold Polynomial.Monic Polynomial.leadingCoeff
        rw [hdeg_eq, hcoeff]
      · apply le_antisymm (degree_C_mul_le_z4 3 _)
        have h33 : Polynomial.C (3 : ZMod 4) * (Polynomial.C (3 : ZMod 4) * (f1 + 2 * g1)) = f1 + 2 * g1 := by
          rw [← mul_assoc, ← map_mul, show (3 : ZMod 4) * 3 = 1 by decide, map_one, one_mul]
        conv_lhs => rw [← h33]
        exact degree_C_mul_le_z4 3 _
  obtain ⟨u, hu2, hmon, hdeg_eq⟩ := hunit_u
  let M := Polynomial.C u * (f1 + 2 * g1)
  let q := l /ₘ M
  let l' := l %ₘ M
  refine ⟨l', ?_, ?_⟩
  · have hdiv : l = M * q + l' := (Polynomial.modByMonic_add_div l M).symm.trans (add_comm _ _)
    apply le_antisymm
    · rw [dcSpan2, Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have heq_x : dcMk r s l (f2 + 2 * g2) =
            (Polynomial.C u * q) • dcMk r s (f1 + 2 * g1) 0 + dcMk r s l' (f2 + 2 * g2) := by
          ext
          · change cycMk r l = cycMk r ((Polynomial.C u * q) * (f1 + 2 * g1) + l')
            congr 1; dsimp only [M] at hdiv; linear_combination hdiv
          · change cycMk s (f2 + 2 * g2) = cycMk s ((Polynomial.C u * q) * 0 + (f2 + 2 * g2))
            simp
        rw [heq_x]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [dcSpan2, Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have heq_x : dcMk r s l' (f2 + 2 * g2) =
            dcMk r s l (f2 + 2 * g2) - (Polynomial.C u * q) • dcMk r s (f1 + 2 * g1) 0 := by
          ext
          · change cycMk r l' = cycMk r (l - (Polynomial.C u * q) * (f1 + 2 * g1))
            congr 1; dsimp only [M] at hdiv; linear_combination -hdiv
          · change cycMk s (f2 + 2 * g2) = cycMk s ((f2 + 2 * g2) - (Polynomial.C u * q) * 0)
            simp
        rw [heq_x]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · rw [← hdeg_eq]
    exact Polynomial.degree_modByMonic_lt l hmon

theorem prove_claim_4 : claim_4 := by
  intro r s _ _ f1 g1 l f2 g2 q2 _ _ hg2f2 hq2 hker
  rcases hg2f2 with ⟨a, rfl⟩
  have hmem : dcMk r s (q2 * l) 0 ∈ dcSpan2 r s (f1 + 2 * g1) 0 l (g2 * a + 2 * g2) := by
    have heq : dcMk r s (q2 * l) 0 = q2 • dcMk r s l (g2 * a + 2 * g2) := by
      ext
      · rfl
      · change cycMk s 0 = cycMk s (q2 * (g2 * a + 2 * g2))
        rw [cycMk, cycMk, Ideal.Quotient.eq]
        rw [Ideal.mem_span_singleton]
        refine ⟨-(a + 2), ?_⟩
        linear_combination -(a + 2) * hq2
    rw [heq]
    exact Submodule.smul_mem _ q2 (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact hker (q2 * l) hmem

theorem prove_claim_15 : claim_15 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro r s hr hs
  have hr_pos : 0 < r := by rcases hr with ⟨k, rfl⟩; omega
  have hs_pos : 0 < s := by rcases hs with ⟨k, rfl⟩; omega
  let k := Nat.lcm r s
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have htheta_mul : ∀ (n m : ℕ), 0 < n → 0 < m →
      (thetaPoly m).comp (Polynomial.X ^ n) * (Polynomial.X ^ n - 1) = Polynomial.X ^ (m * n) - 1 := by
    intro n m _ _
    have hgeom : thetaPoly m * (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X ^ m - 1 := by
      unfold thetaPoly
      rw [geom_sum_mul]
    have hcomp := congrArg (fun p : Polynomial (ZMod 4) => p.comp (Polynomial.X ^ n)) hgeom
    simpa [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul, mul_comm] using hcomp
  have htheta_monic : ∀ (n m : ℕ), 0 < n → 0 < m →
      ((thetaPoly m).comp (Polynomial.X ^ n)).Monic := by
    intro n m hn hm
    have hth_m : (thetaPoly m).Monic := by
      unfold thetaPoly
      rcases m with _ | m
      · omega
      · rw [Finset.sum_range_succ]
        have hlt : (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial (ZMod 4)) ^ i).degree <
            ((Polynomial.X : Polynomial (ZMod 4)) ^ m).degree := by
          rw [Polynomial.degree_X_pow]
          apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
          apply (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr
          intro i hi
          rw [Polynomial.degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
        exact (Polynomial.monic_X_pow m).add_of_right hlt
    exact hth_m.comp (Polynomial.monic_X_pow n) (by rw [Polynomial.natDegree_X_pow]; omega)
  have hstep : ∀ (n : ℕ), 0 < n → n ∣ k →
      ∀ (A B : Polynomial (ZMod 4)), B.natDegree < k →
        cycMk k (A * (thetaPoly (k / n)).comp (Polynomial.X ^ n) *
          Polynomial.X ^ (k - 1 - B.natDegree) * polyRecip B) = 0 →
        cycMk n (A * polyRecip B) = 0 := by
    intro n hn hnk A B hBdeg hphi0
    rw [cycMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hphi0
    rcases hphi0 with ⟨f, hf⟩
    have hm_pos : 0 < k / n := Nat.div_pos (Nat.le_of_dvd hk_pos hnk) hn
    have hkm : k / n * n = k := Nat.div_mul_cancel hnk
    have hth := htheta_mul n (k / n) hn hm_pos
    rw [hkm] at hth
    have heq1 : (thetaPoly (k / n)).comp (Polynomial.X ^ n) *
        (A * Polynomial.X ^ (k - 1 - B.natDegree) * polyRecip B) =
        (thetaPoly (k / n)).comp (Polynomial.X ^ n) * ((Polynomial.X ^ n - 1) * f) := by
      linear_combination hf - f * hth
    have hreg := (htheta_monic n (k / n) hn hm_pos).isRegular
    have heq2 : A * Polynomial.X ^ (k - 1 - B.natDegree) * polyRecip B = (Polynomial.X ^ n - 1) * f :=
      hreg.left heq1
    have hmulX : Polynomial.X ^ k * (A * polyRecip B) =
        (Polynomial.X ^ n - 1) * (f * Polynomial.X ^ (B.natDegree + 1)) := by
      have hexp : k - 1 - B.natDegree + (B.natDegree + 1) = k := by omega
      calc Polynomial.X ^ k * (A * polyRecip B)
          = (A * Polynomial.X ^ (k - 1 - B.natDegree) * polyRecip B) * Polynomial.X ^ (B.natDegree + 1) := by
            have hpow : Polynomial.X ^ (k - 1 - B.natDegree) * Polynomial.X ^ (B.natDegree + 1) =
                (Polynomial.X : Polynomial (ZMod 4)) ^ k := by
              rw [← pow_add, hexp]
            linear_combination -A * polyRecip B * hpow
        _ = (Polynomial.X ^ n - 1) * f * Polynomial.X ^ (B.natDegree + 1) := by rw [heq2]
        _ = (Polynomial.X ^ n - 1) * (f * Polynomial.X ^ (B.natDegree + 1)) := mul_assoc _ _ _
    have hXk : cycMk n (Polynomial.X ^ k) = 1 := by
      have hXn : cycMk n (Polynomial.X ^ n) = 1 := by
        rw [cycMk, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [← hkm, mul_comm, pow_mul, cycMk, map_pow]
      change (cycMk n (Polynomial.X ^ n)) ^ (k / n) = 1
      rw [hXn, one_pow]
    have hprod0 : cycMk n (Polynomial.X ^ k * (A * polyRecip B)) = 0 := by
      rw [hmulX, cycMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨f * Polynomial.X ^ (B.natDegree + 1), rfl⟩
    have hmul_mk : cycMk n (Polynomial.X ^ k * (A * polyRecip B)) =
        cycMk n (Polynomial.X ^ k) * cycMk n (A * polyRecip B) := map_mul (Ideal.Quotient.mk _) _ _
    rw [hmul_mk, hXk, one_mul] at hprod0
    exact hprod0
  constructor
  · intro F1 l F2 hldeg hphi
    unfold phiMap at hphi
    simp only [zero_mul, add_zero] at hphi
    exact hstep r hr_pos (Nat.dvd_lcm_left r s) F1 l hldeg hphi
  · intro D1 m D2 hD2deg hphi
    unfold phiMap at hphi
    simp only [zero_mul, zero_add] at hphi
    exact hstep s hs_pos (Nat.dvd_lcm_right r s) D1 D2 hD2deg hphi

noncomputable def eval1Hom : cycRing 1 →+* ZMod 4 :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ 1 - 1} : Set (Polynomial (ZMod 4))))
    (Polynomial.evalRingHom (1 : ZMod 4))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp)

theorem refute_claim_6 : ¬ claim_6 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have h3x1 : (Polynomial.X - 1 + 2 * (Polynomial.X - 1) : Polynomial (ZMod 4)) =
      Polynomial.C 3 * Polynomial.X + Polynomial.C 1 := by
    have h3 : (3 : Polynomial (ZMod 4)) = Polynomial.C 3 := rfl
    have h1 : (1 : Polynomial (ZMod 4)) = Polynomial.C 1 := rfl
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
    linear_combination h3 * Polynomial.X + h1 - h4
  have hdeg3 : (Polynomial.X - 1 + 2 * (Polynomial.X - 1) : Polynomial (ZMod 4)).degree = (1 : ℕ) := by
    rw [h3x1]
    have hne : (Polynomial.C (3 : ZMod 4) * Polynomial.X + Polynomial.C 1) ≠ 0 := by
      intro h0; have := congrArg (fun p : Polynomial (ZMod 4) => p.coeff 0) h0; simp at this
    rw [Polynomial.degree_eq_natDegree hne]
    congr 1
    have hle : (Polynomial.C (3 : ZMod 4) * Polynomial.X + Polynomial.C 1).natDegree ≤ 1 := by
      apply le_trans (Polynomial.natDegree_add_le _ _)
      apply max_le
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · simp
    have hge : 1 ≤ (Polynomial.C (3 : ZMod 4) * Polynomial.X + Polynomial.C 1).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          Polynomial.coeff_C, mul_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero]
        decide)
    omega
  have h1 := h 1 1 (by decide) (by decide)
    (Polynomial.X - 1) (Polynomial.X - 1) 1 (Polynomial.X - 1) 1 1 1 (Polynomial.X - 1)
    (dvd_refl _) (by ring) (one_dvd _) (by ring) (by ring)
    (by rw [Polynomial.degree_one, hdeg3]; exact WithBot.coe_lt_coe.mpr (by omega))
    (⟨3, by
      have h9 : (9 : Polynomial (ZMod 4)) = 1 := by
        rw [show (9 : Polynomial (ZMod 4)) = Polynomial.C 9 by rfl, show (9 : ZMod 4) = 1 by decide, map_one]
      linear_combination -(Polynomial.X - 1) * h9⟩)
  dsimp only at h1
  have hd_X1 : (Polynomial.X - 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hd_1 : (1 : Polynomial (ZMod 4)).natDegree = 0 := Polynomial.natDegree_one
  rw [hd_X1, hd_1] at h1
  norm_num at h1
  let g := dcMk 1 1 1 (Polynomial.X - 1 + 2)
  let C := dcSpan2 1 1 ((Polynomial.X - 1) + 2 * (Polynomial.X - 1)) 0 1 (Polynomial.X - 1 + 2)
  have hg_mem : g ∈ C := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let emb : Fin 4 → C := fun i => ⟨(Polynomial.C (i.val : ZMod 4)) • g, Submodule.smul_mem _ _ hg_mem⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have hfst := congrArg (fun x : C => eval1Hom x.1.1) hij
    have hev : ∀ k : Fin 4, eval1Hom (((Polynomial.C (k.val : ZMod 4)) • g).1) = (k.val : ZMod 4) := by
      intro k
      change (Polynomial.evalRingHom (1 : ZMod 4)) (Polynomial.C (k.val : ZMod 4) * 1) = (k.val : ZMod 4)
      simp
    simp only [emb] at hfst
    rw [hev i, hev j] at hfst
    have hval := congrArg ZMod.val hfst
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval
    exact Fin.ext hval
  haveI : Finite C := Nat.finite_of_card_ne_zero (by rw [show Nat.card C = 2 from h1]; omega)
  have hle : 4 ≤ Nat.card C := by
    have := Nat.card_le_card_of_injective emb hemb_inj
    simpa using this
  have h2eq : Nat.card C = 2 := h1
  omega

theorem refute_claim_8 : ¬ claim_8 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have h1 := h 1 1 (by decide) (by decide)
    1 (Polynomial.X - 1) 1 1 (Polynomial.X - 1)
    (one_dvd _) (by ring) (by ring) (by simp)
  dsimp only at h1
  have hd_X1 : (Polynomial.X - 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hd_1 : (1 : Polynomial (ZMod 4)).natDegree = 0 := Polynomial.natDegree_one
  rw [hd_X1, hd_1] at h1
  norm_num at h1
  let g := dcMk 1 1 1 (Polynomial.X - 1 + 2)
  let C := dcSpan1 1 1 1 (Polynomial.X - 1 + 2)
  have hg_mem : g ∈ C := Submodule.subset_span (Set.mem_singleton _)
  let emb : Fin 4 → C := fun i => ⟨(Polynomial.C (i.val : ZMod 4)) • g, Submodule.smul_mem _ _ hg_mem⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have hfst := congrArg (fun x : C => eval1Hom x.1.1) hij
    have hev : ∀ k : Fin 4, eval1Hom (((Polynomial.C (k.val : ZMod 4)) • g).1) = (k.val : ZMod 4) := by
      intro k
      change (Polynomial.evalRingHom (1 : ZMod 4)) (Polynomial.C (k.val : ZMod 4) * 1) = (k.val : ZMod 4)
      simp
    simp only [emb] at hfst
    rw [hev i, hev j] at hfst
    have hval := congrArg ZMod.val hfst
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval
    exact Fin.ext hval
  haveI : Finite C := Nat.finite_of_card_ne_zero (by rw [show Nat.card C = 2 from h1]; omega)
  have hle : 4 ≤ Nat.card C := by
    have := Nat.card_le_card_of_injective emb hemb_inj
    simpa using this
  have h2eq : Nat.card C = 2 := h1
  omega

theorem refute_claim_9 : ¬ claim_9 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have h1 := h 1 1 (by decide) (by decide)
    1 (Polynomial.X - 1) 1 1 (Polynomial.X - 1)
    (one_dvd _) (by ring) (by ring) (by simp)
    ((Polynomial.C (2 : ZMod 4)) • dcMk 1 1 1 ((Polynomial.X - 1) + 2 * 1))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨a, b, _, hbdeg, ha0, _, heq⟩ := h1
  have hd_X1 : (Polynomial.X - 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hd_1 : (1 : Polynomial (ZMod 4)).natDegree = 0 := Polynomial.natDegree_one
  rw [hd_X1] at ha0 hbdeg
  rw [hd_1] at hbdeg
  have ha_zero : a = 0 := by rcases ha0 with rfl | hlt; rfl; omega
  have hb0 : b.natDegree = 0 := by omega
  rw [ha_zero, zero_smul, zero_add] at heq
  have hfst := congrArg (fun x : dcRing 1 1 => eval1Hom x.1) heq
  have hL : eval1Hom (((Polynomial.C (2 : ZMod 4)) • dcMk 1 1 1 ((Polynomial.X - 1) + 2 * 1)).1) = 2 := by
    change (Polynomial.evalRingHom (1 : ZMod 4)) (Polynomial.C 2 * 1) = 2
    simp
  have hR : eval1Hom ((f2ToZ4Poly b • dcMk 1 1 (1 * 1) (2 * 1 * 1)).1) = ((b.coeff 0).val : ZMod 4) := by
    change (Polynomial.evalRingHom (1 : ZMod 4)) (f2ToZ4Poly b * (1 * 1)) = _
    unfold f2ToZ4Poly
    rw [hb0]
    simp
  rw [hL, hR] at hfst
  generalize hz : b.coeff 0 = z at hfst
  fin_cases z
  · exact absurd hfst (by decide)
  · exact absurd hfst (by decide)

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![2, 2] : Fin 2 → ℕ)) h
  have hL : 2 ^ 16 ∣ MvPolynomial.eval (![2, 2] : Fin 2 → ℕ)
      (leeWeightEnum (polyToVecCode 1 7 (dcSpan1 1 7 1
        ((Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3) +
         2 * (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3))))) := by
    unfold leeWeightEnum
    rw [map_sum]
    apply Finset.dvd_sum
    intro c _
    simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_add]
    have hwt_le : dcLeeWt c.1 ≤ 16 := by
      unfold dcLeeWt
      have h1' : ∑ i : Fin 1, leeWeight (c.1.1 i) ≤ ∑ _i : Fin 1, 2 :=
        Finset.sum_le_sum (fun i _ => by unfold leeWeight; split_ifs <;> omega)
      have h2' : ∑ j : Fin 7, leeWeight (c.1.2 j) ≤ ∑ _j : Fin 7, 2 :=
        Finset.sum_le_sum (fun j _ => by unfold leeWeight; split_ifs <;> omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1' h2'
      omega
    rw [show 2 * (1 + 7) - dcLeeWt c.1 + dcLeeWt c.1 = 16 by omega]
  rw [hev] at hL
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hL
  norm_num at hL

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have hL_all : ∀ C : Submodule (ZMod 4) ((Fin 3 → ZMod 4) × (Fin 63 → ZMod 4)),
      2 ^ 132 ∣ MvPolynomial.eval (![2, 2] : Fin 2 → ℕ) (leeWeightEnum C) := by
    intro C
    unfold leeWeightEnum
    rw [map_sum]
    apply Finset.dvd_sum
    intro c _
    simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_add]
    have hwt_le : dcLeeWt c.1 ≤ 132 := by
      unfold dcLeeWt
      have h1' : ∑ i : Fin 3, leeWeight (c.1.1 i) ≤ ∑ _i : Fin 3, 2 :=
        Finset.sum_le_sum (fun i _ => by unfold leeWeight; split_ifs <;> omega)
      have h2' : ∑ j : Fin 63, leeWeight (c.1.2 j) ≤ ∑ _j : Fin 63, 2 :=
        Finset.sum_le_sum (fun j _ => by unfold leeWeight; split_ifs <;> omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1' h2'
      omega
    rw [show 2 * (3 + 63) - dcLeeWt c.1 + dcLeeWt c.1 = 132 by omega]
  have hev := congrArg (MvPolynomial.eval (![2, 2] : Fin 2 → ℕ)) h
  have hL : 2 ^ 132 ∣ MvPolynomial.eval (![2, 2] : Fin 2 → ℕ)
      (MvPolynomial.X 0 ^ 132 +
       1260 * MvPolynomial.X 0 ^ 76 * MvPolynomial.X 1 ^ 56 +
       2016 * MvPolynomial.X 0 ^ 74 * MvPolynomial.X 1 ^ 58 +
       756 * MvPolynomial.X 0 ^ 72 * MvPolynomial.X 1 ^ 60 +
       2079 * MvPolynomial.X 0 ^ 58 * MvPolynomial.X 1 ^ 64 +
       4160 * MvPolynomial.X 0 ^ 56 * MvPolynomial.X 1 ^ 66 +
       2079 * MvPolynomial.X 0 ^ 54 * MvPolynomial.X 1 ^ 68 +
       756 * MvPolynomial.X 0 ^ 50 * MvPolynomial.X 1 ^ 72 +
       2016 * MvPolynomial.X 0 ^ 48 * MvPolynomial.X 1 ^ 74 +
       1260 * MvPolynomial.X 0 ^ 46 * MvPolynomial.X 1 ^ 76 +
       MvPolynomial.X 1 ^ 132) := by
    rw [← hev]; exact hL_all _
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hL
  have hrhs :
      2 ^ 132 + 1260 * 2 ^ 76 * 2 ^ 56 + 2016 * 2 ^ 74 * 2 ^ 58 + 756 * 2 ^ 72 * 2 ^ 60 +
      2079 * 2 ^ 58 * 2 ^ 64 + 4160 * 2 ^ 56 * 2 ^ 66 + 2079 * 2 ^ 54 * 2 ^ 68 +
      756 * 2 ^ 50 * 2 ^ 72 + 2016 * 2 ^ 48 * 2 ^ 74 + 1260 * 2 ^ 46 * 2 ^ 76 + 2 ^ 132 =
      (4034 * 1024 + 12350) * 2 ^ 122 := by ring
  rw [hrhs] at hL
  have h1024 : 1024 ∣ 4034 * 1024 + 12350 := by
    have h132 : (2 : ℕ) ^ 132 = 1024 * 2 ^ 122 := by norm_num
    rw [h132] at hL
    exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 2 ^ 122)).mp hL
  omega

theorem refute_claim_11 : ¬ claim_11 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  dsimp only [claim_11] at h
  set f2 : Polynomial (ZMod 4) :=
    Polynomial.X ^ 11 + 3 * Polynomial.X ^ 10 + 2 * Polynomial.X ^ 7 +
    Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 3
  have hmem : dcMk 1 23 1 f2 ∈ dcSpan1 1 23 1 (f2 + 2 * f2) := by
    have h1 : dcMk 1 23 1 f2 ∈ Submodule.span (ZMod 4)
        { c | ∃ i : Fin 12, c = ((Polynomial.X : Polynomial (ZMod 4)) ^ i.val) • dcMk 1 23 1 f2 } :=
      Submodule.subset_span ⟨0, by simp⟩
    rw [h] at h1
    exact h1
  rw [dcSpan1, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 := congrArg (fun x : dcRing 1 23 => eval1Hom x.1) ha
  have ha1 : a.eval 1 = 1 := by
    change (Polynomial.evalRingHom (1 : ZMod 4)) (a * 1) = (Polynomial.evalRingHom (1 : ZMod 4)) 1 at h1
    simpa using h1
  have h2 : cycMk 23 (a * (f2 + 2 * f2)) = cycMk 23 f2 := by
    have := congrArg Prod.snd ha; simpa [dcMk] using this
  rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
  rcases h2 with ⟨k, hk⟩
  let q2 : Polynomial (ZMod 4) :=
    Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 9 +
    3 * Polynomial.X ^ 8 + 3 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 1
  have hfac : f2 * q2 = Polynomial.X ^ 23 - 1 := by
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
    let R2 : Polynomial (ZMod 4) :=
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 1 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
      4 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 +
      4 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 10 + 5 * Polynomial.X ^ 11 + 5 * Polynomial.X ^ 12 +
      2 * Polynomial.X ^ 13 + 3 * Polynomial.X ^ 14 + 5 * Polynomial.X ^ 15 + 2 * Polynomial.X ^ 16 +
      1 * Polynomial.X ^ 17 + 3 * Polynomial.X ^ 18 + 2 * Polynomial.X ^ 19 + 1 * Polynomial.X ^ 20 +
      1 * Polynomial.X ^ 21 + 1 * Polynomial.X ^ 22
    dsimp only [f2, q2, R2]
    linear_combination R2 * h4
  have hf2_monic : f2.Monic := by
    have hadd : ∀ p q : Polynomial (ZMod 4), p.natDegree ≤ 11 → q.natDegree ≤ 11 → (p + q).natDegree ≤ 11 :=
      fun p q hp hq => le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)
    have hnd_le : f2.natDegree ≤ 11 := by
      dsimp only [f2]
      have hterm : ∀ (c : ZMod 4) (d : ℕ), d ≤ 11 → (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ 11 := by
        intro c d hd
        exact le_trans (Polynomial.natDegree_C_mul_le c _) (by rw [Polynomial.natDegree_X_pow]; exact hd)
      have h1 : (Polynomial.X ^ 11 : Polynomial (ZMod 4)).natDegree ≤ 11 := by rw [Polynomial.natDegree_X_pow]
      have h2 : (3 * Polynomial.X ^ 10 : Polynomial (ZMod 4)).natDegree ≤ 11 := hterm 3 10 (by omega)
      have h3 : (2 * Polynomial.X ^ 7 : Polynomial (ZMod 4)).natDegree ≤ 11 := hterm 2 7 (by omega)
      have h4 : (Polynomial.X ^ 6 : Polynomial (ZMod 4)).natDegree ≤ 11 := by rw [Polynomial.natDegree_X_pow]; omega
      have h5 : (Polynomial.X ^ 5 : Polynomial (ZMod 4)).natDegree ≤ 11 := by rw [Polynomial.natDegree_X_pow]; omega
      have h6 : (Polynomial.X ^ 4 : Polynomial (ZMod 4)).natDegree ≤ 11 := by rw [Polynomial.natDegree_X_pow]; omega
      have h7 : (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree ≤ 11 := by rw [Polynomial.natDegree_X_pow]; omega
      have h8 : (2 * Polynomial.X : Polynomial (ZMod 4)).natDegree ≤ 11 := by
        rw [show (2 * Polynomial.X : Polynomial (ZMod 4)) = Polynomial.C 2 * Polynomial.X ^ 1 by rw [pow_one]; rfl]
        exact hterm 2 1 (by omega)
      have h9 : (3 : Polynomial (ZMod 4)).natDegree ≤ 11 := by
        rw [show (3 : Polynomial (ZMod 4)) = Polynomial.C 3 by rfl, Polynomial.natDegree_C]; omega
      exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ h1 h2) h3) h4) h5) h6) h7) h8) h9
    have hcoeff : f2.coeff 11 = 1 := by
      dsimp only [f2]
      have h3c : (3 : Polynomial (ZMod 4)) = Polynomial.C 3 := rfl
      have h2c : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, h3c, h2c,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      decide
    have hnd_ge : 11 ≤ f2.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; decide)
    have hnd : f2.natDegree = 11 := by omega
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hnd, hcoeff]
  have hcancel : f2 * (3 * a - 1) = f2 * (q2 * k) := by
    linear_combination hk - k * hfac
  have hdiv : 3 * a - 1 = q2 * k := hf2_monic.isRegular.left hcancel
  have hev := congrArg (Polynomial.eval (1 : ZMod 4)) hdiv
  have hq2_1 : q2.eval 1 = 0 := by dsimp only [q2]; simp; decide
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
    ha1, hq2_1, zero_mul] at hev
  exact absurd hev (by decide)

theorem refute_claim_13 : ¬ claim_13 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  dsimp only [claim_13] at h
  set f2 : Polynomial (ZMod 4) :=
    1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 8 +
    Polynomial.X ^ 9 + Polynomial.X ^ 10
  have hmem : dcMk 1 15 1 f2 ∈ dcSpan1 1 15 1 (f2 + 2 * f2) := by
    have h1 : dcMk 1 15 1 f2 ∈ Submodule.span (ZMod 4)
        { c | ∃ i : Fin 5, c = ((Polynomial.X : Polynomial (ZMod 4)) ^ i.val) • dcMk 1 15 1 f2 } :=
      Submodule.subset_span ⟨0, by simp⟩
    rw [h] at h1
    exact h1
  rw [dcSpan1, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 := congrArg (fun x : dcRing 1 15 => eval1Hom x.1) ha
  have ha1 : a.eval 1 = 1 := by
    change (Polynomial.evalRingHom (1 : ZMod 4)) (a * 1) = (Polynomial.evalRingHom (1 : ZMod 4)) 1 at h1
    simpa using h1
  have h2 : cycMk 15 (a * (f2 + 2 * f2)) = cycMk 15 f2 := by
    have := congrArg Prod.snd ha; simpa [dcMk] using this
  rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
  rcases h2 with ⟨k, hk⟩
  let q4 : Polynomial (ZMod 4) :=
    Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
    Polynomial.X ^ 2 + 2 * Polynomial.X + 3
  have hfac : f2 * q4 = Polynomial.X ^ 15 - 1 := by
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
    let R4 : Polynomial (ZMod 4) :=
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 +
      5 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 7 + 5 * Polynomial.X ^ 8 +
      6 * Polynomial.X ^ 9 + 5 * Polynomial.X ^ 10 + 3 * Polynomial.X ^ 11 + 3 * Polynomial.X ^ 12 +
      2 * Polynomial.X ^ 13 + 1 * Polynomial.X ^ 14
    dsimp only [f2, q4, R4]
    linear_combination R4 * h4
  have hf2_monic : f2.Monic := by
    have hadd : ∀ p q : Polynomial (ZMod 4), p.natDegree ≤ 10 → q.natDegree ≤ 10 → (p + q).natDegree ≤ 10 :=
      fun p q hp hq => le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)
    have hnd_le : f2.natDegree ≤ 10 := by
      dsimp only [f2]
      have hterm : ∀ (c : ZMod 4) (d : ℕ), d ≤ 10 → (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ 10 := by
        intro c d hd
        exact le_trans (Polynomial.natDegree_C_mul_le c _) (by rw [Polynomial.natDegree_X_pow]; exact hd)
      have h1 : (1 : Polynomial (ZMod 4)).natDegree ≤ 10 := by rw [Polynomial.natDegree_one]; omega
      have h2 : (2 * Polynomial.X : Polynomial (ZMod 4)).natDegree ≤ 10 := by
        rw [show (2 * Polynomial.X : Polynomial (ZMod 4)) = Polynomial.C 2 * Polynomial.X ^ 1 by rw [pow_one]; rfl]
        exact hterm 2 1 (by omega)
      have h3 : (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree ≤ 10 := by rw [Polynomial.natDegree_X_pow]; omega
      have h4 : (2 * Polynomial.X ^ 3 : Polynomial (ZMod 4)).natDegree ≤ 10 := hterm 2 3 (by omega)
      have h5 : (3 * Polynomial.X ^ 5 : Polynomial (ZMod 4)).natDegree ≤ 10 := hterm 3 5 (by omega)
      have h6 : (3 * Polynomial.X ^ 6 : Polynomial (ZMod 4)).natDegree ≤ 10 := hterm 3 6 (by omega)
      have h7 : (3 * Polynomial.X ^ 8 : Polynomial (ZMod 4)).natDegree ≤ 10 := hterm 3 8 (by omega)
      have h8 : (Polynomial.X ^ 9 : Polynomial (ZMod 4)).natDegree ≤ 10 := by rw [Polynomial.natDegree_X_pow]; omega
      have h9 : (Polynomial.X ^ 10 : Polynomial (ZMod 4)).natDegree ≤ 10 := by rw [Polynomial.natDegree_X_pow]
      exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ h1 h2) h3) h4) h5) h6) h7) h8) h9
    have hcoeff : f2.coeff 10 = 1 := by
      dsimp only [f2]
      have h3c : (3 : Polynomial (ZMod 4)) = Polynomial.C 3 := rfl
      have h2c : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, h3c, h2c,
        Polynomial.coeff_C_mul, Polynomial.coeff_X]
      decide
    have hnd_ge : 10 ≤ f2.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; decide)
    have hnd : f2.natDegree = 10 := by omega
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hnd, hcoeff]
  have hcancel : f2 * (3 * a - 1) = f2 * (q4 * k) := by
    linear_combination hk - k * hfac
  have hdiv : 3 * a - 1 = q4 * k := hf2_monic.isRegular.left hcancel
  have hev := congrArg (Polynomial.eval (1 : ZMod 4)) hdiv
  have hq4_1 : q4.eval 1 = 0 := by dsimp only [q4]; simp; decide
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
    ha1, hq4_1, zero_mul] at hev
  exact absurd hev (by decide)

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  dsimp only [claim_25, isDualPolyCode] at h
  let u : (Fin 3 → ZMod 4) × (Fin 9 → ZMod 4) :=
    (![1, 1, 0], ![1, 0, 0, 1, 0, 0, 1, 0, 0])
  let v : (Fin 3 → ZMod 4) × (Fin 9 → ZMod 4) :=
    (![3, 0, 1], ![3, 1, 0, 0, 0, 0, 0, 0, 0])
  have hu : u ∈ polyToVecCode 3 9
      (dcSpan2 3 9 (Polynomial.X ^ 2 + Polynomial.X + 1) 0
        (Polynomial.X + 1) (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1)) := by
    change tauMap 3 9 u ∈ dcSpan2 3 9 (Polynomial.X ^ 2 + Polynomial.X + 1) 0
      (Polynomial.X + 1) (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1)
    have heq : tauMap 3 9 u = dcMk 3 9 (Polynomial.X + 1) (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1) := by
      ext
      · change cycMk 3 (vecToPoly u.1) = cycMk 3 (Polynomial.X + 1)
        congr 1; unfold vecToPoly u; simp [Fin.sum_univ_three]; ring
      · change cycMk 9 (vecToPoly u.2) = cycMk 9 (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1)
        congr 1; unfold vecToPoly u; simp [Fin.sum_univ_eight, Fin.sum_univ_succ]; ring
    rw [heq]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hv : v ∈ polyToVecCode 3 9 (dcSpan1 3 9 (Polynomial.X ^ 2 - 1) (Polynomial.X - 1)) := by
    change tauMap 3 9 v ∈ dcSpan1 3 9 (Polynomial.X ^ 2 - 1) (Polynomial.X - 1)
    have heq : tauMap 3 9 v = dcMk 3 9 (Polynomial.X ^ 2 - 1) (Polynomial.X - 1) := by
      ext
      · change cycMk 3 (vecToPoly v.1) = cycMk 3 (Polynomial.X ^ 2 - 1)
        congr 1; unfold vecToPoly v; simp [Fin.sum_univ_three]
        have h3 : (3 : ZMod 4) = -1 := by decide
        rw [show Polynomial.C (3 : ZMod 4) = -1 by rw [h3, map_neg, map_one]]; ring
      · change cycMk 9 (vecToPoly v.2) = cycMk 9 (Polynomial.X - 1)
        congr 1; unfold vecToPoly v; simp [Fin.sum_univ_succ]
        have h3 : (3 : ZMod 4) = -1 := by decide
        rw [show Polynomial.C (3 : ZMod 4) = -1 by rw [h3, map_neg, map_one]]; ring
    rw [heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [h] at hv
  have hdot : dcDot u v = 0 := hv u hu
  have hval : dcDot u v = 2 := by
    unfold dcDot u v
    simp [Fin.sum_univ_three, Fin.sum_univ_succ]
    decide
  rw [hval] at hdot
  exact absurd hdot (by decide)


theorem cycMk_vecToPoly_inj {n : ℕ} (hn : 0 < n) (u v : Fin n → ZMod 4)
    (h : cycMk n (vecToPoly u) = cycMk n (vecToPoly v)) : u = v := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  have hmon : (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hdeg_lt : (vecToPoly u - vecToPoly v).degree < (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)).degree := by
    rw [show (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)) = Polynomial.X ^ n - Polynomial.C 1 by rfl,
      Polynomial.degree_X_pow_sub_C hn (1 : ZMod 4)]
    have hlt1 : ∀ w : Fin n → ZMod 4, (vecToPoly w).degree < (n : WithBot ℕ) := by
      intro w
      unfold vecToPoly
      apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      intro i _
      apply lt_of_le_of_lt (degree_C_mul_le_z4 _ _)
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr i.isLt
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hlt1 u) (hlt1 v))
  have hq0 : q = 0 := by
    by_contra hqne
    have hmul_ne : (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)) * q ≠ 0 := by
      intro h0
      have := hmon.isRegular.left (by rw [h0, mul_zero] : (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)) * q = (Polynomial.X ^ n - 1) * 0)
      exact hqne this
    have hdeg_ge : (Polynomial.X ^ n - 1 : Polynomial (ZMod 4)).degree ≤
        ((Polynomial.X ^ n - 1 : Polynomial (ZMod 4)) * q).degree := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.degree_eq_natDegree hmul_ne,
        hmon.natDegree_mul' hqne]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
    rw [← hq] at hdeg_ge
    exact not_lt_of_ge hdeg_ge hdeg_lt
  rw [hq0, mul_zero] at hq
  have hpeq : vecToPoly u = vecToPoly v := sub_eq_zero.mp hq
  ext i
  have hc := congrArg (fun p : Polynomial (ZMod 4) => p.coeff i.val) hpeq
  have hcoeff : ∀ (w : Fin n → ZMod 4), (vecToPoly w).coeff i.val = w i := by
    intro w
    unfold vecToPoly
    change (Polynomial.lcoeff (ZMod 4) i.val) (∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ j.val) = w i
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · change (Polynomial.C (w i) * Polynomial.X ^ i.val).coeff i.val = w i
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      change (Polynomial.C (w j) * Polynomial.X ^ j.val).coeff i.val = 0
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  rw [hcoeff u, hcoeff v] at hc
  exact hc

theorem eval_X_sub_one_dvd {p : Polynomial (ZMod 4)} (h : (Polynomial.X - 1) ∣ p) : p.eval 1 = 0 := by
  rcases h with ⟨q, rfl⟩
  simp

theorem refute_claim_16 : ¬ claim_16 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hdual : isDualPolyCode 1 1
      (dcSpan2 1 1 (Polynomial.X - 1) 0 2 (Polynomial.X - 1))
      (dcSpan2 1 1 (Polynomial.X + 1) 0 0 1) := by
    unfold isDualPolyCode
    ext ⟨u, v⟩
    simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcDual,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    have hC_iff : ∀ c : (Fin 1 → ZMod 4) × (Fin 1 → ZMod 4),
        c ∈ polyToVecCode 1 1 (dcSpan2 1 1 (Polynomial.X - 1) 0 2 (Polynomial.X - 1)) ↔
        (c.1 0 = 0 ∨ c.1 0 = 2) ∧ c.2 0 = 0 := by
      intro c
      simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcSpan2,
        Submodule.mem_span_pair]
      constructor
      · rintro ⟨a, b, hab⟩
        have h1 := congrArg (fun x : dcRing 1 1 => eval1Hom x.1) hab
        have h2 := congrArg (fun x : dcRing 1 1 => eval1Hom x.2) hab
        have hev1 : eval1Hom (tauMap 1 1 c).1 = c.1 0 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly c.1) = c.1 0
          simp [vecToPoly]
        have hev2 : eval1Hom (tauMap 1 1 c).2 = c.2 0 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly c.2) = c.2 0
          simp [vecToPoly]
        have hL1 : eval1Hom ((a • dcMk 1 1 (Polynomial.X - 1) 0 + b • dcMk 1 1 2 (Polynomial.X - 1)).1) =
            b.eval 1 * 2 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (a * (Polynomial.X - 1) + b * 2) = _
          simp
        have hL2 : eval1Hom ((a • dcMk 1 1 (Polynomial.X - 1) 0 + b • dcMk 1 1 2 (Polynomial.X - 1)).2) = 0 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (a * 0 + b * (Polynomial.X - 1)) = 0
          simp
        rw [hev1, hL1] at h1
        rw [hev2, hL2] at h2
        refine ⟨?_, h2.symm⟩
        rw [← h1]
        generalize hz : b.eval 1 = z
        fin_cases z <;> decide
      · rintro ⟨h1, h2⟩
        have hgen : ∃ k : ZMod 4, k * 2 = c.1 0 := by
          rcases h1 with h0 | h2'
          · exact ⟨0, by simp [h0]⟩
          · exact ⟨1, by simp [h2']⟩
        rcases hgen with ⟨k, hk⟩
        refine ⟨0, Polynomial.C k, ?_⟩
        ext
        · change cycMk 1 (0 * (Polynomial.X - 1) + Polynomial.C k * 2) = cycMk 1 (vecToPoly c.1)
          congr 1
          have h2c : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
          simp [vecToPoly, ← hk, h2c]
        · change cycMk 1 (0 * 0 + Polynomial.C k * (Polynomial.X - 1)) = cycMk 1 (vecToPoly c.2)
          rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨Polynomial.C k, ?_⟩
          simp [vecToPoly, h2]; ring
    constructor
    · intro hmem c hc
      rw [dcSpan2, Submodule.mem_span_pair] at hmem
      obtain ⟨a, b, hab⟩ := hmem
      have h1 := congrArg (fun x : dcRing 1 1 => eval1Hom x.1) hab
      have hev1 : eval1Hom (tauMap 1 1 (u, v)).1 = u 0 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly u) = u 0; simp [vecToPoly]
      have hL1 : eval1Hom ((a • dcMk 1 1 (Polynomial.X + 1) 0 + b • dcMk 1 1 0 1).1) = a.eval 1 * 2 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (a * (Polynomial.X + 1) + b * 0) = _
        simp; ring
      rw [hev1, hL1] at h1
      have hc' := (hC_iff c).mp hc
      unfold dcDot
      simp only [Fin.sum_univ_one, hc'.2, zero_mul, add_zero, ← h1]
      rcases hc'.1 with h0 | h2'
      · simp [h0]
      · rw [h2']
        generalize hz : a.eval 1 = z
        fin_cases z <;> decide
    · intro horth
      have h2mem : (![2], ![0]) ∈ polyToVecCode 1 1
          (dcSpan2 1 1 (Polynomial.X - 1) 0 2 (Polynomial.X - 1)) :=
        (hC_iff (![2], ![0])).mpr ⟨Or.inr rfl, rfl⟩
      have hd := horth (![2], ![0]) h2mem
      unfold dcDot at hd
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, zero_mul, add_zero] at hd
      have hu_even : u 0 = 0 ∨ u 0 = 2 := by
        have hcases : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 ∨ u 0 = 3 := by
          generalize hz : u 0 = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hcases with h0 | h1 | h2 | h3
        · exact Or.inl h0
        · rw [h1] at hd; exact absurd hd (by decide)
        · exact Or.inr h2
        · rw [h3] at hd; exact absurd hd (by decide)
      have hk : ∃ k : ZMod 4, k * 2 = u 0 := by
        rcases hu_even with h0 | h2'
        · exact ⟨0, by simp [h0]⟩
        · exact ⟨1, by simp [h2']⟩
      rcases hk with ⟨k, hk⟩
      rw [dcSpan2, Submodule.mem_span_pair]
      refine ⟨Polynomial.C k, Polynomial.C (v 0), ?_⟩
      ext
      · change cycMk 1 (Polynomial.C k * (Polynomial.X + 1) + Polynomial.C (v 0) * 0) = cycMk 1 (vecToPoly u)
        rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨Polynomial.C k, ?_⟩
        simp only [vecToPoly, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, mul_zero, add_zero,
          pow_one, ← hk, map_mul]
        have h2c : (Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) = 2 := rfl
        rw [h2c]; ring
      · change cycMk 1 (Polynomial.C k * 0 + Polynomial.C (v 0) * 1) = cycMk 1 (vecToPoly v)
        congr 1; simp [vecToPoly]
  have hgcd : isPolyGcd (Polynomial.X - 1 : Polynomial (ZMod 4)) 2 1 := by
    refine ⟨one_dvd _, one_dvd _, ?_⟩
    intro e heX he2
    rcases he2 with ⟨q, hq⟩
    have hm := congrArg mod2Poly hq
    have hm2 : mod2Poly (2 : Polynomial (ZMod 4)) = 0 := by
      have : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      rw [this, mod2Poly, Polynomial.coe_mapRingHom, Polynomial.map_C]
      simp [show (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 2 = 0 by decide]
    rw [hm2, map_mul] at hm
    have he_ne0 : mod2Poly e ≠ 0 := by
      intro h0
      rcases heX with ⟨t, ht⟩
      have hmt := congrArg mod2Poly ht
      rw [map_mul, h0, zero_mul] at hmt
      have hX1 : mod2Poly (Polynomial.X - 1) ≠ 0 := by
        intro h1
        have hev := congrArg (Polynomial.eval (0 : ZMod 2)) h1
        simp [mod2Poly] at hev
      exact hX1 hmt
    have hq0 : mod2Poly q = 0 := by
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact absurd h1 he_ne0
      · exact h2
    have hq_even : ∃ q' : Polynomial (ZMod 4), q = 2 * q' := by
      refine ⟨∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (((q.coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i, ?_⟩
      ext n
      rw [show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 by rfl, Polynomial.coeff_C_mul]
      change q.coeff n = 2 * (Polynomial.lcoeff (ZMod 4) n)
        (∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C (((q.coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i)
      rw [map_sum]
      by_cases hn : n ≤ q.natDegree
      · rw [Finset.sum_eq_single n]
        · change q.coeff n = 2 * (Polynomial.C (((q.coeff n).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ n).coeff n
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
          have hcn : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (q.coeff n) = 0 := by
            have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff n) hq0
            simpa [mod2Poly, Polynomial.coeff_map] using this
          have hcases : q.coeff n = 0 ∨ q.coeff n = 1 ∨ q.coeff n = 2 ∨ q.coeff n = 3 := by
            generalize hz : q.coeff n = z
            fin_cases z
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          rcases hcases with h0 | h1 | h2 | h3
          · rw [h0]; decide
          · rw [h1] at hcn; exact absurd hcn (by decide)
          · rw [h2]; decide
          · rw [h3] at hcn; exact absurd hcn (by decide)
        · intro i _ hin
          change (Polynomial.C (((q.coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i).coeff n = 0
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hin.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i hi
          have : i ≠ n := by have := Finset.mem_range.mp hi; omega
          change (Polynomial.C (((q.coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i).coeff n = 0
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this.symm]
    rcases hq_even with ⟨q', rfl⟩
    have heq' : mod2Poly (e * q') = 1 := by
      ext n
      have hcn := congrArg (fun p : Polynomial (ZMod 4) => p.coeff n) hq
      have h2eq : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      rw [← mul_assoc, mul_comm e 2, mul_assoc, h2eq, Polynomial.coeff_C_mul] at hcn
      have h2c : (Polynomial.C (2 : ZMod 4)).coeff n = if n = 0 then 2 else 0 := Polynomial.coeff_C
      rw [h2c] at hcn
      simp only [mod2Poly, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_one]
      have hcases : (e * q').coeff n = 0 ∨ (e * q').coeff n = 1 ∨
          (e * q').coeff n = 2 ∨ (e * q').coeff n = 3 := by
        generalize hz : (e * q').coeff n = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      split_ifs at hcn ⊢ with hn0
      · rcases hcases with h0 | h1 | h2 | h3
        · rw [h0] at hcn; exact absurd hcn (by decide)
        · rw [h1]; decide
        · rw [h2] at hcn; exact absurd hcn (by decide)
        · rw [h3]; decide
      · rcases hcases with h0 | h1 | h2 | h3
        · rw [h0]; decide
        · rw [h1] at hcn; exact absurd hcn (by decide)
        · rw [h2]; decide
        · rw [h3] at hcn; exact absurd hcn (by decide)
    have hmul_eq : ∃ t : Polynomial (ZMod 4), e * q' = 1 + 2 * t := by
      refine ⟨∑ i ∈ Finset.range ((e * q' - 1).natDegree + 1),
        Polynomial.C ((((e * q' - 1).coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i, ?_⟩
      have hsub0 : mod2Poly (e * q' - 1) = 0 := by rw [map_sub, map_one, heq', sub_self]
      have hsub : e * q' - 1 = 2 * ∑ i ∈ Finset.range ((e * q' - 1).natDegree + 1),
          Polynomial.C ((((e * q' - 1).coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i := by
        ext n
        rw [show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 by rfl, Polynomial.coeff_C_mul]
        change (e * q' - 1).coeff n = 2 * (Polynomial.lcoeff (ZMod 4) n)
          (∑ i ∈ Finset.range ((e * q' - 1).natDegree + 1),
            Polynomial.C ((((e * q' - 1).coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i)
        rw [map_sum]
        by_cases hn : n ≤ (e * q' - 1).natDegree
        · rw [Finset.sum_eq_single n]
          · change (e * q' - 1).coeff n =
              2 * (Polynomial.C ((((e * q' - 1).coeff n).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ n).coeff n
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
            have hcn : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) ((e * q' - 1).coeff n) = 0 := by
              have h1 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff n) hsub0
              rw [mod2Poly, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h1
              exact h1
            have hcases : (e * q' - 1).coeff n = 0 ∨ (e * q' - 1).coeff n = 1 ∨
                (e * q' - 1).coeff n = 2 ∨ (e * q' - 1).coeff n = 3 := by
              generalize hz : (e * q' - 1).coeff n = z
              fin_cases z
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases hcases with h0 | h1 | h2 | h3
            · rw [h0]; decide
            · rw [h1] at hcn; exact absurd hcn (by decide)
            · rw [h2]; decide
            · rw [h3] at hcn; exact absurd hcn (by decide)
          · intro i _ hin
            change (Polynomial.C ((((e * q' - 1).coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i).coeff n = 0
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hin.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          rw [Finset.sum_eq_zero]
          · simp
          · intro i hi
            have : i ≠ n := by have := Finset.mem_range.mp hi; omega
            change (Polynomial.C ((((e * q' - 1).coeff i).val / 2 : ℕ) : ZMod 4) * Polynomial.X ^ i).coeff n = 0
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this.symm]
      linear_combination hsub
    rcases hmul_eq with ⟨t, ht⟩
    refine ⟨q' * (1 + 2 * t), ?_⟩
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
    calc (1 : Polynomial (ZMod 4)) = (1 + 2 * t) * (1 + 2 * t) := by
          linear_combination -(t ^ 2 + t) * h4
      _ = e * q' * (1 + 2 * t) := by rw [ht]
      _ = e * (q' * (1 + 2 * t)) := by ring
  have h1 := h 1 1 (by decide) (by decide)
    (Polynomial.X - 1) 2 (Polynomial.X - 1) (Polynomial.X + 1) 0 1 1
    (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_sub_C 1)
    (Polynomial.monic_X_add_C 1) Polynomial.monic_one
    hdual hgcd
  rcases h1 with ⟨lam, hlam⟩
  have hrec : polyRecip (Polynomial.X + 1 : Polynomial (ZMod 4)) = Polynomial.X + 1 := by
    unfold polyRecip
    have hd1 : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hd1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_X_one, Polynomial.coeff_X_zero, Polynomial.coeff_one_zero,
      Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero, zero_add, map_one, one_mul]
    ring
  rw [hrec, mul_one] at hlam
  have hev := congrArg (Polynomial.eval (1 : ZMod 4)) hlam
  simp at hev
  exact absurd hev (by decide)

theorem helper_dual_13 :
    isDualPolyCode 1 3
      (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1))
      (dcSpan2 1 3 (Polynomial.X + 1) 0 1 (Polynomial.X + 1)) := by
  unfold isDualPolyCode
  have hC_iff : ∀ c : (Fin 1 → ZMod 4) × (Fin 3 → ZMod 4),
      c ∈ polyToVecCode 1 3 (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1)) ↔
      ∃ a : ZMod 4, c = (![2 * a], ![a, a, a]) := by
    intro c
    simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcSpan2,
      Submodule.mem_span_pair]
    constructor
    · rintro ⟨p, q, hpq⟩
      have h1 := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hpq
      have hev1 : eval1Hom (tauMap 1 3 c).1 = c.1 0 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly c.1) = c.1 0; simp [vecToPoly]
      have hL1 : eval1Hom ((p • dcMk 1 3 (Polynomial.X - 1) 0 +
          q • dcMk 1 3 2 (Polynomial.X ^ 2 + Polynomial.X + 1)).1) = q.eval 1 * 2 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (p * (Polynomial.X - 1) + q * 2) = _
        simp
      rw [hev1, hL1] at h1
      have h2 : cycMk 3 (q * (Polynomial.X ^ 2 + Polynomial.X + 1)) = cycMk 3 (vecToPoly c.2) := by
        have := congrArg Prod.snd hpq
        simpa [dcMk, tauMap] using this
      have hq_const : cycMk 3 (q * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
          cycMk 3 (vecToPoly ![q.eval 1, q.eval 1, q.eval 1]) := by
        have hqdiv : (Polynomial.X - 1) ∣ (q - Polynomial.C (q.eval 1)) :=
          Polynomial.dvd_iff_isRoot.mpr (by simp)
        rcases hqdiv with ⟨t, ht⟩
        rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨t, ?_⟩
        have hvec : vecToPoly ![q.eval 1, q.eval 1, q.eval 1] =
            Polynomial.C (q.eval 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
          unfold vecToPoly; simp [Fin.sum_univ_three]; ring
        rw [hvec]
        linear_combination (Polynomial.X ^ 2 + Polynomial.X + 1) * ht
      rw [hq_const] at h2
      have hc2 := cycMk_vecToPoly_inj (by omega) ![q.eval 1, q.eval 1, q.eval 1] c.2 h2
      refine ⟨q.eval 1, ?_⟩
      ext i
      · fin_cases i; simp [← h1, mul_comm]
      · rw [← hc2]
    · rintro ⟨a, rfl⟩
      refine ⟨0, Polynomial.C a, ?_⟩
      ext
      · change cycMk 1 (0 * (Polynomial.X - 1) + Polynomial.C a * 2) = cycMk 1 (vecToPoly ![2 * a])
        congr 1
        have h2c : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
        simp [vecToPoly, h2c, mul_comm]
      · change cycMk 3 (0 * 0 + Polynomial.C a * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
          cycMk 3 (vecToPoly ![a, a, a])
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three]; ring
  ext ⟨u, v⟩
  simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcDual,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro hmem c hc
    obtain ⟨a, rfl⟩ := (hC_iff c).mp hc
    rw [dcSpan2, Submodule.mem_span_pair] at hmem
    obtain ⟨p, q, hpq⟩ := hmem
    have h1 := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hpq
    have hev1 : eval1Hom (tauMap 1 3 (u, v)).1 = u 0 := by
      change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly u) = u 0; simp [vecToPoly]
    have hL1 : eval1Hom ((p • dcMk 1 3 (Polynomial.X + 1) 0 + q • dcMk 1 3 1 (Polynomial.X + 1)).1) =
        p.eval 1 * 2 + q.eval 1 := by
      change (Polynomial.evalRingHom (1 : ZMod 4)) (p * (Polynomial.X + 1) + q * 1) = _
      simp; ring
    rw [hev1, hL1] at h1
    have h2 : cycMk 3 (q * (Polynomial.X + 1)) = cycMk 3 (vecToPoly v) := by
      have := congrArg Prod.snd hpq
      simpa [dcMk, tauMap] using this
    have hev3 : (vecToPoly v).eval 1 = q.eval 1 * 2 := by
      rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
      rcases h2 with ⟨t, ht⟩
      have := congrArg (Polynomial.eval (1 : ZMod 4)) ht
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow, one_pow, sub_self, zero_mul] at this
      have heq := sub_eq_zero.mp this
      rw [← heq]; ring
    have hsumv : v 0 + v 1 + v 2 = (vecToPoly v).eval 1 := by
      unfold vecToPoly; simp [Fin.sum_univ_three]
    unfold dcDot
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc 2 * a * u 0 + (a * v 0 + a * v 1 + a * v 2)
        = a * (2 * u 0 + (v 0 + v 1 + v 2)) := by ring
      _ = a * (2 * (p.eval 1 * 2 + q.eval 1) + q.eval 1 * 2) := by rw [← h1, hsumv, hev3]
      _ = a * (4 * p.eval 1 + 4 * q.eval 1) := by ring
      _ = 0 := by rw [h4]; ring
  · intro horth
    have hmem1 : (![2], ![1, 1, 1]) ∈ polyToVecCode 1 3
        (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1)) :=
      (hC_iff (![2], ![1, 1, 1])).mpr ⟨1, by simp⟩
    have hd := horth (![2], ![1, 1, 1]) hmem1
    unfold dcDot at hd
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul] at hd
    have hpar : ∃ q0 q1 q2 : ZMod 4,
        q0 + q2 = v 0 ∧ q0 + q1 = v 1 ∧ q1 + q2 = v 2 ∧
        ∃ p0 : ZMod 4, 2 * p0 + (q0 + q1 + q2) = u 0 := by
      have h4 : (4 : ZMod 4) = 0 := by decide
      have hsum_even : v 0 + v 1 + v 2 = 2 * u 0 := by
        linear_combination hd - u 0 * h4
      have hsol : ∃ q0 : ZMod 4, 2 * q0 = v 0 + v 1 - v 2 := by
        have h2v : v 0 + v 1 - v 2 = 2 * u 0 - 2 * v 2 := by linear_combination hsum_even
        exact ⟨u 0 - v 2, by linear_combination -h2v⟩
      rcases hsol with ⟨q0, hq0⟩
      let q1 := v 1 - q0
      let q2 := v 0 - q0
      have hq12 : q1 + q2 = v 2 := by
        dsimp only [q1, q2]; linear_combination -hq0
      have hu_diff : ∃ p0 : ZMod 4, 2 * p0 = u 0 - (q0 + q1 + q2) := by
        have h2diff : 2 * (u 0 - (q0 + q1 + q2)) = 0 := by
          have hsumq : 2 * (q0 + q1 + q2) = v 0 + v 1 + v 2 := by
            dsimp only [q1, q2]; linear_combination -hq0
          linear_combination -hsum_even - hsumq
        have hcases : u 0 - (q0 + q1 + q2) = 0 ∨ u 0 - (q0 + q1 + q2) = 1 ∨
            u 0 - (q0 + q1 + q2) = 2 ∨ u 0 - (q0 + q1 + q2) = 3 := by
          generalize hz : u 0 - (q0 + q1 + q2) = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hcases with h0 | h1 | h2 | h3
        · exact ⟨0, by rw [h0]; decide⟩
        · rw [h1] at h2diff; exact absurd h2diff (by decide)
        · exact ⟨1, by rw [h2]; decide⟩
        · rw [h3] at h2diff; exact absurd h2diff (by decide)
      rcases hu_diff with ⟨p0, hp0⟩
      exact ⟨q0, q1, q2, by dsimp [q2]; ring, by dsimp [q1]; ring, hq12, p0, by linear_combination hp0⟩
    rcases hpar with ⟨q0, q1, q2, hv0, hv1, hv2, p0, hu0⟩
    rw [dcSpan2, Submodule.mem_span_pair]
    refine ⟨Polynomial.C p0, Polynomial.C q0 + Polynomial.C q1 * Polynomial.X + Polynomial.C q2 * Polynomial.X ^ 2, ?_⟩
    ext
    · change cycMk 1 (Polynomial.C p0 * (Polynomial.X + 1) +
        (Polynomial.C q0 + Polynomial.C q1 * Polynomial.X + Polynomial.C q2 * Polynomial.X ^ 2) * 1) =
        cycMk 1 (vecToPoly u)
      rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C p0 + Polynomial.C q1 + Polynomial.C q2 * (Polynomial.X + 1), ?_⟩
      simp only [vecToPoly, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one, ← hu0, map_add, map_mul]
      have h2c : (Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) = 2 := rfl
      rw [h2c]; ring
    · change cycMk 3 (Polynomial.C p0 * 0 +
        (Polynomial.C q0 + Polynomial.C q1 * Polynomial.X + Polynomial.C q2 * Polynomial.X ^ 2) * (Polynomial.X + 1)) =
        cycMk 3 (vecToPoly v)
      rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C q2, ?_⟩
      unfold vecToPoly
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
        pow_one, ← hv0, ← hv1, ← hv2, map_add]
      ring

theorem helper_free_13 :
    Module.Free (ZMod 4)
      (polyToVecCode 1 3 (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1))) := by
  let C := polyToVecCode 1 3 (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1))
  have hmem1 : (![2], ![1, 1, 1]) ∈ C := by
    change tauMap 1 3 (![2], ![1, 1, 1]) ∈ dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1)
    have heq : tauMap 1 3 (![2], ![1, 1, 1]) = dcMk 1 3 2 (Polynomial.X ^ 2 + Polynomial.X + 1) := by
      ext
      · change cycMk 1 (vecToPoly ![2]) = cycMk 1 2; congr 1
        simp only [vecToPoly, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, Matrix.cons_val_zero]; rfl
      · change cycMk 3 (vecToPoly ![1, 1, 1]) = cycMk 3 (Polynomial.X ^ 2 + Polynomial.X + 1)
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three]; ring
    rw [heq]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let e : (ZMod 4) ≃ₗ[ZMod 4] C :=
    LinearEquiv.ofBijective
      { toFun := fun a => a • ⟨(![2], ![1, 1, 1]), hmem1⟩
        map_add' := fun a b => add_smul a b _
        map_smul' := fun r a => mul_smul r a _ }
      ⟨by
        intro a b hab
        have h2 := congrArg (fun x : C => x.1.2 0) hab
        simpa using h2,
       by
        rintro ⟨c, hc⟩
        have hmem_c : c ∈ C := hc
        simp only [C, polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcSpan2,
          Submodule.mem_span_pair] at hmem_c
        obtain ⟨p, q, hpq⟩ := hmem_c
        have h1 := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hpq
        have hev1 : eval1Hom (tauMap 1 3 c).1 = c.1 0 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly c.1) = c.1 0; simp [vecToPoly]
        have hL1 : eval1Hom ((p • dcMk 1 3 (Polynomial.X - 1) 0 +
            q • dcMk 1 3 2 (Polynomial.X ^ 2 + Polynomial.X + 1)).1) = q.eval 1 * 2 := by
          change (Polynomial.evalRingHom (1 : ZMod 4)) (p * (Polynomial.X - 1) + q * 2) = _; simp
        rw [hev1, hL1] at h1
        have h2 : cycMk 3 (q * (Polynomial.X ^ 2 + Polynomial.X + 1)) = cycMk 3 (vecToPoly c.2) := by
          have := congrArg Prod.snd hpq; simpa [dcMk, tauMap] using this
        have hq_const : cycMk 3 (q * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
            cycMk 3 (vecToPoly ![q.eval 1, q.eval 1, q.eval 1]) := by
          have hqdiv : (Polynomial.X - 1) ∣ (q - Polynomial.C (q.eval 1)) :=
            Polynomial.dvd_iff_isRoot.mpr (by simp)
          rcases hqdiv with ⟨t, ht⟩
          rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨t, ?_⟩
          have hvec : vecToPoly ![q.eval 1, q.eval 1, q.eval 1] =
              Polynomial.C (q.eval 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
            unfold vecToPoly; simp [Fin.sum_univ_three]; ring
          rw [hvec]; linear_combination (Polynomial.X ^ 2 + Polynomial.X + 1) * ht
        rw [hq_const] at h2
        have hc2 := cycMk_vecToPoly_inj (by omega) ![q.eval 1, q.eval 1, q.eval 1] c.2 h2
        refine ⟨q.eval 1, Subtype.ext ?_⟩
        ext i
        · fin_cases i; simp [← h1]
        · rw [← hc2]; fin_cases i <;> simp⟩
  exact Module.Free.of_equiv e

theorem refute_claim_19 : ¬ claim_19 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hker : ∀ p : Polynomial (ZMod 4),
      dcMk 1 3 p 0 ∈ dcSpan2 1 3 (Polynomial.X + 1) 0 1 (Polynomial.X + 1) →
      ∃ m : Polynomial (ZMod 4), cycMk 1 p = cycMk 1 (m * (Polynomial.X + 1)) := by
    intro p hp
    rw [dcSpan2, Submodule.mem_span_pair] at hp
    obtain ⟨a, b, hab⟩ := hp
    have h2 : cycMk 3 (b * (Polynomial.X + 1)) = 0 := by
      have := congrArg Prod.snd hab
      simpa [dcMk] using this
    rw [cycMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    rcases h2 with ⟨t, ht⟩
    have hev := congrArg (Polynomial.eval (1 : ZMod 4)) ht
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_pow, one_pow, sub_self, zero_mul] at hev
    have hb_even : b.eval 1 = 0 ∨ b.eval 1 = 2 := by
      have hcases : b.eval 1 = 0 ∨ b.eval 1 = 1 ∨ b.eval 1 = 2 ∨ b.eval 1 = 3 := by
        generalize hz : b.eval 1 = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hcases with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · rw [h1] at hev; exact absurd hev (by decide)
      · exact Or.inr h2
      · rw [h3] at hev; exact absurd hev (by decide)
    have h1 := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hab
    have hp1 : p.eval 1 = a.eval 1 * 2 + b.eval 1 := by
      change (Polynomial.evalRingHom (1 : ZMod 4)) (a * (Polynomial.X + 1) + b * 1) =
        (Polynomial.evalRingHom (1 : ZMod 4)) p at h1
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, mul_one] at h1
      linear_combination -h1
    have hp_even : ∃ k : ZMod 4, k * 2 = p.eval 1 := by
      rw [hp1]
      rcases hb_even with h0 | h2'
      · exact ⟨a.eval 1, by simp [h0]⟩
      · exact ⟨a.eval 1 + 1, by rw [h2']; ring⟩
    rcases hp_even with ⟨k, hk⟩
    refine ⟨Polynomial.C k, ?_⟩
    rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv : (Polynomial.X - 1) ∣ (p - Polynomial.C k * (Polynomial.X + 1)) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      linear_combination -hk
    rcases hdiv with ⟨w, hw⟩
    exact ⟨w, by linear_combination hw⟩
  have h1 := h 1 3 (by decide) (by decide)
    (Polynomial.X - 1) 2 (Polynomial.X ^ 2 + Polynomial.X + 1)
    (Polynomial.X + 1) 1 (Polynomial.X + 1)
    (Polynomial.monic_X_sub_C 1)
    (by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
        rw [Polynomial.degree_X_pow]
        apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        apply max_lt
        · rw [Polynomial.degree_X]; decide
        · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt)
    (Polynomial.monic_X_add_C 1) (Polynomial.monic_X_add_C 1)
    (⟨1, by ring⟩) (⟨Polynomial.X - 1, by ring⟩)
    (by
      have h2 : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      have hX1 : (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 := rfl
      rw [h2, Polynomial.degree_C (by decide : (2 : ZMod 4) ≠ 0), hX1, Polynomial.degree_X_sub_C]
      exact WithBot.coe_lt_coe.mpr (by omega))
    helper_dual_13 hker
  have hdeg1 := h1.1
  have hm_Fh1 : mod2Poly (Polynomial.X + 1) = Polynomial.X + 1 := by simp [mod2Poly]
  have hm_F1 : mod2Poly (Polynomial.X - 1) = Polynomial.X - 1 := by simp [mod2Poly]
  have hm_2 : mod2Poly (2 : Polynomial (ZMod 4)) = 0 := by
    rw [show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 by rfl, mod2Poly, Polynomial.coe_mapRingHom,
      Polynomial.map_C]
    simp [show (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 2 = 0 by decide]
  rw [hm_Fh1, hm_F1, hm_2, EuclideanDomain.gcd_zero_right] at hdeg1
  have hd_p : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 2)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C 1
  rw [hd_p, hd_m] at hdeg1
  omega

theorem refute_claim_21 : ¬ claim_21 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have h1 := h 1 3 (by decide) (by decide)
    (Polynomial.X - 1) 2 (Polynomial.X ^ 2 + Polynomial.X + 1)
    (Polynomial.monic_X_sub_C 1)
    (by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
        rw [Polynomial.degree_X_pow]
        apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        apply max_lt
        · rw [Polynomial.degree_X]; decide
        · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt)
    (⟨1, by ring⟩) (⟨Polynomial.X - 1, by ring⟩)
    (by
      have h2 : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      have hX1 : (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 := rfl
      rw [h2, Polynomial.degree_C (by decide : (2 : ZMod 4) ≠ 0), hX1, Polynomial.degree_X_sub_C]
      exact WithBot.coe_lt_coe.mpr (by omega))
    helper_free_13
  rcases h1 with ⟨eps, heps⟩
  have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 4)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C 1
  rw [hd_m] at heps
  set Cr : Set (Fin 1 → ZMod 4) :=
    Prod.fst '' ((polyToVecCode 1 3
      (dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1)) :
      Set ((Fin 1 → ZMod 4) × (Fin 3 → ZMod 4))))
  have hCr_eq : Cr = {![0], ![2]} := by
    ext u
    simp only [Cr, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u', v'⟩, hmem, rfl⟩
      simp only [SetLike.mem_coe, polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem,
        dcSpan2, Submodule.mem_span_pair] at hmem
      obtain ⟨p, q, hpq⟩ := hmem
      have h1' := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hpq
      have hev1 : eval1Hom (tauMap 1 3 (u', v')).1 = u' 0 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (vecToPoly u') = u' 0; simp [vecToPoly]
      have hL1 : eval1Hom ((p • dcMk 1 3 (Polynomial.X - 1) 0 +
          q • dcMk 1 3 2 (Polynomial.X ^ 2 + Polynomial.X + 1)).1) = q.eval 1 * 2 := by
        change (Polynomial.evalRingHom (1 : ZMod 4)) (p * (Polynomial.X - 1) + q * 2) = _; simp
      rw [hev1, hL1] at h1'
      have hu_even : u' 0 = 0 ∨ u' 0 = 2 := by
        rw [← h1']
        generalize hz : q.eval 1 = z
        fin_cases z <;> decide
      rcases hu_even with h0 | h2'
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h2'
    · rintro (rfl | rfl)
      · refine ⟨(![0], ![0, 0, 0]), ?_, rfl⟩
        have hz : ((![0], ![0, 0, 0]) : (Fin 1 → ZMod 4) × (Fin 3 → ZMod 4)) = 0 := by
          ext i <;> fin_cases i <;> rfl
        rw [hz]; exact Submodule.zero_mem _
      · refine ⟨(![2], ![1, 1, 1]), ?_, rfl⟩
        change tauMap 1 3 (![2], ![1, 1, 1]) ∈ dcSpan2 1 3 (Polynomial.X - 1) 0 2 (Polynomial.X ^ 2 + Polynomial.X + 1)
        have heq : tauMap 1 3 (![2], ![1, 1, 1]) = dcMk 1 3 2 (Polynomial.X ^ 2 + Polynomial.X + 1) := by
          ext
          · change cycMk 1 (vecToPoly ![2]) = cycMk 1 2; congr 1
            simp only [vecToPoly, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, Matrix.cons_val_zero]; rfl
          · change cycMk 3 (vecToPoly ![1, 1, 1]) = cycMk 3 (Polynomial.X ^ 2 + Polynomial.X + 1)
            congr 1; unfold vecToPoly; simp [Fin.sum_univ_three]; ring
        rw [heq]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hcard2 : Nat.card Cr = 2 := by
    rw [hCr_eq]
    have hne : (![0] : Fin 1 → ZMod 4) ≠ ![2] := by
      intro h0; have := congrFun h0 0; exact absurd this (by decide)
    rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
  rw [hcard2] at heps
  rcases eps with _ | eps
  · simp at heps
  · have hge : 4 ≤ 4 ^ (1 - 1 + (eps + 1)) := by
      have : 1 - 1 + (eps + 1) = eps + 1 := by omega
      rw [this, pow_succ]
      have : 1 ≤ 4 ^ eps := Nat.one_le_pow eps 4 (by omega)
      omega
    omega

theorem refute_claim_22 : ¬ claim_22 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hker : ∀ p : Polynomial (ZMod 4),
      dcMk 1 3 p 0 ∈ dcSpan2 1 3 (Polynomial.X + 1) 0 1 (Polynomial.X + 1) →
      ∃ m : Polynomial (ZMod 4), cycMk 1 p = cycMk 1 (m * (Polynomial.X + 1)) := by
    intro p hp
    rw [dcSpan2, Submodule.mem_span_pair] at hp
    obtain ⟨a, b, hab⟩ := hp
    have h2 : cycMk 3 (b * (Polynomial.X + 1)) = 0 := by
      have := congrArg Prod.snd hab; simpa [dcMk] using this
    rw [cycMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    rcases h2 with ⟨t, ht⟩
    have hev := congrArg (Polynomial.eval (1 : ZMod 4)) ht
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_pow, one_pow, sub_self, zero_mul] at hev
    have hb_even : b.eval 1 = 0 ∨ b.eval 1 = 2 := by
      have hcases : b.eval 1 = 0 ∨ b.eval 1 = 1 ∨ b.eval 1 = 2 ∨ b.eval 1 = 3 := by
        generalize hz : b.eval 1 = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hcases with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · rw [h1] at hev; exact absurd hev (by decide)
      · exact Or.inr h2
      · rw [h3] at hev; exact absurd hev (by decide)
    have h1 := congrArg (fun x : dcRing 1 3 => eval1Hom x.1) hab
    have hp1 : p.eval 1 = a.eval 1 * 2 + b.eval 1 := by
      change (Polynomial.evalRingHom (1 : ZMod 4)) (a * (Polynomial.X + 1) + b * 1) =
        (Polynomial.evalRingHom (1 : ZMod 4)) p at h1
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, mul_one] at h1
      linear_combination -h1
    have hp_even : ∃ k : ZMod 4, k * 2 = p.eval 1 := by
      rw [hp1]
      rcases hb_even with h0 | h2'
      · exact ⟨a.eval 1, by simp [h0]⟩
      · exact ⟨a.eval 1 + 1, by rw [h2']; ring⟩
    rcases hp_even with ⟨k, hk⟩
    refine ⟨Polynomial.C k, ?_⟩
    rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv : (Polynomial.X - 1) ∣ (p - Polynomial.C k * (Polynomial.X + 1)) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      linear_combination -hk
    rcases hdiv with ⟨w, hw⟩
    exact ⟨w, by linear_combination hw⟩
  have him : ∀ q : Polynomial (ZMod 4),
      (∃ p : Polynomial (ZMod 4), dcMk 1 3 p q ∈ dcSpan2 1 3 (Polynomial.X + 1) 0 1 (Polynomial.X + 1)) →
      ∃ m : Polynomial (ZMod 4), cycMk 3 q = cycMk 3 (m * (Polynomial.X + 1)) := by
    rintro q ⟨p, hp⟩
    rw [dcSpan2, Submodule.mem_span_pair] at hp
    obtain ⟨a, b, hab⟩ := hp
    refine ⟨b, ?_⟩
    have := congrArg Prod.snd hab
    simpa [dcMk] using this.symm
  have h1 := h 1 3 (by decide) (by decide)
    (Polynomial.X - 1) 2 (Polynomial.X ^ 2 + Polynomial.X + 1)
    (Polynomial.X + 1) 1 (Polynomial.X + 1)
    (Polynomial.monic_X_sub_C 1)
    (by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
        rw [Polynomial.degree_X_pow]
        apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        apply max_lt
        · rw [Polynomial.degree_X]; decide
        · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt)
    (Polynomial.monic_X_add_C 1) (Polynomial.monic_X_add_C 1)
    (⟨1, by ring⟩) (⟨Polynomial.X - 1, by ring⟩)
    (by
      have h2 : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
      have hX1 : (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 := rfl
      rw [h2, Polynomial.degree_C (by decide : (2 : ZMod 4) ≠ 0), hX1, Polynomial.degree_X_sub_C]
      exact WithBot.coe_lt_coe.mpr (by omega))
    helper_free_13 helper_dual_13 hker him
  rcases h1 with ⟨d, hd1, hd2⟩
  have hd_p : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hdeg_q : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 2 := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree := by
      rw [hd_p, Polynomial.natDegree_X_pow]; omega
    have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
    rw [hre, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [hd_p] at hd1 hd2
  rw [hd_m, hdeg_q] at hd2
  omega

theorem helper_dual_33 :
    isDualPolyCode 3 3
      (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1))
      (dcSpan2 3 3 (Polynomial.X ^ 3 - 1) 0 (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) 1) := by
  unfold isDualPolyCode
  have hC_iff : ∀ c : (Fin 3 → ZMod 4) × (Fin 3 → ZMod 4),
      c ∈ polyToVecCode 3 3
        (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)) ↔
      c.2 0 + c.2 1 + c.2 2 = 0 ∧ c.1 0 - c.2 0 = c.1 1 - c.2 1 ∧ c.1 1 - c.2 1 = c.1 2 - c.2 2 := by
    intro c
    simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcSpan2,
      Submodule.mem_span_pair]
    constructor
    · rintro ⟨p, q, hpq⟩
      have h2 : cycMk 3 (q * (Polynomial.X - 1)) = cycMk 3 (vecToPoly c.2) := by
        have := congrArg Prod.snd hpq; simpa [dcMk, tauMap] using this
      have h1 : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1) + q * (Polynomial.X - 1)) =
          cycMk 3 (vecToPoly c.1) := by
        have := congrArg Prod.fst hpq; simpa [dcMk, tauMap] using this
      have hsum2 : c.2 0 + c.2 1 + c.2 2 = 0 := by
        rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
        rcases h2 with ⟨t, ht⟩
        have hev := congrArg (Polynomial.eval (1 : ZMod 4)) ht
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_pow, one_pow, sub_self, mul_zero, zero_mul] at hev
        have hvec : (vecToPoly c.2).eval 1 = c.2 0 + c.2 1 + c.2 2 := by
          unfold vecToPoly; simp [Fin.sum_univ_three]
        rw [hvec] at hev
        linear_combination -hev
      have hdiff : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
          cycMk 3 (vecToPoly (fun i => c.1 i - c.2 i)) := by
        have hsub : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
            cycMk 3 (vecToPoly c.1) - cycMk 3 (vecToPoly c.2) := by
          rw [← h1, ← h2, cycMk_sub]
          congr 1; ring
        rw [hsub, cycMk_sub]
        congr 1
        unfold vecToPoly
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; simp [sub_mul]
      have hp_const : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
          cycMk 3 (vecToPoly ![p.eval 1, p.eval 1, p.eval 1]) := by
        have hpdiv : (Polynomial.X - 1) ∣ (p - Polynomial.C (p.eval 1)) := by
          rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
            Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
        rcases hpdiv with ⟨t, ht⟩
        rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨t, ?_⟩
        have hvec : vecToPoly ![p.eval 1, p.eval 1, p.eval 1] =
            Polynomial.C (p.eval 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
          unfold vecToPoly; simp [Fin.sum_univ_three]; ring
        rw [hvec]; linear_combination (Polynomial.X ^ 2 + Polynomial.X + 1) * ht
      rw [hp_const] at hdiff
      have hvec_eq := cycMk_vecToPoly_inj (by omega) ![p.eval 1, p.eval 1, p.eval 1]
        (fun i => c.1 i - c.2 i) hdiff
      have e0 := congrFun hvec_eq 0
      have e1 := congrFun hvec_eq 1
      have e2 := congrFun hvec_eq 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
      exact ⟨hsum2, by rw [← e0, ← e1], by rw [← e1, ← e2]⟩
    · rintro ⟨hsum2, hd01, hd12⟩
      let a := c.1 0 - c.2 0
      let q0 := -c.2 0
      let q1 := c.2 2
      refine ⟨Polynomial.C a, Polynomial.C q0 + Polynomial.C q1 * Polynomial.X, ?_⟩
      ext
      · change cycMk 3 (Polynomial.C a * (Polynomial.X ^ 2 + Polynomial.X + 1) +
            (Polynomial.C q0 + Polynomial.C q1 * Polynomial.X) * (Polynomial.X - 1)) =
          cycMk 3 (vecToPoly c.1)
        congr 1
        unfold vecToPoly
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
        have hc1_0 : c.1 0 = a + c.2 0 := by dsimp [a]; ring
        have hc1_1 : c.1 1 = a + c.2 1 := by dsimp [a]; linear_combination -hd01
        have hc1_2 : c.1 2 = a + c.2 2 := by dsimp [a]; linear_combination -hd01 - hd12
        have hc2_1 : c.2 1 = -(c.2 0) - c.2 2 := by linear_combination hsum2
        rw [hc1_0, hc1_1, hc1_2, hc2_1]
        dsimp only [q0, q1]
        simp only [map_add, map_neg, map_sub]
        ring
      · change cycMk 3 (Polynomial.C a * 0 +
            (Polynomial.C q0 + Polynomial.C q1 * Polynomial.X) * (Polynomial.X - 1)) =
          cycMk 3 (vecToPoly c.2)
        congr 1
        unfold vecToPoly
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
        have hc2_1 : c.2 1 = -(c.2 0) - c.2 2 := by linear_combination hsum2
        rw [hc2_1]
        dsimp only [q0, q1]
        simp only [map_neg, map_sub]
        ring
  ext ⟨u, v⟩
  simp only [polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcDual,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro hmem c hc
    obtain ⟨hsum2, hd01, hd12⟩ := (hC_iff c).mp hc
    rw [dcSpan2, Submodule.mem_span_pair] at hmem
    obtain ⟨p, q, hpq⟩ := hmem
    have h2 : cycMk 3 q = cycMk 3 (vecToPoly v) := by
      have := congrArg Prod.snd hpq; simpa [dcMk, tauMap] using this
    have h1 : cycMk 3 (q * (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2)) = cycMk 3 (vecToPoly u) := by
      have hp0 : cycMk 3 (p * (Polynomial.X ^ 3 - 1)) = 0 := by
        rw [cycMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨p, by ring⟩
      have := congrArg Prod.fst hpq
      simp only [dcMk, tauMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst] at this
      change cycMk 3 (p * (Polynomial.X ^ 3 - 1)) +
        cycMk 3 (q * (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2)) = cycMk 3 (vecToPoly u) at this
      rw [hp0, zero_add] at this
      exact this
    have h1' : cycMk 3 (vecToPoly v * (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2)) =
        cycMk 3 (vecToPoly u) := by
      have hmul := congrArg (fun x : cycRing 3 => x * cycMk 3 (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2)) h2
      rw [← h1]
      exact hmul.symm
    have hu_eq : u = ![2 * v 0 + 3 * v 1 + 3 * v 2, 3 * v 0 + 2 * v 1 + 3 * v 2, 3 * v 0 + 3 * v 1 + 2 * v 2] := by
      apply cycMk_vecToPoly_inj (by omega)
      rw [← h1', cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C (3 * v 1 + 3 * v 2) + Polynomial.C (3 * v 2) * Polynomial.X, ?_⟩
      unfold vecToPoly
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
        pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_add, map_mul]
      have h2c : (Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) = 2 := rfl
      have h3c : (Polynomial.C (3 : ZMod 4) : Polynomial (ZMod 4)) = 3 := rfl
      rw [h2c, h3c]; ring
    rw [hu_eq]
    unfold dcDot
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hc1_1 : c.1 1 = c.1 0 - c.2 0 + c.2 1 := by linear_combination -hd01
    have hc1_2 : c.1 2 = c.1 0 - c.2 0 + c.2 2 := by linear_combination -hd01 - hd12
    rw [hc1_1, hc1_2]
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination (2 * v 0 + 2 * v 1 + 2 * v 2) * h4 * c.1 0 +
      (-2 * v 0 - 2 * v 1 - 2 * v 2) * h4 * c.2 0 +
      (3 * v 0 + 3 * v 1 + 3 * v 2) * hsum2
  · intro horth
    have hmem0 : (![1, 1, 1], ![0, 0, 0]) ∈ polyToVecCode 3 3
        (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)) :=
      (hC_iff _).mpr ⟨by decide, by decide, by decide⟩
    have hmem1 : (![3, 1, 0], ![3, 1, 0]) ∈ polyToVecCode 3 3
        (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)) :=
      (hC_iff _).mpr ⟨by decide, by decide, by decide⟩
    have hmem2 : (![0, 3, 1], ![0, 3, 1]) ∈ polyToVecCode 3 3
        (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)) :=
      (hC_iff _).mpr ⟨by decide, by decide, by decide⟩
    have hd0 := horth _ hmem0
    have hd1 := horth _ hmem1
    have hd2 := horth _ hmem2
    unfold dcDot at hd0 hd1 hd2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero, zero_add] at hd0 hd1 hd2
    have h3 : (3 : ZMod 4) = -1 := by decide
    have h4 : (4 : ZMod 4) = 0 := by decide
    have e1 : u 1 - u 0 + v 1 - v 0 = 0 := by rw [h3] at hd1; linear_combination hd1
    have e2 : u 2 - u 1 + v 2 - v 1 = 0 := by rw [h3] at hd2; linear_combination hd2
    have hu0 : u 0 = 2 * v 0 + 3 * v 1 + 3 * v 2 := by
      have e3 : 3 * u 0 = v 1 + v 2 - 2 * v 0 := by linear_combination hd0 - 2 * e1 - e2
      linear_combination 3 * e3 - (2 * u 0 + 2 * v 0) * h4
    have hu1 : u 1 = 3 * v 0 + 2 * v 1 + 3 * v 2 := by
      linear_combination hu0 + e1
    have hu2 : u 2 = 3 * v 0 + 3 * v 1 + 2 * v 2 := by
      linear_combination hu1 + e2
    rw [dcSpan2, Submodule.mem_span_pair]
    refine ⟨0, vecToPoly v, ?_⟩
    ext
    · change cycMk 3 (0 * (Polynomial.X ^ 3 - 1) +
        vecToPoly v * (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2)) = cycMk 3 (vecToPoly u)
      rw [zero_mul, zero_add, cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C (3 * v 1 + 3 * v 2) + Polynomial.C (3 * v 2) * Polynomial.X, ?_⟩
      unfold vecToPoly
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
        pow_one, hu0, hu1, hu2, map_add, map_mul]
      have h2c : (Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) = 2 := rfl
      have h3c : (Polynomial.C (3 : ZMod 4) : Polynomial (ZMod 4)) = 3 := rfl
      rw [h2c, h3c]; ring
    · change cycMk 3 (0 * 0 + vecToPoly v * 1) = cycMk 3 (vecToPoly v)
      simp

theorem helper_free_33 :
    Module.Free (ZMod 4)
      (polyToVecCode 3 3
        (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1))) := by
  let C := polyToVecCode 3 3
    (dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1))
  have hmem_g0 : (![1, 1, 1], ![0, 0, 0]) ∈ C := by
    change tauMap 3 3 (![1, 1, 1], ![0, 0, 0]) ∈
      dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)
    have heq : tauMap 3 3 (![1, 1, 1], ![0, 0, 0]) = dcMk 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 := by
      ext
      · change cycMk 3 (vecToPoly ![1, 1, 1]) = cycMk 3 (Polynomial.X ^ 2 + Polynomial.X + 1)
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three]; ring
      · change cycMk 3 (vecToPoly ![0, 0, 0]) = cycMk 3 0
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three]
    rw [heq]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hmem_g1 : (![3, 1, 0], ![3, 1, 0]) ∈ C := by
    change tauMap 3 3 (![3, 1, 0], ![3, 1, 0]) ∈
      dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)
    have heq : tauMap 3 3 (![3, 1, 0], ![3, 1, 0]) = dcMk 3 3 (Polynomial.X - 1) (Polynomial.X - 1) := by
      have h3 : (Polynomial.C (3 : ZMod 4) : Polynomial (ZMod 4)) = -1 := by
        rw [show (3 : ZMod 4) = -1 by decide, map_neg, map_one]
      ext <;>
      · change cycMk 3 (vecToPoly ![3, 1, 0]) = cycMk 3 (Polynomial.X - 1)
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three, h3]; ring
    rw [heq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem_g2 : (![0, 3, 1], ![0, 3, 1]) ∈ C := by
    change tauMap 3 3 (![0, 3, 1], ![0, 3, 1]) ∈
      dcSpan2 3 3 (Polynomial.X ^ 2 + Polynomial.X + 1) 0 (Polynomial.X - 1) (Polynomial.X - 1)
    have heq : tauMap 3 3 (![0, 3, 1], ![0, 3, 1]) =
        (Polynomial.X : Polynomial (ZMod 4)) • dcMk 3 3 (Polynomial.X - 1) (Polynomial.X - 1) := by
      have h3 : (Polynomial.C (3 : ZMod 4) : Polynomial (ZMod 4)) = -1 := by
        rw [show (3 : ZMod 4) = -1 by decide, map_neg, map_one]
      ext <;>
      · change cycMk 3 (vecToPoly ![0, 3, 1]) = cycMk 3 (Polynomial.X * (Polynomial.X - 1))
        congr 1; unfold vecToPoly; simp [Fin.sum_univ_three, h3]; ring
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let g0 : C := ⟨(![1, 1, 1], ![0, 0, 0]), hmem_g0⟩
  let g1 : C := ⟨(![3, 1, 0], ![3, 1, 0]), hmem_g1⟩
  let g2 : C := ⟨(![0, 3, 1], ![0, 3, 1]), hmem_g2⟩
  let e : (Fin 3 → ZMod 4) ≃ₗ[ZMod 4] C :=
    LinearEquiv.ofBijective
      { toFun := fun x => x 0 • g0 + x 1 • g1 + x 2 • g2
        map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
      ⟨by
        intro x y hxy
        have c0 := congrArg (fun z : C => z.1.1 0 - z.1.2 0) hxy
        have c1 := congrArg (fun z : C => z.1.2 0) hxy
        have c2 := congrArg (fun z : C => z.1.2 2) hxy
        simp only [LinearMap.coe_mk, AddHom.coe_mk, g0, g1, g2, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero,
          add_zero, zero_add] at c0 c1 c2
        have hx0 : x 0 = y 0 := by linear_combination c0
        have hx2 : x 2 = y 2 := c2
        have hx1 : x 1 = y 1 := by
          have h33 : (3 : ZMod 4) * 3 = 1 := by decide
          calc x 1 = 3 * (x 1 * 3) := by rw [mul_comm (x 1) 3, ← mul_assoc, h33, one_mul]
            _ = 3 * (y 1 * 3) := by rw [c1]
            _ = y 1 := by rw [mul_comm (y 1) 3, ← mul_assoc, h33, one_mul]
        ext i; fin_cases i <;> assumption,
       by
        rintro ⟨c, hc⟩
        have hmem_c : c ∈ C := hc
        simp only [C, polyToVecCode, Submodule.mem_comap, Submodule.restrictScalars_mem, dcSpan2,
          Submodule.mem_span_pair] at hmem_c
        obtain ⟨p, q, hpq⟩ := hmem_c
        have h2 : cycMk 3 (q * (Polynomial.X - 1)) = cycMk 3 (vecToPoly c.2) := by
          have := congrArg Prod.snd hpq; simpa [dcMk, tauMap] using this
        have h1 : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1) + q * (Polynomial.X - 1)) =
            cycMk 3 (vecToPoly c.1) := by
          have := congrArg Prod.fst hpq; simpa [dcMk, tauMap] using this
        have hsum2 : c.2 0 + c.2 1 + c.2 2 = 0 := by
          rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
          rcases h2 with ⟨t, ht⟩
          have hev := congrArg (Polynomial.eval (1 : ZMod 4)) ht
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
            Polynomial.eval_pow, one_pow, sub_self, mul_zero, zero_mul] at hev
          have hvec : (vecToPoly c.2).eval 1 = c.2 0 + c.2 1 + c.2 2 := by
            unfold vecToPoly; simp [Fin.sum_univ_three]
          rw [hvec] at hev; linear_combination -hev
        have hdiff : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
            cycMk 3 (vecToPoly (fun i => c.1 i - c.2 i)) := by
          have hsub : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
              cycMk 3 (vecToPoly c.1) - cycMk 3 (vecToPoly c.2) := by
            rw [← h1, ← h2, cycMk_sub]; congr 1; ring
          rw [hsub, cycMk_sub]; congr 1; unfold vecToPoly; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; simp [sub_mul]
        have hp_const : cycMk 3 (p * (Polynomial.X ^ 2 + Polynomial.X + 1)) =
            cycMk 3 (vecToPoly ![p.eval 1, p.eval 1, p.eval 1]) := by
          have hpdiv : (Polynomial.X - 1) ∣ (p - Polynomial.C (p.eval 1)) := by
            rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
              Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
          rcases hpdiv with ⟨t, ht⟩
          rw [cycMk, cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨t, ?_⟩
          have hvec : vecToPoly ![p.eval 1, p.eval 1, p.eval 1] =
              Polynomial.C (p.eval 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
            unfold vecToPoly; simp [Fin.sum_univ_three]; ring
          rw [hvec]; linear_combination (Polynomial.X ^ 2 + Polynomial.X + 1) * ht
        rw [hp_const] at hdiff
        have hvec_eq := cycMk_vecToPoly_inj (by omega) ![p.eval 1, p.eval 1, p.eval 1]
          (fun i => c.1 i - c.2 i) hdiff
        have e0 := congrFun hvec_eq 0
        have e1 := congrFun hvec_eq 1
        have e2 := congrFun hvec_eq 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
        refine ⟨![c.1 0 - c.2 0, -(c.2 0), c.2 2], Subtype.ext ?_⟩
        have h3 : (3 : ZMod 4) = -1 := by decide
        ext i
        · fin_cases i
          · simp [g0, g1, g2, h3]
          · simp [g0, g1, g2, h3]; linear_combination e1 - e0 - hsum2
          · simp [g0, g1, g2, h3]; linear_combination e2 - e0
        · fin_cases i
          · simp [g0, g1, g2, h3]
          · simp [g0, g1, g2, h3]; linear_combination -hsum2
          · simp [g0, g1, g2, h3]⟩
  exact Module.Free.of_equiv e

theorem refute_claim_17 : ¬ claim_17 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hm_q : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).Monic := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
      rw [Polynomial.degree_X_pow]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      apply max_lt
      · rw [Polynomial.degree_X]; decide
      · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
    have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
    rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg_lt : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree <
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).degree := by
    have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree = (1 : ℕ) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.degree_X_sub_C]
      rfl
    have hd_p : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hd_m, Polynomial.degree_eq_natDegree hm_q.ne_zero]
    have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 2 := by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree := by
        rw [hd_p, Polynomial.natDegree_X_pow]; omega
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [hnd]; exact WithBot.coe_lt_coe.mpr (by omega)
  have h1 := h 3 3 (by decide) (by decide)
    (Polynomial.X ^ 2 + Polynomial.X + 1) (Polynomial.X - 1) (Polynomial.X - 1)
    (Polynomial.X ^ 3 - 1) (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) 1 (Polynomial.X - 1)
    hm_q (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_pow_sub_C 1 (by omega)) Polynomial.monic_one
    (⟨Polynomial.X - 1, by ring⟩) (⟨Polynomial.X ^ 2 + Polynomial.X + 1, by ring⟩)
    hdeg_lt helper_dual_33 ⟨dvd_refl _, dvd_refl _, fun _ he _ => he⟩
  rcases h1 with ⟨mu, hmu⟩
  have hrec1 : polyRecip (1 : Polynomial (ZMod 4)) = 1 := by
    unfold polyRecip; simp
  rw [hrec1, one_mul] at hmu
  have hm := congrArg mod2Poly hmu
  simp only [map_mul, map_sub, map_add, map_pow, map_one, mod2Poly, Polynomial.coe_mapRingHom,
    Polynomial.map_X] at hm
  have hfac : (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X - 1) =
      (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) := by ring
  rw [hfac] at hm
  have hne0 : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
  have hmul : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) * 1 =
      (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) *
        (Polynomial.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) mu * (Polynomial.X - 1)) := by
    linear_combination hm
  have h1eq := mul_left_cancel₀ hne0 hmul
  have hev := congrArg (Polynomial.eval (1 : ZMod 2)) h1eq
  simp at hev

theorem refute_claim_20 : ¬ claim_20 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hm_q : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).Monic := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
      rw [Polynomial.degree_X_pow]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      apply max_lt
      · rw [Polynomial.degree_X]; decide
      · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
    have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
    rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg_lt : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree <
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).degree := by
    have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree = (1 : ℕ) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.degree_X_sub_C]
      rfl
    have hd_p : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hd_m, Polynomial.degree_eq_natDegree hm_q.ne_zero]
    have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 2 := by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree := by
        rw [hd_p, Polynomial.natDegree_X_pow]; omega
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [hnd]; exact WithBot.coe_lt_coe.mpr (by omega)
  have h1 := (h 3 3 (by decide) (by decide)
    (Polynomial.X ^ 2 + Polynomial.X + 1) (Polynomial.X - 1) (Polynomial.X - 1)
    (Polynomial.X ^ 3 - 1) (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) 1
    hm_q (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_pow_sub_C 1 (by omega)) Polynomial.monic_one
    (⟨Polynomial.X - 1, by ring⟩) (⟨Polynomial.X ^ 2 + Polynomial.X + 1, by ring⟩)
    hdeg_lt helper_dual_33).2
  have hrec1 : polyRecip (1 : Polynomial (ZMod 4)) = 1 := by unfold polyRecip; simp
  rw [hrec1, map_one, one_mul, EuclideanDomain.gcd_self] at h1
  simp only [mod2Poly, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h1
  have hfac : (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X - 1) =
      (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) := by ring
  rw [hfac] at h1
  have hne0 : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
  have h1eq := mul_left_cancel₀ hne0 (by linear_combination h1 :
    (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) * 1 = (Polynomial.X ^ 3 - 1) * (Polynomial.X - 1))
  have hev := congrArg (Polynomial.eval (1 : ZMod 2)) h1eq
  simp at hev

theorem refute_claim_23 : ¬ claim_23 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have hm_q : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).Monic := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
      rw [Polynomial.degree_X_pow]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      apply max_lt
      · rw [Polynomial.degree_X]; decide
      · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
    have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
    rw [hre]; exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg_lt : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree <
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).degree := by
    have hd_m : (Polynomial.X - 1 : Polynomial (ZMod 4)).degree = (1 : ℕ) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.degree_X_sub_C]
      rfl
    have hd_p : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hd_m, Polynomial.degree_eq_natDegree hm_q.ne_zero]
    have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree = 2 := by
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod 4)).natDegree < (Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree := by
        rw [hd_p, Polynomial.natDegree_X_pow]; omega
      have hre : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hre, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [hnd]; exact WithBot.coe_lt_coe.mpr (by omega)
  have hgcd1 : isPolyGcd (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) (Polynomial.X - 1) 1 := by
    refine ⟨one_dvd _, one_dvd _, ?_⟩
    intro e he1 he2
    rcases he1 with ⟨a, ha⟩
    rcases he2 with ⟨b, hb⟩
    refine ⟨3 * (a - (Polynomial.X + 2) * b), ?_⟩
    have hbez : 3 * ((Polynomial.X ^ 2 + Polynomial.X + 1) - (Polynomial.X + 2) * (Polynomial.X - 1)) =
        (1 : Polynomial (ZMod 4)) := by
      have h9 : (9 : Polynomial (ZMod 4)) = 1 := by
        rw [show (9 : Polynomial (ZMod 4)) = Polynomial.C 9 by rfl, show (9 : ZMod 4) = 1 by decide, map_one]
      linear_combination h9
    linear_combination 3 * ha - 3 * (Polynomial.X + 2) * hb - hbez
  have h1 := (h 3 3 (by decide) (by decide)
    (Polynomial.X ^ 2 + Polynomial.X + 1) (Polynomial.X - 1) (Polynomial.X - 1)
    (Polynomial.X ^ 3 - 1) (2 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) 1 1 (Polynomial.X - 1)
    hm_q (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_pow_sub_C 1 (by omega)) Polynomial.monic_one
    (⟨Polynomial.X - 1, by ring⟩) (⟨Polynomial.X ^ 2 + Polynomial.X + 1, by ring⟩)
    hdeg_lt helper_free_33 helper_dual_33 hgcd1 ⟨dvd_refl _, dvd_refl _, fun _ he _ => he⟩).2
  have hrec1 : polyRecip (1 : Polynomial (ZMod 4)) = 1 := by unfold polyRecip; simp
  rw [hrec1, one_mul] at h1
  have hm := congrArg mod2Poly h1
  simp only [mod2Poly, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at hm
  have hfac : (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X - 1) =
      (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) := by ring
  rw [hfac] at hm
  have hne0 : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
  have h1eq := mul_left_cancel₀ hne0 (by linear_combination hm :
    (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2)) * 1 = (Polynomial.X ^ 3 - 1) * (Polynomial.X - 1))
  have hev := congrArg (Polynomial.eval (1 : ZMod 2)) h1eq
  simp at hev

theorem refute_claim_24 : ¬ claim_24 := fun h => refute_claim_20 h.1

end Audit.A2504
