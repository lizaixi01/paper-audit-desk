import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10089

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

noncomputable def dcMk (r s : ℕ) (p : Polynomial (ZMod 4)) (q : Polynomial (ZMod 4)) : dcRing r s :=
  (cycMk r p, cycMk s q)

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

noncomputable def mod2Poly : Polynomial (ZMod 4) →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

def isPolyGcd {R : Type} [CommRing R] (a b d : Polynomial R) : Prop :=
  d.Monic ∧ d ∣ a ∧ d ∣ b ∧ ∀ e : Polynomial R, e ∣ a → e ∣ b → e ∣ d

def vecOrth {n : ℕ} (S : Set (Fin n → ZMod 4)) : Set (Fin n → ZMod 4) :=
  { v | ∀ u ∈ S, ∑ i : Fin n, u i * v i = 0 }

-- [REPAIR] implicit_domain_guard: include standing Odd r, Odd s from Section 2, F1.Monic, F2.Monic from Section 4 L627, and normalize gcd d2 to be Monic via isPolyGcd (removed extra unprinted Fh1.Monic, Fh2.Monic, divisibility, and deg l < deg F1; keeps printed gcd(F2, l) literally, though proof L737-L741 uses gcd(F1, l))
def claim_1 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      isPolyGcd F2 l d2 →
      ∃ mu : Polynomial (ZMod 4), polyRecip Fh2 * F1 * F2 = mu * (Polynomial.X ^ s - 1) * d2

-- [REPAIR] implicit_domain_guard: include standing Odd r, Odd s from Section 2 and F1.Monic, F2.Monic from Section 4 L627 (removed extra unprinted lh.natDegree < r; generalizes away Section 4 L627 decomposition F_i = f_i + 2 g_i)
def claim_2 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      ∃ nu : Polynomial (ZMod 4), polyRecip lh * F1 = nu * (Polynomial.X ^ r - 1)

-- [REPAIR] implicit_domain_guard: include standing Odd r, Odd s from Section 2, F1.Monic, F2.Monic from Section 4 L627, free-code criterion F1 | X^r-1, F2 | X^s-1 from L857, Monic normalization on isPolyGcd d1 and canonical dual generator bounds Fh1.Monic, Fh2.Monic, Fh1 | X^r-1, Fh2 | X^s-1, and use Z for the second degree identity to avoid Nat subtraction truncation
def claim_3 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d1 : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic → Fh1.Monic → Fh2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      Fh1 ∣ (Polynomial.X ^ r - 1) → Fh2 ∣ (Polynomial.X ^ s - 1) →
      isPolyGcd F1 l d1 →
      Module.Free (ZMod 4) (polyToVecCode r s (dcSpan2 r s F1 0 l F2)) →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      Fh1.natDegree = r - d1.natDegree ∧
      (Fh2.natDegree : ℤ) = (s : ℤ) - F2.natDegree - F1.natDegree + d1.natDegree

-- [REPAIR] implicit_domain_guard: include standing Odd r, Odd s from Section 2, F1.Monic, F2.Monic from Section 4 L627, free-code criterion F1 | X^r-1, F2 | X^s-1 from L857, Monic normalization on isPolyGcd d1 and d2, express nu existence as an existential conclusion with multiplicative quotients A and M (keeps printed gcd(F2, l) literally)
def claim_4 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (F1 l F2 Fh1 lh Fh2 d1 d2 A M : Polynomial (ZMod 4)),
      F1.Monic → F2.Monic →
      F1 ∣ (Polynomial.X ^ r - 1) → F2 ∣ (Polynomial.X ^ s - 1) →
      Module.Free (ZMod 4) (polyToVecCode r s (dcSpan2 r s F1 0 l F2)) →
      isDualPolyCode r s (dcSpan2 r s F1 0 l F2) (dcSpan2 r s Fh1 0 lh Fh2) →
      isPolyGcd F1 l d1 → isPolyGcd F2 l d2 →
      A * d1 = l →
      M * polyRecip d1 = polyRecip F1 →
      let k := Nat.lcm r s
      polyRecip Fh1 * d1 = Polynomial.X ^ r - 1 ∧
      polyRecip Fh2 * F1 * F2 = (Polynomial.X ^ s - 1) * d2 ∧
      ∃ nu : Polynomial (ZMod 4),
        polyRecip lh * F1 = nu * (Polynomial.X ^ r - 1) ∧
        M ∣ (nu * polyRecip A - Polynomial.X ^ (k - F2.natDegree + l.natDegree))

end Audit.A10089
