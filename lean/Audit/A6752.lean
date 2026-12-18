import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6752

/-- The Frobenius automorphism generates the Galois group of the finite field extension. -/
noncomputable def claim_12 : Prop :=
  ∀ (q n : ℕ) [Fact q.Prime], 0 < n →
    ∃ φ : GaloisField q n →ₐ[ZMod q] GaloisField q n,
      (∀ β : GaloisField q n, φ β = β ^ q) ∧
      (∀ σ : GaloisField q n →ₐ[ZMod q] GaloisField q n,
        ∃ i : ℕ, i < n ∧ ∀ β : GaloisField q n, σ β = (⇑φ)^[i] β) ∧
      (∀ i j : ℕ, i < n → j < n →
        (∀ β : GaloisField q n, (⇑φ)^[i] β = (⇑φ)^[j] β) → i = j) ∧
      Nat.card (GaloisField q n →ₐ[ZMod q] GaloisField q n) = n

def differenceRepresentations {m : ℕ} (a : ZMod m) : Set (ZMod m × ZMod m) :=
  {p | p.1 - p.2 = a ∧ p.1 ≠ p.2}

def listedRepresentations {m : ℕ} (a : ZMod m) : Set (ZMod m × ZMod m) :=
  Set.range (fun i : ZMod m => (a + i, i))

/-- In the cyclic group of order 2^n - 1, every nonzero element has exactly 2^n - 1
ordered difference representations, namely a + i minus i. -/
noncomputable def claim_17 : Prop :=
  ∀ (n k : ℕ) (a : ZMod (2 ^ n - 1)),
    2 ≤ n → 2 ≤ k → Nat.Coprime k n → a ≠ 0 →
    differenceRepresentations a = listedRepresentations a ∧
    Set.ncard (differenceRepresentations a) = 2 ^ n - 1

theorem prove_claim_17 : claim_17 := by
  intro n k a hn hk hcop ha
  have hset : differenceRepresentations a = listedRepresentations a := by
    ext p
    rcases p with ⟨p1, p2⟩
    constructor
    · intro hp
      refine ⟨p2, ?_⟩
      show (a + p2, p2) = (p1, p2)
      rw [← hp.1]
      congr 1
      abel
    · rintro ⟨i, hi⟩
      rw [← hi]
      show a + i - i = a ∧ a + i ≠ i
      constructor
      · ring
      · intro h
        apply ha
        have h2 := congrArg (fun x => x - i) h
        simpa using h2
  have hinj : Function.Injective (fun i : ZMod (2 ^ n - 1) => (a + i, i)) := by
    intro i j h
    exact congrArg Prod.snd h
  refine ⟨hset, ?_⟩
  rw [hset]
  show (Set.range fun i : ZMod (2 ^ n - 1) => (a + i, i)).ncard = 2 ^ n - 1
  rw [Set.ncard_range_of_injective hinj, Nat.card_zmod]

theorem prove_claim_12 : claim_12 := by
  intro q n hq hn
  haveI : Fact q.Prime := hq
  haveI : Finite (GaloisField q n) := inferInstance
  have hfin : Module.finrank (ZMod q) (GaloisField q n) = n :=
    GaloisField.finrank q (Nat.pos_iff_ne_zero.mp hn)
  let φe : GaloisField q n ≃ₐ[ZMod q] GaloisField q n :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) (GaloisField q n)
  let φ : GaloisField q n →ₐ[ZMod q] GaloisField q n := φe.toAlgHom
  have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod q) (GaloisField q n)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro β
    have h := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (K := ZMod q) (L := GaloisField q n)) β
    simpa [φ, φe, ZMod.card] using h
  · intro σ
    let σe : GaloisField q n ≃ₐ[ZMod q] GaloisField q n :=
      AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)
    have hσe : σe.toAlgHom = σ := rfl
    obtain ⟨i, hi⟩ := hbij.2 σe
    have hi' : φe ^ i.1 = σe := hi
    refine ⟨i.1, by have h := i.2; omega, ?_⟩
    intro β
    calc σ β = σe.toAlgHom β := by rw [hσe]
      _ = σe β := rfl
      _ = (φe ^ i.1) β := by rw [← hi']
      _ = (⇑φe)^[i.1] β := by rw [AlgEquiv.coe_pow]
      _ = (⇑φ)^[i.1] β := rfl
  · intro i j hi hj h
    have heq : φe ^ i = φe ^ j := by
      ext β
      rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
      exact h β
    have h1 : (⟨i, by omega⟩ : Fin (Module.finrank (ZMod q) (GaloisField q n))) =
        ⟨j, by omega⟩ := hbij.1 heq
    exact congrArg Fin.val h1
  · rw [FiniteField.natCard_algHom_of_finrank_dvd (F := ZMod q) (K := GaloisField q n)
      (L := GaloisField q n) (dvd_refl _), hfin]

end Audit.A6752
