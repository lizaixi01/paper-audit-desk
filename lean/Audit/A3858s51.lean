import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s51

def RepOfCard {m k : ℕ} {F : Type*} [Field F] (C : Fin m → Fin k → F) (i : Fin m) (t : ℕ) : Prop :=
  ∃ S : Finset (Fin m), ∃ a : Fin m → F, S.card = t ∧ i ∉ S ∧ ∑ j ∈ S, a j • C j = C i

def LocEq {m k : ℕ} {F : Type*} [Field F] (C : Fin m → Fin k → F) (i : Fin m) (r : ℕ) : Prop :=
  RepOfCard C i r ∧ ∀ t : ℕ, t < r → ¬ RepOfCard C i t

def LocGt {m k : ℕ} {F : Type*} [Field F] (C : Fin m → Fin k → F) (i : Fin m) (r : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ r → ¬ RepOfCard C i t

noncomputable def SpanFinrank {m k : ℕ} {F : Type*} [Field F] (C : Fin m → Fin k → F) (S : Finset (Fin m)) : ℕ :=
  Module.finrank F (Submodule.span F (C '' ((S : Set (Fin m)))))

def DistanceHyp {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), (SpanFinrank C S : ℤ) ≤ (k : ℤ) - 1 → (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def InfoLocality {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), SpanFinrank C I = k ∧ ∀ i ∈ I, ∃ t : ℕ, t ≤ r ∧ RepOfCard C i t

def SystematicWith {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (e : Fin k → Fin n) : Prop :=
  Function.Injective e ∧ ∀ i : Fin k, C (e i) = Pi.single i (1 : F)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k d r : ℕ) (C : Fin n → Fin k → F) (e : Fin k → Fin n),
    (∃ p eprime : ℕ, Nat.Prime p ∧ 0 < eprime ∧ q = p ^ eprime) →
    Fintype.card F = q →
    2 ≤ d →
    r < d + 3 →
    r < k →
    r ∣ k →
    (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2 →
    Submodule.span F (Set.range C) = ⊤ →
    DistanceHyp C d →
    SystematicWith C e →
    InfoLocality C r →
    ∃ I Cp Cpp : Finset (Fin n),
      I = Finset.univ.image e ∧
      I ∪ Cp ∪ Cpp = Finset.univ ∧
      Disjoint I Cp ∧
      Disjoint I Cpp ∧
      Disjoint Cp Cpp ∧
      (I.card : ℤ) = (k : ℤ) ∧
      (Cp.card : ℤ) = ((k / r : ℕ) : ℤ) ∧
      (Cpp.card : ℤ) = (d : ℤ) - 2 ∧
      (∀ i : Fin n, i ∈ I ∪ Cp → LocEq C i r) ∧
      (∀ i : Fin n, i ∈ Cpp → LocGt C i r)

end Audit.A3858s51
