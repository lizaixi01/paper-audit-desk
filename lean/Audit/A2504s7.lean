import Mathlib

set_option autoImplicit false

namespace Audit.A2504s7

abbrev VecZ (r : ℕ) : Type := Fin r → ZMod 4
abbrev PairZ (r s : ℕ) : Type := VecZ r × VecZ s
noncomputable def shiftVec (r : ℕ) (v : VecZ r) : VecZ r :=
  fun i => v ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
noncomputable def shiftPowVec (r : ℕ) : ℕ → VecZ r → VecZ r
  | 0, v => v
  | n + 1, v => shiftVec r (shiftPowVec r n v)
noncomputable def shiftPair (r s : ℕ) (y : PairZ r s) : PairZ r s :=
  (shiftVec r y.1, shiftVec s y.2)
noncomputable def shiftPowPair (r s : ℕ) : ℕ → PairZ r s → PairZ r s
  | 0, y => y
  | n + 1, y => shiftPair r s (shiftPowPair r s n y)
noncomputable def coeffVec (r : ℕ) (p : Polynomial (ZMod 4)) : VecZ r :=
  fun i => p.coeff i.val
noncomputable def genPair (r s : ℕ) (f g : Polynomial (ZMod 4)) : PairZ r s :=
  (coeffVec r (f + 2 * g), 0)
noncomputable def sOne (r s t1 : ℕ) (f g : Polynomial (ZMod 4)) : Set (PairZ r s) :=
  {y | ∃ i : ℕ, i < r - t1 ∧ y = shiftPowPair r s i (genPair r s f g)}
noncomputable def sTwo (r s t1 t2 : ℕ) (h g : Polynomial (ZMod 4)) : Set (PairZ r s) :=
  {y | ∃ i : ℕ, i < t1 - t2 ∧ y = shiftPowPair r s i (coeffVec r (2 * h * g), 0)}
noncomputable def genSet (r s t1 t2 : ℕ) (f g h : Polynomial (ZMod 4)) : Set (PairZ r s) :=
  sOne r s t1 f g ∪ sTwo r s t1 t2 h g
noncomputable def cycCode (r : ℕ) (f g : Polynomial (ZMod 4)) : Submodule (ZMod 4) (VecZ r) :=
  Submodule.span (ZMod 4) (Set.range fun i => shiftPowVec r i (coeffVec r (f + 2 * g)))
noncomputable def claim_1 : Prop :=
  ∀ (r s t1 t2 : ℕ) (f1 g1 h1 : Polynomial (ZMod 4)) (C : Submodule (ZMod 4) (PairZ r s)),
    Odd r → Odd s → 0 < r → 0 < s →
    g1 ∣ f1 → f1 ∣ (Polynomial.X ^ r - 1) →
    Polynomial.natDegree f1 = t1 → Polynomial.natDegree g1 = t2 →
    f1 * h1 = Polynomial.X ^ r - 1 →
    C = Submodule.span (ZMod 4) (Set.range fun i => shiftPowPair r s i (genPair r s f1 g1)) →
    (∀ y : PairZ r s, y ∈ C → shiftPair r s y ∈ C) →
    (genSet r s t1 t2 f1 g1 h1 ⊆ (C : Set (PairZ r s))) ∧
    Submodule.span (ZMod 4) (genSet r s t1 t2 f1 g1 h1) = C ∧
    (∀ a : PairZ r s, a ∈ genSet r s t1 t2 f1 g1 h1 →
      a ∉ Submodule.span (ZMod 4) (genSet r s t1 t2 f1 g1 h1 \ {a})) ∧
    (∃ e : ↥C ≃ₗ[ZMod 4] ↥(cycCode r f1 g1), ∀ c : ↥C, (e c : VecZ r) = (c : PairZ r s).1) ∧
    Nat.card ↥C = 4 ^ (r - t1) * 2 ^ (t1 - t2)

end Audit.A2504s7
