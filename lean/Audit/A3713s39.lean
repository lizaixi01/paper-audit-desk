import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s39

def wtFun {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

noncomputable def locOf {F : Type} [Field F] {k : ℕ}
    (Cset : Finset (Fin k → F)) (c : Fin k → F) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin k → F), R ⊆ Cset ∧ R.card = r ∧
    ∃ coeff : (Fin k → F) → F, c = ∑ v ∈ R, coeff v • v}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (k r d n : ℕ)
    (C : Fin n → Fin k → F)
    (eIdx : Fin k → Fin n)
    (cpIdx : Fin (k / r) → Fin n)
    (cppIdx : Fin (d - 2) → Fin n),
    0 < r → r < k → d < r + 3 → r ∣ k → 2 ≤ d →
    n = k + k / r + d - 2 →
    Function.Injective C → Function.Injective eIdx →
    Function.Injective cpIdx → Function.Injective cppIdx →
    (Finset.univ.image eIdx ∪ Finset.univ.image cpIdx ∪
      Finset.univ.image cppIdx) = Finset.univ →
    Disjoint (Finset.univ.image eIdx) (Finset.univ.image cpIdx) →
    Disjoint (Finset.univ.image eIdx) (Finset.univ.image cppIdx) →
    Disjoint (Finset.univ.image cpIdx) (Finset.univ.image cppIdx) →
    (∀ a : Fin k, C (eIdx a) = fun j => if j = a then 1 else 0) →
    (∀ j : Fin (k / r), wtFun (C (cpIdx j)) = r) →
    (∀ a : Fin k, ∃! j : Fin (k / r), C (cpIdx j) a ≠ 0) →
    (∀ j : Fin (d - 2), wtFun (C (cppIdx j)) = k) →
    (∀ a : Fin k, locOf (Finset.univ.image C) (C (eIdx a)) ≤ r) →
    (∀ S : Finset (Fin n),
      Module.finrank F (Submodule.span F ((S.image C : Finset (Fin k → F)) : Set (Fin k → F))) ≤ k - 1 →
      S.card ≤ n - d) →
    (∃ Rfam : Fin (k / r) → Finset (Fin n),
      (∀ j : Fin (k / r),
        Rfam j = insert (cpIdx j)
          ((Finset.univ.filter fun a => C (cpIdx j) a ≠ 0).image eIdx ∪
            Finset.univ.image cppIdx)) ∧
      (∀ a b : Fin (k / r), a ≠ b →
        Disjoint (Rfam a ∩ (Finset.univ.image eIdx ∪ Finset.univ.image cpIdx))
          (Rfam b ∩ (Finset.univ.image eIdx ∪ Finset.univ.image cpIdx))) ∧
      Finset.biUnion Finset.univ
        (fun j => Rfam j ∩ (Finset.univ.image eIdx ∪ Finset.univ.image cpIdx)) =
        (Finset.univ.image eIdx ∪ Finset.univ.image cpIdx)) ∧
    (∀ j : Fin (d - 2), ∃ L : Finset (Fin k → F),
      L ⊆ Finset.univ.image C ∧
      L.card = locOf (Finset.univ.image C) (C (cppIdx j)) ∧
      ∃ coeff : (Fin k → F) → F, C (cppIdx j) = ∑ v ∈ L, coeff v • v)

end Audit.A3713s39
