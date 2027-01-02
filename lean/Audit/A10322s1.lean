import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10322s1

def anMul (a : ℕ+) : ℤ → ℤ := fun z => (a : ℤ) * z

def anAdd (b : ℤ) : ℤ → ℤ := fun z => z + b

abbrev ANMinus : Type :=
  { g : ℤ → ℤ // ∃ (a : ℕ+) (b : ℤ), ∀ z : ℤ, g z = (a : ℤ) * z + b }

def anAddEl (b : ℤ) : ANMinus :=
  ⟨anAdd b, ⟨1, b, fun z => by simp [anAdd]⟩⟩

def anMulEl (a : ℕ+) : ANMinus :=
  ⟨anMul a, ⟨a, 0, fun z => by simp [anMul]⟩⟩

def anComp (g h : ANMinus) : ANMinus :=
  ⟨g.1 ∘ h.1, by
    rcases g.2 with ⟨ag, bg, hg⟩
    rcases h.2 with ⟨ah, bh, hh⟩
    refine ⟨ag * ah, (ag : ℤ) * bh + bg, fun z => ?_⟩
    simp only [Function.comp_apply, hg, hh, PNat.mul_coe, Nat.cast_mul]
    ring⟩

def isAdditiveMinimal {X : Type*} [TopologicalSpace X]
    (T : ANMinus → X → X) (x : X) : Prop :=
  let Y : Set X := closure (Set.range fun u : ℤ => T (anAddEl u) x)
  Y.Nonempty ∧ IsClosed Y ∧ (∀ u : ℤ, Set.MapsTo (T (anAddEl u)) Y Y) ∧
    ∀ Z : Set X, Z.Nonempty → IsClosed Z →
      (∀ u : ℤ, Set.MapsTo (T (anAddEl u)) Z Z) → Z ⊆ Y → Z = Y

open Classical in
def claim_1 : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (T : ANMinus → X → X),
    (∀ g, Continuous (T g)) →
    (∀ g h x, T g (T h x) = T (anComp g h) x) →
    Dense { x : X | isAdditiveMinimal T x } →
    (∀ g, IsOpenMap (T g) ∧ Function.Injective (T g)) →
    ∀ (s : ℕ+) (F : (i : Fin s.1) → Finset ((Fin (i.1 + 1) → ℕ+) → ℤ)),
      (∀ (i : Fin s.1), ∀ f ∈ F i, ∀ y : Fin i.1 → ℕ+,
        ∃ p : Polynomial ℚ, p.coeff 0 = 0 ∧
          ∀ x : ℕ+, (f (Fin.snoc y x) : ℚ) = p.eval (x : ℚ)) →
      ∀ (U_cov : Set (Set X)),
        (∀ U ∈ U_cov, IsOpen U) →
        ⋃₀ U_cov = Set.univ →
        ∃ U ∈ U_cov,
          Set.Infinite { x : Fin s.1 → ℕ+ |
            (U ∩ ⋂ (j : Fin s.1), ⋂ (i : Fin s.1), ⋂ (_ : j.1 ≤ i.1),
              ⋂ (f : (Fin (i.1 - j.1 + 1) → ℕ+) → ℤ),
              ⋂ (_ : f ∈ F ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩),
                let prod := ∏ k ∈ Finset.univ.filter (fun k : Fin s.1 => j.1 ≤ k.1), x k
                let arg : Fin (i.1 - j.1 + 1) → ℕ+ :=
                  fun t => x ⟨j.1 + t.1, by omega⟩
                T (anMulEl prod) '' (T (anAddEl (f arg)) '' U)).Nonempty }

end Audit.A10322s1
