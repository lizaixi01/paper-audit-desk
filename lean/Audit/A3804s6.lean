import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s6

noncomputable def saddim (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W]
    (A B : Submodule F W) : ℕ :=
  Module.finrank F ↥(A ⊔ B) - Module.finrank F ↥(A ⊓ B)

def gras (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W]
    (ℓ : ℕ) : Set (Submodule F W) :=
  {U | Module.finrank F ↥U = ℓ}

def sph (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W]
    (V : Submodule F W) (ℓ t : ℕ) : Set (Submodule F W) :=
  {U | Module.finrank F ↥U = ℓ ∧ saddim F W U V ≤ 2 * t}

noncomputable def minDist (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W]
    (C : Set (Submodule F W)) : ℕ :=
  sInf {n : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ saddim F W X Y = n}

def gaussq (q n ℓ : ℕ) : ℚ :=
  ∏ i ∈ Finset.range ℓ, (((q : ℚ) ^ (n - i)) - 1) / (((q : ℚ) ^ (ℓ - i)) - 1)

def sOf (t : ℕ) : ℕ := (t - 1) / 2

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (W : Type) [AddCommGroup W] [Module F W]
    [Module.Finite F W] (ℓ t : ℕ) (C : Set (Submodule F W)),
    C ⊆ gras F W ℓ →
    minDist F W C ≥ 2 * t →
    ((∀ V ∈ gras F W ℓ,
        (Nat.card ↥C : ℚ) ≤
          (Nat.card ↥(gras F W ℓ) : ℚ) / (Nat.card ↥(sph F W V ℓ (sOf t)) : ℚ)
        ∧ (Nat.card ↥(gras F W ℓ) : ℚ) / (Nat.card ↥(sph F W V ℓ (sOf t)) : ℚ) =
            gaussq (Fintype.card F) (Module.finrank F W) ℓ /
              (Nat.card ↥(sph F W V ℓ (sOf t)) : ℚ)
        ∧ gaussq (Fintype.card F) (Module.finrank F W) ℓ /
              (Nat.card ↥(sph F W V ℓ (sOf t)) : ℚ) <
            gaussq (Fintype.card F) (Module.finrank F W) ℓ /
              ((Fintype.card F : ℚ) ^ (sOf t * sOf t) *
                gaussq (Fintype.card F) ℓ (sOf t) *
                gaussq (Fintype.card F) (Module.finrank F W - ℓ) (sOf t))
        ∧ gaussq (Fintype.card F) (Module.finrank F W) ℓ /
              ((Fintype.card F : ℚ) ^ (sOf t * sOf t) *
                gaussq (Fintype.card F) ℓ (sOf t) *
                gaussq (Fintype.card F) (Module.finrank F W - ℓ) (sOf t)) <
            4 * (Fintype.card F : ℚ) ^
              (((ℓ : ℤ) - (sOf t : ℤ)) *
                ((Module.finrank F W : ℤ) - (sOf t : ℤ) - (ℓ : ℤ))))
      ∧ ∃ C' : Set (Submodule F W),
          C' ⊆ gras F W ℓ ∧ C'.Nonempty ∧
          minDist F W C' ≥ 2 * t ∧
          ∀ V ∈ gras F W ℓ,
            (Nat.card ↥C : ℚ) ≥
              (Nat.card ↥(gras F W ℓ) : ℚ) / (Nat.card ↥(sph F W V ℓ (t - 1)) : ℚ)
            ∧ (Nat.card ↥(gras F W ℓ) : ℚ) / (Nat.card ↥(sph F W V ℓ (t - 1)) : ℚ) =
                gaussq (Fintype.card F) (Module.finrank F W) ℓ /
                  (Nat.card ↥(sph F W V ℓ (t - 1)) : ℚ)
            ∧ gaussq (Fintype.card F) (Module.finrank F W) ℓ /
                  (Nat.card ↥(sph F W V ℓ (t - 1)) : ℚ) >
                gaussq (Fintype.card F) (Module.finrank F W) ℓ /
                  (((t - 1 : ℕ) : ℚ) * (Fintype.card F : ℚ) ^ ((t - 1) * (t - 1)) *
                    gaussq (Fintype.card F) ℓ t *
                    gaussq (Fintype.card F) (Module.finrank F W - ℓ) (t - 1))
            ∧ gaussq (Fintype.card F) (Module.finrank F W) ℓ /
                  (((t - 1 : ℕ) : ℚ) * (Fintype.card F : ℚ) ^ ((t - 1) * (t - 1)) *
                    gaussq (Fintype.card F) ℓ t *
                    gaussq (Fintype.card F) (Module.finrank F W - ℓ) (t - 1)) >
                (1 / (16 * (t : ℚ))) *
                  (Fintype.card F : ℚ) ^
                    (((ℓ : ℤ) - (t : ℤ) + 1) *
                      ((Module.finrank F W : ℤ) - (t : ℤ) - (ℓ : ℤ) + 1)))

end Audit.A3804s6
