import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s1

open scoped BigOperators

variable {F : Type*} [Field F]

noncomputable def uVec (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹

noncomputable def Lcoef (n : ℕ) (α : Fin n → F) (m : ℕ) : F :=
  ∑ l : Fin n, uVec n α l * (α l) ^ (n - 1 + m)

noncomputable def tildeL (n k t h : ℕ) (α : Fin n → F) (η : F) : F :=
  (∑ m ∈ Finset.Icc 1 (k - h - 1), Lcoef n α m * Lcoef n α (k + t - h - 1 - m))
    - η⁻¹ * (1 + η * Lcoef n α (k + t - h - 1))

noncomputable def Hmat (n k t h : ℕ) (α v : Fin n → F) (η : F) :
    Matrix (Fin (n - k)) (Fin n) F :=
  fun r j =>
    (uVec n α j) * (v j)⁻¹ *
      if (r : ℕ) < n - (k + t) then (α j) ^ (r : ℕ)
      else if (r : ℕ) = n - (k + t) then
        (α j) ^ (n - (h + 1))
          - (∑ m ∈ Finset.Icc 1 (k - h - 1), Lcoef n α m * (α j) ^ (n - (h + 1) - m))
          + tildeL n k t h α η * (α j) ^ (n - (k + t))
      else
        (α j) ^ (n - (k + t - ((r : ℕ) - (n - (k + t)))))
          - Lcoef n α ((r : ℕ) - (n - (k + t))) * (α j) ^ (n - (k + t))

noncomputable def TGRS (n k t h : ℕ) (α v : Fin n → F) (η : F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : Fin k =>
    (fun j : Fin n => v j * ((α j) ^ (i : ℕ) + if (i : ℕ) = h then η * (α j) ^ (k - 1 + t) else 0)))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (α v : Fin n → F) (η : F),
    0 < t → 0 < k → k + t ≤ n → h < k → η ≠ 0 →
    Function.Injective α → (∀ i, v i ≠ 0) →
    ∀ c : Fin n → F,
      c ∈ TGRS n k t h α v η ↔ Matrix.mulVec (Hmat n k t h α v η) c = 0

end Audit.A4065s1
