import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s12

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (fun x : F => IsSquare x)] (p n : ℕ),
    (hp : Fact (Nat.Prime p)) →
    (hodd : Odd p) →
    (hn : 0 < n) →
    (hmod : p ^ n % 4 = 3) →
    (hcard : Fintype.card F = p ^ n) →
    (hge : p ^ n ≥ 7) →
    let q : ℕ := Fintype.card F
    let d₁ : ℕ := (q - 1) / 2 - 1
    let d₂ : ℕ := q - 2
    let f : F → F := fun x => x ^ d₁ + x ^ d₂
    let fneg : F → F := fun x => -(x ^ d₁) + x ^ d₂
    let χ : F → ℤ := fun x =>
      if x = 0 then (0 : ℤ)
      else if IsSquare x then (1 : ℤ) else (-1 : ℤ)
    let Γ : ℤ := ∑ x : F, χ (x * (x + 1) * (x + 4))
    let δf : F → F → ℕ := fun a b =>
      (Finset.filter (fun x => f (x + a) - f x = b) (Finset.univ : Finset F)).card
    let δfneg : F → F → ℕ := fun a b =>
      (Finset.filter (fun x => fneg (x + a) - fneg x = b) (Finset.univ : Finset F)).card
    let nz : Finset F :=
      Finset.filter (fun a => a ≠ (0 : F)) (Finset.univ : Finset F)
    let allpairs : Finset (F × F) := nz ×ˢ (Finset.univ : Finset F)
    let duF : ℕ := (allpairs.image (fun ab => δf ab.1 ab.2)).sup id
    let duFneg : ℕ := (allpairs.image (fun ab => δfneg ab.1 ab.2)).sup id
    let ω : ℕ → ℕ := fun i =>
      (allpairs.filter (fun ab => δf ab.1 ab.2 = i)).card
    let ωneg : ℕ → ℕ := fun i =>
      (allpairs.filter (fun ab => δfneg ab.1 ab.2 = i)).card
    duF = duFneg ∧
    (∀ i : ℕ, ω i = ωneg i) ∧
    duF = (q + 1) / 4 ∧
    (ω 0 : ℚ) = ((q : ℚ) - 1) * ((q : ℚ) + 1 - (Γ : ℚ)) / 8 ∧
    (ω 1 : ℚ) = ((q : ℚ) - 1) * (2 * (q : ℚ) - 2 + (Γ : ℚ)) / 4 ∧
    (ω 2 : ℚ) = ((q : ℚ) - 1) * ((q : ℚ) + 1 - (Γ : ℚ)) / 8 ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ (q - 3) / 4 → ω i = 0) ∧
    ω ((q + 1) / 4) = q - 1

end Audit.A1633s12
