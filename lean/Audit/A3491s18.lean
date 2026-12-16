import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s18

noncomputable def charZ (N : ℕ) (r x : ZMod N) : ℂ :=
  Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (r.val : ℂ) * (x.val : ℂ) / (N : ℂ))

def bohrSet (N : ℕ) (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) : Set (ZMod N) :=
  {n | ∀ r ∈ Γ, ‖charZ N r n - 1‖ < ρ r}

def bohrScale (N : ℕ) (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) (lam : ℝ) : Set (ZMod N) :=
  bohrSet N Γ (fun r => lam * ρ r)

noncomputable def setCardR {N : ℕ} (s : Set (ZMod N)) : ℝ :=
  (s.ncard : ℝ)

def bohrRegular (N : ℕ) (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ ((2 : ℝ) ^ 6)⁻¹ * (Γ.card : ℝ)⁻¹ →
    |setCardR (bohrScale N Γ ρ (1 + κ)) - setCardR (bohrSet N Γ ρ)| ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * |κ| * setCardR (bohrSet N Γ ρ)

noncomputable def Lfunc (δ : ℝ) : ℝ :=
  2 + (Int.ceil (Real.log (1 / δ)) : ℝ)

noncomputable def convCount (N : ℕ) [NeZero N] (A₁ A₂ A₃ : Set (ZMod N)) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
    if a ∈ A₁ ∧ b ∈ A₂ ∧ a + b ∈ A₃ then (1 : ℝ) else 0

def translateSet {N : ℕ} (A : Set (ZMod N)) (x : ZMod N) : Set (ZMod N) :=
  (fun y => y - x) '' A

def claim_1 : Prop :=
  ∃ (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 < K) (C₁ : ℝ) (hC₁ : 0 < C₁)
      (C₂ : ℝ) (hC₂ : 0 < C₂),
    ∀ (N : ℕ) [NeZero N] (_hN : Nat.Prime N)
      (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ)
      (hρ : ∀ r ∈ Γ, 0 ≤ ρ r ∧ ρ r ≤ 2)
      (hreg : bohrRegular N Γ ρ)
      (d : ℕ) (hd : d = Γ.card)
      (A₁ A₂ A₃ : Set (ZMod N))
      (δ : ℝ) (hδ : 0 < δ)
      (hA₁ : A₁ ⊆ bohrSet N Γ ρ) (hA₂ : A₂ ⊆ bohrSet N Γ ρ)
      (hA₃ : A₃ ⊆ bohrScale N Γ ρ δ)
      (hregδ : bohrRegular N Γ (fun r => δ * ρ r))
      (α₁ α₂ α₃ : ℝ)
      (hα₁def : α₁ = setCardR (A₁ ∩ bohrSet N Γ ρ) / setCardR (bohrSet N Γ ρ))
      (hα₂def : α₂ = setCardR (A₂ ∩ bohrSet N Γ ρ) / setCardR (bohrSet N Γ ρ))
      (hα₃def : α₃ = setCardR (A₃ ∩ bohrScale N Γ ρ δ) / setCardR (bohrScale N Γ ρ δ))
      (α : ℝ) (hαdef : α = min c (min α₁ (min α₂ α₃)))
      (hαpos : 0 < α)
      (hBpos : 0 < setCardR (bohrSet N Γ ρ))
      (hBδpos : 0 < setCardR (bohrScale N Γ ρ δ))
      (hdle : (d : ℝ) ≤ Real.exp (c * (Lfunc α) ^ 2))
      (hδlow : c * (d : ℝ)⁻¹ * α / 4 ≤ δ)
      (hδhigh : δ ≤ c * (d : ℝ)⁻¹ * α),
      (K * α₁ * α₂ * α₃ * setCardR (bohrSet N Γ ρ) *
          setCardR (bohrScale N Γ ρ δ) ≤ convCount N A₁ A₂ A₃) ∨
      (∃ (Γ' : Finset (ZMod N)) (ρ' : ZMod N → ℝ)
          (hρ' : ∀ r ∈ Γ', 0 ≤ ρ' r ∧ ρ' r ≤ 2)
          (hreg' : bohrRegular N Γ' ρ')
          (hrank : (Γ'.card : ℝ) ≤ (d : ℝ) + C₁ * Lfunc α / α)
          (hsize : setCardR (bohrSet N Γ' ρ') ≥
            Real.exp (-(C₂ * (Lfunc α) ^ 2 * ((d : ℝ) + Lfunc α / α))) *
              setCardR (bohrSet N Γ ρ)),
        (∃ x : ZMod N,
          setCardR (translateSet A₁ x ∩ bohrSet N Γ' ρ') ≥
            (1 + c) * α₁ * setCardR (bohrSet N Γ' ρ')) ∨
        (∃ x : ZMod N,
          setCardR (translateSet A₂ x ∩ bohrSet N Γ' ρ') ≥
            (1 + c) * α₂ * setCardR (bohrSet N Γ' ρ')))

end Audit.A3491s18
