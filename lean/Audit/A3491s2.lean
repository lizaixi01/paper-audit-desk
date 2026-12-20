import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s2

open scoped BigOperators Classical
abbrev Dual (G : Type) [AddCommGroup G] := Additive (AddChar G Circle)
def fourier {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ) (c : Dual G) : ℂ :=
  ∑ x,f x*(Additive.toMul c x:ℂ)
noncomputable def lOne {G : Type} [Fintype G] (f : G → ℂ) : ℝ := ∑ x,‖f x‖
noncomputable def lP {G : Type} [Fintype G] (f : G → ℂ) (p : ℝ) : ℝ :=
  (∑ x,‖f x‖^p)^(1/p)
noncomputable def ind {G : Type} (B : Finset G) (x : G) : ℂ :=
  if x∈B then 1 else 0
noncomputable def spectrum {G : Type} [AddCommGroup G] [Fintype G] [Fintype (Dual G)]
    (B : Finset G) (ε : ℝ) : Finset (Dual G) :=
  Finset.univ.filter (fun c => ε*lOne (ind B)≤‖fourier (ind B) c‖)
noncomputable def energy {D : Type} [AddCommGroup D] [Fintype D] (w : D → ℝ) (C : Finset D) (m : ℕ) : ℝ :=
  ∑ a : Fin m → D,∑ b : Fin m → D,
    if (∑ i,a i)-(∑ i,b i)∈C then (∏ i,w (a i))*(∏ i,w (b i)) else 0
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [Fintype (Dual G)]
    (ε η : ℝ),0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 →
    ∀ (B : Finset G) (f : B → ℂ) (w : Dual G → ℝ),(∀ c,0 ≤ w c) →
    ∀ m : ℕ,1 ≤ m →
      energy w (spectrum B ε) m ≥
        (∑ c,|w c|)^(2*m) *
          ((η * (lOne f / (lP f ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) *
            ((B.card : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))))))) ^ (2 * m) - ε)

end Audit.A3491s2
