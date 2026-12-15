import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s26

def IsThetaBounded (n r : ℕ) (Theta : ℝ) (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ f : Finset (Fin n), f.card = r - 1 →
    ((∑ e ∈ Finset.univ.filter (fun e => e.card = r ∧ f ⊆ e), (J e).natAbs : ℕ) : ℝ)
      < Theta * (n : ℝ)

noncomputable def Density (n r : ℕ) (L : Finset (Finset (Fin n))) : ℝ :=
  (L.card : ℝ) / (Nat.choose n r : ℝ)

def IsTypical (n r : ℕ) (c : ℝ) (h : ℕ) (L : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ L, e.card = r) ∧
  ∀ A : Finset (Finset (Fin n)),
    (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
    (1 - (A.card : ℝ) * c) * Density n r L ^ A.card * (n : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin n => ∀ S ∈ A, insert x S ∈ L)).card : ℝ) ∧
    ((Finset.univ.filter (fun x : Fin n => ∀ S ∈ A, insert x S ∈ L)).card : ℝ) ≤
      (1 + (A.card : ℝ) * c) * Density n r L ^ A.card * (n : ℝ)

def IsBoundedWrt (n r : ℕ) (Theta : ℝ) (s : ℕ)
    (L : Finset (Finset (Fin n))) (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
      (phi : Fin m → Fin n) (e0 : Finset (Fin m)),
    (∀ e ∈ L, e.card = r) →
    (∀ f ∈ H, f.card = r) →
    e0 ∈ H →
    ¬ e0 ⊆ F →
    H.card ≤ s →
    (∀ a ∈ F, ∀ b ∈ F, phi a = phi b → a = b) →
    (∀ v ∈ F, ∃ f ∈ H, v ∈ f) →
    ((∑ psi ∈ Finset.univ.filter
        (fun psi : Fin m → Fin n =>
          Function.Injective psi ∧
          (∀ v ∈ F, psi v = phi v) ∧
          ∀ f ∈ H \ {e0}, f ⊆ F ∨ Finset.image psi f ∈ L),
        (J (Finset.image psi e0)).natAbs : ℕ) : ℝ)
      < Theta * Density n r L ^ ((H \ {e0}).filter (fun f => ¬ f ⊆ F)).card *
          (n : ℝ) ^ ((Finset.biUnion (H \ {e0}) id) \ F).card

def Shadow (n q r : ℕ) (Phi : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Qp ∈ Finset.univ.filter (fun Qp => Qp.card = q ∧ e ⊆ Qp), Phi Qp

def ShadowPlus (n q r : ℕ) (Phi : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Qp ∈ Finset.univ.filter (fun Qp => Qp.card = q ∧ e ⊆ Qp ∧ 0 < Phi Qp), Phi Qp

def ShadowMinus (n q r : ℕ) (Phi : Finset (Fin n) → ℤ) (e : Finset (Fin n)) : ℤ :=
  ∑ Qp ∈ Finset.univ.filter (fun Qp => Qp.card = q ∧ e ⊆ Qp ∧ Phi Qp < 0), -Phi Qp

def claim_1 : Prop :=
  ∃ n0 : ℕ → ℕ,
    ∀ (q r n : ℕ) (c Theta : ℝ)
      (J : Finset (Fin n) → ℤ) (L : Finset (Finset (Fin n))),
      1 ≤ r → r < q → n0 q < n → 0 ≤ c → 0 ≤ Theta →
      IsThetaBounded n r Theta J →
      IsTypical n r c (Nat.choose q r) L →
      IsBoundedWrt n r Theta (Nat.choose q r) L J →
      ∃ (Jp : Finset (Fin n) → ℤ) (Phi : Finset (Fin n) → ℤ),
        (∀ e : Finset (Fin n), e.card = r → e ∉ L → Jp e = 0) ∧
        (∀ e : Finset (Fin n), e.card = r → Shadow n q r Phi e = J e - Jp e) ∧
        IsThetaBounded n r ((q : ℝ) ^ q * Theta) Jp ∧
        IsThetaBounded n r ((q : ℝ) ^ q * Theta) (ShadowPlus n q r Phi) ∧
        IsThetaBounded n r ((q : ℝ) ^ q * Theta) (ShadowMinus n q r Phi)

end Audit.A3551s26
