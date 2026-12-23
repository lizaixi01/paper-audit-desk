import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9630

open scoped BigOperators
def IsDist (w : Bool → Bool → ℝ) : Prop := (∀ a b, 0 ≤ w a b) ∧ ∑ a, ∑ b, w a b = 1
def IsBox {U V : Type} (R : U → V → Bool → Bool → ℝ) : Prop :=
  (∀ u v, IsDist (R u v)) ∧ (∀ u v v' a, ∑ b, R u v a b = ∑ b, R u v' a b) ∧
    ∀ u u' v b, ∑ a, R u v a b = ∑ a, R u' v a b
def Succ {X Y : Type} (W : X → Y → Bool → Bool → ℝ) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, if xor a b = f x y then W x y a b else 0
-- [REPAIR] Classical one-bit communication is modeled by resource-using local/mixed/box protocols, not an arbitrary no-signaling joint W injected for free.
inductive ResourceProtocol {U V : Type} (R : U → V → Bool → Bool → ℝ) : {X Y : Type} → (X → Y → Bool → Bool → ℝ) → Prop where
| localStep {X Y : Type} (A : X → Bool) (B : Y → Bool) :
    ResourceProtocol R (fun x y a b => (if A x = a then (1 : ℝ) else 0) * (if B y = b then (1 : ℝ) else 0))
| mixStep {X Y Ω : Type} (s : Finset Ω) (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω ∈ s, μ ω = 1)
    (P : Ω → X → Y → Bool → Bool → ℝ) (hP : ∀ ω ∈ s, ResourceProtocol R (P ω)) :
    ResourceProtocol R (fun x y a b => ∑ ω ∈ s, μ ω * P ω x y a b)
| boxStep {X Y : Type} (u : X → U) (v : Y → V)
    (P : (X × Bool) → (Y × Bool) → Bool → Bool → ℝ) (hP : ResourceProtocol R P) :
    ResourceProtocol R (fun x y a b => ∑ a', ∑ b', R (u x) (v y) a' b' * P (x,a') (y,b') a b)
def ResourceBiasAt {U V X Y : Type} (R : U → V → Bool → Bool → ℝ) (f : X → Y → Bool) (t : ℝ) : Prop :=
  ∃ W : X → Y → Bool → Bool → ℝ, ResourceProtocol R W ∧ ∀ x y, t ≤ Succ W f x y
def ResourceOneBitAt {U V X Y : Type} (R : U → V → Bool → Bool → ℝ) (f : X → Y → Bool) (t : ℝ) : Prop :=
  ∃ W : X → Y → Bool → Bool → ℝ, ∃ guess : X → Bool → Bool → Bool,
    ResourceProtocol R W ∧ ∀ x y, t ≤ ∑ a, ∑ msg, if guess x a msg = f x y then W x y a msg else 0
def ResourceBias (R : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∃ t : ℝ, 1 / 2 < t ∧ ∀ (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool) → Bool), ResourceBiasAt R f t
def NLBApprox (R : Bool → Bool → Bool → Bool → ℝ) (p : ℝ) : Prop :=
  IsBox R ∧ ∀ u v, p ≤ Succ R (fun u v => u && v) u v
-- [REPAIR] Lemma 2 keeps the same world resource R across distributed bias and one-bit communication; Bob transmits his output and Alice xors it.
-- [REPAIR] Carrier generalization: state the lemma for arbitrary resource/input types U,V,X,Y (finite X,Y); instantiating the paper's finite input strings recovers its domains.
def claim_2 : Prop :=
  ∀ (U V : Type) (R : U → V → Bool → Bool → ℝ), IsBox R →
    ∀ (X Y : Type) (f : X → Y → Bool) (t : ℝ), 1 / 2 < t → ResourceBiasAt R f t → ResourceOneBitAt R f t
theorem prove_claim_2 : claim_2 := by
  intro U V R hR X Y f t ht ⟨W, hw, hs⟩
  exact ⟨W, fun x a msg => xor a msg, hw, by intro x y; simpa [Succ] using hs x y⟩
-- [REPAIR] Theorem 1 records the stronger intermediate fact in its proof: uniform bounded bias for every f without communication using R; Lemma 2 then implies trivial one-bit CC.
def claim_6 : Prop :=
  ∀ p : ℝ, (3 + Real.sqrt 6) / 6 < p → p ≤ 1 →
    ∀ R : Bool → Bool → Bool → Bool → ℝ, NLBApprox R p → ResourceBias R

end Audit.A9630
