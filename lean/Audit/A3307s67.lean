import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s67

open Classical

noncomputable def IsFolnerSequence (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧
  ∀ m : Nat,
    Filter.Tendsto
      (fun N =>
        ((((Phi N).image (fun x => x + m)) \ (Phi N) ∪
          (Phi N) \ ((Phi N).image (fun x => x + m))).card : ℝ) /
        ((Phi N).card : ℝ))
      Filter.atTop (nhds 0)

def IsUltrafilterOnNat (p : Set (Set Nat)) : Prop :=
  p.Nonempty ∧
  (∀ A B, A ∈ p → B ∈ p → A ∩ B ∈ p) ∧
  (∀ A B, A ∈ p → A ⊆ B → B ∈ p) ∧
  (∀ A : Set Nat, A ∈ p ↔ Aᶜ ∉ p)

noncomputable def upperdens (Phi : Nat → Finset Nat) (A : Set Nat) : ℝ :=
  Filter.limsup
    (fun N =>
      (((Phi N).filter (fun n => n ∈ A)).card : ℝ) / ((Phi N).card : ℝ))
    Filter.atTop

def IsPhiEssential (Phi : Nat → Finset Nat) (p : Set (Set Nat)) : Prop :=
  IsUltrafilterOnNat p ∧
  ∀ E : Set Nat, E ∈ p → upperdens Phi E > 0

def claim_1 : Prop :=
  ∀ (Phi : Nat → Finset Nat) (p : Set (Set Nat)),
    IsUltrafilterOnNat p →
    IsFolnerSequence Phi →
    (IsPhiEssential Phi p ↔
      ∀ E : Set Nat, E ∈ p → upperdens Phi E > 0)

end Audit.A3307s67
