import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s54

def setMinusNat (A : Set ℕ) (n : ℕ) : Set ℕ :=
  { m | m + n ∈ A }

def setMinusUltrafilter (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  { n | setMinusNat A n ∈ p }

def ultrafilterPlus (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind fun n => q.map fun m => n + m

def ultrafilterLimit (p : Ultrafilter ℕ) (Φ : ℕ → Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind Φ

def claim_1 : Prop :=
  ∀ (p q : Ultrafilter ℕ) (A : Set ℕ),
    (A ∈ ultrafilterPlus p q ↔ setMinusUltrafilter A q ∈ p) ∧
    ultrafilterPlus p q =
      ultrafilterLimit p (fun n =>
        ultrafilterLimit q (fun m => (pure (n + m) : Ultrafilter ℕ)))

end Audit.A3307s54
