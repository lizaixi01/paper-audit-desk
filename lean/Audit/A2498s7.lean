import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s7

def hammingWeightZMod (q m : ℕ) (u : Fin m → ZMod q) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => u r ≠ 0)).card

def cyclicDotProduct (q : ℕ) {m : ℕ} (u v : Fin m → ZMod q) : ZMod q :=
  Finset.univ.sum (fun r : Fin m => u r * v r)

def krawtchouk (q t x m : ℕ) : ℂ :=
  (Finset.range (t + 1)).sum (fun j : ℕ =>
    (-1 : ℂ) ^ j * ((q - 1 : ℕ) : ℂ) ^ (t - j) *
      (Nat.choose x j : ℂ) * (Nat.choose (m - x) (t - j) : ℂ))

def claim_1 : Prop :=
  ∀ (q m i t : ℕ) (hq : q ≠ 0) (hm : 0 < m)
    (ζ : ℂ) (u : Fin m → ZMod q),
    IsPrimitiveRoot ζ q →
    hammingWeightZMod q m u = i →
    letI : NeZero q := ⟨hq⟩
    (Finset.univ.filter (fun v : Fin m → ZMod q =>
        hammingWeightZMod q m v = t)).sum
      (fun v : Fin m → ZMod q => ζ ^ (cyclicDotProduct q u v).val) =
      krawtchouk q t i m

end Audit.A2498s7
