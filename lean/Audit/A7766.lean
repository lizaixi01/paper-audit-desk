import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7766

open scoped Classical

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨by norm_num⟩

abbrev F2m (m : ℕ) := GaloisField 2 m

noncomputable instance (m : ℕ) : Fintype (F2m m) := Fintype.ofFinite (F2m m)

noncomputable def tr2 {m : ℕ} (x : F2m m) : ZMod 2 :=
  Algebra.trace (ZMod 2) (F2m m) x

def APN {F : Type} [Field F] [Finite F] (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → ∀ y : F,
    Nat.card {x : F // f (x + a) + f x = y} = 0 ∨
    Nat.card {x : F // f (x + a) + f x = y} = 2

def claim_1 : Prop :=
  ∀ (m i : ℕ), 4 ≤ m → Even m → Nat.gcd m i = 1 →
    APN (F := F2m m) (fun x : F2m m =>
      x ^ (2 ^ i + 1) +
        (x ^ (2 ^ i) + x + 1) *
          (algebraMap (ZMod 2) (F2m m) (tr2 (x ^ (2 ^ i + 1)))))

end Audit.A7766
