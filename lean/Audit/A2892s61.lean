import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s61

def mooshineGenerators : Fin 6 → Fin 7 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1],
    ![-22, -6, 2, 2, -2, 2, 0],
    ![44, 12, 28, 4, 4, 0, 0],
    ![-24, 8, 24, 8, 0, 0, 0],
    ![-208, -16, 16, 0, 0, 0, 0],
    ![448, 64, 0, 0, 0, 0, 0]]

def mooshineE2TwoCoeff (k : ℕ) : ℚ :=
  if k = 0 then 1 else
    24 * ((∑ d ∈ Nat.divisors k, (d : ℚ)) -
      if 2 ∣ k then (∑ d ∈ Nat.divisors k, (d : ℚ)) else 0)

def mooshineSeriesCongruence (m : ℕ) (a b : ℕ → ℚ) : Prop :=
  ∀ k, ∃ z : ℤ, a k - b k = (m : ℚ) * z

def mooshineHeadCongruences (H : ℕ → Fin 7 → ℤ) (n : ℕ) : Prop :=
  (H n 5 ≡ H n 6 [ZMOD 2]) ∧
  (H n 4 ≡ 2 * H n 6 - H n 5 [ZMOD 4]) ∧
  (H n 3 ≡ H n 4 + 2 * H n 5 - 2 * H n 6 [ZMOD 8]) ∧
  (H n 2 ≡ 3 * H n 3 + 4 * H n 4 + 2 * H n 5 + 8 * H n 6 [ZMOD 16]) ∧
  (H n 1 ≡ -H n 2 + 4 * H n 3 + 6 * H n 4 - 8 * H n 6 [ZMOD 64]) ∧
  (H n 0 ≡ 7 * H n 1 - 6 * H n 2 + 8 * H n 3 +
    24 * H n 4 + 32 * H n 5 - 64 * H n 6 [ZMOD 1024])

def claim_1 : Prop :=
  ∀ (H : ℕ → Fin 7 → ℤ)
    (f e2Two : Fin 7 → ℕ → ℚ)
    (h0 : Fin 7 → ℕ) (N : Fin 7 → ℕ),
    (∀ k, h0 k ∣ N k ∧ N k = 16) →
    (∀ n : ℕ, mooshineHeadCongruences H n) ∧
    (∀ v : Fin 7 → ℤ,
      (∃ a : Fin 6 → ℤ,
        v = fun i => ∑ j, a j * mooshineGenerators j i) →
      ∀ n : ℕ, 1024 ∣ ∑ i, v i * H n i) ∧
    mooshineSeriesCongruence 4
      (fun k => 2 * f 5 k) (fun k => 2 * f 6 k + e2Two 0 k) ∧
    mooshineSeriesCongruence 4
      (fun k => f 4 k) (fun k => 2 * f 6 k - f 5 k) ∧
    mooshineSeriesCongruence 8
      (fun k => f 3 k) (fun k => f 4 k + 2 * f 5 k - 2 * f 6 k) ∧
    mooshineSeriesCongruence 16
      (fun k => f 2 k)
      (fun k => 3 * f 3 k + 4 * f 4 k + 2 * f 5 k + 8 * f 6 k + 8 * e2Two 0 k) ∧
    mooshineSeriesCongruence 64
      (fun k => f 1 k) (fun k => -f 2 k + 4 * f 3 k + 6 * f 4 k - 8 * f 6 k) ∧
    mooshineSeriesCongruence 1024
      (fun k => 7 * f 1 k - 6 * f 2 k + 8 * f 3 k +
        24 * f 4 k + 32 * f 5 k - 64 * f 6 k)
      (fun _ => 0) ∧
    (∀ k, e2Two k = fun _ => mooshineE2TwoCoeff k)

end Audit.A2892s61
