import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s1

structure GlobalParameters where
  p : Nat
  e : Nat
  m : Nat
  k : Nat
  s : Nat
  q : Nat
  p_prime : Nat.Prime p
  p_odd : p ≠ 2
  m_pos : 0 < m
  k_pos : 0 < k
  e_eq_gcd : e = Nat.gcd m k
  s_eq : s = m / e
  s_odd : s % 2 = 1
  s_at_least_three : 3 ≤ s
  q_eq : q = p ^ e

noncomputable def magnitude (q : Nat) (s : Nat) (r : Nat) : ℝ :=
  (q : ℝ) ^ ((s : ℝ) - (r : ℝ) / 2)

structure QuadraticFormData (g : GlobalParameters)
    (P F L : Type)
    [Field P] [Field F] [Field L]
    [Fintype P] [Fintype F] [Fintype L]
    [DecidableEq F] where
  cardP : Nat.card P = g.p
  cardF : Nat.card F = g.q
  cardL : Nat.card L = g.q ^ g.s
  pi_element : L
  pi_ne_zero : pi_element ≠ 0
  pi_generates : ∀ x : L, x ≠ 0 → ∃ i : Nat, pi_element ^ i = x
  coordinates : L ≃ (Fin g.s → F)
  f : L → F
  coefficients : Fin g.s → Fin g.s → F
  f_eq : ∀ x : L,
    f x =
      ∑ i : Fin g.s, ∑ j : Fin g.s,
        if i ≤ j then
          coefficients i j * (coordinates x i) * (coordinates x j)
        else
          0
  radical : Set L
  radical_eq : radical =
    {x : L | ∀ z : L, f (x + z) - f x - f z = 0}
  r : Nat
  rank_card : Nat.card radical = g.q ^ (g.s - r)
  diagonal_coefficients : Fin r → F
  diagonal_nonzero : ∀ i : Fin r, diagonal_coefficients i ≠ 0
  delta : F
  delta_eq : delta =
    if r = 0 then 1 else ∏ i : Fin r, diagonal_coefficients i
  trace : F → P
  trace_zero : trace 0 = 0
  trace_add : ∀ x y : F, trace (x + y) = trace x + trace y
  eta : F → Complex
  eta_zero : eta 0 = 0
  eta_mul : ∀ x y : F, eta (x * y) = eta x * eta y
  eta_ne_zero_square : ∀ x : F, x ≠ 0 → eta x * eta x = 1
  eta_square : ∀ x : F, x ≠ 0 → eta x = 1 ↔ IsSquare x
  eta_nonsquare : ∀ x : F, x ≠ 0 → eta x = -1 ↔ ¬ IsSquare x
  zeta : P → Complex
  zeta_zero : zeta 0 = 1
  zeta_add : ∀ x y : P, zeta (x + y) = zeta x * zeta y
  zeta_pth_power : ∀ x : P, zeta x ^ g.p = 1
  zeta_primitive : ∀ x : P, x ≠ 0 → zeta x ≠ 1

def claim_1 : Prop :=
  ∀ (g : GlobalParameters)
    (P F L : Type)
    [Field P] [Field F] [Field L]
    [Fintype P] [Fintype F] [Fintype L]
    [DecidableEq F]
    (data : QuadraticFormData g P F L),
    (g.q % 4 = 1 →
      (∑ x : L, data.zeta (data.trace (data.f x))) =
        data.eta data.delta * (magnitude g.q g.s data.r : ℂ))
    ∧
    (g.q % 4 = 3 →
      (∑ x : L, data.zeta (data.trace (data.f x))) =
        data.eta data.delta * (Complex.I ^ data.r) * (magnitude g.q g.s data.r : ℂ))

end Audit.A3473s1
