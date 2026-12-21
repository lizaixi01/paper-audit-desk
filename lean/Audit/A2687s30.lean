import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s30

structure GCDGraph : Type where
  mu : ℕ → ℝ
  mu_nonneg : ∀ n, 0 ≤ mu n
  V : Finset ℕ
  W : Finset ℕ
  V_pos : ∀ v ∈ V, 0 < v
  W_pos : ∀ w ∈ W, 0 < w
  E : Finset (ℕ × ℕ)
  E_sub : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W
  P : Set ℕ
  P_prime : ∀ p ∈ P, Nat.Prime p
  f : ℕ → ℕ
  g : ℕ → ℕ
  dvd_V : ∀ p ∈ P, ∀ v ∈ V, p ^ f p ∣ v
  dvd_W : ∀ p ∈ P, ∀ w ∈ W, p ^ g p ∣ w
  exact_gcd : ∀ p ∈ P, ∀ e ∈ E,
    p ^ min (f p) (g p) ∣ Nat.gcd e.1 e.2 ∧ ¬ p ^ (min (f p) (g p) + 1) ∣ Nat.gcd e.1 e.2
  exact_V_of_ne : ∀ p ∈ P, f p ≠ g p → ∀ v ∈ V,
    p ^ f p ∣ v ∧ ¬ p ^ (f p + 1) ∣ v
  exact_W_of_ne : ∀ p ∈ P, f p ≠ g p → ∀ w ∈ W,
    p ^ g p ∣ w ∧ ¬ p ^ (g p + 1) ∣ w

def muSet (mu : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  S.sum mu

def muPairSet (mu : ℕ → ℝ) (S : Finset (ℕ × ℕ)) : ℝ :=
  S.sum (fun e => mu e.1 * mu e.2)

noncomputable def edgeDensity (G : GCDGraph) : ℝ :=
  if 0 < muSet G.mu G.V ∧ 0 < muSet G.mu G.W then
    muPairSet G.mu G.E / (muSet G.mu G.V * muSet G.mu G.W)
  else
    0

noncomputable def qualityFactor (G : GCDGraph) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (Int.natAbs ((G.f p : ℤ) - (G.g p : ℤ))) /
    ((1 - (if G.f p = G.g p ∧ 1 ≤ G.f p then (1 : ℝ) / (p : ℝ) else 0)) ^ 2 *
      (1 - (1 : ℝ) / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)

noncomputable def quality (G : GCDGraph) : ℝ :=
  (edgeDensity G) ^ 10 * muSet G.mu G.V * muSet G.mu G.W *
    tprod (fun p : {x : ℕ // x ∈ G.P} => qualityFactor G p.1)

def claim_1 : Prop :=
  ∀ (G : GCDGraph),
    0 < muSet G.mu G.V →
    0 < muSet G.mu G.W →
    quality G =
      (muPairSet G.mu G.E) ^ 10 / ((muSet G.mu G.V) ^ 9 * (muSet G.mu G.W) ^ 9) *
        tprod (fun p : {x : ℕ // x ∈ G.P} => qualityFactor G p.1)

end Audit.A2687s30
