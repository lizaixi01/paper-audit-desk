import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2670s8

def hsiTensor (M N p : ℕ) : Type := Fin M → Fin N → Fin p → ℝ

noncomputable def hsiInner {M N p : ℕ} (X Y : hsiTensor M N p) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, ∑ k : Fin p, X i j k * Y i j k

noncomputable def hsiFroSq {M N p : ℕ} (X : hsiTensor M N p) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, ∑ k : Fin p, (X i j k) ^ 2

noncomputable def hsiL1 {M N p : ℕ} (X : hsiTensor M N p) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, ∑ k : Fin p, |X i j k|

noncomputable def softR (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ else if x < Δ then x + Δ else 0

noncomputable def sSubproblemObj {M N p : ℕ} (lam mu : ℝ) (Y X G : hsiTensor M N p)
    (S : hsiTensor M N p) : ℝ :=
  lam * hsiL1 S
    + hsiInner G (fun i j k => Y i j k - X i j k - S i j k)
    + mu / 2 * hsiFroSq (fun i j k => Y i j k - X i j k - S i j k)

noncomputable def sUpdate {M N p : ℕ} (lam mu : ℝ) (Y X G : hsiTensor M N p) : hsiTensor M N p :=
  fun i j k => softR (lam / mu) (Y i j k - X i j k + G i j k / mu)

def claim_1 : Prop :=
  ∀ (M N p : ℕ) (lam mu : ℝ) (Y X G : hsiTensor M N p),
    0 < lam → 0 < mu →
    ∀ S : hsiTensor M N p,
      sSubproblemObj lam mu Y X G (sUpdate lam mu Y X G) ≤ sSubproblemObj lam mu Y X G S

end Audit.A2670s8
