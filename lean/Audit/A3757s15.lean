import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s15

def neighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

def neighborCountIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  ((Finset.univ.filter (G.Adj v)).filter (fun u => u ∈ S)).card

def remainingNeighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  ((Finset.univ.filter (G.Adj v)).filter (fun u => u ∉ S)).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : Nonempty V)
    (Δ : ℕ) (hΔ : ∀ v : V, neighborCount G v ≤ Δ)
    (w : V) (hw : neighborCount G w = Δ)
    (lam : ℝ) (hlam : 0 < lam),
    let V1 : Finset V := Finset.univ.filter (fun v => G.dist w v = 1)
    let V2 : Finset V := Finset.univ.filter (fun v => G.dist w v = 2)
    let d : V → ℕ := fun v => neighborCount G v
    let f : V → ℕ := fun v => remainingNeighborCount G V1 v
    (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((d v : ℝ)⁻¹)) +
      lam * (∏ v ∈ V2,
        (((f v : ℝ) + 1) * lam + 1) ^ (((f v : ℝ) + 1)⁻¹) /
        (((d v : ℝ) + 1) * lam + 1) ^ (((d v : ℝ) + 1)⁻¹)) ≥
    (((Δ : ℝ) + 1) * lam + 1) ^ (((Δ : ℝ) + 1)⁻¹) *
      (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((d v : ℝ)⁻¹))

end Audit.A3757s15
