import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s1

structure Graph where
  n : ℕ
  m : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n
  noLoop : ∀ e : Fin m, src e ≠ dst e
  connected : ∀ v : Fin n,
    Relation.ReflTransGen
      (fun a b : Fin n =>
        ∃ e : Fin m, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a))
      v v

def Graph.laplacian (G : Graph) : Matrix (Fin G.n) (Fin G.n) ℚ :=
  fun i j =>
    if i = j then
      (Finset.univ.filter (fun e : Fin G.m => G.src e = i ∨ G.dst e = i)).card
    else
      -((Finset.univ.filter (fun e : Fin G.m =>
        (G.src e = i ∧ G.dst e = j) ∨ (G.src e = j ∧ G.dst e = i))).card : ℚ)

def Graph.isGenInverse (G : Graph) (L : Matrix (Fin G.n) (Fin G.n) ℚ) : Prop :=
  G.laplacian * L * G.laplacian = G.laplacian

def Graph.isDiv0 (G : Graph) (D : Fin G.n → ℤ) : Prop :=
  ∑ v : Fin G.n, D v = 0

def Graph.energyPairing (G : Graph) (L : Matrix (Fin G.n) (Fin G.n) ℚ)
    (D₁ D₂ : Fin G.n → ℤ) : ℚ :=
  ∑ i : Fin G.n, ∑ j : Fin G.n, (D₁ i : ℚ) * L i j * (D₂ j : ℚ)

def claim_1 : Prop :=
  ∀ (G : Graph) (L : Matrix (Fin G.n) (Fin G.n) ℚ) (D : Fin G.n → ℤ),
    G.isGenInverse L → G.isDiv0 D →
      0 ≤ G.energyPairing L D D ∧
      (G.energyPairing L D D = 0 ↔ D = 0)

end Audit.A3560s1
