import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Data.Set.Function

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s51

def simpleBoundedNeighbors (V : Type) (d : ℕ) (N : V → Finset V) : Prop :=
  (∀ i : V, i ∉ N i) ∧
  (∀ i j : V, j ∈ N i ↔ i ∈ N j) ∧
  (∀ i : V, (N i).card ≤ d)

def coversByNeighbors (V W : Type) (N : V → Finset V) (M : W → Finset W)
    (π : W → V) : Prop :=
  Function.Surjective π ∧
  ∀ x : W, Set.BijOn π (↑(M x) : Set W) (↑(N (π x)) : Set V)

def graphGreenRows (V : Type) (d : ℕ) (N : V → Finset V) (z : ℂ)
    (G : V → V → ℂ) : Prop :=
  ∀ i : V,
    Summable (fun k : V => Complex.normSq (G i k)) ∧
    1 + z * G i i = (∑ k ∈ N i, G i k) / (Real.sqrt ((d : ℝ) - 1) : ℂ) ∧
    ∀ j : V, j ≠ i →
      z * G i j = (∑ k ∈ N j, G i k) / (Real.sqrt ((d : ℝ) - 1) : ℂ)

def claim_1 : Prop :=
  ∀ (V W : Type) (d : ℕ) (N : V → Finset V) (M : W → Finset W)
    (π : W → V) (z : ℂ) (G : V → V → ℂ) (T : W → W → ℂ),
    1 < d → 0 < z.im →
    simpleBoundedNeighbors V d N → simpleBoundedNeighbors W d M →
    coversByNeighbors V W N M π →
    graphGreenRows V d N z G → graphGreenRows W d M z T →
    ∀ (i : V) (x : W), π x = i →
      (∀ j : V, Summable (fun y : {y : W // π y = j} => T x y.val)) →
      ∀ j : V, G i j = ∑' y : {y : W // π y = j}, T x y.val

end Audit.A11319s51
