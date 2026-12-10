import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1724

def spectralSimple {n : Nat} (g : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun u =>
    !(g u u) && (List.finRange n).all (fun v => g u v == g v u)

def spectralReach {n : Nat} (g : Fin n → Fin n → Bool) (start : Fin n) :
    Nat → List (Fin n)
  | 0 => [start]
  | steps + 1 =>
    let seen := spectralReach g start steps
    (List.finRange n).filter (fun v => seen.contains v || seen.any (fun u => g u v))

def spectralConnected {n : Nat} (g : Fin n → Fin n → Bool) : Bool :=
  n != 0 && (List.finRange n).all (fun u => (spectralReach g u (n - 1)).length == n)

def spectralSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | u :: vs =>
    let tails := spectralSubsets vs
    tails ++ tails.map (fun t => u :: t)

def spectralCliqueNumber {n : Nat} (g : Fin n → Fin n → Bool) : Nat :=
  (spectralSubsets (List.finRange n)).foldl
    (fun cur vs => if vs.all (fun u => vs.all (fun v => (u == v) || g u v)) then
      max cur vs.length else cur) 0

def spectralBipartite {n : Nat} (g : Fin n → Fin n → Bool) : Bool :=
  (List.range (2 ^ n)).any (fun mask =>
    (List.finRange n).all (fun u =>
      (List.finRange n).all (fun v => !(g u v) || (mask.testBit u.val != mask.testBit v.val))))

def claim_1 : Prop :=
  ∀ (n : Nat) (g : Fin n → Fin n → Bool),
    spectralSimple g = true →
    spectralConnected g = true →
    spectralCliqueNumber g = 2 →
    spectralBipartite g = true

def signlessForm {n : Nat} (g : Fin n → Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ((List.finRange n).map (fun u =>
    (((List.finRange n).filter (fun v => decide (u.val < v.val) && g u v)).map
      (fun v => (x u + x v) ^ 2)).sum)).sum

def signlessNormSq {n : Nat} (x : Fin n → ℝ) : ℝ :=
  ((List.finRange n).map (fun v => x v ^ 2)).sum

def signlessMax {n : Nat} (g : Fin n → Fin n → Bool) (q : ℝ) : Prop :=
  (∀ x, signlessForm g x ≤ q * signlessNormSq x) ∧
  ∃ x, 0 < signlessNormSq x ∧ signlessForm g x = q * signlessNormSq x

def claim_2 : Prop :=
  ∀ (n : Nat) (g : Fin n → Fin n → Bool) (w : Nat) (q : ℝ),
    spectralSimple g = true →
    spectralConnected g = true →
    spectralCliqueNumber g = w →
    3 ≤ w →
    signlessMax g q →
    let wr : ℝ := w
    (2*wr - 1 + Real.sqrt (4*wr^2 - 12*wr + 17)) / 2 ≤ q

end Audit.A1724
