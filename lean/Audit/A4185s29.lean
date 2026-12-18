import Mathlib
import Mathlib.Computability.TuringMachine.PostTuringMachine

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4185s29

def candidateBits (width x : ℕ) : List (Option Bool) :=
  (List.range width).map fun j => some (x.testBit j)

def wordBits {N m q : ℕ} (r : Fin N → Fin m → Fin q) : List (Option Bool) :=
  (List.ofFn fun i => (List.ofFn fun j =>
    candidateBits ((q - 1).log2 + 1) (r i j).val).flatten).flatten

def claim_1 : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε R : ℝ, 0 < ε → 0 < R → R < 1 →
    ∃ s : ℕ, ∃ M : Turing.TM0.Machine (Option Bool) (Fin (s+1)),
    ∀ L : ℕ, ∃ N m k q : ℕ, L ≤ N ∧ 0 < N ∧ 0 < m ∧
    N = (q-1)/m ∧ k < N*m ∧ R * (N*m : ℕ) ≤ ((k+1 : ℕ) : ℝ) ∧
    (q : ℝ)^m ≤ ((N : ℝ)/ε^2)^(a/ε^2) ∧
    ∃ field : Field (Fin q), ∃ γ : Fin q, IsPrimitiveRoot γ (q-1) ∧ γ ≠ 0 ∧
    ∀ r : Fin N → Fin m → Fin q,
    let enc := fun (f : Fin (k+1) → Fin q) (i : Fin N) (j : Fin m) =>
      ∑ d, f d * (γ ^ (i.val*m+j.val)) ^ d.val
    let bound := ((N : ℝ)/ε^2)^(b * Real.log (1/R)/ε)
    ∃ out : List (Fin (k+1) → Fin q), out.Nodup ∧
      (∀ f, f ∈ out ↔ ((Finset.univ.filter (fun i => enc f i ≠ r i)).card : ℝ)
        ≤ (1-R-ε)*N) ∧ (out.length : ℝ) ≤ bound ∧
      ∃ t : ℕ, (t : ℝ) ≤ bound ∧ ∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (s+1)),
        (fun c => Option.bind c (Turing.TM0.step M))^[t]
          (some (Turing.TM0.init (wordBits r))) = some cfg ∧
        Turing.TM0.step M cfg = none ∧
        cfg.Tape.right₀ = (Turing.Tape.mk₁ ((out.map fun f =>
          (List.ofFn fun d => candidateBits ((q-1).log2+1) (f d).val).flatten).flatten)).right₀

end Audit.A4185s29
