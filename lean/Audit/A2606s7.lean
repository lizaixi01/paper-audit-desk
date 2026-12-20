import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s7

open scoped BigOperators Matrix

def signed {ι : Type} (W : Matrix ι ι ℤ) : Prop := ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1
def weighing {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℤ) (k : ℕ) : Prop :=
  signed W ∧ W*W.transpose = (k:ℤ) • (1 : Matrix ι ι ℤ)
def latin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))
def extra {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun i j => W i.2 j.1 * W j.2 i.1
def fromLatin {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (L : Fin n → Fin n → Fin n) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun i j => W i.2 (L i.1 j.1) * W j.2 (L i.1 j.1)
def claim_1 : Prop := ∀ (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (L : Fin n → Fin n → Fin n),
  weighing W k → latin L → weighing (extra W) k ∧
    ∃ m : ℕ, ∃ U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ,
      k*k = m*m ∧ weighing U (k*k) ∧ (extra W)*(fromLatin W L).transpose = (m:ℤ) • U

end Audit.A2606s7
