import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4063s1

open scoped Classical

noncomputable def mixedEntry (u v : Prop) : ℂ :=
  if u then (if v then 1 else Complex.I) else (if v then -Complex.I else 0)

noncomputable def adjacency {n : ℕ} (D : Fin n → Fin n → Prop) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x y => mixedEntry (D x y) (D y x)

def reversed {n : ℕ} (D : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun x y => D y x

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ D : Fin n → Fin n → Prop, (∀ v, ¬ D v v) →
    (adjacency D).charpoly = (adjacency (reversed D)).charpoly

end Audit.A4063s1
