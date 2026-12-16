import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s5

def stackedDet {F : Type} [Field F] {m n r b K : ℕ}
    (Mm : Fin K → Matrix (Fin m) (Fin n) F) (x : Fin K → F)
    (Cmat : Matrix (Fin r) (Fin n) F) (j : Fin b → Fin m)
    (J : Finset (Fin n)) (hJ : J.card = r + b) : F :=
  Matrix.det (fun i : Fin (r + b) => fun t : Fin (r + b) =>
    let col := J.orderEmbOfFin hJ t
    if h : i.val < b then
      ∑ s : Fin K, x s * Mm s (j ⟨i.val, h⟩) col
    else
      Cmat ⟨i.val - b, by omega⟩ col)

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] {m n r b K : ℕ}
    (Mm : Fin K → Matrix (Fin m) (Fin n) F) (x : Fin K → F)
    (Cmat : Matrix (Fin r) (Fin n) F),
    2 ≤ b →
    ∀ S : (Fin b → Fin m) → F,
      (∀ (σ : Equiv.Perm (Fin b)) (j : Fin b → Fin m), S (j ∘ σ) = S j) →
      ∀ (J : Finset (Fin n)) (hJ : J.card = r + b),
        ∑ j : Fin b → Fin m, S j * stackedDet Mm x Cmat j J hJ = 0

end Audit.A3137s5
