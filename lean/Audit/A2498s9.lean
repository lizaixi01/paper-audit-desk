import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s9

def wt {F : Type} {n : ℕ} [Zero F] [DecidableEq F] (v : Fin n → F) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => v i ≠ 0)).card

def vecCap {F : Type} {n : ℕ} [Zero F] [DecidableEq F] (a b : Fin n → F) : Fin n → F :=
  fun i => if a i = b i ∧ a i ≠ 0 then a i else 0

def claim_1 : Prop :=
  ∀ (q n : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    IsPrimePow q → Fintype.card F = q →
    ∀ (a b : Fin n → F),
      (q - 1) * (wt a + wt b) =
        ((Finset.univ : Finset F).erase 0).sum (fun c => wt (fun i => a i + c * b i)) +
          q * ((Finset.univ : Finset F).erase 0).sum (fun c => wt (vecCap (fun i => c * a i) b))

end Audit.A2498s9
