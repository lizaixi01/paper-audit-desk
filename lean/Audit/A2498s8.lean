import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s8

open Classical

noncomputable def vecSupport {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def hammingWt {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (vecSupport v).card

noncomputable def vecInter {F : Type} [Zero F] {n : ℕ} (a b : Fin n → F) : Fin n → F :=
  fun i => if a i = b i ∧ a i ≠ 0 then a i else 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F),
    (vecSupport b ⊆ vecSupport a ↔
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecInter (c • a) b) = b) ∧
    ((∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), vecInter (c • a) b) = b ↔
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), hammingWt (vecInter (c • a) b)) = hammingWt b)

end Audit.A2498s8
