import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s8

noncomputable def hammWeight {F : Type*} [Field F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Function.support c).ncard

def codeMDS (F : Type*) [Field F] (n k : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  ∃ d : ℕ, d = n + 1 - k ∧
    (∀ c ∈ C, c = 0 ∨ d ≤ hammWeight c) ∧
    ∃ c ∈ C, c ≠ 0 ∧ hammWeight c = d

def codeSelfDual (F : Type*) [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c : Fin n → F, (c ∈ C ↔ ∀ x ∈ C, (∑ i : Fin n, c i * x i) = 0)

noncomputable def tgrsCode (F : Type*) [Field F] (n k t h : ℕ) (α v : Fin n → F) (η : F) :
    Submodule F (Fin n → F) :=
  Submodule.span F
    { w | ∃ a : ℕ → F,
        w = fun j => v j * ((∑ i ∈ Finset.range k, a i * (α j) ^ i) +
          η * a h * (α j) ^ (k - 1 + t)) }

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F]
    (t s m : ℕ)
    (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    (hdiv : s ∣ m)
    (hbound : t ≤ 2 ^ (s - 1) - 2)
    (hcard : Nat.card F = 2 ^ m)
    (S : Subfield F)
    (hScard : Nat.card S = 2 ^ s)
    (η : F)
    (hη : η ≠ 0)
    (hηnot : η ∉ S)
    (α : Fin (2 ^ s) → F)
    (hαsub : ∀ i, α i ∈ S)
    (hαenum : ∀ x : F, x ∈ S → ∃ i, α i = x)
    (hαdistinct : ∀ i j : Fin (2 ^ s), i ≠ j → α i ≠ α j)
    (v : Fin (2 ^ s) → F)
    (hvdef : ∀ i : Fin (2 ^ s),
      v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (m - 1))),
    codeSelfDual F (tgrsCode F (2 ^ s) (2 ^ (s - 1)) t (2 ^ (s - 1) - t) α v η) ∧
      codeMDS F (2 ^ s) (2 ^ (s - 1))
        (tgrsCode F (2 ^ s) (2 ^ (s - 1)) t (2 ^ (s - 1) - t) α v η)

end Audit.A3782s8
