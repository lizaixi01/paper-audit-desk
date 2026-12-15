import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s6

noncomputable def uSeq (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (α i - α j)⁻¹

noncomputable def sigmaSeq (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (i : ℤ) : F :=
  if _h : 0 ≤ i ∧ i ≤ (n : ℤ) - 1 then
    (-1 : F) ^ (n - i.toNat) *
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = n - i.toNat),
        ∏ l ∈ s, α l
  else 0

noncomputable def tgrsCode (F : Type) [Field F] (n k t h : ℕ) (α v : Fin n → F) (η : F) :
    Set (Fin n → F) :=
  {c | ∃ a : ℕ → F, ∀ j : Fin n,
    c j = v j * ((∑ i ∈ Finset.range k, a i * α j ^ i) + η * a h * α j ^ (k - 1 + t))}

noncomputable def dualCode (F : Type) [Field F] (n : ℕ) (C : Set (Fin n → F)) :
    Set (Fin n → F) :=
  {c' | ∀ c ∈ C, ∑ i : Fin n, c' i * c i = 0}

def selfDualConds (F : Type) [Field F] (n k t h : ℕ) (α v : Fin n → F) (η : F) : Prop :=
  h + t = k ∧
  (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, (v i) ^ 2 / uSeq F n α i = lam) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaSeq F n α ((n : ℤ) - (m : ℤ)) = 0) ∧
  (2 - η * sigmaSeq F n α ((n : ℤ) - (2 * (t : ℤ) - 1)) = 0)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (α v : Fin n → F) (η : F),
    n = 2 * k → 4 ≤ k → 1 ≤ t → k - 1 + t ≤ n → h < k → k ≤ Fintype.card F →
    η ≠ 0 → Function.Injective α → (∀ i : Fin n, v i ≠ 0) →
    (selfDualConds F n k t h α v η →
      tgrsCode F n k t h α v η = dualCode F n (tgrsCode F n k t h α v η)) ∧
    (t ≤ h → tgrsCode F n k t h α v η = dualCode F n (tgrsCode F n k t h α v η) →
      selfDualConds F n k t h α v η)

end Audit.A3782s6
