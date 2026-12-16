import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s3

def IsFreeBasis {G : Type*} [Group G] (S : Set G) : Prop :=
  Function.Bijective (FreeGroup.lift (fun x : S => (x : G)))

noncomputable def subgroupRank (k : ℕ) (J : Subgroup (FreeGroup (Fin k))) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ S : Finset J, IsFreeBasis (S : Set J) ∧ (S.card : ℕ∞) = n}

def IsPrimitiveIn (k : ℕ) (w : FreeGroup (Fin k)) (J : Subgroup (FreeGroup (Fin k))) : Prop :=
  ∃ h : w ∈ J, ∃ S : Set J, IsFreeBasis S ∧ (⟨w, h⟩ : J) ∈ S

noncomputable def primRank (k : ℕ) (w : FreeGroup (Fin k)) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ J : Subgroup (FreeGroup (Fin k)),
    w ∈ J ∧ ¬ IsPrimitiveIn k w J ∧ subgroupRank k J = r}

def letterWords (k t : ℕ) : Set (List (FreeGroup (Fin k))) :=
  {l | l.length = t ∧
    ∀ a ∈ l, (∃ i : Fin k, a = FreeGroup.of i) ∨ (∃ i : Fin k, a = (FreeGroup.of i)⁻¹)}

noncomputable def b (k : ℕ) (m : ℕ∞) (t : ℕ) : ℕ :=
  {l ∈ letterWords k t | primRank k l.prod = m}.ncard

noncomputable def growthRate (k : ℕ) (m : ℕ) : ℝ :=
  if 2 * (m : ℝ) - 1 ≤ Real.sqrt (2 * (k : ℝ) - 1) then
    2 * Real.sqrt (2 * (k : ℝ) - 1)
  else
    2 * (m : ℝ) - 1 + (2 * (k : ℝ) - 1) / (2 * (m : ℝ) - 1)

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Filter.Tendsto (fun t : ℕ => ((b k 0 (2 * t) : ℝ) ^ (1 / (2 * (t : ℝ)))))
      Filter.atTop (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1))) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ k →
      Filter.Tendsto (fun t : ℕ => ((b k (m : ℕ∞) t : ℝ) ^ (1 / (t : ℝ))))
        Filter.atTop (nhds (growthRate k m))) ∧
    Filter.Tendsto (fun t : ℕ => ((b k ⊤ t : ℝ) ^ (1 / (t : ℝ))))
      Filter.atTop (nhds (2 * (k : ℝ) - 2 + 2 / (2 * (k : ℝ) - 3)))

end Audit.A3041s3
