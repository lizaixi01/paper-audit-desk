import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s13

noncomputable def leeWeightZ4 (a : ZMod 4) : ℕ :=
  if a = 0 then 0 else if a = 1 then 1 else if a = 2 then 2 else 1

noncomputable def grayZ4 (a : ZMod 4) : ZMod 2 × ZMod 2 :=
  if a = 0 then (0, 0) else if a = 1 then (0, 1) else if a = 2 then (1, 1) else (1, 0)

noncomputable def shiftPart (n : ℕ) (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun i => v ⟨(i.val + n - 1) % n, by
    have hn : 0 < n := by
      by_contra h
      push_neg at h
      have h0 : n = 0 := Nat.eq_zero_of_le_zero h
      subst h0
      exact Fin.elim0 i
    exact Nat.mod_lt _ hn⟩

noncomputable def xStar115 (c : (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)) :
    (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4) :=
  (shiftPart 1 c.1, shiftPart 15 c.2)

noncomputable def gen115 : (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4) :=
  (fun _ => 1, fun i =>
    if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val = 2 then 1
    else if i.val = 3 then 2 else if i.val = 5 then 3 else if i.val = 6 then 3
    else if i.val = 8 then 3 else if i.val = 9 then 3 else if i.val = 10 then 3 else 0)

noncomputable def S3115 : Set ((Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)) :=
  ⋃ i ∈ Finset.range 5, {xStar115^[i] gen115}

noncomputable def C115 : Set ((Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)) :=
  (Submodule.span (ZMod 4) S3115 : Set ((Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)))

noncomputable def leeWt115 (c : (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)) : ℕ :=
  (∑ i : Fin 1, leeWeightZ4 (c.1 i)) + (∑ i : Fin 15, leeWeightZ4 (c.2 i))

noncomputable def gray115 (c : (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)) :
    Fin 32 → ZMod 2 :=
  fun j =>
    if h : j.val < 2 then
      (if j.val = 0 then (grayZ4 (c.1 ⟨0, by decide⟩)).1
        else (grayZ4 (c.1 ⟨0, by decide⟩)).2)
    else
      (if (j.val - 2) % 2 = 0 then
        (grayZ4 (c.2 ⟨(j.val - 2) / 2, by omega⟩)).1
      else
        (grayZ4 (c.2 ⟨(j.val - 2) / 2, by omega⟩)).2)

noncomputable def hammingDist32 (u v : Fin 32 → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

noncomputable def claim_1 : Prop :=
  Set.Finite C115 ∧
  Set.ncard C115 = 4 ^ 5 ∧
  (∀ c ∈ C115, c ≠ (0, 0) → 12 ≤ leeWt115 c) ∧
  (∃ c ∈ C115, leeWt115 c = 12) ∧
  Set.ncard (gray115 '' C115) = 2 ^ 10 ∧
  (∀ u ∈ gray115 '' C115, ∀ v ∈ gray115 '' C115, u ≠ v → 12 ≤ hammingDist32 u v) ∧
  (∃ u ∈ gray115 '' C115, ∃ v ∈ gray115 '' C115, hammingDist32 u v = 12) ∧
  ¬ ∃ (S : Submodule (ZMod 2) (Fin 32 → ZMod 2)), (S : Set (Fin 32 → ZMod 2)) = gray115 '' C115 ∧
  (∀ w : ℕ, Set.ncard {c ∈ C115 | leeWt115 c = w} =
    if w = 0 then 1 else if w = 12 then 240 else if w = 16 then 542
    else if w = 20 then 240 else if w = 32 then 1 else 0)

end Audit.A2504s13
