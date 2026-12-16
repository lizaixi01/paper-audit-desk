import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s49

open Filter

open Classical in
noncomputable def deltaD (n d : ℕ) (ff : Set (Finset (Fin n))) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = d ∧
    c = {F : Finset (Fin n) | F ∈ ff ∧ S ⊆ F}.ncard}

open Classical in
noncomputable def isFracMatch (n : ℕ) (ff : Set (Finset (Fin n))) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ F ∈ ff, 0 ≤ w F ∧ w F ≤ 1) ∧
  ∀ v : Fin n,
    (∑ F ∈ Finset.univ, if F ∈ ff ∧ v ∈ F then w F else 0) ≤ 1

open Classical in
noncomputable def sizeW (n : ℕ) (ff : Set (Finset (Fin n))) (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ F ∈ Finset.univ, if F ∈ ff then w F else 0

open Classical in
noncomputable def nuStar (n : ℕ) (ff : Set (Finset (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset (Fin n) → ℝ, isFracMatch n ff w ∧ r = sizeW n ff w}

open Classical in
noncomputable def mstarD (n k d s : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ ff : Set (Finset (Fin n)),
    (∀ F ∈ ff, F.card = k) ∧ nuStar n ff < (s : ℝ) + 1 ∧ c = deltaD n d ff}

open Classical in
noncomputable def cstar (k d : ℕ) (y : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ =>
    (mstarD n k d (Nat.floor (y * (n : ℝ))) : ℝ) /
      ((Nat.choose (n - d) (k - d)) : ℝ)) Filter.atTop

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (k d : ℕ), d ≤ k - 1 →
    ∀ x : ℝ, 0 ≤ x → x < 1 / (k : ℝ) →
      ∀ ε : ℝ, 0 < ε → x + ε < 1 / (k : ℝ) →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ ff : Set (Finset (Fin n)), (∀ F ∈ ff, F.card = k) →
            (deltaD n d ff : ℝ) >
              (cstar k d (x + ε) + ε) * ((Nat.choose (n - d) (k - d)) : ℝ) →
            ∃ R : ℕ → Finset (Fin n),
              ∃ ov or : ℕ → ℝ,
                Tendsto ov atTop (nhds 0) ∧ Tendsto or atTop (nhds 0) ∧
                (∀ v : Fin n,
                  ({i : ℕ | i < Nat.ceil ((n : ℝ) ^ (11 / 10)) ∧ v ∈ R i}.ncard : ℝ) =
                    (1 + ov n) * (n : ℝ) ^ (1 / 5)) ∧
                (∀ u v : Fin n, u ≠ v →
                  {i : ℕ | i < Nat.ceil ((n : ℝ) ^ (11 / 10)) ∧
                    u ∈ R i ∧ v ∈ R i}.ncard ≤ 2) ∧
                (∀ F ∈ ff,
                  {i : ℕ | i < Nat.ceil ((n : ℝ) ^ (11 / 10)) ∧ F ⊆ R i}.ncard ≤ 1) ∧
                (∀ i : ℕ, i < Nat.ceil ((n : ℝ) ^ (11 / 10)) →
                  ((R i).card : ℝ) = (1 + or n) * (n : ℝ) ^ (1 / 10)) ∧
                (∀ i : ℕ, i < Nat.ceil ((n : ℝ) ^ (11 / 10)) →
                  (deltaD n d {F : Finset (Fin n) | F ∈ ff ∧ F ⊆ R i} : ℝ) ≥
                    (cstar k d (x + ε) + ε / 2) *
                      ((Nat.choose ((R i).card - d) (k - d)) : ℝ))

end Audit.A3526s49
