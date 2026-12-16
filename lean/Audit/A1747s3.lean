import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1747s3

def octPos (n : ℕ) (u : Fin (6 * n + 2)) : ℕ :=
  if u.val < 3 * n + 1 then u.val else u.val - (3 * n + 1)

def octSide (n : ℕ) (u : Fin (6 * n + 2)) : Bool :=
  decide (u.val < 3 * n + 1)

def octAdj (n : ℕ) (u v : Fin (6 * n + 2)) : Prop :=
  (octSide n u = octSide n v ∧ Nat.dist (octPos n u) (octPos n v) = 1) ∨
    (octSide n u ≠ octSide n v ∧
      (Nat.dist (octPos n u) (octPos n v) = 1 ∨
        (octPos n u = octPos n v ∧ octPos n u % 3 = 0)))

theorem octAdj_symm (n : ℕ) (u v : Fin (6 * n + 2)) :
    octAdj n u v → octAdj n v u := by
  intro h
  unfold octAdj at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1.symm, ?_⟩
    rw [Nat.dist_comm]
    exact h2
  · right
    refine ⟨fun hb => h1 hb.symm, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · left
      rw [Nat.dist_comm]
      exact h2
    · right
      refine ⟨h2.symm, ?_⟩
      rw [← h2]
      exact h3

theorem octAdj_irrefl (n : ℕ) (u : Fin (6 * n + 2)) :
    ¬ octAdj n u u := by
  intro h
  unfold octAdj at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · simp at h2
  · exact h1 rfl

instance octDecidable (n : ℕ) (u v : Fin (6 * n + 2)) : Decidable (octAdj n u v) := by
  unfold octAdj
  infer_instance

def OnGraph (n : ℕ) : SimpleGraph (Fin (6 * n + 2)) where
  Adj u v := octAdj n u v
  symm := ⟨fun {u v} h => octAdj_symm n u v h⟩
  loopless := ⟨fun u h => octAdj_irrefl n u h⟩

def degOn (n : ℕ) (i : Fin (6 * n + 2)) : ℕ :=
  (Finset.univ.filter (fun j => octAdj n i j)).card

noncomputable def GutOn (n : ℕ) : ℕ :=
  ∑ i : Fin (6 * n + 2),
    ∑ j ∈ Finset.univ.filter (fun j => i < j),
      degOn n i * degOn n j * (OnGraph n).dist i j

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    GutOn n = 107 + 92 * n + 126 * n ^ 2 + 338 * n ^ 3

end Audit.A1747s3
