import Mathlib
import Audit.A5117
import Audit.A5117s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6168

open Audit Finset
private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

private theorem families (m q : ℕ) :
    partitionFamilies m q = A5117.parts univ q := by
  ext P
  simp only [partitionFamilies, mem_filter, mem_univ, true_and, A5117.parts,
    powerset_univ]
  constructor
  · rintro ⟨hc, hn, hd, he⟩
    refine ⟨hc, hn, fun i _ => ?_⟩
    obtain ⟨B, hb, hi⟩ := he i
    refine ⟨B, ⟨hb, hi⟩, fun D hD => ?_⟩
    exact by_contra fun h => disjoint_left.mp (hd D hD.1 B hb h) hD.2 hi
  · rintro ⟨hc, hn, he⟩
    refine ⟨hc, hn, ?_, fun i => (he i trivial).exists⟩
    intro A ha B hb h
    exact disjoint_left.mpr fun i hi hj => h ((he i trivial).unique ⟨ha,hi⟩ ⟨hb,hj⟩)

theorem solution : A5117.claim_3 ↔ A5117s3.claim_1 := by
  classical
  have eq (m p n : ℕ) (x : Fin m → ℂ) : A5117.markedTerm univ p n x =
      (∑ P ∈ partitionFamilies m p,
        ∑ B ∈ P.filter (fun B => n ≤ B.card),
          (Nat.choose B.card n : ℂ) *
            (∑ i ∈ B, x i) ^ (B.card - n) *
            ∏ C ∈ P.filter (fun C => C ≠ B),
              (∑ i ∈ C, x i) ^ (C.card - 1)) := by
    rw [A5117.markedTerm, families]
    refine sum_congr rfl fun P _ => sum_congr rfl fun B _ => ?_
    congr 1
    refine prod_congr ?_ (fun _ _ => rfl)
    ext; simp [and_comm]
  constructor
  · intro h m p hp hp' n hn hn' x
    exact (eq m p n x).symm.trans (h m p n hp hp' hn hn' x)
  · intro h m p n hp hp' hn hn' x
    exact (eq m p n x).trans (h m p hp hp' n hn hn' x)

end Sub.S6168
