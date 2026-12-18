import Audit.A3475
import Audit.A3475s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s18

theorem at_least_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (f : K → K) (c : K) : 1 ≤ Audit.A3475s18.maxSolutions f c := by
  unfold Audit.A3475s18.maxSolutions
  let z : K × K := (0, f (0 + 0) - c * f 0)
  have hx : (0 : K) ∈ Finset.univ.filter (fun x => f (x + z.1) - c * f x = z.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact (Finset.one_le_card.mpr ⟨0,hx⟩).trans
    (Finset.le_sup (f := fun ab : K × K =>
      (Finset.univ.filter (fun x => f (x + ab.1) - c * f x = ab.2)).card)
      (Finset.mem_univ z))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3475.claim_18 ↔ Audit.A3475s18.claim_1 := by
  unfold Audit.A3475.claim_18 Audit.A3475s18.claim_1
  constructor
  · intro h K _ _ _ hK w hw c hc
    dsimp only
    intro hs
    obtain ⟨H0,H2⟩ := h K hK w c hw hc hs
    refine ⟨?_,H2⟩
    intro h0
    exact le_antisymm (H0 h0) (at_least_one (Audit.A3475s18.examplePolynomial w) c)
  · intro h K _ _ _ hK w c hw hc
    dsimp only
    intro hs
    obtain ⟨H0,H2⟩ := h K hK w hw c hc hs
    exact ⟨fun h0 => le_of_eq (H0 h0),H2⟩

end Sub.S3475s18
