import Mathlib
import Audit.A3307
import Audit.A3307s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s1

open Filter Audit.A3307

private theorem window_mem (n : ℕ) (x : ℕ+) :
    x ∈ prefixN n ↔ x ∈ Set.Icc (1 : ℕ+) (Nat.succPNat n) := by
  change x ∈ (Finset.range (n+1)).image Nat.succPNat ↔ _
  rw [Finset.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    change 1 ≤ i + 1 ∧ i + 1 ≤ n + 1
    omega
  · rintro ⟨l, r⟩
    change 1 ≤ (x : ℕ) at l
    change (x : ℕ) ≤ n + 1 at r
    refine ⟨(x : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Subtype.ext
    change (x : ℕ) - 1 + 1 = (x : ℕ)
    omega

private theorem agree (A : Set ℕ+) :
    upperD prefixN A = Audit.A3307s1.upperDensity A := by
  classical
  unfold upperD Audit.A3307s1.upperDensity
  let e := OrderIso.pnatIsoNat.symm
  let u := fun N : ℕ+ => ((A ∩ Set.Icc (1 : ℕ+) N).ncard : ℝ) / ((N : ℕ) : ℝ)
  have eq : (fun i => proportion A (prefixN i)) = u ∘ e := by
    funext n
    have h : (↑((prefixN n).filter (· ∈ A)) : Set ℕ+) =
        A ∩ Set.Icc (1 : ℕ+) (Nat.succPNat n) := by
      ext x
      rw [Finset.mem_coe, Finset.mem_filter, window_mem, Set.mem_inter_iff, and_comm]
    have hsize : (prefixN n).card = n + 1 := by
      change ((Finset.range (n+1)).image Nat.succPNat).card = _
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      exact Nat.succ.inj (congrArg (fun y : ℕ+ => (y : ℕ)) hab)
    change proportion A (prefixN n) = ((A ∩ Set.Icc (1 : ℕ+) (Nat.succPNat n)).ncard : ℝ) / ((n+1 : ℕ) : ℝ)
    unfold proportion
    rw [← h, Set.ncard_coe_finset, hsize]
  rw [eq, limsup_comp, e.map_atTop]

theorem solution : Audit.A3307.claim_1 ↔ Audit.A3307s1.claim_1 := by
  constructor
  · intro h A hd
    obtain ⟨B,C,b,c,H⟩ := h A ((agree A).symm ▸ hd)
    refine ⟨B,C,b,c,?_⟩
    rintro _ ⟨i,hi,j,hj,rfl⟩
    exact H i hi j hj
  · intro h A hd
    obtain ⟨B,C,b,c,H⟩ := h A (by rw [agree] at hd; exact hd)
    exact ⟨B,C,b,c,fun i hi j hj => H ⟨i,hi,j,hj,rfl⟩⟩

end Sub.S3307s1
