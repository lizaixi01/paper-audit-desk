import Mathlib
import Audit.A3526
import Audit.A3526s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s26

theorem solution : Audit.A3526.claim_26 ↔ Audit.A3526s26.claim_1 := by
  have h1 : ∀ F : Finset (Finset ℕ),
      Audit.A3526.matchNum F = Audit.A3526s26.matchingNumber F := by
    intro F
    have h : F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
        = F.powerset.filter Audit.A3526s26.IsMatching :=
      Finset.filter_congr (fun _ _ => Iff.rfl)
    calc Audit.A3526.matchNum F
        = (F.powerset.filter
            (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card := rfl
      _ = (F.powerset.filter Audit.A3526s26.IsMatching).sup Finset.card := by rw [h]
      _ = Audit.A3526s26.matchingNumber F := rfl
  have h2 : ∀ n k s : ℕ, Audit.A3526.emcMax n k s = Audit.A3526s26.mFun n k s := by
    intro n k s
    calc Audit.A3526.emcMax n k s
        = (((Finset.Icc 1 n).powersetCard k).powerset.filter
            (fun F => Audit.A3526.matchNum F < s + 1)).sup Finset.card := rfl
      _ = (((Finset.Icc 1 n).powersetCard k).powerset.filter
            (fun F => Audit.A3526s26.matchingNumber F < s + 1)).sup Finset.card := by
          congr 1
          apply Finset.filter_congr
          intro F _
          rw [h1 F]
      _ = Audit.A3526s26.mFun n k s := rfl
  constructor
  · intro h n k s hk
    obtain ⟨hn, hk0, hs0, hks⟩ := hk
    have h3 := h n k s hk0 hs0 hks
    rw [h2 n k s] at h3
    exact h3
  · intro h n k s hk0 hs0 hks
    have hpos : 0 < k * (s + 1) := Nat.mul_pos hk0 (Nat.succ_pos s)
    have hn : 0 < n := lt_of_lt_of_le hpos hks
    have h3 := h n k s ⟨hn, hk0, hs0, hks⟩
    rw [h2 n k s]
    exact h3

end Sub.S3526s26
