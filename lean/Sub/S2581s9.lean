import Mathlib
import Audit.A2581
import Audit.A2581s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2581s9

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2581.claim_9 ↔ Audit.A2581s9.claim_1 := by
  have equiv : ∀ (n : ℕ) (f : ℕ → Bool), Audit.A2581.Fn n f ↔ Audit.A2581s9.SatisfiesPythagoreanEncoding n f := by
    intro n f
    constructor
    · intro h a b c ha1 ha2 hb1 hb2 hc1 hc2 hpy
      exact h a b c ⟨⟨ha1, hb1, hc1, hpy⟩, ha2, hb2, hc2⟩
    · intro h a b c ht
      obtain ⟨⟨ha1, hb1, hc1, hpy⟩, ha2, hb2, hc2⟩ := ht
      exact h a b c ha1 ha2 hb1 hb2 hc1 hc2 hpy
  have hcc : ∀ f : ℕ → Bool, Audit.A2581s9.ComplementAssignment (Audit.A2581s9.ComplementAssignment f) = f := by
    intro f
    funext i
    show (!(!(f i))) = f i
    cases f i <;> rfl
  constructor
  · intro h n
    obtain ⟨hswap, hpt⟩ := h n
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (equiv n _).mp ((hswap x).mp ((equiv n x).mpr hx))
    · intro i hi1 hin
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro ⟨x, hx, _⟩
        exact ⟨x, hx⟩
      · intro hex
        obtain ⟨y, hy⟩ := hex
        have hyFn : Audit.A2581.Fn n y := (equiv n y).mpr hy
        obtain ⟨z, hzFn, hzi⟩ := (hpt i hi1 hin).mp ⟨y, hyFn⟩
        exact ⟨z, (equiv n z).mp hzFn, hzi⟩
      · intro x hx
        by_cases hxi : x i = true
        · exact Or.inl hxi
        · refine Or.inr ⟨?_, ?_⟩
          · exact (equiv n _).mp ((hswap x).mp ((equiv n x).mpr hx))
          · have hb : x i = false := by
              cases hval : x i with
              | false => rfl
              | true => exact (hxi hval).elim
            simp [Audit.A2581s9.ComplementAssignment, hb]
  · intro h n
    obtain ⟨hcomp, hpt⟩ := h n
    refine ⟨?_, ?_⟩
    · intro f
      constructor
      · intro hf
        exact (equiv n _).mpr (hcomp f ((equiv n f).mp hf))
      · intro hf
        apply (equiv n f).mpr
        have hc : Audit.A2581s9.SatisfiesPythagoreanEncoding n (Audit.A2581s9.ComplementAssignment f) := (equiv n _).mp hf
        have hccSat := hcomp _ hc
        rwa [hcc f] at hccSat
    · intro i hi1 hin
      obtain ⟨hiff, _⟩ := hpt i hi1 hin
      constructor
      · intro hex
        obtain ⟨y, hyFn⟩ := hex
        have hySat : Audit.A2581s9.SatisfiesPythagoreanEncoding n y := (equiv n y).mp hyFn
        obtain ⟨z, hzSat, hzi⟩ := hiff.mpr ⟨y, hySat⟩
        exact ⟨z, (equiv n z).mpr hzSat, hzi⟩
      · rintro ⟨y, hyFn, _⟩
        exact ⟨y, hyFn⟩

end Sub.S2581s9
