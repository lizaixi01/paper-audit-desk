import Mathlib
import Audit.A9203

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9647

theorem prove_claim_1 : Audit.A9203.claim_1 := by
  intro G _ _ H
  constructor
  · rintro ⟨S, h1S, hSinv, hS⟩
    refine ⟨S ∪ {1}, Or.inr rfl, ?_, ?_⟩
    · intro t ht
      rcases ht with ht | ht
      · exact Or.inl (hSinv t ht)
      · have : t = 1 := ht
        subst this
        exact Or.inr (by simp)
    · intro g
      obtain ⟨h, ⟨hhH, hh⟩, huniq⟩ := hS g⁻¹
      have hex : ∃ t, t ∈ S ∪ {1} ∧ t * g⁻¹ ∈ H := by
        rcases hh with hh | hh
        · refine ⟨1, Or.inr rfl, ?_⟩
          have : (1 : G) * g⁻¹ = h := by rw [one_mul, ← hh]
          rw [this]
          exact hhH
        · refine ⟨(g⁻¹ * h⁻¹)⁻¹, Or.inl (hSinv _ hh), ?_⟩
          have heq : (g⁻¹ * h⁻¹)⁻¹ * g⁻¹ = h := by group
          rw [heq]
          exact hhH
      obtain ⟨t₀, ht₀T, ht₀H⟩ := hex
      refine ⟨t₀, ⟨ht₀T, ht₀H⟩, ?_⟩
      intro t ht
      obtain ⟨htT, htH⟩ := ht
      have key : ∀ u : G, u ∈ S ∪ {1} → u * g⁻¹ ∈ H →
          (u * g⁻¹) ∈ H ∧ (g⁻¹ = u * g⁻¹ ∨ g⁻¹ * (u * g⁻¹)⁻¹ ∈ S) := by
        intro u huT huH
        refine ⟨huH, ?_⟩
        rcases huT with huS | hu1
        · right
          have heq : g⁻¹ * (u * g⁻¹)⁻¹ = u⁻¹ := by group
          rw [heq]
          exact hSinv u huS
        · left
          have : u = 1 := hu1
          subst this
          simp
      have h1 := huniq (t * g⁻¹) (key t htT htH)
      have h2 := huniq (t₀ * g⁻¹) (key t₀ ht₀T ht₀H)
      have : t * g⁻¹ = t₀ * g⁻¹ := h1.trans h2.symm
      exact mul_right_cancel this
  · rintro ⟨T, h1T, hTinv, hT⟩
    refine ⟨T \ {1}, ?_, ?_, ?_⟩
    · intro hcon
      exact hcon.2 rfl
    · intro s hs
      obtain ⟨hsT, hs1⟩ := hs
      refine ⟨hTinv s hsT, ?_⟩
      intro hcon
      apply hs1
      have : s⁻¹ = 1 := hcon
      have : s = 1 := by
        have := congrArg Inv.inv this
        simpa using this
      exact this
    · intro g
      obtain ⟨t, ⟨htT, htH⟩, huniq⟩ := hT g⁻¹
      have htH' : t * g ∈ H := by
        have := htH
        rwa [inv_inv] at this
      have hex : ∃ h, h ∈ H ∧ (g = h ∨ g * h⁻¹ ∈ T \ {1}) := by
        refine ⟨t * g, htH', ?_⟩
        by_cases ht1 : t = 1
        · left
          rw [ht1, one_mul]
        · right
          have heq : g * (t * g)⁻¹ = t⁻¹ := by group
          rw [heq]
          refine ⟨hTinv t htT, ?_⟩
          intro hcon
          apply ht1
          have : t⁻¹ = 1 := hcon
          have := congrArg Inv.inv this
          simpa using this
      obtain ⟨h₀, hh₀H, hh₀g⟩ := hex
      refine ⟨h₀, ⟨hh₀H, hh₀g⟩, ?_⟩
      intro h hh
      obtain ⟨hhH, hhg⟩ := hh
      have key : ∀ u : G, u ∈ H → (g = u ∨ g * u⁻¹ ∈ T \ {1}) →
          (u * g⁻¹) ∈ T ∧ (u * g⁻¹) * (g⁻¹)⁻¹ ∈ H := by
        intro u huH hu
        constructor
        · rcases hu with hu | hu
          · have heq : u * g⁻¹ = 1 := by rw [← hu]; group
            rw [heq]
            exact h1T
          · have heq : u * g⁻¹ = (g * u⁻¹)⁻¹ := by group
            rw [heq]
            exact hTinv _ hu.1
        · have heq : (u * g⁻¹) * (g⁻¹)⁻¹ = u := by group
          rw [heq]
          exact huH
      have h1 := huniq (h * g⁻¹) (key h hhH hhg)
      have h2 := huniq (h₀ * g⁻¹) (key h₀ hh₀H hh₀g)
      have : h * g⁻¹ = h₀ * g⁻¹ := h1.trans h2.symm
      exact mul_right_cancel this

end Sub.S9647
