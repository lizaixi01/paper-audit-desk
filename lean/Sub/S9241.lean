import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9241

open MeasureTheory Set
open Audit.A7667

theorem prove_claim_4 : Audit.A7667.claim_4 := by
  intro d D C T g _ _ hg

  have key : ∀ (S : Score D) (h : D → D), Function.LeftInverse h g →
      (consistent univ C T S → consistent (range g) C (relabel g T) (fun x => S (h x))) ∧
      (strictScore univ C T S → strictScore (range g) C (relabel g T) (fun x => S (h x))) := by
    intro S h hh
    have hrisk : ∀ (μ : Measure D) (a : D),
        risk (fun x => S (h x)) μ (g a) = risk S μ a := by
      intro μ a
      simp only [risk, hh a]
    constructor
    · intro hcons μ hμ t' ht' x' hx'
      obtain ⟨t, ht, rfl⟩ := ht'
      obtain ⟨x, rfl⟩ := hx'
      rw [hrisk μ t, hrisk μ x]
      exact hcons μ hμ t ht x (mem_univ x)
    · intro hstrict
      constructor
      · intro μ hμ t' ht' x' hx'
        obtain ⟨t, ht, rfl⟩ := ht'
        obtain ⟨x, rfl⟩ := hx'
        rw [hrisk μ t, hrisk μ x]
        exact hstrict.1 μ hμ t ht x (mem_univ x)
      · intro μ hμ t' ht' x' hx' heq
        obtain ⟨t, ht, rfl⟩ := ht'
        obtain ⟨x, rfl⟩ := hx'
        rw [hrisk μ t, hrisk μ x] at heq
        exact ⟨x, hstrict.2 μ hμ t ht x (mem_univ x) heq, rfl⟩
  constructor
  · intro hel
    obtain ⟨hfunc, S, hscoring, hstrict⟩ := hel

    classical
    set h : D → D := fun x => if hx : ∃ a, g a = x then Classical.choose hx else x with hh_def
    have hh : Function.LeftInverse h g := by
      intro a
      have hex : ∃ b, g b = g a := ⟨a, rfl⟩
      show (if hx : ∃ b, g b = g a then Classical.choose hx else g a) = a
      split
      · rename_i hx
        exact hg (Classical.choose_spec hx)
      · rename_i hx
        exact absurd hex hx
    refine ⟨?_, fun x => S (h x), ?_, (key S h hh).2 hstrict⟩
    · intro μ hμ
      obtain ⟨hne, -⟩ := hfunc μ hμ
      exact ⟨hne.image g, image_subset_range g (T μ)⟩
    · intro x _
      exact hscoring (h x) (mem_univ (h x))
  · intro S h hscoring hh
    exact key S h hh

end Sub.S9241
