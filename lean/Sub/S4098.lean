import Audit.A4063
import Audit.A4063s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4098

open Audit.A4063 Audit.A4063s2
open scoped Classical
open Finset

theorem entry_range (x : ℂ) : permittedEntry x ↔ ∃ a : Fin 3, tv a = x := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨a,rfl⟩
    fin_cases a <;> simp [permittedEntry,tv]


theorem opposite_expand (x y z : ℂ) :
    ((x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = Complex.I ∧ z = -Complex.I) ∨
      (x = 0 ∧ y = -Complex.I ∧ z = Complex.I) ∨ (x = Complex.I ∧ y = 0 ∧ z = -Complex.I) ∨
      (x = Complex.I ∧ y = -Complex.I ∧ z = 0) ∨ (x = -Complex.I ∧ y = 0 ∧ z = Complex.I) ∨
      (x = -Complex.I ∧ y = Complex.I ∧ z = 0)) ↔
    ((x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ oppositePair y z) ∨
      (y = 0 ∧ oppositePair x z) ∨ (z = 0 ∧ oppositePair x y)) := by
  constructor
  · rintro (h|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
    · exact .inl h
    · exact .inr (.inl ⟨a,.inl ⟨b,c⟩⟩)
    · exact .inr (.inl ⟨a,.inr ⟨b,c⟩⟩)
    · exact .inr (.inr (.inl ⟨b,.inl ⟨a,c⟩⟩))
    · exact .inr (.inr (.inr ⟨c,.inl ⟨a,b⟩⟩))
    · exact .inr (.inr (.inl ⟨b,.inr ⟨a,c⟩⟩))
    · exact .inr (.inr (.inr ⟨c,.inr ⟨a,b⟩⟩))
  · unfold oppositePair
    rintro (h|⟨a,⟨b,c⟩|⟨b,c⟩⟩|⟨b,⟨a,c⟩|⟨a,c⟩⟩|⟨c,⟨a,b⟩|⟨a,b⟩⟩)
    · exact .inl h
    · exact .inr (.inl ⟨a,b,c⟩)
    · exact .inr (.inr (.inl ⟨a,b,c⟩))
    · exact .inr (.inr (.inr (.inl ⟨a,b,c⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,c⟩)))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨a,b,c⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨a,b,c⟩)))))

theorem solution : Audit.A4063.claim_2 ↔ Audit.A4063s2.claim_1 := by
  constructor
  · intro h x y z hx hy hz
    obtain ⟨a,rfl⟩ := (entry_range x).mp hx
    obtain ⟨b,rfl⟩ := (entry_range y).mp hy
    obtain ⟨c,rfl⟩ := (entry_range z).mp hz
    exact (h a b c).trans (opposite_expand _ _ _)
  · intro h a b c
    have ht (i : Fin 3) := (entry_range (tv i)).mpr ⟨i,rfl⟩
    exact (h _ _ _ (ht a) (ht b) (ht c)).trans (opposite_expand _ _ _).symm

end Sub.S4098
