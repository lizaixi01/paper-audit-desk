import Mathlib
import Audit.A2214
import Audit.A2214s2

set_option autoImplicit false

namespace Sub.S2214s2

theorem solution : Audit.A2214.claim_2 ↔ Audit.A2214s2.claim_1 := by
  have key : ∀ x : ℤ, Audit.A2214.pseudoFrobeniusH x ↔ x ∈ Audit.A2214s2.PFnum := by
    intro x
    unfold Audit.A2214.pseudoFrobeniusH Audit.A2214.semigroupH Audit.A2214s2.PFnum Audit.A2214s2.Hnum
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨hx1, ?_⟩
      intro h hh hne
      apply hx2 h _ hh
      obtain ⟨a, b, c, d, hh_eq⟩ := hh
      have hge : (0 : ℤ) ≤ 5 * (a : ℤ) + 8 * (b : ℤ) + 11 * (c : ℤ) + 12 * (d : ℤ) := by positivity
      omega
    · intro hx
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨hx1, ?_⟩
      intro h hpos hh
      exact hx2 h hh (by omega)
  constructor
  · intro h
    have h' : ∀ n : ℤ, n ∈ ([6, 7, 11] : List ℤ) ↔ Audit.A2214.pseudoFrobeniusH n := h
    show Audit.A2214s2.PFnum = {6, 7, 11}
    ext x
    constructor
    · intro hxmem
      have hpseudo := (key x).mpr hxmem
      have hlist := (h' x).mpr hpseudo
      simpa using hlist
    · intro hxmem
      have hlist : x ∈ ([6, 7, 11] : List ℤ) := by simpa using hxmem
      have hpseudo := (h' x).mp hlist
      exact (key x).mp hpseudo
  · intro hset
    have hset' : Audit.A2214s2.PFnum = {6, 7, 11} := hset
    show ∀ n : ℤ, n ∈ ([6, 7, 11] : List ℤ) ↔ Audit.A2214.pseudoFrobeniusH n
    intro x
    constructor
    · intro hlist
      have hxset : x ∈ ({6, 7, 11} : Set ℤ) := by simpa using hlist
      have hxmem : x ∈ Audit.A2214s2.PFnum := by
        rw [hset']
        exact hxset
      exact (key x).mpr hxmem
    · intro hpseudo
      have hxmem : x ∈ Audit.A2214s2.PFnum := (key x).mp hpseudo
      rw [hset'] at hxmem
      simpa using hxmem

end Sub.S2214s2
