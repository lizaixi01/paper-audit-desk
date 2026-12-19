import Mathlib
import Audit.A5825
import Audit.A5825s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5825s16

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5825.claim_16 ↔ Audit.A5825s16.claim_1 := by
  classical
  constructor
  · intro h n c k
    let Gc : SimpleGraph (Fin n) :=
      { Adj := fun u v => u ≠ v ∧ c u = c v
        symm := by
          constructor
          intro u v huv
          exact ⟨fun e => huv.1 e.symm, huv.2.symm⟩
        loopless := by
          constructor
          intro u hu
          exact hu.1 rfl }
    have hwalk : ∀ {a b : Fin n} (p : Gc.Walk a b), c a = c b := by
      intro a b p
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        have hadj' : _ ≠ _ ∧ c _ = c _ := hadj
        exact hadj'.2.trans ih
    have hreach : ∀ v u : Fin n, Gc.Reachable v u ↔ c v = c u := by
      intro v u
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        exact hwalk p
      · intro hcu
        by_cases huv : u = v
        · subst huv
          exact ⟨SimpleGraph.Walk.nil⟩
        · have hadj : Gc.Adj v u := ⟨fun hh => huv hh.symm, hcu⟩
          exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
    have hcomp : ∀ v : Fin n, Audit.A5825.compSize Gc v = Audit.A5825s16.csize c v := by
      intro v
      let e : {u : Fin n // Gc.Reachable v u} ≃ {u : Fin n // c u = c v} :=
        ⟨fun u => ⟨u.1, ((hreach v u.1).mp u.2).symm⟩, fun u => ⟨u.1, (hreach v u.1).mpr u.2.symm⟩, fun u => Subtype.ext rfl, fun u => Subtype.ext rfl⟩
      calc Audit.A5825.compSize Gc v = Nat.card {u : Fin n // c u = c v} := Nat.card_congr e
        _ = Audit.A5825s16.csize c v := by simp [Audit.A5825s16.csize, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq := h n Gc k
    have hNle : Audit.A5825.Nleof Gc k = Audit.A5825s16.Nle k c := by simp [Audit.A5825.Nleof, Audit.A5825s16.Nle, hcomp]
    have hNge : Audit.A5825.Ngeof Gc (k + 1) = Audit.A5825s16.Nge (k + 1) c := by simp [Audit.A5825.Ngeof, Audit.A5825s16.Nge, hcomp]
    rw [← hNle, ← hNge]
    exact heq
  · intro h n G k
    have hex : ∀ v : Fin n, ∃ m : Fin n, G.Reachable v m ∧ ∀ u : Fin n, G.Reachable v u → m ≤ u := by
      intro v
      let s : Finset (Fin n) := Finset.univ.filter (fun u => G.Reachable v u)
      have hs : s.Nonempty := by
        refine ⟨v, ?_⟩
        simp [s]
      refine ⟨s.min' hs, ?_, ?_⟩
      · have hm := Finset.min'_mem s hs
        simpa [s] using hm
      · intro u hu
        exact Finset.min'_le s u (by simp [s, hu])
    choose cG hcG using hex
    have hcG_reach : ∀ v : Fin n, G.Reachable v (cG v) := fun v => (hcG v).1
    have hcG_min : ∀ v u : Fin n, G.Reachable v u → cG v ≤ u := fun v u hu => (hcG v).2 u hu
    have hkey : ∀ v u : Fin n, cG u = cG v ↔ G.Reachable v u := by
      intro v u
      constructor
      · intro heq
        have h1 := hcG_reach u
        rw [heq] at h1
        exact (hcG_reach v).trans h1.symm
      · intro hr
        apply le_antisymm
        · exact hcG_min u (cG v) (hr.symm.trans (hcG_reach v))
        · exact hcG_min v (cG u) (hr.trans (hcG_reach u))
    have hcomp : ∀ v : Fin n, Audit.A5825s16.csize cG v = Audit.A5825.compSize G v := by
      intro v
      let e : {u : Fin n // G.Reachable v u} ≃ {u : Fin n // cG u = cG v} :=
        ⟨fun u => ⟨u.1, (hkey v u.1).mpr u.2⟩, fun u => ⟨u.1, (hkey v u.1).mp u.2⟩, fun u => Subtype.ext rfl, fun u => Subtype.ext rfl⟩
      calc Audit.A5825s16.csize cG v = Nat.card {u : Fin n // cG u = cG v} := by simp [Audit.A5825s16.csize, Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ = Nat.card {u : Fin n // G.Reachable v u} := Nat.card_congr e.symm
        _ = Audit.A5825.compSize G v := rfl
    have heq := h cG k
    have hNle : Audit.A5825s16.Nle k cG = Audit.A5825.Nleof G k := by simp [Audit.A5825s16.Nle, Audit.A5825.Nleof, hcomp]
    have hNge : Audit.A5825s16.Nge (k + 1) cG = Audit.A5825.Ngeof G (k + 1) := by simp [Audit.A5825s16.Nge, Audit.A5825.Ngeof, hcomp]
    rw [← hNle, ← hNge]
    exact heq

end Sub.S5825s16
