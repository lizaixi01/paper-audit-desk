import Mathlib
import Audit.A2924
import Audit.A2924s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s9

open Audit.A2924
open Audit.A2924s9

private theorem bound_nonneg (n : ℕ) : 0 ≤ improvedBound n := by
  by_cases h : n = 0
  · simp [h, improvedBound]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold improvedBound
  linarith [Real.log_le_sub_one_of_pos hp]

private theorem relabel {n : ℕ} {C D : Type} [DecidableEq C] [DecidableEq D]
    (f : Fin n × Fin n → C) (g : Fin n × Fin n → D)
    (same : ∀ p q, g p = g q ↔ f p = f q)
    (h : ∀ a, ((Finset.univ.filter (fun p => f p = a)).card : ℝ) ≤ improvedBound n) :
    ∀ b, ((Finset.univ.filter (fun p => g p = b)).card : ℝ) ≤ improvedBound n := by
  intro b
  by_cases hb : ∃ q, g q = b
  · obtain ⟨q,rfl⟩ := hb
    simpa only [same] using h (f q)
  · have he : (Finset.univ.filter (fun p => g p = b)) = ∅ := by
      ext p
      simp [show g p ≠ b from fun e => hb ⟨p,e⟩]
    simpa [he] using bound_nonneg n

private theorem normBound (n : ℕ) : improvedBound n = (n : ℝ) - Real.log n / 85 := by
  unfold improvedBound
  ring

theorem solution : Audit.A2924.claim_9 ↔ Audit.A2924s9.claim_1 := by
  constructor
  · intro h N
    obtain ⟨n,hn,m,g,hg,ht⟩ := h N
    let e := Fintype.equivFin (Fin m ⊕ (Fin n × Fin n))
    let A := fun i j => (e (g (i,j))).val
    have hs (p q : Fin n × Fin n) : A p.1 p.2 = A q.1 q.2 ↔ g p = g q :=
      ⟨fun h' => e.injective (Fin.ext h'), fun h' => congrArg (fun x => (e x).val) h'⟩
    refine ⟨n,hn,A,?_,?_⟩
    · exact relabel g (fun p => A p.1 p.2) hs (by simpa only [normBound] using hg)
    · rintro ⟨T,⟨hr,hc,hsym⟩,hT⟩
      apply ht
      refine ⟨T,hT,?_,?_,?_⟩
      · intro p hp q hq h'
        exact hr p hp q hq h'
      · intro p hp q hq h'
        exact hc p hp q hq h'
      · intro p hp q hq h'
        exact hsym p hp q hq ((hs p q).mpr h')
  · intro h N
    obtain ⟨n,hn,A,hb,ht⟩ := h N
    let f := fun p : Fin n × Fin n => A p.1 p.2
    let e := Fintype.equivFin (Set.range f)
    let g := fun p => (Sum.inl (e (Set.rangeFactorization f p)) :
      Fin (Fintype.card (Set.range f)) ⊕ (Fin n × Fin n))
    have hs (p q) : g p = g q ↔ f p = f q := by
      constructor
      · intro he
        exact congrArg Subtype.val (e.injective (Sum.inl.inj he))
      · intro he
        unfold g
        exact congrArg Sum.inl (congrArg e (Subtype.ext he))
    refine ⟨n,hn,_,g,?_,?_⟩
    · simpa only [normBound] using relabel f g hs hb
    · rintro ⟨T,hT,hr,hc,hg⟩
      apply ht
      exact ⟨T,⟨fun _ hp _ hq e' => hr hp hq e', fun _ hp _ hq e' => hc hp hq e',
        fun p hp q hq e' => hg hp hq ((hs p q).mpr e')⟩,hT⟩

end Sub.S2924s9
