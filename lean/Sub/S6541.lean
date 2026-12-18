import Audit.A3777
import Audit.A3777s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6541

open Audit.A3777 Audit.A3777s3

variable {m n : ℕ}

abbrev Cell (m n : ℕ) := Fin m × Fin n

def edge (e : Cell m n × Cell m n) : Sym2 (Cell m n) := s(e.1,e.2)

def simpD (S : Finset (Cell m n)) (D : Finset (Cell m n × Cell m n)) : Prop :=
  (∀ e ∈ D, e.1 ≠ e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S) ∧
  (∀ e ∈ D, ∀ f ∈ D, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

theorem simpleEq (S : Finset (Cell m n)) (D : Finset (Cell m n × Cell m n))
    (h : ¬ hasC4 S) : simpD S D ↔
    isAugGraph S (D.image edge) ∧ Set.InjOn edge (↑D : Set (Cell m n × Cell m n)) := by
  have memEdge (e : Cell m n × Cell m n) (c : Cell m n) :
      c ∈ edge e ↔ c = e.1 ∨ c = e.2 := Sym2.mem_iff
  have diagEdge (e : Cell m n × Cell m n) :
      (edge e).IsDiag ↔ e.1 = e.2 := Sym2.mk_isDiag_iff
  constructor
  · rintro ⟨valid, separate⟩
    have disj : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ∀ c, c ∈ edge e → c ∉ edge f := by
      intro e he f hf hne c hc hc'
      obtain ⟨h11, h12, h21, h22⟩ := separate e he f hf hne
      rcases (memEdge e c).mp hc with rfl | rfl
      · exact ((memEdge f e.1).mp hc').elim h11 h12
      · exact ((memEdge f e.2).mp hc').elim h21 h22
    refine ⟨⟨h, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      exact fun hd => (valid e he).1 ((diagEdge e).mp hd)
    · intro a ha c hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      rcases (memEdge e c).mp hc with rfl | rfl
      · exact (valid e he).2.1
      · exact (valid e he).2.2
    · intro a ha b hb hne
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
      exact disj e he f hf (fun eq => hne (congrArg edge eq))
    · intro e he f hf eq
      by_contra hne
      have hc : e.1 ∈ edge e := (memEdge e e.1).mpr (.inl rfl)
      exact disj e he f hf hne e.1 hc (eq ▸ hc)
  · rintro ⟨⟨_, nd, outside, disj⟩, inj⟩
    constructor
    · intro e he
      have ha := Finset.mem_image_of_mem edge he
      exact ⟨fun eq => nd _ ha ((diagEdge e).mpr eq),
        outside _ ha _ ((memEdge e e.1).mpr (.inl rfl)),
        outside _ ha _ ((memEdge e e.2).mpr (.inr rfl))⟩
    · intro e he f hf hne
      have sep := disj _ (Finset.mem_image_of_mem edge he) _ (Finset.mem_image_of_mem edge hf)
        (fun eq => hne (inj he hf eq))
      have left := sep e.1 ((memEdge e e.1).mpr (.inl rfl))
      have right := sep e.2 ((memEdge e e.2).mpr (.inr rfl))
      exact ⟨fun eq => left ((memEdge f e.1).mpr (.inl eq)),
        fun eq => left ((memEdge f e.1).mpr (.inr eq)),
        fun eq => right ((memEdge f e.2).mpr (.inl eq)),
        fun eq => right ((memEdge f e.2).mpr (.inr eq))⟩

theorem cyclesEq (S : Finset (Cell m n)) (D : Finset (Cell m n × Cell m n))
    (h : ¬ hasC4 S) :
    (¬ hasGenC4 S (D.image edge)) ↔
    (¬ ∃ (i p : Fin m) (j q : Fin n),
      ((i, j), (p, q)) ∈ D ∧ i ≠ p ∧ j ≠ q ∧
      bipOccupied S D (i, q) ∧ bipOccupied S D (p, j)) ∧
    (¬ ∃ (i p k : Fin m) (j q l : Fin n),
      ((i, j), (p, q)) ∈ D ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
      bipOccupied S D (k, l) ∧ bipOccupied S D (k, j) ∧
      bipOccupied S D (k, q) ∧ bipOccupied S D (i, l) ∧
      bipOccupied S D (p, l)) := by
  have occ (c : Cell m n) :
      (c ∈ S ∨ ∃ e ∈ D.image edge, c ∈ e) ↔ bipOccupied S D c := by
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨e, he, hc⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact ⟨d, hd, (Sym2.mem_iff.mp hc).imp Eq.symm Eq.symm⟩
    · rintro ⟨d, hd, hc⟩
      exact ⟨edge d, Finset.mem_image_of_mem edge hd,
        Sym2.mem_iff.mpr (hc.imp Eq.symm Eq.symm)⟩
  have liftEdge {a b : Cell m n} (he : s(a, b) ∈ D.image edge) :
      (a, b) ∈ D ∨ (b, a) ∈ D := by
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp he
    rcases (Sym2.mk_eq_mk_iff (p := d) (q := (a, b))).mp heq with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  simp only [hasGenC4, occ]
  constructor
  · intro hf
    constructor
    · rintro ⟨i, p, j, q, he, hip, hjq, hiq, hpj⟩
      exact hf (.inr (.inl ⟨i, p, j, q, hip, hjq, Finset.mem_image_of_mem edge he,
        hiq, hpj⟩))
    · rintro ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl⟩
      refine hf (.inr (.inr ⟨i, p, k, j, q, l, Finset.mem_image_of_mem edge he,
        hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, ?_⟩))
      rintro ⟨hip, hjq⟩
      simp [hki, hkp, hlj, hlq, hip, hjq]
  · rintro ⟨h₂, h₃⟩ (hc | hc | hc)
    · exact h hc
    · obtain ⟨i, p, j, q, hip, hjq, he, hiq, hpj⟩ := hc
      rcases liftEdge he with hd | hd
      · exact h₂ ⟨i, p, j, q, hd, hip, hjq, hiq, hpj⟩
      · exact h₂ ⟨p, i, q, j, hd, hip.symm, hjq.symm, hpj, hiq⟩
    · obtain ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩ := hc
      rcases liftEdge he with hd | hd
      · exact h₃ ⟨i, p, k, j, q, l, hd, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl⟩
      · exact h₃ ⟨p, i, k, q, j, l, hd, hkp, hki, hlq, hlj, hkl, hkq, hkj, hpl, hil⟩

def feasible (m n : ℕ) : Set ℕ :=
  {k | ∃ (S : Finset (Cell m n)) (U : Finset (Sym2 (Cell m n))),
    isAugGraph S U ∧ S.card = SimpleGraph.zarankiewicz m n 2 2 ∧
    ¬ hasGenC4 S U ∧ S.card + U.card = k}

theorem counts (k : ℕ) : k ∈ feasible m n ↔ limitedEdgeCount m n k := by
  constructor
  · rintro ⟨S, U, hg, hz, hcy, hcard⟩
    have sur : Function.Surjective (edge (m := m) (n := n)) := Sym2.mk_surjective
    let f := Function.surjInv sur
    have hf : Function.RightInverse f edge := Function.rightInverse_surjInv sur
    let D := U.image f
    have back : D.image edge = U := by
      simp only [D, Finset.image_image, show edge ∘ f = id from funext hf, Finset.image_id]
    have inj : Set.InjOn edge (↑D : Set (Cell m n × Cell m n)) := by
      intro a ha b hb hab
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hf x, hf y] at hab
      exact congrArg f hab
    have hs := (simpleEq S D hg.1).mpr ⟨by rw [back]; exact hg, inj⟩
    have hc := (cyclesEq S D hg.1).mp (by rw [back]; exact hcy)
    have hm := (thm3_1_aux1 (m := m) (n := n) S.card).mp hz.ge
    refine ⟨S, D, ⟨hg.1, hm, hs.1, hs.2, hc⟩, ?_⟩
    rw [← Finset.card_image_of_injOn inj, back]
    exact hcard
  · rintro ⟨S, D, ⟨hc, hm, hs, hd, hcy⟩, hk⟩
    obtain ⟨hg, inj⟩ := (simpleEq S D hc).mp ⟨hs, hd⟩
    refine ⟨S, D.image edge, hg, ?_, (cyclesEq S D hc).mpr hcy, ?_⟩
    · exact le_antisymm ((thm3_1_aux1 _).mp le_rfl S hc) ((thm3_1_aux1 _).mpr hm)
    · rw [Finset.card_image_of_injOn inj]
      exact hk

theorem eqMaximum (t : ℕ) (ht : 0 < t) :
    zL m n = t ↔ limitedMaximum m n t := by
  change sSup (feasible m n) = t ↔ _
  have bound : BddAbove (feasible m n) := thm3_1_aux5 m n
  constructor
  · intro e
    have ne : (feasible m n).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he, csSup_empty] at e
      exact ht.ne e
    rw [← e]
    exact ⟨(counts _).mp (Nat.sSup_mem ne bound),
      fun k hk => le_csSup bound ((counts k).mpr hk)⟩
  · rintro ⟨h, ub⟩
    have hmem : t ∈ feasible m n := (counts _).mpr h
    exact le_antisymm (csSup_le ⟨t, hmem⟩ (fun k hk => ub k ((counts k).mp hk)))
      (le_csSup bound hmem)

theorem solution : Audit.A3777.claim_3 ↔ Audit.A3777s3.claim_1 := by
  unfold Audit.A3777.claim_3 Audit.A3777s3.claim_1
  refine and_congr ?_ (and_congr (eqMaximum 6 (by decide)) (eqMaximum 8 (by decide)))
  exact forall_congr' fun i => forall_congr' fun _ => eqMaximum (i+1) (Nat.succ_pos _)

end Sub.S6541
