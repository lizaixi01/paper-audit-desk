import Audit.A4059
import Audit.A4059s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6543

open Audit.A4059 Audit.A4059s8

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

theorem cyclesEq (S : Finset (B8Cell)) (D : Finset (B8Cell × B8Cell))
    (h : ¬ hasC4 S) :
    (¬ hasGenC4 S (D.image edge)) ↔
    (¬ ∃ (i p : Fin 5) (j q : Fin 4),
      ((i, j), (p, q)) ∈ D ∧ i ≠ p ∧ j ≠ q ∧
      b8Occupied S D (i, q) ∧ b8Occupied S D (p, j)) ∧
    (¬ ∃ (i p k : Fin 5) (j q l : Fin 4),
      ((i, j), (p, q)) ∈ D ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
      b8Occupied S D (k, l) ∧ b8Occupied S D (k, j) ∧
      b8Occupied S D (k, q) ∧ b8Occupied S D (i, l) ∧
      b8Occupied S D (p, l)) := by
  have occ (c : B8Cell) :
      (c ∈ S ∨ ∃ e ∈ D.image edge, c ∈ e) ↔ b8Occupied S D c := by
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨e, he, hc⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact ⟨d, hd, Sym2.mem_iff.mp hc⟩
    · rintro ⟨d, hd, hc⟩
      exact ⟨edge d, Finset.mem_image_of_mem edge hd,
        Sym2.mem_iff.mpr hc⟩
  have liftEdge {a b : B8Cell} (he : s(a, b) ∈ D.image edge) :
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

def candidates8 : Set ℕ :=
  {k | ∃ (S : Finset B8Cell) (U : Finset (Sym2 B8Cell)),
    isAugGraph S U ∧ S.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧ allNondeg U ∧
    ¬ hasGenC4 S U ∧ S.card + U.card = k}

theorem counts8 (k : ℕ) : k ∈ candidates8 ↔
    ∃ S D, b8Admissible S D ∧ S.card + D.card = k := by
  constructor
  · rintro ⟨S, U, hg, hz, hn, hcy, hcard⟩
    have sur : Function.Surjective (edge (m := 5) (n := 4)) := Sym2.mk_surjective
    let f := Function.surjInv sur
    have hf : Function.RightInverse f edge := Function.rightInverse_surjInv sur
    let D := U.image f
    have back : D.image edge = U := by
      simp only [D, Finset.image_image, show edge ∘ f = id from funext hf, Finset.image_id]
    have inj : Set.InjOn edge (↑D : Set B8Pair) := by
      intro a ha b hb hab
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hf x, hf y] at hab
      exact congrArg f hab
    have hs := (simpleEq S D hg.1).mpr ⟨by rw [back]; exact hg, inj⟩
    have hc := (cyclesEq S D hg.1).mp (by rw [back]; exact hcy)
    have hm := (thm3_1_aux1 (m := 5) (n := 4) S.card).mp hz.ge
    have nd (e : B8Pair) (he : e ∈ D) : e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 := by
      have hmem := Finset.mem_image_of_mem edge he
      rw [back] at hmem
      exact hn _ _ _ _ hmem
    refine ⟨S, D, ⟨hg.1, hm, ⟨?_,hs.2⟩, ?_⟩, ?_⟩
    · intro e he
      exact ⟨(nd e he).1, (nd e he).2, (hs.1 e he).2⟩
    · intro i p j q he
      have hp := nd _ he
      constructor
      · rintro ⟨a,b⟩
        exact hc.1 ⟨i,p,j,q,he,hp.1,hp.2,a,b⟩
      · rintro ⟨u,v,h⟩
        exact hc.2 ⟨i,p,u,j,q,v,he,h⟩
    · rw [← Finset.card_image_of_injOn inj, back]
      exact hcard
  · rintro ⟨S,D,⟨hc,hm,⟨hs,hd⟩,hcy⟩,hk⟩
    have hs' : simpD S D := by
      refine ⟨?_,hd⟩
      intro e he
      exact ⟨fun h => (hs e he).1 (congrArg Prod.fst h), (hs e he).2.2⟩
    obtain ⟨hg,inj⟩ := (simpleEq S D hc).mp hs'
    refine ⟨S,D.image edge,hg,?_,?_,(cyclesEq S D hc).mpr ?_,?_⟩
    · exact le_antisymm ((thm3_1_aux1 _).mp le_rfl S hc) ((thm3_1_aux1 _).mpr hm)
    · intro i p j q he
      obtain ⟨e, h, heq⟩ := Finset.mem_image.mp he
      rcases (Sym2.mk_eq_mk_iff (p := e) (q := ((i,j),(p,q)))).mp heq with rfl|rfl
      · exact ⟨(hs _ h).1, (hs _ h).2.1⟩
      · exact ⟨(hs _ h).1.symm, (hs _ h).2.1.symm⟩
    · constructor
      · rintro ⟨i,p,j,q,he,_,_,h⟩
        exact (hcy i p j q he).1 h
      · rintro ⟨i,p,u,j,q,v,he,h⟩
        exact (hcy i p j q he).2 ⟨u,v,h⟩
    · rw [Finset.card_image_of_injOn inj]
      exact hk

theorem solution : Audit.A4059.claim_8 ↔ Audit.A4059s8.claim_1 := by
  have bound : BddAbove candidates8 := zLnd_bdd 5 4
  change sSup candidates8 = 11 ↔ _
  constructor
  · intro h
    have ne : candidates8.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he, csSup_empty] at h
      exact (by decide : (⊥ : ℕ) ≠ 11) h
    exact ⟨(counts8 _).mp (h ▸ Nat.sSup_mem ne bound),
      fun S D hd => h ▸ le_csSup bound ((counts8 _).mpr ⟨S,D,hd,rfl⟩)⟩
  · rintro ⟨hm,hu⟩
    have he := (counts8 11).mpr hm
    refine le_antisymm (csSup_le ⟨11,he⟩ ?_) (le_csSup bound he)
    intro k hk
    obtain ⟨S,D,hd,rfl⟩ := (counts8 k).mp hk
    exact hu S D hd

end Sub.S6543
