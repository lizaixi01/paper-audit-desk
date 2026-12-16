import Mathlib
import Audit.A3770
import Audit.A3770s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s38

private def toFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

private def ofFin2 (i : Fin 2) : Bool :=
  i = 1

private lemma ofFin2_toFin2 (b : Bool) : ofFin2 (toFin2 b) = b := by
  cases b <;> rfl

private lemma toFin2_ofFin2 (i : Fin 2) : toFin2 (ofFin2 i) = i := by
  fin_cases i <;> rfl

private lemma toFin2_inj {a b : Bool} (h : toFin2 a = toFin2 b) : a = b := by
  have := congrArg ofFin2 h
  simpa [ofFin2_toFin2] using this

private lemma ofFin2_inj {a b : Fin 2} (h : ofFin2 a = ofFin2 b) : a = b := by
  have := congrArg toFin2 h
  simpa [toFin2_ofFin2] using this

private lemma containsPattern_true_iff {V : Type} (G : SimpleGraph V) (k : ℕ) :
    Audit.A3770.containsPattern G true k ↔
      Audit.A3770s38.containsCopy (Audit.A3770s38.bookGraph k) G := by
  constructor
  · rintro ⟨f, hf, hadj⟩
    refine ⟨fun x => match x with | .inl i => f (.inl (ofFin2 i)) | .inr j => f (.inr j), ?_, ?_⟩
    · intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · have h1 := hf hxy
        simp only [Sum.inl.injEq] at h1
        exact congrArg Sum.inl (ofFin2_inj h1)
      · exact absurd (hf hxy) (by simp)
      · exact absurd (hf hxy) (by simp)
      · have h1 := hf hxy
        simp only [Sum.inr.injEq] at h1
        exact congrArg Sum.inr h1
    · intro a b hab
      rw [Audit.A3770s38.bookGraph, SimpleGraph.fromRel_adj] at hab
      rcases hab with ⟨hne, hrel | hrel⟩
      · rcases hrel with ⟨ha, hb⟩ | ⟨x, y, ha, hb⟩
        · subst ha hb
          apply hadj
          simp [Audit.A3770.pairPattern, ofFin2]
        · subst ha hb
          apply hadj
          simp [Audit.A3770.pairPattern]
      · rcases hrel with ⟨hb, ha⟩ | ⟨x, y, hb, ha⟩
        · subst ha hb
          apply hadj
          simp [Audit.A3770.pairPattern, ofFin2]
        · subst ha hb
          apply hadj
          simp [Audit.A3770.pairPattern]
  · rintro ⟨f, hf, hadj⟩
    refine ⟨fun x => match x with | .inl b => f (.inl (toFin2 b)) | .inr j => f (.inr j), ?_, ?_⟩
    · intro x y hxy
      rcases x with b | j <;> rcases y with b' | j'
      · have h1 := hf hxy
        simp only [Sum.inl.injEq] at h1
        exact congrArg Sum.inl (toFin2_inj h1)
      · exact absurd (hf hxy) (by simp)
      · exact absurd (hf hxy) (by simp)
      · have h1 := hf hxy
        simp only [Sum.inr.injEq] at h1
        exact congrArg Sum.inr h1
    · intro u v huv
      rcases u with b | j <;> rcases v with b' | j'
      · simp only [Audit.A3770.pairPattern, true_and] at huv
        apply hadj
        rw [Audit.A3770s38.bookGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => huv (toFin2_inj (Sum.inl.inj h)), ?_⟩
        cases b <;> cases b'
        · exact absurd rfl huv
        · left; left; exact ⟨rfl, rfl⟩
        · right; left; exact ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · apply hadj
        rw [Audit.A3770s38.bookGraph, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inl (Or.inr ⟨toFin2 b, j', rfl, rfl⟩)⟩
      · apply hadj
        rw [Audit.A3770s38.bookGraph, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inr (Or.inr ⟨toFin2 b', j, rfl, rfl⟩)⟩
      · simp [Audit.A3770.pairPattern] at huv

private lemma containsPattern_false_iff {V : Type} (G : SimpleGraph V) (l : ℕ) :
    Audit.A3770.containsPattern G false l ↔
      Audit.A3770s38.containsCopy (Audit.A3770s38.completeBipartite 2 l) G := by
  constructor
  · rintro ⟨f, hf, hadj⟩
    refine ⟨fun x => match x with | .inl i => f (.inl (ofFin2 i)) | .inr j => f (.inr j), ?_, ?_⟩
    · intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · have h1 := hf hxy
        simp only [Sum.inl.injEq] at h1
        exact congrArg Sum.inl (ofFin2_inj h1)
      · exact absurd (hf hxy) (by simp)
      · exact absurd (hf hxy) (by simp)
      · have h1 := hf hxy
        simp only [Sum.inr.injEq] at h1
        exact congrArg Sum.inr h1
    · intro a b hab
      rw [Audit.A3770s38.completeBipartite, SimpleGraph.fromRel_adj] at hab
      rcases hab with ⟨_, ⟨x, y, ha, hb⟩ | ⟨x, y, hb, ha⟩⟩
      · subst ha hb
        apply hadj
        simp [Audit.A3770.pairPattern]
      · subst ha hb
        apply hadj
        simp [Audit.A3770.pairPattern]
  · rintro ⟨f, hf, hadj⟩
    refine ⟨fun x => match x with | .inl b => f (.inl (toFin2 b)) | .inr j => f (.inr j), ?_, ?_⟩
    · intro x y hxy
      rcases x with b | j <;> rcases y with b' | j'
      · have h1 := hf hxy
        simp only [Sum.inl.injEq] at h1
        exact congrArg Sum.inl (toFin2_inj h1)
      · exact absurd (hf hxy) (by simp)
      · exact absurd (hf hxy) (by simp)
      · have h1 := hf hxy
        simp only [Sum.inr.injEq] at h1
        exact congrArg Sum.inr h1
    · intro u v huv
      rcases u with b | j <;> rcases v with b' | j'
      · simp [Audit.A3770.pairPattern] at huv
      · apply hadj
        rw [Audit.A3770s38.completeBipartite, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inl ⟨toFin2 b, j', rfl, rfl⟩⟩
      · apply hadj
        rw [Audit.A3770s38.completeBipartite, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inr ⟨toFin2 b', j, rfl, rfl⟩⟩
      · simp [Audit.A3770.pairPattern] at huv

private lemma others_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    Audit.A3770.others G u = Finset.univ \ (G.neighborFinset u ∪ {u}) := by
  ext x
  simp only [Audit.A3770.others, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_union, Finset.mem_singleton, SimpleGraph.mem_neighborFinset, not_or]
  tauto

private lemma between_eq_edgesBetween {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    Audit.A3770.between G A B = (Audit.A3770s38.edgesBetween G A B : ℝ) := by
  unfold Audit.A3770.between Audit.A3770s38.edgesBetween
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

theorem solution : Audit.A3770.claim_38 ↔ Audit.A3770s38.claim_1 := by
  unfold Audit.A3770.claim_38 Audit.A3770s38.claim_1 Audit.A3770.avoids
  constructor
  · intro h k l V _ _ G _ u hkl hbook hbip
    have : Nonempty V := ⟨u⟩
    have hav : ¬Audit.A3770.containsPattern G true (k + 1) ∧
        ¬Audit.A3770.containsPattern G false (l + 1) :=
      ⟨mt (containsPattern_true_iff G (k + 1)).mp hbook,
       mt (containsPattern_false_iff G (l + 1)).mp hbip⟩
    have hspec := h V G k l hkl hav u
    dsimp only at hspec ⊢
    rw [others_eq G u, between_eq_edgesBetween G (G.neighborFinset u)
      (Finset.univ \ (G.neighborFinset u ∪ {u}))] at hspec
    rcases hspec with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
    · exact_mod_cast h4
  · intro h V _ _ _ G _ k l hkl ⟨htrue, hfalse⟩ u
    have hbook : ¬Audit.A3770s38.containsCopy (Audit.A3770s38.bookGraph (k + 1)) G :=
      mt (containsPattern_true_iff G (k + 1)).mpr htrue
    have hbip : ¬Audit.A3770s38.containsCopy (Audit.A3770s38.completeBipartite 2 (l + 1)) G :=
      mt (containsPattern_false_iff G (l + 1)).mpr hfalse
    have hspec := h k l V G u hkl hbook hbip
    dsimp only at hspec ⊢
    rw [others_eq G u, between_eq_edgesBetween G (G.neighborFinset u)
      (Finset.univ \ (G.neighborFinset u ∪ {u}))]
    rcases hspec with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
    · exact_mod_cast h4

end Sub.S3770s38
