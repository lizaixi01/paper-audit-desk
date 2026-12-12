import Mathlib
import Audit.A1739
import Audit.A1739s2

set_option autoImplicit false

namespace Sub.S1739s2

def expandS (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (A : Finset (Option (Fin 5))) : Finset (Option (Fin 5)) :=
  A ∪ Finset.univ.filter (fun w => ∃ u ∈ A, ∃ e ∈ T, Audit.A1739s2.endsW5p e = (u, w) ∨ Audit.A1739s2.endsW5p e = (w, u))

def iterS : Nat → Finset (Fin 5 ⊕ (Fin 5 × Fin 2)) → Finset (Option (Fin 5)) → Finset (Option (Fin 5))
  | 0, _, A => A
  | n + 1, T, A => expandS T (iterS n T A)

def internalEdges (S : Finset (Option (Fin 5))) : Finset (Fin 5 ⊕ (Fin 5 × Fin 2)) :=
  Finset.univ.filter (fun e => (Audit.A1739s2.endsW5p e).1 ∈ S ∧ (Audit.A1739s2.endsW5p e).2 ∈ S)

def tauCount (S : Finset (Option (Fin 5))) : Nat :=
  (((internalEdges S).powersetCard 3).filter (fun T => ∃ x ∈ S, iterS 6 T {x} ∩ S = S)).card

lemma iter_mono_succ (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (n : Nat) (A : Finset (Option (Fin 5))) :
    iterS n T A ⊆ iterS (n + 1) T A := by
  simp only [iterS, expandS]
  exact Finset.subset_union_left

lemma iter_subset_add (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (A : Finset (Option (Fin 5))) : ∀ k m : Nat, iterS k T A ⊆ iterS (k + m) T A := by
  intro k m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ]
    exact Finset.Subset.trans ih (iter_mono_succ T (k + m) A)

lemma subset_iterS (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (A : Finset (Option (Fin 5))) (k : Nat) :
    A ⊆ iterS k T A := by
  have h := iter_subset_add T A 0 k
  simpa [iterS] using h

lemma reachable_of_iter (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) : ∀ (k : Nat) (A : Finset (Option (Fin 5))) (x y : Option (Fin 5)), (∀ a ∈ A, Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x a) → y ∈ iterS k T A → Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x y := by
  intro k
  induction k with
  | zero =>
    intro A x y hA hy
    have hyA : y ∈ A := by simpa only [iterS] using hy
    exact hA y hyA
  | succ k ih =>
    intro A x y hA hy
    simp only [iterS, expandS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with hy | hy
    · exact ih A x y hA hy
    · obtain ⟨u, hu, e, he, hadj⟩ := hy
      have hxu := ih A x u hA hu
      exact Relation.ReflTransGen.tail hxu ⟨e, he, hadj⟩

lemma iter_stable_exists (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (x : Option (Fin 5)) :
    ∃ k ≤ 6, iterS (k + 1) T {x} = iterS k T {x} := by
  by_contra hcon
  push_neg at hcon
  have hstrict : ∀ k ≤ 6, iterS k T {x} ⊂ iterS (k + 1) T {x} := by
    intro k hk
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨iter_mono_succ T k {x}, fun h => hcon k hk h.symm⟩
  have hcard : ∀ n ≤ 6, n + 1 ≤ (iterS n T {x}).card := by
    intro n
    induction n with
    | zero => intro _; simp [iterS]
    | succ n ih =>
      intro hn
      have hn6 : n ≤ 6 := by omega
      have ih' := ih hn6
      have hlt := Finset.card_lt_card (hstrict n hn6)
      omega
  have h6 := hcard 6 le_rfl
  have hle := Finset.card_le_card (Finset.subset_univ (iterS 6 T {x}))
  have huniv : (Finset.univ : Finset (Option (Fin 5))).card = 6 := by simp
  rw [huniv] at hle
  omega

lemma iter_eq_of_stable (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (A : Finset (Option (Fin 5))) (k : Nat) (hstable : iterS (k + 1) T A = iterS k T A) : ∀ m : Nat, iterS (k + m) T A = iterS k T A := by
  have hexp : expandS T (iterS k T A) = iterS k T A := by
    simpa only [iterS] using hstable
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [iterS]
    rw [ih, hexp]

lemma iter_mem_iff (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) (x y : Option (Fin 5)) :
    y ∈ iterS 6 T {x} ↔ Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x y := by
  obtain ⟨k, hk6, hstable⟩ := iter_stable_exists T x
  have h6eq : iterS 6 T {x} = iterS k T {x} := by
    have h := iter_eq_of_stable T {x} k hstable (6 - k)
    rwa [Nat.add_sub_cancel' hk6] at h
  have hexp : expandS T (iterS k T {x}) = iterS k T {x} := by
    simpa only [iterS] using hstable
  constructor
  · intro hy
    exact reachable_of_iter T 6 {x} x y (by intro a ha; simp at ha; subst ha; exact Relation.ReflTransGen.refl) hy
  · intro hreach
    rw [h6eq]
    induction hreach with
    | refl =>
      exact subset_iterS T {x} k (Finset.mem_singleton_self x)
    | tail hab hstep ih =>
      obtain ⟨e, he, hadj⟩ := hstep
      rw [← hexp]
      simp only [expandS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨_, ih, e, he, hadj⟩

lemma mgStep_symm (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) {a b : Option (Fin 5)} (h : Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T) a b) : Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T) b a := by
  obtain ⟨e, he, hadj⟩ := h
  refine ⟨e, he, ?_⟩
  unfold Audit.A1739s2.mgAdj at hadj
  unfold Audit.A1739s2.mgAdj
  rcases hadj with h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1

lemma reach_symm (T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2))) {a b : Option (Fin 5)} (h : Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) a b) : Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hstep ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (mgStep_symm T hstep)) ih

lemma step_internal_eq (S : Finset (Option (Fin 5))) : Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => (Audit.A1739s2.endsW5p e).1 ∈ S ∧ (Audit.A1739s2.endsW5p e).2 ∈ S) = Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ internalEdges S) := by
  funext a b
  simp [Audit.A1739s2.mgStep, internalEdges]

lemma mgTau_eq (S : Finset (Option (Fin 5))) (hS : S.card = 4) :
    Audit.A1739s2.mgTauInd Audit.A1739s2.endsW5p S = tauCount S := by
  have hiff : ∀ T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2)), ((∀ e ∈ T, (Audit.A1739s2.endsW5p e).1 ∈ S ∧ (Audit.A1739s2.endsW5p e).2 ∈ S) ∧ T.card + 1 = S.card ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x y) ↔ (T ⊆ internalEdges S ∧ T.card = 3 ∧ ∃ x ∈ S, iterS 6 T {x} ∩ S = S) := by
    intro T
    constructor
    · intro h
      have hcardEq : T.card + 1 = S.card := h.2.1
      have hsub : T ⊆ internalEdges S := by
        intro e he
        simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h.1 e he
      refine ⟨hsub, by omega, ?_⟩
      have hpos : 0 < S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      refine ⟨x, hx, ?_⟩
      apply Finset.Subset.antisymm
      · intro y hy
        exact (Finset.mem_inter.mp hy).2
      · intro y hy
        rw [Finset.mem_inter]
        exact ⟨(iter_mem_iff T x y).mpr (h.2.2 x hx y hy), hy⟩
    · intro h
      obtain ⟨hsub, hcard, x, hx, hxiter⟩ := h
      have hinternal : ∀ e ∈ T, (Audit.A1739s2.endsW5p e).1 ∈ S ∧ (Audit.A1739s2.endsW5p e).2 ∈ S := by
        intro e he
        have he2 := hsub he
        simpa only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] using he2
      refine ⟨hinternal, by omega, ?_⟩
      intro a ha b hb
      have hsubS : S ⊆ iterS 6 T {x} := by
        intro y hy
        have hy2 : y ∈ iterS 6 T {x} ∩ S := by
          rw [hxiter]
          exact hy
        exact (Finset.mem_inter.mp hy2).1
      have hra : Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x a := (iter_mem_iff T x a).mp (hsubS ha)
      have hrb : Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x b := (iter_mem_iff T x b).mp (hsubS hb)
      exact Relation.ReflTransGen.trans (reach_symm T hra) hrb
  have hequiv : { T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2)) // (∀ e ∈ T, (Audit.A1739s2.endsW5p e).1 ∈ S ∧ (Audit.A1739s2.endsW5p e).2 ∈ S) ∧ T.card + 1 = S.card ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (Audit.A1739s2.mgStep Audit.A1739s2.endsW5p (fun e => e ∈ T)) x y } ≃ { T : Finset (Fin 5 ⊕ (Fin 5 × Fin 2)) // T ⊆ internalEdges S ∧ T.card = 3 ∧ ∃ x ∈ S, iterS 6 T {x} ∩ S = S } :=
    { toFun := fun a => ⟨a.1, (hiff a.1).mp a.2⟩
      invFun := fun a => ⟨a.1, (hiff a.1).mpr a.2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl }
  unfold Audit.A1739s2.mgTauInd tauCount
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, Finset.subset_univ, true_and]
  tauto

def Sspec : Finset (Option (Fin 5)) := {Option.none, Option.some 0, Option.some 1, Option.some 2}

lemma connNone : ∀ y ∈ Sspec, y ∈ iterS 6 (internalEdges Sspec) {Option.none} := by
  intro y hy
  simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> decide

lemma conn0 : ∀ y ∈ Sspec, y ∈ iterS 6 (internalEdges Sspec) {Option.some 0} := by
  intro y hy
  simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> decide

lemma conn1 : ∀ y ∈ Sspec, y ∈ iterS 6 (internalEdges Sspec) {Option.some 1} := by
  intro y hy
  simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> decide

lemma conn2 : ∀ y ∈ Sspec, y ∈ iterS 6 (internalEdges Sspec) {Option.some 2} := by
  intro y hy
  simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
lemma tauSpec : tauCount Sspec = 30 := by decide

lemma mgInCSpec : Audit.A1739s2.mgInC Audit.A1739s2.endsW5p Audit.A1739s2.centerW5p 4 Sspec := by
  unfold Audit.A1739s2.mgInC
  refine ⟨by norm_num, ?_, by decide, by decide, ?_, ?_⟩
  · have hcardV : Nat.card (Option (Fin 5)) = 6 := by
      rw [Nat.card_eq_fintype_card]
      simp
    omega
  · intro x hx y hy
    rw [step_internal_eq Sspec]
    apply (iter_mem_iff (internalEdges Sspec) x y).mp
    simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact connNone y hy
    · exact conn0 y hy
    · exact conn1 y hy
    · exact conn2 y hy
  · intro v hv
    cases v with
    | none => simp [Sspec] at hv
    | some i =>
      fin_cases i
      · simp [Sspec] at hv
      · simp [Sspec] at hv
      · simp [Sspec] at hv
      · refine ⟨Sum.inl 3, Option.some 4, by decide, by decide, ?_⟩
        unfold Audit.A1739s2.mgAdj
        left
        rfl
      · refine ⟨Sum.inl 3, Option.some 3, by decide, by decide, ?_⟩
        unfold Audit.A1739s2.mgAdj
        right
        rfl

lemma notRight : ¬ Audit.A1739s2.claim_1 := by
  intro h
  unfold Audit.A1739s2.claim_1 at h
  obtain ⟨-, -, htau⟩ := h
  have h32 := (htau Sspec mgInCSpec).2
  have h30 : Audit.A1739s2.mgTauInd Audit.A1739s2.endsW5p Sspec = 30 := by
    rw [mgTau_eq Sspec (by decide)]
    exact tauSpec
  omega

lemma countSpec : Audit.A1739.spanningCount [0, 1, 2, 3] (Audit.A1739.inducedEdges [0, 1, 2, 3] (Audit.A1739.wheelEdges 5 2)) = 30 := by decide

lemma pieceSpec : Audit.A1739.fourPiece [0, 1, 2, 3] := by
  unfold Audit.A1739.fourPiece
  decide

lemma notLeft : ¬ Audit.A1739.claim_2 := by
  intro h
  have h32 := h [0, 1, 2, 3] pieceSpec
  have hc := countSpec
  omega

theorem solution : Audit.A1739.claim_2 ↔ Audit.A1739s2.claim_1 :=
  ⟨fun h => (notLeft h).elim, fun h => (notRight h).elim⟩

end Sub.S1739s2
