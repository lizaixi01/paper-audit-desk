import Audit.A4416

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6305

/-
  Proof of Audit.A4416.claim_1 (arXiv:0905.4100 Theorem 3, Feldman-Mehta-Mirrokni-Muthukrishnan):
  Hardness of online stochastic matching on a single 6-cycle (26/27) and k disjoint copies (1 - delta).
-/

/- Part 1: Matching witness and invariants for onlineRunAux -/

noncomputable def onlineMatchList {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) :
    (used : Finset A) → (seen : List I) → (todo : List I) → List (Option A)
  | _, _, [] => []
  | used, seen, i :: rest =>
      match p.choice (seen ++ [i]) with
      | none => none :: onlineMatchList E p used (seen ++ [i]) rest
      | some a =>
          if a ∈ used ∨ ¬ E a i then
            none :: onlineMatchList E p used (seen ++ [i]) rest
          else
            some a :: onlineMatchList E p (insert a used) (seen ++ [i]) rest

lemma onlineMatchList_length {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen todo : List I) :
    (onlineMatchList E p used seen todo).length = todo.length := by
  induction todo generalizing used seen with
  | nil => rfl
  | cons i rest ih =>
    unfold onlineMatchList
    cases p.choice (seen ++ [i]) with
    | none => simp [ih]
    | some a =>
      dsimp only
      split_ifs <;> simp [ih]

lemma onlineRunAux_fst_indep_matched {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (m1 m2 : ℕ) (seen todo : List I) :
    (Audit.A4416.onlineRunAux E p used m1 seen todo).1 =
      (Audit.A4416.onlineRunAux E p used m2 seen todo).1 := by
  induction todo generalizing used m1 m2 seen with
  | nil => rfl
  | cons i rest ih =>
    unfold Audit.A4416.onlineRunAux
    cases p.choice (seen ++ [i]) with
    | none => exact ih used m1 m2 (seen ++ [i])
    | some a =>
      dsimp only
      split_ifs
      · exact ih used m1 m2 (seen ++ [i])
      · exact ih (insert a used) (m1 + 1) (m2 + 1) (seen ++ [i])

lemma onlineRunAux_snd_shift {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (m : ℕ) (seen todo : List I) :
    (Audit.A4416.onlineRunAux E p used m seen todo).2 =
      (Audit.A4416.onlineRunAux E p used 0 seen todo).2 + m := by
  induction todo generalizing used m seen with
  | nil => simp [Audit.A4416.onlineRunAux]
  | cons i rest ih =>
    unfold Audit.A4416.onlineRunAux
    cases p.choice (seen ++ [i]) with
    | none => exact ih used m (seen ++ [i])
    | some a =>
      dsimp only
      split_ifs
      · exact ih used m (seen ++ [i])
      · rw [ih (insert a used) (m + 1) (seen ++ [i]), ih (insert a used) 1 (seen ++ [i])]
        omega

lemma onlineMatchList_countP {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen todo : List I) :
    (onlineMatchList E p used seen todo).countP Option.isSome =
      (Audit.A4416.onlineRunAux E p used 0 seen todo).2 := by
  induction todo generalizing used seen with
  | nil => rfl
  | cons i rest ih =>
    unfold onlineMatchList Audit.A4416.onlineRunAux
    cases p.choice (seen ++ [i]) with
    | none => simp [ih]
    | some a =>
      dsimp only
      split_ifs
      · simp [ih]
      · simp only [List.countP_cons, Option.isSome_some, ↓reduceIte]
        rw [ih (insert a used) (seen ++ [i]), onlineRunAux_snd_shift E p (insert a used) 1 (seen ++ [i])]

lemma onlineRunAux_used_mem {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (m : ℕ) (seen todo : List I) {a : A}
    (ha : a ∈ (Audit.A4416.onlineRunAux E p used m seen todo).1) :
    a ∈ used ∨ ∃ i ∈ todo, E a i := by
  induction todo generalizing used m seen with
  | nil => exact Or.inl ha
  | cons i rest ih =>
    unfold Audit.A4416.onlineRunAux at ha
    cases hch : p.choice (seen ++ [i]) with
    | none =>
      rw [hch] at ha
      dsimp only at ha
      rcases ih used m (seen ++ [i]) ha with h1 | ⟨j, hj, hE⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hE⟩
    | some b =>
      rw [hch] at ha
      dsimp only at ha
      split_ifs at ha with hbad
      · rcases ih used m (seen ++ [i]) ha with h1 | ⟨j, hj, hE⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hE⟩
      · push Not at hbad
        rcases ih (insert b used) (m + 1) (seen ++ [i]) ha with h1 | ⟨j, hj, hE⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inr ⟨i, List.mem_cons_self, hbad.2⟩
          · exact Or.inl h2
        · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hE⟩

lemma onlineMatchList_mem_not_used {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen todo : List I) {a : A}
    (ha : some a ∈ onlineMatchList E p used seen todo) :
    a ∉ used := by
  induction todo generalizing used seen with
  | nil => simp [onlineMatchList] at ha
  | cons i rest ih =>
    unfold onlineMatchList at ha
    cases hch : p.choice (seen ++ [i]) with
    | none =>
      rw [hch] at ha
      dsimp only at ha
      simp only [List.mem_cons, reduceCtorEq, false_or] at ha
      exact ih used (seen ++ [i]) ha
    | some b =>
      rw [hch] at ha
      dsimp only at ha
      split_ifs at ha with hbad
      · simp only [List.mem_cons, reduceCtorEq, false_or] at ha
        exact ih used (seen ++ [i]) ha
      · push Not at hbad
        simp only [List.mem_cons, Option.some.injEq] at ha
        rcases ha with rfl | hrest
        · exact hbad.1
        · have hnot := ih (insert b used) (seen ++ [i]) hrest
          intro hmem
          exact hnot (Finset.mem_insert_of_mem hmem)

lemma onlineMatchList_adj {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen todo : List I) :
    ∀ (t : ℕ) (ht : t < todo.length) (a : A),
      (onlineMatchList E p used seen todo)[t]'(by rw [onlineMatchList_length]; exact ht) = some a →
        E a (todo[t]'ht) := by
  induction todo generalizing used seen with
  | nil => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | cons i rest ih =>
    intro t ht a hget
    cases t with
    | zero =>
      unfold onlineMatchList at hget
      cases hch : p.choice (seen ++ [i]) with
      | none => simp [hch] at hget
      | some b =>
        simp only [hch] at hget
        split_ifs at hget with hbad
        · simp at hget
        · push Not at hbad
          simp only [List.getElem_cons_zero, Option.some.injEq] at hget
          subst hget
          exact hbad.2
    | succ t' =>
      have ht' : t' < rest.length := Nat.lt_of_succ_lt_succ ht
      unfold onlineMatchList at hget
      cases hch : p.choice (seen ++ [i]) with
      | none =>
        simp only [hch, List.getElem_cons_succ] at hget
        exact ih used (seen ++ [i]) t' ht' a hget
      | some b =>
        simp only [hch] at hget
        split_ifs at hget with hbad
        · simp only [List.getElem_cons_succ] at hget
          exact ih used (seen ++ [i]) t' ht' a hget
        · simp only [List.getElem_cons_succ] at hget
          exact ih (insert b used) (seen ++ [i]) t' ht' a hget

lemma onlineMatchList_inj {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen todo : List I) :
    ∀ (t1 t2 : ℕ) (h1 : t1 < todo.length) (h2 : t2 < todo.length) (a : A),
      (onlineMatchList E p used seen todo)[t1]'(by rw [onlineMatchList_length]; exact h1) = some a →
      (onlineMatchList E p used seen todo)[t2]'(by rw [onlineMatchList_length]; exact h2) = some a →
      t1 = t2 := by
  induction todo generalizing used seen with
  | nil => intro t1 _ h1; exact absurd h1 (Nat.not_lt_zero t1)
  | cons i rest ih =>
    intro t1 t2 h1 h2 a hg1 hg2
    cases t1 with
    | zero =>
      cases t2 with
      | zero => rfl
      | succ t2' =>
        unfold onlineMatchList at hg1 hg2
        cases hch : p.choice (seen ++ [i]) with
        | none => simp [hch] at hg1
        | some b =>
          simp only [hch] at hg1 hg2
          split_ifs at hg1 hg2 with hbad
          · simp at hg1
          · simp only [List.getElem_cons_zero, Option.some.injEq] at hg1
            subst hg1
            simp only [List.getElem_cons_succ] at hg2
            have hmem : some b ∈ onlineMatchList E p (insert b used) (seen ++ [i]) rest := by
              rw [← hg2]; exact List.getElem_mem _
            exact absurd (Finset.mem_insert_self b used)
              (onlineMatchList_mem_not_used E p (insert b used) (seen ++ [i]) rest hmem)
    | succ t1' =>
      cases t2 with
      | zero =>
        unfold onlineMatchList at hg1 hg2
        cases hch : p.choice (seen ++ [i]) with
        | none => simp [hch] at hg2
        | some b =>
          simp only [hch] at hg1 hg2
          split_ifs at hg1 hg2 with hbad
          · simp at hg2
          · simp only [List.getElem_cons_zero, Option.some.injEq] at hg2
            subst hg2
            simp only [List.getElem_cons_succ] at hg1
            have hmem : some b ∈ onlineMatchList E p (insert b used) (seen ++ [i]) rest := by
              rw [← hg1]; exact List.getElem_mem _
            exact absurd (Finset.mem_insert_self b used)
              (onlineMatchList_mem_not_used E p (insert b used) (seen ++ [i]) rest hmem)
      | succ t2' =>
        have h1' : t1' < rest.length := Nat.lt_of_succ_lt_succ h1
        have h2' : t2' < rest.length := Nat.lt_of_succ_lt_succ h2
        unfold onlineMatchList at hg1 hg2
        cases hch : p.choice (seen ++ [i]) with
        | none =>
          simp only [hch, List.getElem_cons_succ] at hg1 hg2
          exact congrArg Nat.succ (ih used (seen ++ [i]) t1' t2' h1' h2' a hg1 hg2)
        | some b =>
          simp only [hch] at hg1 hg2
          split_ifs at hg1 hg2 with hbad
          · simp only [List.getElem_cons_succ] at hg1 hg2
            exact congrArg Nat.succ (ih used (seen ++ [i]) t1' t2' h1' h2' a hg1 hg2)
          · simp only [List.getElem_cons_succ] at hg1 hg2
            exact congrArg Nat.succ (ih (insert b used) (seen ++ [i]) t1' t2' h1' h2' a hg1 hg2)

lemma onlineMatchList_append {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen pre post : List I) :
    onlineMatchList E p used seen (pre ++ post) =
      onlineMatchList E p used seen pre ++
      onlineMatchList E p (Audit.A4416.onlineRunAux E p used 0 seen pre).1 (seen ++ pre) post := by
  induction pre generalizing used seen with
  | nil => simp [onlineMatchList, Audit.A4416.onlineRunAux]
  | cons i rest ih =>
    simp only [List.cons_append]
    rw [onlineMatchList, onlineMatchList, Audit.A4416.onlineRunAux]
    cases hch : p.choice (seen ++ [i]) with
    | none =>
      dsimp only
      simp only [List.cons_append]
      rw [ih used (seen ++ [i])]
      simp [List.append_assoc]
    | some a =>
      dsimp only
      split_ifs with hbad
      · simp only [List.cons_append]
        rw [ih used (seen ++ [i])]
        simp [List.append_assoc]
      · simp only [List.cons_append]
        rw [ih (insert a used) (seen ++ [i]),
          onlineRunAux_fst_indep_matched E p (insert a used) 1 0 (seen ++ [i]) rest]
        simp [List.append_assoc]

lemma onlineMatchList_cons_head {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (seen : List I) (i : I) (rest : List I) :
    (onlineMatchList E p used seen (i :: rest))[0]'(by rw [onlineMatchList_length]; simp) =
      match p.choice (seen ++ [i]) with
      | none => none
      | some a => if a ∈ used ∨ ¬ E a i then none else some a := by
  cases hch : p.choice (seen ++ [i]) with
  | none =>
    have heq : onlineMatchList E p used seen (i :: rest) =
        none :: onlineMatchList E p used (seen ++ [i]) rest := by
      rw [onlineMatchList, hch]
    simp [heq]
  | some a =>
    by_cases hbad : a ∈ used ∨ ¬ E a i
    · have heq : onlineMatchList E p used seen (i :: rest) =
          none :: onlineMatchList E p used (seen ++ [i]) rest := by
        rw [onlineMatchList, hch]; simp [hbad]
      simp [heq, hbad]
    · have heq : onlineMatchList E p used seen (i :: rest) =
          some a :: onlineMatchList E p (insert a used) (seen ++ [i]) rest := by
        rw [onlineMatchList, hch]; simp [hbad]
      simp [heq, hbad]

noncomputable def onlineAlgMatch {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I) :
    Fin s.length → Option A :=
  fun t => (onlineMatchList E p ∅ [] s)[t.val]'(by rw [onlineMatchList_length]; exact t.isLt)

lemma onlineAlgMatch_valid {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I) :
    Audit.A4416.RealizationMatching E s (onlineAlgMatch E p s) := by
  constructor
  · intro t a h
    exact onlineMatchList_adj E p ∅ [] s t.val t.isLt a h
  · intro t1 t2 a h1 h2
    exact Fin.ext (onlineMatchList_inj E p ∅ [] s t1.val t2.val t1.isLt t2.isLt a h1 h2)

lemma list_countP_eq_fin_card {α : Type*} (l : List α) (q : α → Bool) :
    l.countP q = (Finset.univ.filter fun t : Fin l.length => q (l[t.val]'t.isLt) = true).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsplit : (Finset.univ.filter fun t : Fin (xs.length + 1) => q ((x :: xs)[t.val]'t.isLt) = true).card =
        (if q x = true then 1 else 0) +
        (Finset.univ.filter fun t : Fin xs.length => q (xs[t.val]'t.isLt) = true).card := by
      let S := Finset.univ.filter fun t : Fin (xs.length + 1) => q ((x :: xs)[t.val]'t.isLt) = true
      let T := Finset.univ.filter fun t : Fin xs.length => q (xs[t.val]'t.isLt) = true
      have hcard_erase : (S.erase 0).card = T.card := by
        refine Finset.card_bij (fun t ht => ⟨t.val - 1, by
          have hne : t ≠ 0 := (Finset.mem_erase.mp ht).1
          have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
          omega⟩) ?_ ?_ ?_
        · intro t ht
          have hne : t ≠ 0 := (Finset.mem_erase.mp ht).1
          have hmem : t ∈ S := (Finset.mem_erase.mp ht).2
          have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
          have hq := (Finset.mem_filter.mp hmem).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : (x :: xs)[t.val]'t.isLt = xs[t.val - 1]'(by omega) := by
            rcases t with ⟨v, hv⟩
            cases v with
            | zero => exact absurd rfl (Nat.ne_of_gt hpos)
            | succ k => simp
          rwa [← heq]
        · intro t1 ht1 t2 ht2 h
          have hne1 : t1 ≠ 0 := (Finset.mem_erase.mp ht1).1
          have hne2 : t2 ≠ 0 := (Finset.mem_erase.mp ht2).1
          have hp1 : 0 < t1.val := Nat.pos_of_ne_zero (fun h0 => hne1 (Fin.ext h0))
          have hp2 : 0 < t2.val := Nat.pos_of_ne_zero (fun h0 => hne2 (Fin.ext h0))
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro t ht
          refine ⟨t.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Fin.ext (by simp)⟩
          simpa using (Finset.mem_filter.mp ht).2
      change S.card = (if q x = true then 1 else 0) + T.card
      by_cases h0 : q x = true
      · have h0mem : (0 : Fin (xs.length + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        have hadd := Finset.card_erase_add_one h0mem
        simp only [h0, ↓reduceIte]
        omega
      · have h0nmem : (0 : Fin (xs.length + 1)) ∉ S := by
          intro hm; exact h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem h0nmem] at hcard_erase
        simp [h0, hcard_erase]
    rw [hsplit, ih]
    split_ifs <;> omega

lemma onlineAlgMatch_card {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I) :
    (Finset.univ.filter fun t : Fin s.length => (onlineAlgMatch E p s t).isSome).card =
      Audit.A4416.onlineAlgSize E p s := by
  unfold Audit.A4416.onlineAlgSize onlineAlgMatch
  rw [← onlineMatchList_countP E p ∅ [] s, list_countP_eq_fin_card]
  have hlen : (onlineMatchList E p ∅ [] s).length = s.length := onlineMatchList_length E p ∅ [] s
  refine Finset.card_bij (fun t _ => ⟨t.val, by omega⟩) ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa using (Finset.mem_filter.mp ht).2
  · intro t1 _ t2 _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext h
  · intro t ht
    refine ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa using (Finset.mem_filter.mp ht).2

lemma le_optSize_of_matching {A I : Type*} [Fintype A]
    (E : A → I → Prop) [DecidableRel E] (s : List I)
    (f : Fin s.length → Option A)
    (hf : Audit.A4416.RealizationMatching E s f) :
    (Finset.univ.filter fun t : Fin s.length => (f t).isSome).card ≤
      Audit.A4416.optSize E s := by
  have hscore : Audit.A4416.realizationScore E s f =
      (Finset.univ.filter fun t : Fin s.length => (f t).isSome).card := by
    unfold Audit.A4416.realizationScore
    simp [hf]
  rw [← hscore]
  unfold Audit.A4416.optSize
  exact Finset.le_sup (f := fun g : Fin s.length → Option A =>
    Audit.A4416.realizationScore E s g) (Finset.mem_univ f)

lemma onlineRunAux_decEq_irrel {A I : Type*} (d1 d2 : DecidableEq A)
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A)
    (used : Finset A) (m : ℕ) (seen todo : List I) :
    @Audit.A4416.onlineRunAux A I d1 E _ p used m seen todo =
      @Audit.A4416.onlineRunAux A I d2 E _ p used m seen todo := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

lemma policyRatio_eq_div {A I : Type*} [Fintype A] [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I)
    (hopt : Audit.A4416.optSize E s ≠ 0) :
    Audit.A4416.policyRatio E p s =
      (Audit.A4416.onlineAlgSize E p s : ℝ) / (Audit.A4416.optSize E s : ℝ) := by
  unfold Audit.A4416.policyRatio
  simp only [hopt, ↓reduceIte]
  congr 2
  unfold Audit.A4416.onlineAlgSize
  exact congrArg Prod.snd (onlineRunAux_decEq_irrel _ _ E p ∅ 0 [] s)

lemma onlineAlgSize_le_optSize {A I : Type*} [Fintype A] [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I) :
    Audit.A4416.onlineAlgSize E p s ≤ Audit.A4416.optSize E s := by
  rw [← onlineAlgMatch_card E p s]
  exact le_optSize_of_matching E s (onlineAlgMatch E p s) (onlineAlgMatch_valid E p s)

lemma policyRatio_le_one {A I : Type*} [Fintype A]
    (E : A → I → Prop) [DecidableRel E] (p : Audit.A4416.OnlinePolicy I A) (s : List I) :
    Audit.A4416.policyRatio E p s ≤ 1 := by
  classical
  unfold Audit.A4416.policyRatio
  by_cases h0 : Audit.A4416.optSize E s = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : (0 : ℝ) < (Audit.A4416.optSize E s : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast onlineAlgSize_le_optSize E p s

/- Part 2: Convexity reduction from FiniteMix to deterministic OnlinePolicy -/

lemma expectedPolicyRatio_le_of_det {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (μ : Audit.A4416.FiniteMix (Audit.A4416.OnlinePolicy I A)) (B : ℝ)
    (hdet : ∀ p : Audit.A4416.OnlinePolicy I A,
      (∑ s : Fin n → I, Audit.A4416.sequenceWeight e n s *
        @Audit.A4416.policyRatio A I _ E (fun a i => Classical.propDecidable (E a i)) p (List.ofFn s)) ≤ B) :
    Audit.A4416.expectedPolicyRatio E e n μ ≤ B := by
  classical
  unfold Audit.A4416.expectedPolicyRatio
  have hswap : (∑ s : Fin n → I, Audit.A4416.sequenceWeight e n s *
        ∑ p ∈ μ.support, μ.weight p * Audit.A4416.policyRatio E p (List.ofFn s)) =
      ∑ p ∈ μ.support, μ.weight p *
        ∑ s : Fin n → I, Audit.A4416.sequenceWeight e n s *
          Audit.A4416.policyRatio E p (List.ofFn s) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro s _
    ring
  rw [hswap]
  calc ∑ p ∈ μ.support, μ.weight p *
          ∑ s : Fin n → I, Audit.A4416.sequenceWeight e n s *
            Audit.A4416.policyRatio E p (List.ofFn s)
      ≤ ∑ p ∈ μ.support, μ.weight p * B := by
        apply Finset.sum_le_sum; intro p _
        exact mul_le_mul_of_nonneg_left (hdet p) (μ.weight_nonneg p)
    _ = (∑ p ∈ μ.support, μ.weight p) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [μ.total_weight, one_mul]

/- Part 3: 6-cycle combinatorics and Conjunct 1 (sixExpectedFactor <= 26/27) -/

lemma sixAdj_self (i : Fin 3) : Audit.A4416.sixAdj i i := by
  unfold Audit.A4416.sixAdj
  fin_cases i <;> decide

lemma sixAdj_prev (i : Fin 3) : Audit.A4416.sixAdj (i - 1) i := by
  unfold Audit.A4416.sixAdj
  fin_cases i <;> decide

lemma sixAdj_iff (a i : Fin 3) : Audit.A4416.sixAdj a i ↔ a = i ∨ a = i - 1 := by
  unfold Audit.A4416.sixAdj
  fin_cases a <;> fin_cases i <;> decide

def badNextSix (ch : Option (Fin 3)) (i0 : Fin 3) : Fin 3 :=
  match ch with
  | some a => if a = i0 - 1 then i0 - 1 else i0 + 1
  | none => i0 + 1

lemma badNextSix_ne (ch : Option (Fin 3)) (i0 : Fin 3) : badNextSix ch i0 ≠ i0 := by
  unfold badNextSix
  cases ch with
  | none => dsimp only; fin_cases i0 <;> decide
  | some a => dsimp only; split_ifs <;> fin_cases i0 <;> decide

lemma six_pair_perfect_match (i0 j : Fin 3) (hne : j ≠ i0) :
    ∃ (a0 a1 a2 : Fin 3),
      Audit.A4416.sixAdj a0 i0 ∧ Audit.A4416.sixAdj a1 j ∧ Audit.A4416.sixAdj a2 j ∧
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 := by
  unfold Audit.A4416.sixAdj
  fin_cases i0 <;> fin_cases j
  · exact absurd rfl hne
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hne
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hne

lemma six_optSize_bad_triple [DecidableRel Audit.A4416.sixAdj] (i0 j : Fin 3) (hne : j ≠ i0) :
    Audit.A4416.optSize Audit.A4416.sixAdj [i0, j, j] = 3 := by
  classical
  have hle : Audit.A4416.optSize Audit.A4416.sixAdj [i0, j, j] ≤ 3 := by
    unfold Audit.A4416.optSize
    apply Finset.sup_le; intro f _
    unfold Audit.A4416.realizationScore
    split_ifs
    · exact le_trans (Finset.card_filter_le _ _) (by simp)
    · exact Nat.zero_le 3
  obtain ⟨a0, a1, a2, h0, h1, h2, h01, h02, h12⟩ := six_pair_perfect_match i0 j hne
  let f : Fin ([i0, j, j] : List (Fin 3)).length → Option (Fin 3) := fun t =>
    match t.val with
    | 0 => some a0
    | 1 => some a1
    | _ => some a2
  have hf_val : Audit.A4416.RealizationMatching Audit.A4416.sixAdj [i0, j, j] f := by
    constructor
    · intro t a ht
      fin_cases t <;> simp [f] at ht <;> subst ht <;> assumption
    · intro t1 t2 a ht1 ht2
      fin_cases t1 <;> fin_cases t2 <;> simp [f] at ht1 ht2 <;>
        first | rfl | (exfalso; subst ht1; exact h01 ht2) | (exfalso; subst ht1; exact h02 ht2) |
          (exfalso; subst ht1; exact h12 ht2) | (exfalso; subst ht1; exact h01 ht2.symm) |
          (exfalso; subst ht1; exact h02 ht2.symm) | (exfalso; subst ht1; exact h12 ht2.symm)
  have hge : 3 ≤ Audit.A4416.optSize Audit.A4416.sixAdj [i0, j, j] := by
    have hcard : (Finset.univ.filter fun t : Fin ([i0, j, j] : List (Fin 3)).length => (f t).isSome).card = 3 := by
      have : (Finset.univ.filter fun t : Fin ([i0, j, j] : List (Fin 3)).length => (f t).isSome) = Finset.univ := by
        ext t; fin_cases t <;> simp [f]
      rw [this]; simp
    exact le_trans (le_of_eq hcard.symm)
      (le_optSize_of_matching Audit.A4416.sixAdj [i0, j, j] f hf_val)
  omega

lemma six_algSize_bad_triple [DecidableRel Audit.A4416.sixAdj]
    (p : Audit.A4416.OnlinePolicy Audit.A4416.SixImp Audit.A4416.SixAd)
    (i0 : Fin 3) :
    Audit.A4416.onlineAlgSize Audit.A4416.sixAdj p [i0, badNextSix (p.choice [i0]) i0, badNextSix (p.choice [i0]) i0] ≤ 2 := by
  let j := badNextSix (p.choice [i0]) i0
  let s : List (Fin 3) := [i0, j, j]
  let f := onlineAlgMatch Audit.A4416.sixAdj p s
  have hval := onlineAlgMatch_valid Audit.A4416.sixAdj p s
  rw [← onlineAlgMatch_card Audit.A4416.sixAdj p s]
  change (Finset.univ.filter fun t : Fin s.length => (f t).isSome).card ≤ 2
  by_contra hgt
  have hge3 : 3 ≤ (Finset.univ.filter fun t : Fin s.length => (f t).isSome).card := by omega
  have hall : ∀ t : Fin s.length, (f t).isSome := by
    have hcard_univ : (Finset.univ : Finset (Fin s.length)).card = 3 := by simp [s]
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun t : Fin s.length => (f t).isSome) Finset.univ) (by omega)
    intro t
    have : t ∈ Finset.univ.filter (fun t : Fin s.length => (f t).isSome) := by rw [heq]; exact Finset.mem_univ t
    exact (Finset.mem_filter.mp this).2
  obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.mp (hall ⟨0, by simp [s]⟩)
  obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp (hall ⟨1, by simp [s]⟩)
  obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp (hall ⟨2, by simp [s]⟩)
  have h01 : a0 ≠ a1 := fun h => by
    have := hval.2 ⟨0, by simp [s]⟩ ⟨1, by simp [s]⟩ a0 ha0 (h ▸ ha1); simp at this
  have h02 : a0 ≠ a2 := fun h => by
    have := hval.2 ⟨0, by simp [s]⟩ ⟨2, by simp [s]⟩ a0 ha0 (h ▸ ha2); simp at this
  have h12 : a1 ≠ a2 := fun h => by
    have := hval.2 ⟨1, by simp [s]⟩ ⟨2, by simp [s]⟩ a1 ha1 (h ▸ ha2); simp at this
  have he1 : Audit.A4416.sixAdj a1 j := hval.1 ⟨1, by simp [s]⟩ a1 ha1
  have he2 : Audit.A4416.sixAdj a2 j := hval.1 ⟨2, by simp [s]⟩ a2 ha2
  have hf0 := onlineMatchList_cons_head Audit.A4416.sixAdj p ∅ [] i0 [j, j]
  change (onlineMatchList Audit.A4416.sixAdj p ∅ [] (i0 :: [j, j]))[0]'(by rw [onlineMatchList_length]; simp) = some a0 at ha0
  rw [hf0] at ha0
  cases hch : p.choice [i0] with
  | none =>
    simp only [List.nil_append, hch] at ha0
    simp at ha0
  | some a =>
    simp only [List.nil_append, hch] at ha0
    by_cases hbad : a ∈ (∅ : Finset (Fin 3)) ∨ ¬ Audit.A4416.sixAdj a i0
    · simp only [hbad, ↓reduceIte] at ha0
      simp at ha0
    · simp only [hbad, ↓reduceIte, Option.some.injEq] at ha0
      subst ha0
      push Not at hbad
      have ha_adj : a = i0 ∨ a = i0 - 1 := (sixAdj_iff a i0).mp hbad.2
      have hj_eq : j = if a = i0 - 1 then i0 - 1 else i0 + 1 := by
        dsimp only [j, badNextSix]; rw [hch]
      have ha_in_j : Audit.A4416.sixAdj a j := by
        rcases ha_adj with ha_eq | ha_eq
        · rw [ha_eq] at hj_eq ⊢
          have hne : i0 ≠ i0 - 1 := by fin_cases i0 <;> decide
          simp only [hne, ↓reduceIte] at hj_eq; rw [hj_eq]; unfold Audit.A4416.sixAdj; fin_cases i0 <;> decide
        · rw [ha_eq] at hj_eq ⊢
          simp only [↓reduceIte] at hj_eq; rw [hj_eq]; exact sixAdj_self (i0 - 1)
      have ha_pair := (sixAdj_iff a j).mp ha_in_j
      have h1_pair := (sixAdj_iff a1 j).mp he1
      have h2_pair := (sixAdj_iff a2 j).mp he2
      rcases ha_pair with rfl | rfl <;> rcases h1_pair with rfl | rfl <;> rcases h2_pair with rfl | rfl <;>
        first | exact h01 rfl | exact h02 rfl | exact h12 rfl

lemma six_expected_factor_le (μ : Audit.A4416.FiniteMix (Audit.A4416.OnlinePolicy Audit.A4416.SixImp Audit.A4416.SixAd)) :
    Audit.A4416.sixExpectedFactor μ ≤ (26 : ℝ) / 27 := by
  classical
  unfold Audit.A4416.sixExpectedFactor
  refine expectedPolicyRatio_le_of_det _ _ _ μ _ ?_
  intro p
  have hw : ∀ s : Fin 3 → Fin 3, Audit.A4416.sequenceWeight (fun _ => 1) 3 s = (1 : ℝ) / 27 := by
    intro s
    unfold Audit.A4416.sequenceWeight
    simp; norm_num
  simp_rw [hw, ← Finset.mul_sum]
  let badSeq : Fin 3 → (Fin 3 → Fin 3) := fun i0 =>
    ![i0, badNextSix (p.choice [i0]) i0, badNextSix (p.choice [i0]) i0]
  have hbad_inj : Function.Injective badSeq := by
    intro i1 i2 h
    have := congrFun h 0
    simpa [badSeq] using this
  let Sbad : Finset (Fin 3 → Fin 3) := Finset.univ.image badSeq
  have hSbad_card : Sbad.card = 3 := by
    rw [Finset.card_image_of_injective _ hbad_inj]; simp
  have hbad_ratio : ∀ s ∈ Sbad, Audit.A4416.policyRatio Audit.A4416.sixAdj p (List.ofFn s) ≤ (2 : ℝ) / 3 := by
    intro s hs
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hs
    have hlist : List.ofFn (badSeq i0) = [i0, badNextSix (p.choice [i0]) i0, badNextSix (p.choice [i0]) i0] := by
      simp [badSeq, List.ofFn_succ]
    rw [hlist]
    have hopt := six_optSize_bad_triple i0 (badNextSix (p.choice [i0]) i0) (badNextSix_ne (p.choice [i0]) i0)
    have halg := six_algSize_bad_triple p i0
    rw [policyRatio_eq_div Audit.A4416.sixAdj p _ (by rw [hopt]; decide), hopt]
    have hcast : (Audit.A4416.onlineAlgSize Audit.A4416.sixAdj p
        [i0, badNextSix (p.choice [i0]) i0, badNextSix (p.choice [i0]) i0] : ℝ) ≤ 2 := by
      exact_mod_cast halg
    push_cast
    linarith
  have hsum_le : (∑ s : Fin 3 → Fin 3, Audit.A4416.policyRatio Audit.A4416.sixAdj p (List.ofFn s)) ≤ 26 := by
    calc (∑ s : Fin 3 → Fin 3, Audit.A4416.policyRatio Audit.A4416.sixAdj p (List.ofFn s))
        = (∑ s ∈ Sbad, Audit.A4416.policyRatio Audit.A4416.sixAdj p (List.ofFn s)) +
          (∑ s ∈ Finset.univ \ Sbad, Audit.A4416.policyRatio Audit.A4416.sixAdj p (List.ofFn s)) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Sbad)]
      _ ≤ (∑ _s ∈ Sbad, ((2 : ℝ) / 3)) + (∑ _s ∈ Finset.univ \ Sbad, (1 : ℝ)) :=
          add_le_add (Finset.sum_le_sum hbad_ratio)
            (Finset.sum_le_sum (fun s _ => policyRatio_le_one _ p (List.ofFn s)))
      _ = (Sbad.card : ℝ) * (2 / 3) + ((Finset.univ \ Sbad).card : ℝ) := by simp
      _ = 26 := by
          have hcard_diff : (Finset.univ \ Sbad).card = 24 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSbad_card]
            simp
          rw [hSbad_card, hcard_diff]; norm_num
  linarith

/- Part 4: k disjoint 6-cycles and Conjunct 2 (multiExpectedFactor <= 1 - 2/729) -/

def badNextMulti {k : ℕ} (ch : Option (Fin k × Audit.A4416.SixAd)) (c : Fin k) (i0 : Fin 3) : Fin 3 :=
  match ch with
  | some (c', a) => if c' = c ∧ a = i0 - 1 then i0 - 1 else i0 + 1
  | none => i0 + 1

lemma badNextMulti_ne {k : ℕ} (ch : Option (Fin k × Audit.A4416.SixAd)) (c : Fin k) (i0 : Fin 3) :
    badNextMulti ch c i0 ≠ i0 := by
  unfold badNextMulti
  cases ch with
  | none => dsimp only; fin_cases i0 <;> decide
  | some p =>
    rcases p with ⟨c', a⟩
    dsimp only
    split_ifs <;> fin_cases i0 <;> decide

/-- A copy c is bad for deterministic policy p on sequence s when exactly 3 arrivals fall in copy c,
    they allow a perfect 3-matching in copy c (not all equal), and onlineAlgMatch matches <= 2 of them. -/
noncomputable def isBadCopy {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)]
    (p : Audit.A4416.OnlinePolicy (Fin k × Audit.A4416.SixImp) (Fin k × Audit.A4416.SixAd))
    (s : Fin (3 * k) → Fin k × Audit.A4416.SixImp) (c : Fin k) : Prop :=
  let T := Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c
  ∃ (hT : T.card = 3),
    let emb := T.orderEmbOfFin hT
    (s (emb 0)).2 ≠ (s (emb 1)).2 ∧ (s (emb 1)).2 = (s (emb 2)).2 ∧
    (T.filter fun t =>
      (onlineAlgMatch (Audit.A4416.multiAdj k) p (List.ofFn s)
        ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome).card ≤ 2

lemma optSize_multi_pos {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)] (hk : 0 < k)
    (s : Fin (3 * k) → Fin k × Audit.A4416.SixImp) :
    0 < Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) := by
  have hlen : (List.ofFn s).length = 3 * k := List.length_ofFn
  let t0 : Fin (List.ofFn s).length := ⟨0, by omega⟩
  let f : Fin (List.ofFn s).length → Option (Fin k × Audit.A4416.SixAd) := fun t =>
    if t = t0 then some (s ⟨0, by omega⟩) else none
  have hf_val : Audit.A4416.RealizationMatching (Audit.A4416.multiAdj k) (List.ofFn s) f := by
    constructor
    · intro t a h
      dsimp only [f] at h
      by_cases ht : t = t0
      · subst ht
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        have hget : (List.ofFn s).get t0 = s ⟨0, by omega⟩ := by
          simp [t0]
        rw [hget]
        exact ⟨rfl, sixAdj_self _⟩
      · simp [ht] at h
    · intro t1 t2 a h1 h2
      dsimp only [f] at h1 h2
      by_cases ht1 : t1 = t0
      · by_cases ht2 : t2 = t0
        · rw [ht1, ht2]
        · simp [ht2] at h2
      · simp [ht1] at h1
  have hpos : 0 < (Finset.univ.filter fun t : Fin (List.ofFn s).length => (f t).isSome).card := by
    refine Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]⟩⟩
  exact lt_of_lt_of_le hpos (le_optSize_of_matching (Audit.A4416.multiAdj k) (List.ofFn s) f hf_val)

lemma optSize_multi_le {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)]
    (s : Fin (3 * k) → Fin k × Audit.A4416.SixImp) :
    Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) ≤ 3 * k := by
  classical
  unfold Audit.A4416.optSize
  apply Finset.sup_le; intro f _
  unfold Audit.A4416.realizationScore
  split_ifs
  · calc (Finset.univ.filter fun t : Fin (List.ofFn s).length => (f t).isSome).card
        ≤ (Finset.univ : Finset (Fin (List.ofFn s).length)).card := Finset.card_filter_le _ _
      _ = 3 * k := by simp
  · exact Nat.zero_le _

lemma optSize_multi_ge_alg_add_badCopies {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)]
    (p : Audit.A4416.OnlinePolicy (Fin k × Audit.A4416.SixImp) (Fin k × Audit.A4416.SixAd))
    (s : Fin (3 * k) → Fin k × Audit.A4416.SixImp)
    [DecidablePred fun c : Fin k => isBadCopy p s c] :
    Audit.A4416.onlineAlgSize (Audit.A4416.multiAdj k) p (List.ofFn s) +
      (Finset.univ.filter fun c : Fin k => isBadCopy p s c).card ≤
      Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) := by
  classical
  let l := List.ofFn s
  have hl : l.length = 3 * k := List.length_ofFn
  let fAlg := onlineAlgMatch (Audit.A4416.multiAdj k) p l
  have hfAlg_val := onlineAlgMatch_valid (Audit.A4416.multiAdj k) p l
  let Bad := Finset.univ.filter fun c : Fin k => isBadCopy p s c
  let Tof : Fin k → Finset (Fin (3 * k)) := fun c => Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c
  -- Construct improved matching fNew by replacing each bad copy c with a perfect 3-matching
  let perfMatch : ∀ c : Fin k, isBadCopy p s c → Fin 3 → Audit.A4416.SixAd := fun c hc =>
    let hT := hc.choose
    let emb := (Tof c).orderEmbOfFin hT
    let hne : (s (emb 1)).2 ≠ (s (emb 0)).2 := hc.choose_spec.1.symm
    let hex := six_pair_perfect_match (s (emb 0)).2 (s (emb 1)).2 hne
    fun r => match r.val with
      | 0 => hex.choose
      | 1 => hex.choose_spec.choose
      | _ => hex.choose_spec.choose_spec.choose
  let fNew : Fin l.length → Option (Fin k × Audit.A4416.SixAd) := fun t =>
    let t' : Fin (3 * k) := ⟨t.val, by omega⟩
    let c := (s t').1
    if hc : isBadCopy p s c then
      let hT := hc.choose
      let emb := (Tof c).orderEmbOfFin hT
      if t' = emb 0 then some (c, perfMatch c hc 0)
      else if t' = emb 1 then some (c, perfMatch c hc 1)
      else some (c, perfMatch c hc 2)
    else fAlg t
  have hcopy_eq : ∀ (t : Fin l.length) (a : Fin k × Audit.A4416.SixAd),
      fNew t = some a → a.1 = (s ⟨t.val, by omega⟩).1 := by
    intro t a ht
    dsimp only [fNew] at ht
    split_ifs at ht with hc h0 h1
    · simp only [Option.some.injEq] at ht; rw [← ht]
    · simp only [Option.some.injEq] at ht; rw [← ht]
    · simp only [Option.some.injEq] at ht; rw [← ht]
    · have hadj := hfAlg_val.1 t a ht
      have hget : l.get t = s ⟨t.val, by omega⟩ := by simp [l]
      rw [hget] at hadj
      exact hadj.1
  have hfNew_val : Audit.A4416.RealizationMatching (Audit.A4416.multiAdj k) l fNew := by
    constructor
    · intro t a ht
      have hget : l.get t = s ⟨t.val, by omega⟩ := by simp [l]
      rw [hget]
      let t' : Fin (3 * k) := ⟨t.val, by omega⟩
      dsimp only [fNew] at ht
      split_ifs at ht with hc h0 h1
      · let c := (s t').1
        have hT : (Tof c).card = 3 := hc.choose
        let emb := (Tof c).orderEmbOfFin hT
        have hspec := hc.choose_spec
        have hne : (s (emb 1)).2 ≠ (s (emb 0)).2 := hspec.1.symm
        have hpm := (six_pair_perfect_match (s (emb 0)).2 (s (emb 1)).2 hne).choose_spec.choose_spec.choose_spec
        simp only [Option.some.injEq] at ht; rw [← ht]
        refine ⟨rfl, ?_⟩
        have hs2 : (s ⟨t.val, by omega⟩).2 = (s (emb 0)).2 := congrArg (fun x => (s x).2) h0
        rw [hs2]; exact hpm.1
      · let c := (s t').1
        have hT : (Tof c).card = 3 := hc.choose
        let emb := (Tof c).orderEmbOfFin hT
        have hspec := hc.choose_spec
        have hne : (s (emb 1)).2 ≠ (s (emb 0)).2 := hspec.1.symm
        have hpm := (six_pair_perfect_match (s (emb 0)).2 (s (emb 1)).2 hne).choose_spec.choose_spec.choose_spec
        simp only [Option.some.injEq] at ht; rw [← ht]
        refine ⟨rfl, ?_⟩
        have hs2 : (s ⟨t.val, by omega⟩).2 = (s (emb 1)).2 := congrArg (fun x => (s x).2) h1
        rw [hs2]; exact hpm.2.1
      · let c := (s t').1
        have hT : (Tof c).card = 3 := hc.choose
        let emb := (Tof c).orderEmbOfFin hT
        have hspec := hc.choose_spec
        have ht'_mem : t' ∈ Tof c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hrange : Set.range emb = (Tof c : Set (Fin (3 * k))) := Finset.range_orderEmbOfFin (Tof c) hT
        have hex_r : ∃ r : Fin 3, emb r = t' := by
          have : t' ∈ Set.range emb := by rw [hrange]; exact ht'_mem
          exact this
        have hne : (s (emb 1)).2 ≠ (s (emb 0)).2 := hspec.1.symm
        have hpm := (six_pair_perfect_match (s (emb 0)).2 (s (emb 1)).2 hne).choose_spec.choose_spec.choose_spec
        obtain ⟨r, hr⟩ := hex_r
        have h2 : t' = emb 2 := by
          fin_cases r
          · exact absurd hr.symm h0
          · exact absurd hr.symm h1
          · exact hr.symm
        simp only [Option.some.injEq] at ht; rw [← ht]
        refine ⟨rfl, ?_⟩
        have hs2 : (s ⟨t.val, by omega⟩).2 = (s (emb 2)).2 := congrArg (fun x => (s x).2) h2
        rw [hs2, ← hspec.2.1]; exact hpm.2.2.1
      · have hadj := hfAlg_val.1 t a ht
        rwa [hget] at hadj
    · intro t1 t2 a h1 h2
      have hc1 : a.1 = (s ⟨t1.val, by omega⟩).1 := hcopy_eq t1 a h1
      have hc2 : a.1 = (s ⟨t2.val, by omega⟩).1 := hcopy_eq t2 a h2
      have hceq : (s ⟨t1.val, by omega⟩).1 = (s ⟨t2.val, by omega⟩).1 := hc1.symm.trans hc2
      by_cases hc : isBadCopy p s (s ⟨t1.val, by omega⟩).1
      · have hc' : isBadCopy p s (s ⟨t2.val, by omega⟩).1 := hceq ▸ hc
        let c := (s ⟨t1.val, by omega⟩).1
        have hT : (Tof c).card = 3 := hc.choose
        let emb := (Tof c).orderEmbOfFin hT
        have hne : (s (emb 1)).2 ≠ (s (emb 0)).2 := hc.choose_spec.1.symm
        have hpm := (six_pair_perfect_match (s (emb 0)).2 (s (emb 1)).2 hne).choose_spec.choose_spec.choose_spec
        have hpm_inj : ∀ r1 r2 : Fin 3, perfMatch c hc r1 = perfMatch c hc r2 → r1 = r2 := by
          intro r1 r2 hr
          fin_cases r1 <;> fin_cases r2 <;> dsimp only [perfMatch] at hr <;>
            first | rfl | exact absurd hr hpm.2.2.2.1 | exact absurd hr hpm.2.2.2.2.1 |
              exact absurd hr hpm.2.2.2.2.2 | exact absurd hr.symm hpm.2.2.2.1 |
              exact absurd hr.symm hpm.2.2.2.2.1 | exact absurd hr.symm hpm.2.2.2.2.2
        have hrange : Set.range emb = (Tof c : Set (Fin (3 * k))) := Finset.range_orderEmbOfFin (Tof c) hT
        have hex1 : ∃ r1 : Fin 3, emb r1 = ⟨t1.val, by omega⟩ := by
          have : (⟨t1.val, by omega⟩ : Fin (3 * k)) ∈ Set.range emb := by
            rw [hrange]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          exact this
        have hex2 : ∃ r2 : Fin 3, emb r2 = ⟨t2.val, by omega⟩ := by
          have : (⟨t2.val, by omega⟩ : Fin (3 * k)) ∈ Set.range emb := by
            rw [hrange]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hceq.symm⟩
          exact this
        obtain ⟨r1, hr1⟩ := hex1
        obtain ⟨r2, hr2⟩ := hex2
        have hval_r : ∀ (t : Fin l.length) (r : Fin 3), emb r = ⟨t.val, by omega⟩ →
            fNew t = some (c, perfMatch c hc r) := by
          intro t r hr
          have hct : (s ⟨t.val, by omega⟩).1 = c := by
            have hmem : emb r ∈ Tof c := by
              rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self r
            rw [← hr]; exact (Finset.mem_filter.mp hmem).2
          dsimp only [fNew]
          have hcast : isBadCopy p s (s ⟨t.val, by omega⟩).1 := by rw [hct]; exact hc
          simp only [hcast, ↓reduceDIte]
          have hsub : ∀ (c' : Fin k) (h1 : isBadCopy p s c') (h2 : isBadCopy p s c),
              c' = c →
              (if (⟨t.val, by omega⟩ : Fin (3 * k)) = (Tof c').orderEmbOfFin h1.choose 0
                then some (c', perfMatch c' h1 0)
               else if (⟨t.val, by omega⟩ : Fin (3 * k)) = (Tof c').orderEmbOfFin h1.choose 1
                then some (c', perfMatch c' h1 1)
               else some (c', perfMatch c' h1 2)) =
              some (c, perfMatch c h2 r) := by
            intro c' h1 h2 heq_c
            subst heq_c
            change (if (⟨t.val, by omega⟩ : Fin (3 * k)) = emb 0
              then some (c, perfMatch c hc 0)
              else if (⟨t.val, by omega⟩ : Fin (3 * k)) = emb 1
              then some (c, perfMatch c hc 1)
              else some (c, perfMatch c hc 2)) = some (c, perfMatch c hc r)
            rw [← hr]
            fin_cases r
            · simp
            · have hne10 : emb 1 ≠ emb 0 := fun h => by have := emb.injective h; simp at this
              simp [hne10]
            · have hne20 : emb 2 ≠ emb 0 := fun h => by have := emb.injective h; simp at this
              have hne21 : emb 2 ≠ emb 1 := fun h => by have := emb.injective h; simp at this
              simp [hne20, hne21]
          exact hsub (s ⟨t.val, by omega⟩).1 hcast hc hct
        have hf1 := hval_r t1 r1 hr1
        have hf2 := hval_r t2 r2 hr2
        rw [hf1] at h1; rw [hf2] at h2
        have hpa : perfMatch c hc r1 = perfMatch c hc r2 := by
          have := Option.some.inj (h1.trans h2.symm)
          exact congrArg Prod.snd this
        have hr_eq : r1 = r2 := hpm_inj r1 r2 hpa
        subst hr_eq
        have hv : t1.val = t2.val := congrArg (Fin.val : Fin (3 * k) → ℕ) (hr1.symm.trans hr2)
        exact Fin.ext hv
      · have hc' : ¬ isBadCopy p s (s ⟨t2.val, by omega⟩).1 := by rw [← hceq]; exact hc
        dsimp only [fNew] at h1 h2
        simp only [hc, hc', ↓reduceDIte] at h1 h2
        exact hfAlg_val.2 t1 t2 a h1 h2
  -- Compare cardinalities copy by copy
  have hcard_part : ∀ g : Fin l.length → Option (Fin k × Audit.A4416.SixAd),
      (Finset.univ.filter fun t : Fin l.length => (g t).isSome).card =
        ∑ c : Fin k, ((Tof c).filter fun t : Fin (3 * k) =>
          (g ⟨t.val, by omega⟩).isSome).card := by
    intro g
    have hbij : (Finset.univ.filter fun t : Fin l.length => (g t).isSome).card =
        (Finset.univ.filter fun t : Fin (3 * k) => (g ⟨t.val, by omega⟩).isSome).card := by
      refine Finset.card_bij (fun t _ => ⟨t.val, by omega⟩) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      · intro t1 _ t2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) h)
      · intro t ht; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_filter]
    have hsum : (∑ t : Fin (3 * k), if (g ⟨t.val, by omega⟩).isSome then 1 else 0) =
        ∑ c : Fin k, ∑ t ∈ Tof c, if (g ⟨t.val, by omega⟩).isSome then 1 else 0 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext t; simp [Tof]
      · intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [hsum]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.card_filter]
  have hcopy_le : ∀ c : Fin k,
      ((Tof c).filter fun t : Fin (3 * k) => (fAlg ⟨t.val, by omega⟩).isSome).card +
        (if isBadCopy p s c then 1 else 0) ≤
      ((Tof c).filter fun t : Fin (3 * k) => (fNew ⟨t.val, by omega⟩).isSome).card := by
    intro c
    by_cases hc : isBadCopy p s c
    · simp only [hc, ↓reduceIte]
      have hnew_all : ((Tof c).filter fun t : Fin (3 * k) => (fNew ⟨t.val, by omega⟩).isSome) = Tof c := by
        ext t; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro ht
        have hst : (s t).1 = c := (Finset.mem_filter.mp ht).2
        dsimp only [fNew]
        have hcast : isBadCopy p s (s t).1 := by rw [hst]; exact hc
        simp only [hcast, ↓reduceDIte]
        split_ifs <;> rfl
      rw [hnew_all, hc.choose]
      have halg_le2 := hc.choose_spec.2.2
      exact Nat.add_le_of_le_sub (by omega) halg_le2
    · simp only [hc, ↓reduceIte, add_zero]
      have heq_f : ((Tof c).filter fun t : Fin (3 * k) => (fNew ⟨t.val, by omega⟩).isSome) =
          ((Tof c).filter fun t : Fin (3 * k) => (fAlg ⟨t.val, by omega⟩).isSome) := by
        ext t; simp only [Finset.mem_filter]
        refine and_congr_right (fun ht => ?_)
        have hst : (s t).1 = c := (Finset.mem_filter.mp ht).2
        dsimp only [fNew]
        have hcast : ¬ isBadCopy p s (s t).1 := by rw [hst]; exact hc
        simp only [hcast, ↓reduceDIte]
      rw [heq_f]
  have htot : (Finset.univ.filter fun t : Fin l.length => (fAlg t).isSome).card + Bad.card ≤
      (Finset.univ.filter fun t : Fin l.length => (fNew t).isSome).card := by
    rw [hcard_part fAlg, hcard_part fNew]
    have hBad : Bad.card = ∑ c : Fin k, if isBadCopy p s c then 1 else 0 := by
      dsimp only [Bad]; rw [Finset.card_filter]
    rw [hBad, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun c _ => hcopy_le c)
  rw [onlineAlgMatch_card (Audit.A4416.multiAdj k) p l] at htot
  exact le_trans htot (le_optSize_of_matching (Audit.A4416.multiAdj k) l fNew hfNew_val)

/-- Given a 3-element set T of positions, fixed arrivals outside T (not in copy c), and 3 impressions
    in copy c, reconstruct the full length-3k arrival sequence. -/
def rebuildSeq {k : ℕ} (c : Fin k) (T : Finset (Fin (3 * k))) (hT : T.card = 3)
    (sOut : {t : Fin (3 * k) // t ∉ T} → {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c})
    (v : Fin 3 → Fin 3) : Fin (3 * k) → Fin k × Audit.A4416.SixImp :=
  let emb := T.orderEmbOfFin hT
  fun t =>
    if ht : t ∈ T then
      if t = emb 0 then (c, v 0)
      else if t = emb 1 then (c, v 1)
      else (c, v 2)
    else (sOut ⟨t, ht⟩).1

lemma rebuildSeq_eval_emb {k : ℕ} (c : Fin k) (T : Finset (Fin (3 * k))) (hT : T.card = 3)
    (sOut : {t : Fin (3 * k) // t ∉ T} → {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c})
    (v : Fin 3 → Fin 3) (r : Fin 3) :
    rebuildSeq c T hT sOut v (T.orderEmbOfFin hT r) = (c, v r) := by
  let emb := T.orderEmbOfFin hT
  have hmem : T.orderEmbOfFin hT r ∈ T := Finset.orderEmbOfFin_mem T hT r
  dsimp only [rebuildSeq]
  simp only [hmem, ↓reduceDIte]
  fin_cases r
  · simp
  · have h10 : emb 1 ≠ emb 0 := fun h => by have := emb.injective h; simp at this
    simp [emb, h10]
  · have h20 : emb 2 ≠ emb 0 := fun h => by have := emb.injective h; simp at this
    have h21 : emb 2 ≠ emb 1 := fun h => by have := emb.injective h; simp at this
    simp [emb, h20, h21]

lemma rebuildSeq_filter_eq {k : ℕ} (c : Fin k) (T : Finset (Fin (3 * k))) (hT : T.card = 3)
    (sOut : {t : Fin (3 * k) // t ∉ T} → {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c})
    (v : Fin 3 → Fin 3) :
    (Finset.univ.filter fun t : Fin (3 * k) => (rebuildSeq c T hT sOut v t).1 = c) = T := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [rebuildSeq]
  by_cases ht : t ∈ T
  · simp only [ht, ↓reduceDIte, iff_true]
    split_ifs <;> rfl
  · simp only [ht, ↓reduceDIte, iff_false]
    exact (sOut ⟨t, ht⟩).2

lemma rebuildSeq_isBadCopy {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)]
    (p : Audit.A4416.OnlinePolicy (Fin k × Audit.A4416.SixImp) (Fin k × Audit.A4416.SixAd))
    (c : Fin k) (T : Finset (Fin (3 * k))) (hT : T.card = 3)
    (sOut : {t : Fin (3 * k) // t ∉ T} → {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c})
    (i0 : Fin 3) :
    let emb := T.orderEmbOfFin hT
    let pre : List (Fin k × Audit.A4416.SixImp) :=
      List.ofFn (fun u : Fin (emb 0).val =>
        (sOut ⟨⟨u.val, by omega⟩, fun hmem => by
          have hle : emb 0 ≤ ⟨u.val, by omega⟩ := by
            have hrange : Set.range emb = (T : Set (Fin (3 * k))) := Finset.range_orderEmbOfFin T hT
            have : (⟨u.val, by omega⟩ : Fin (3 * k)) ∈ Set.range emb := by rw [hrange]; exact hmem
            obtain ⟨r, hr⟩ := this
            rw [← hr]
            exact emb.monotone (Fin.zero_le r)
          have : (emb 0).val ≤ u.val := hle
          omega⟩).1)
    let j := badNextMulti (p.choice (pre ++ [(c, i0)])) c i0
    isBadCopy p (rebuildSeq c T hT sOut ![i0, j, j]) c := by
  classical
  intro emb pre j
  let s := rebuildSeq c T hT sOut ![i0, j, j]
  have hfilt : (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c) = T :=
    rebuildSeq_filter_eq c T hT sOut ![i0, j, j]
  have hcard : (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c).card = 3 := by
    rw [hfilt]; exact hT
  refine ⟨hcard, ?_, ?_, ?_⟩
  · have hcast : ∀ r : Fin 3, (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c).orderEmbOfFin hcard r = emb r := by
      intro r
      have h1 : ∀ (U V : Finset (Fin (3 * k))) (hU : U.card = 3) (hV : V.card = 3),
          U = V → U.orderEmbOfFin hU r = V.orderEmbOfFin hV r := by
        intro U V hU hV hUV; subst hUV; rfl
      exact h1 _ T hcard hT hfilt
    rw [hcast 0, hcast 1, rebuildSeq_eval_emb, rebuildSeq_eval_emb]
    simpa using (badNextMulti_ne (p.choice (pre ++ [(c, i0)])) c i0).symm
  · have hcast : ∀ r : Fin 3, (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c).orderEmbOfFin hcard r = emb r := by
      intro r
      have h1 : ∀ (U V : Finset (Fin (3 * k))) (hU : U.card = 3) (hV : V.card = 3),
          U = V → U.orderEmbOfFin hU r = V.orderEmbOfFin hV r := by
        intro U V hU hV hUV; subst hUV; rfl
      exact h1 _ T hcard hT hfilt
    rw [hcast 1, hcast 2, rebuildSeq_eval_emb, rebuildSeq_eval_emb]
    rfl
  · rw [hfilt]
    let f := onlineAlgMatch (Audit.A4416.multiAdj k) p (List.ofFn s)
    have hval := onlineAlgMatch_valid (Audit.A4416.multiAdj k) p (List.ofFn s)
    change (T.filter fun t : Fin (3 * k) =>
      (f ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome).card ≤ 2
    by_contra hgt
    have hge3 : 3 ≤ (T.filter fun t : Fin (3 * k) =>
        (f ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome).card := by omega
    have hall : ∀ t ∈ T, (f ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome := by
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun t : Fin (3 * k) =>
          (f ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome) T) (by omega)
      intro t ht
      have : t ∈ T.filter (fun t : Fin (3 * k) => (f ⟨t.val, by rw [List.length_ofFn]; exact t.isLt⟩).isSome) := by
        rw [heq]; exact ht
      exact (Finset.mem_filter.mp this).2
    let t0 : Fin (List.ofFn s).length := ⟨(emb 0).val, by rw [List.length_ofFn]; exact (emb 0).isLt⟩
    let t1 : Fin (List.ofFn s).length := ⟨(emb 1).val, by rw [List.length_ofFn]; exact (emb 1).isLt⟩
    let t2 : Fin (List.ofFn s).length := ⟨(emb 2).val, by rw [List.length_ofFn]; exact (emb 2).isLt⟩
    obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.mp (hall (emb 0) (Finset.orderEmbOfFin_mem T hT 0))
    obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp (hall (emb 1) (Finset.orderEmbOfFin_mem T hT 1))
    obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp (hall (emb 2) (Finset.orderEmbOfFin_mem T hT 2))
    have h01 : a0 ≠ a1 := fun h => by
      have heq := hval.2 t0 t1 a0 ha0 (h ▸ ha1)
      have hv : (emb 0).val = (emb 1).val := congrArg (Fin.val : Fin (List.ofFn s).length → ℕ) heq
      have := emb.injective (Fin.ext hv); simp at this
    have h02 : a0 ≠ a2 := fun h => by
      have heq := hval.2 t0 t2 a0 ha0 (h ▸ ha2)
      have hv : (emb 0).val = (emb 2).val := congrArg (Fin.val : Fin (List.ofFn s).length → ℕ) heq
      have := emb.injective (Fin.ext hv); simp at this
    have h12 : a1 ≠ a2 := fun h => by
      have heq := hval.2 t1 t2 a1 ha1 (h ▸ ha2)
      have hv : (emb 1).val = (emb 2).val := congrArg (Fin.val : Fin (List.ofFn s).length → ℕ) heq
      have := emb.injective (Fin.ext hv); simp at this
    have hadj1 : Audit.A4416.multiAdj k a1 (c, j) := by
      have h := hval.1 t1 a1 ha1
      have hg : (List.ofFn s).get t1 = (c, j) := by
        simpa [t1, s] using rebuildSeq_eval_emb c T hT sOut ![i0, j, j] 1
      rwa [hg] at h
    have hadj2 : Audit.A4416.multiAdj k a2 (c, j) := by
      have h := hval.1 t2 a2 ha2
      have hg : (List.ofFn s).get t2 = (c, j) := by
        simpa [t2, s] using rebuildSeq_eval_emb c T hT sOut ![i0, j, j] 2
      rwa [hg] at h
    -- Express List.ofFn s = pre ++ (c, i0) :: post
    have htake : (List.ofFn s).take (emb 0).val = pre := by
      apply List.ext_getElem
      · simp [pre, (emb 0).isLt.le]
      · intro idx h1 h2
        have hidx_lt : idx < (emb 0).val := by simpa [pre] using h2
        have hidx_3k : idx < 3 * k := lt_trans hidx_lt (emb 0).isLt
        simp only [List.getElem_take, List.getElem_ofFn, pre]
        have hnmem : (⟨idx, hidx_3k⟩ : Fin (3 * k)) ∉ T := fun hmem => by
          have hrange : Set.range emb = (T : Set (Fin (3 * k))) := Finset.range_orderEmbOfFin T hT
          have : (⟨idx, hidx_3k⟩ : Fin (3 * k)) ∈ Set.range emb := by rw [hrange]; exact hmem
          obtain ⟨r, hr⟩ := this
          have hle : emb 0 ≤ emb r := emb.monotone (Fin.zero_le r)
          rw [hr] at hle
          have : (emb 0).val ≤ idx := hle
          omega
        dsimp only [s, rebuildSeq]
        simp only [hnmem, ↓reduceDIte]
    have hsplit : List.ofFn s = pre ++ (c, i0) :: (List.ofFn s).drop ((emb 0).val + 1) := by
      have h1 := (List.take_append_drop (emb 0).val (List.ofFn s)).symm
      rw [htake] at h1
      have hdrop : (List.ofFn s).drop (emb 0).val =
          (List.ofFn s)[(emb 0).val]'(by rw [List.length_ofFn]; exact (emb 0).isLt) ::
          (List.ofFn s).drop ((emb 0).val + 1) :=
        List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact (emb 0).isLt)
      have hget0 : (List.ofFn s)[(emb 0).val]'(by rw [List.length_ofFn]; exact (emb 0).isLt) = (c, i0) := by
        simpa [s] using rebuildSeq_eval_emb c T hT sOut ![i0, j, j] 0
      rw [hdrop, hget0] at h1
      exact h1
    have hpre_ne_c : ∀ x ∈ pre, x.1 ≠ c := by
      intro x hx
      simp only [pre, List.mem_ofFn] at hx
      obtain ⟨u, rfl⟩ := hx
      exact (sOut _).2
    let usedPre := (Audit.A4416.onlineRunAux (Audit.A4416.multiAdj k) p ∅ 0 [] pre).1
    have hnot_used : ∀ x : Fin 3, (c, x) ∉ usedPre := by
      intro x hx
      rcases onlineRunAux_used_mem (Audit.A4416.multiAdj k) p ∅ 0 [] pre hx with h0 | ⟨y, hy, hE⟩
      · exact Finset.notMem_empty _ h0
      · exact hpre_ne_c y hy hE.1.symm
    have hget_f0 : f t0 = (match p.choice (pre ++ [(c, i0)]) with
        | none => none
        | some a => if a ∈ usedPre ∨ ¬ Audit.A4416.multiAdj k a (c, i0) then none else some a) := by
      dsimp only [f, onlineAlgMatch, t0]
      have hlen_pre : pre.length = (emb 0).val := by simp [pre]
      have hml := onlineMatchList_append (Audit.A4416.multiAdj k) p ∅ [] pre
        ((c, i0) :: (List.ofFn s).drop ((emb 0).val + 1))
      have hml_len : (onlineMatchList (Audit.A4416.multiAdj k) p ∅ [] pre).length = (emb 0).val := by
        rw [onlineMatchList_length, hlen_pre]
      have hget_eq : (onlineMatchList (Audit.A4416.multiAdj k) p ∅ [] (List.ofFn s))[(emb 0).val]'(by
            rw [onlineMatchList_length, List.length_ofFn]; exact (emb 0).isLt) =
          (onlineMatchList (Audit.A4416.multiAdj k) p usedPre pre
            ((c, i0) :: (List.ofFn s).drop ((emb 0).val + 1)))[0]'(by rw [onlineMatchList_length]; simp) := by
        have hstep : ∀ (L1 L2 : List (Option (Fin k × Audit.A4416.SixAd))) (hL : L1 = L2)
            (idx : ℕ) (h1 : idx < L1.length) (h2 : idx < L2.length), L1[idx]'h1 = L2[idx]'h2 := by
          intro L1 L2 hL idx h1 h2; subst hL; rfl
        have h1 : (onlineMatchList (Audit.A4416.multiAdj k) p ∅ [] (List.ofFn s))[(emb 0).val]'(by
              rw [onlineMatchList_length, List.length_ofFn]; exact (emb 0).isLt) =
            (onlineMatchList (Audit.A4416.multiAdj k) p ∅ [] pre ++
              onlineMatchList (Audit.A4416.multiAdj k) p usedPre pre
                ((c, i0) :: (List.ofFn s).drop ((emb 0).val + 1)))[(emb 0).val]'(by
              rw [List.length_append, hml_len, onlineMatchList_length]; simp) :=
          hstep _ _ (by conv_lhs => rw [hsplit, hml, List.nil_append]) _ _ _
        rw [h1, List.getElem_append_right (by omega)]
        simp [hml_len]
      rw [hget_eq, onlineMatchList_cons_head (Audit.A4416.multiAdj k) p usedPre pre (c, i0)
        ((List.ofFn s).drop ((emb 0).val + 1))]
      cases p.choice (pre ++ [(c, i0)]) with
      | none => rfl
      | some a =>
        by_cases h : a ∈ usedPre ∨ ¬ Audit.A4416.multiAdj k a (c, i0) <;> simp [h]
    rw [hget_f0] at ha0
    cases hch : p.choice (pre ++ [(c, i0)]) with
    | none =>
      simp only [hch] at ha0
      simp at ha0
    | some a =>
      simp only [hch] at ha0
      by_cases hbad : a ∈ usedPre ∨ ¬ Audit.A4416.multiAdj k a (c, i0)
      · simp only [hbad, ↓reduceIte] at ha0
        simp at ha0
      · simp only [hbad, ↓reduceIte, Option.some.injEq] at ha0
        subst ha0
        push Not at hbad
        rcases a with ⟨ca, aa⟩
        have hca : ca = c := hbad.2.1
        have haa_adj : aa = i0 ∨ aa = i0 - 1 := (sixAdj_iff aa i0).mp hbad.2.2
        have hj_eq : j = if aa = i0 - 1 then i0 - 1 else i0 + 1 := by
          dsimp only [j, badNextMulti]; rw [hch]; simp [hca]
        have ha_in_j : Audit.A4416.sixAdj aa j := by
          rcases haa_adj with haa_eq | haa_eq
          · rw [haa_eq] at hj_eq ⊢
            have hne : i0 ≠ i0 - 1 := by fin_cases i0 <;> decide
            simp only [hne, ↓reduceIte] at hj_eq; rw [hj_eq]; unfold Audit.A4416.sixAdj; fin_cases i0 <;> decide
          · rw [haa_eq] at hj_eq ⊢
            simp only [↓reduceIte] at hj_eq; rw [hj_eq]; exact sixAdj_self (i0 - 1)
        rcases a1 with ⟨c1, b1⟩
        rcases a2 with ⟨c2, b2⟩
        have hc1 : c1 = c := hadj1.1
        have hc2 : c2 = c := hadj2.1
        have ha_p := (sixAdj_iff aa j).mp ha_in_j
        have h1_p := (sixAdj_iff b1 j).mp hadj1.2
        have h2_p := (sixAdj_iff b2 j).mp hadj2.2
        rcases ha_p with h0_e | h0_e <;> rcases h1_p with h1_e | h1_e <;> rcases h2_p with h2_e | h2_e
        · exact h01 (Prod.ext (hca.trans hc1.symm) (h0_e.trans h1_e.symm))
        · exact h01 (Prod.ext (hca.trans hc1.symm) (h0_e.trans h1_e.symm))
        · exact h02 (Prod.ext (hca.trans hc2.symm) (h0_e.trans h2_e.symm))
        · exact h12 (Prod.ext (hc1.trans hc2.symm) (h1_e.trans h2_e.symm))
        · exact h12 (Prod.ext (hc1.trans hc2.symm) (h1_e.trans h2_e.symm))
        · exact h02 (Prod.ext (hca.trans hc2.symm) (h0_e.trans h2_e.symm))
        · exact h01 (Prod.ext (hca.trans hc1.symm) (h0_e.trans h1_e.symm))
        · exact h01 (Prod.ext (hca.trans hc1.symm) (h0_e.trans h1_e.symm))

lemma card_badCopy_seqs_ge {k : ℕ} [DecidableRel (Audit.A4416.multiAdj k)] (hk : 0 < k)
    (p : Audit.A4416.OnlinePolicy (Fin k × Audit.A4416.SixImp) (Fin k × Audit.A4416.SixAd))
    (c : Fin k)
    [DecidablePred fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp => isBadCopy p s c] :
    3 * ((3 * k).choose 3) * (3 * k - 3) ^ (3 * k - 3) ≤
      (Finset.univ.filter fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp => isBadCopy p s c).card := by
  classical
  let BadSeqs := Finset.univ.filter fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp => isBadCopy p s c
  let Ts := Finset.powersetCard 3 (Finset.univ : Finset (Fin (3 * k)))
  have hpart : (∑ T ∈ Ts, (BadSeqs.filter fun s =>
      (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c) = T).card) ≤ BadSeqs.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro s hs
      obtain ⟨T, _, hmem⟩ := Finset.mem_biUnion.mp hs
      exact (Finset.mem_filter.mp hmem).1
    · intro T1 _ T2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hT_ge : ∀ T ∈ Ts, 3 * (3 * k - 3) ^ (3 * k - 3) ≤
      (BadSeqs.filter fun s => (Finset.univ.filter fun t : Fin (3 * k) => (s t).1 = c) = T).card := by
    intro T hTmem
    have hT : T.card = 3 := (Finset.mem_powersetCard.mp hTmem).2
    let emb := T.orderEmbOfFin hT
    let SOut := {t : Fin (3 * k) // t ∉ T} → {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c}
    let mkBad : SOut × Fin 3 → (Fin (3 * k) → Fin k × Audit.A4416.SixImp) := fun ⟨sOut, i0⟩ =>
      let pre : List (Fin k × Audit.A4416.SixImp) :=
        List.ofFn (fun u : Fin (emb 0).val =>
          (sOut ⟨⟨u.val, by omega⟩, fun hmem => by
            have hrange : Set.range emb = (T : Set (Fin (3 * k))) := Finset.range_orderEmbOfFin T hT
            have : (⟨u.val, by omega⟩ : Fin (3 * k)) ∈ Set.range emb := by rw [hrange]; exact hmem
            obtain ⟨r, hr⟩ := this
            have hle : emb 0 ≤ emb r := emb.monotone (Fin.zero_le r)
            rw [hr] at hle
            have : (emb 0).val ≤ u.val := hle
            omega⟩).1)
      let j := badNextMulti (p.choice (pre ++ [(c, i0)])) c i0
      rebuildSeq c T hT sOut ![i0, j, j]
    have hinj : Function.Injective mkBad := by
      rintro ⟨sOut1, i1⟩ ⟨sOut2, i2⟩ h
      have hi : i1 = i2 := by
        have h0 := congrFun h (emb 0)
        dsimp only [mkBad] at h0
        rw [rebuildSeq_eval_emb, rebuildSeq_eval_emb] at h0
        simpa using congrArg Prod.snd h0
      subst hi
      have hsOut : sOut1 = sOut2 := by
        funext ⟨t, ht⟩
        have h1 := congrFun h t
        dsimp only [mkBad, rebuildSeq] at h1
        simp only [ht, ↓reduceDIte] at h1
        exact Subtype.ext h1
      exact Prod.ext hsOut rfl
    have hcard_dom : Fintype.card (SOut × Fin 3) = 3 * (3 * k - 3) ^ (3 * k - 3) := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
      congr 1
      dsimp only [SOut]
      rw [Fintype.card_fun]
      have hct : Fintype.card {t : Fin (3 * k) // t ∉ T} = 3 * k - 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT]
      have hcx : Fintype.card {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c} = 3 * k - 3 := by
        have hcompl : Fintype.card {x : Fin k × Audit.A4416.SixImp // x.1 ≠ c} =
            (Finset.univ.filter fun x : Fin k × Audit.A4416.SixImp => x.1 ≠ c).card :=
          Fintype.card_subtype _
        have hadd : (Finset.univ.filter fun x : Fin k × Audit.A4416.SixImp => x.1 = c).card +
            (Finset.univ.filter fun x : Fin k × Audit.A4416.SixImp => x.1 ≠ c).card =
            (Finset.univ : Finset (Fin k × Audit.A4416.SixImp)).card := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl; intro x _; by_cases h : x.1 = c <;> simp [h]
        have hce : (Finset.univ.filter fun x : Fin k × Audit.A4416.SixImp => x.1 = c).card = 3 := by
          have heq : (Finset.univ.filter fun x : Fin k × Audit.A4416.SixImp => x.1 = c) =
              Finset.univ.image (fun i : Fin 3 => (c, i)) := by
            ext ⟨c', i⟩; simp [eq_comm]
          rw [heq, Finset.card_image_of_injective _ (fun i1 i2 h => congrArg Prod.snd h)]
          simp
        have htot : (Finset.univ : Finset (Fin k × Audit.A4416.SixImp)).card = 3 * k := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
        rw [hcompl]; omega
      rw [hct, hcx]
    rw [← hcard_dom, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn mkBad ?_ (fun x _ y _ h => hinj h)
    rintro ⟨sOut, i0⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact rebuildSeq_isBadCopy p c T hT sOut i0
    · exact rebuildSeq_filter_eq c T hT sOut _
  have hsum := Finset.sum_le_sum hT_ge
  rw [Finset.sum_const, smul_eq_mul] at hsum
  have hTs_card : Ts.card = (3 * k).choose 3 := by
    dsimp only [Ts]; rw [Finset.card_powersetCard]; simp
  rw [hTs_card] at hsum
  have hrew : (3 * k).choose 3 * (3 * (3 * k - 3) ^ (3 * k - 3)) =
      3 * (3 * k).choose 3 * (3 * k - 3) ^ (3 * k - 3) := by ring
  have hBad_card : BadSeqs.card =
      (Finset.univ.filter fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp => isBadCopy p s c).card := by
    congr 1
  omega

lemma badCopy_prob_lower_bound {k : ℕ} (hk : 0 < k) :
    (2 : ℝ) / 243 ≤
      (3 * ((3 * k).choose 3 : ℝ) * ((3 * k - 3 : ℕ) : ℝ) ^ (3 * k - 3)) / ((3 * k : ℝ) ^ (3 * k)) := by
  by_cases hk1 : k = 1
  · subst hk1; norm_num
  have hk2 : 2 ≤ k := by omega
  have h3k_pos : (0 : ℝ) < (3 * k : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hchoose_ge : 2 * (k : ℝ) ^ 3 ≤ ((3 * k).choose 3 : ℝ) := by
    have hnat : 12 * k ^ 3 ≤ 6 * (3 * k).choose 3 := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 3 * k by omega)
      have h2 : Nat.factorial (3 * k) = (3 * k) * (3 * k - 1) * (3 * k - 2) * Nat.factorial (3 * k - 3) := by
        obtain ⟨m, hm⟩ : ∃ m, 3 * k = m + 3 := ⟨3 * k - 3, by omega⟩
        rw [hm]; simp [Nat.factorial_succ]; ring
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h2, h3] at h1
      have hne : Nat.factorial (3 * k - 3) ≠ 0 := Nat.factorial_ne_zero _
      have hmul : ((3 * k).choose 3 * 6) * Nat.factorial (3 * k - 3) =
          ((3 * k) * (3 * k - 1) * (3 * k - 2)) * Nat.factorial (3 * k - 3) := by linarith
      have hch_eq := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) hmul
      have hb1 : 2 * k ≤ 3 * k - 1 := by omega
      have hb2 : 2 * k ≤ 3 * k - 2 := by omega
      have hm1 : (3 * k) * (2 * k) ≤ (3 * k) * (3 * k - 1) := Nat.mul_le_mul_left _ hb1
      have hm2 : (3 * k) * (2 * k) * (2 * k) ≤ (3 * k) * (3 * k - 1) * (3 * k - 2) := Nat.mul_le_mul hm1 hb2
      have h12 : (3 * k) * (2 * k) * (2 * k) = 12 * k ^ 3 := by ring
      omega
    have hnat2 : 2 * k ^ 3 ≤ (3 * k).choose 3 := by omega
    exact_mod_cast hnat2
  have hpow_ge : (1 : ℝ) / 27 ≤ (((3 * k - 3 : ℕ) : ℝ) / (3 * k : ℝ)) ^ (3 * k - 3) := by
    have hsub : ((3 * k - 3 : ℕ) : ℝ) / (3 * k : ℝ) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      have h1 : ((3 * k - 3 : ℕ) : ℝ) = 3 * ((k - 1 : ℕ) : ℝ) := by
        have : 3 * k - 3 = 3 * (k - 1) := by omega
        exact_mod_cast this
      rw [h1]; field_simp [ne_of_gt hk_pos]
    rw [hsub]
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hinv_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (1 + 1 / ((k - 1 : ℕ) : ℝ))⁻¹ := by
      have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
      rw [hk_eq]; field_simp [ne_of_gt hkm1_pos]
    have hbase_le : (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) ≤ Real.exp 1 := by
      have h1 : 1 + 1 / ((k - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((k - 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((k - 1 : ℕ) : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity) h1 (k - 1)
      rw [← Real.exp_nat_mul] at h2
      have h3 : ((k - 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) = 1 := by field_simp [ne_of_gt hkm1_pos]
      rwa [h3] at h2
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hstep1 : (1 : ℝ) / 3 ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) := by
      rw [hinv_eq, inv_pow, one_div]
      exact inv_anti₀ (by positivity) (le_trans hbase_le he1)
    have hstep3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hstep1 3
    rw [← pow_mul, show (k - 1) * 3 = 3 * k - 3 by omega] at hstep3
    norm_num at hstep3
    exact hstep3
  have hsplit : (3 * ((3 * k).choose 3 : ℝ) * ((3 * k - 3 : ℕ) : ℝ) ^ (3 * k - 3)) / ((3 * k : ℝ) ^ (3 * k)) =
      (1 / 9 : ℝ) * (((3 * k).choose 3 : ℝ) / (k : ℝ) ^ 3) *
        (((3 * k - 3 : ℕ) : ℝ) / (3 * k : ℝ)) ^ (3 * k - 3) := by
    rw [div_pow, show (3 * k : ℝ) ^ (3 * k) = (3 * k : ℝ) ^ 3 * (3 * k : ℝ) ^ (3 * k - 3) by
      rw [← pow_add]; congr 1; omega]
    field_simp [ne_of_gt hk_pos, ne_of_gt h3k_pos]
    ring
  rw [hsplit]
  have hch_div : (2 : ℝ) ≤ ((3 * k).choose 3 : ℝ) / (k : ℝ) ^ 3 :=
    (le_div_iff₀ (by positivity)).mpr hchoose_ge
  have hmul := mul_le_mul hch_div hpow_ge (by norm_num) (by positivity)
  linarith

lemma multi_expected_factor_le {k : ℕ} (hk : 0 < k)
    (μ : Audit.A4416.FiniteMix (Audit.A4416.OnlinePolicy (Fin k × Audit.A4416.SixImp) (Fin k × Audit.A4416.SixAd))) :
    Audit.A4416.multiExpectedFactor k μ ≤ 1 - (2 : ℝ) / 729 := by
  classical
  unfold Audit.A4416.multiExpectedFactor
  refine expectedPolicyRatio_le_of_det _ _ _ μ _ ?_
  intro p
  have h3k_pos : (0 : ℝ) < (3 * k : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hw_eq : ∀ s : Fin (3 * k) → Fin k × Audit.A4416.SixImp,
      Audit.A4416.sequenceWeight (fun _ => 1) (3 * k) s = ((3 * k : ℝ) ^ (3 * k))⁻¹ := by
    intro s
    unfold Audit.A4416.sequenceWeight
    simp only [Nat.cast_one, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [inv_pow]
  have hpt : ∀ s : Fin (3 * k) → Fin k × Audit.A4416.SixImp,
      Audit.A4416.policyRatio (Audit.A4416.multiAdj k) p (List.ofFn s) ≤
        1 - ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) / (3 * (k : ℝ)) := by
    intro s
    have hopt_pos := optSize_multi_pos hk s
    have hopt_ne : Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) ≠ 0 := ne_of_gt hopt_pos
    rw [policyRatio_eq_div (Audit.A4416.multiAdj k) p (List.ofFn s) hopt_ne]
    have hopt_pos_r : (0 : ℝ) < (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) :=
      Nat.cast_pos.mpr hopt_pos
    have hopt_le_r : (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) ≤ 3 * (k : ℝ) := by
      have := optSize_multi_le s
      exact_mod_cast this
    have hgap : (Audit.A4416.onlineAlgSize (Audit.A4416.multiAdj k) p (List.ofFn s) : ℝ) +
        ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) ≤
        (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) := by
      exact_mod_cast optSize_multi_ge_alg_add_badCopies p s
    have h1 : (Audit.A4416.onlineAlgSize (Audit.A4416.multiAdj k) p (List.ofFn s) : ℝ) /
          (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) ≤
        1 - ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) /
          (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hopt_pos_r]
      exact hgap
    have h2 : ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) / (3 * (k : ℝ)) ≤
        ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) /
          (Audit.A4416.optSize (Audit.A4416.multiAdj k) (List.ofFn s) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hopt_pos_r hopt_le_r
    linarith
  have hsum_w : (∑ _s : Fin (3 * k) → Fin k × Audit.A4416.SixImp, ((3 * k : ℝ) ^ (3 * k))⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin]
    have hcard_eq : (k * 3) ^ (3 * k) = (3 * k) ^ (3 * k) := by rw [mul_comm k 3]
    rw [hcard_eq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt (pow_pos h3k_pos _))
  simp_rw [hw_eq]
  calc (∑ s : Fin (3 * k) → Fin k × Audit.A4416.SixImp,
        ((3 * k : ℝ) ^ (3 * k))⁻¹ * Audit.A4416.policyRatio (Audit.A4416.multiAdj k) p (List.ofFn s))
      ≤ ∑ s : Fin (3 * k) → Fin k × Audit.A4416.SixImp,
          ((3 * k : ℝ) ^ (3 * k))⁻¹ *
            (1 - ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) / (3 * (k : ℝ))) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hpt s) (by positivity))
    _ = 1 - (1 / (3 * (k : ℝ))) *
          ∑ c : Fin k, ((Finset.univ.filter fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp =>
            isBadCopy p s c).card : ℝ) / ((3 * k : ℝ) ^ (3 * k)) := by
        have hsub : ∀ s : Fin (3 * k) → Fin k × Audit.A4416.SixImp,
            ((3 * k : ℝ) ^ (3 * k))⁻¹ *
              (1 - ((Finset.univ.filter fun c : Fin k => isBadCopy p s c).card : ℝ) / (3 * (k : ℝ))) =
            ((3 * k : ℝ) ^ (3 * k))⁻¹ -
              (1 / (3 * (k : ℝ))) * (((3 * k : ℝ) ^ (3 * k))⁻¹ *
                ∑ c : Fin k, if isBadCopy p s c then (1 : ℝ) else 0) := by
          intro s
          rw [Finset.sum_boole]
          ring
        simp_rw [hsub, Finset.sum_sub_distrib, hsum_w, ← Finset.mul_sum]
        congr 2
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul]
    _ ≤ 1 - (1 / (3 * (k : ℝ))) * ∑ _c : Fin k, ((2 : ℝ) / 243) := by
        apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro c _
        have hcnt : (3 * ((3 * k).choose 3 : ℝ) * ((3 * k - 3 : ℕ) : ℝ) ^ (3 * k - 3)) ≤
            ((Finset.univ.filter fun s : Fin (3 * k) → Fin k × Audit.A4416.SixImp =>
              isBadCopy p s c).card : ℝ) := by
          exact_mod_cast card_badCopy_seqs_ge hk p c
        exact le_trans (badCopy_prob_lower_bound hk)
          (div_le_div_of_nonneg_right hcnt (by positivity))
    _ = 1 - (2 : ℝ) / 729 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hk_pos]
        ring

/- Part 5: Main theorem Audit.A4416.claim_1 -/

theorem solution : Audit.A4416.claim_1 := by
  refine ⟨fun μ => six_expected_factor_le μ, ?_⟩
  refine ⟨(2 : ℝ) / 729, by norm_num, ?_⟩
  intro k hk μ
  exact multi_expected_factor_le hk μ

end Sub.S6305
