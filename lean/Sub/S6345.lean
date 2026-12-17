import Mathlib
import Audit.A4123
import Audit.A4123s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6345

lemma walk_mem_iff {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) {u v : V} (w : G.Walk u v) :
    u ∈ S ↔ v ∈ S := by
  induction w with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hS _ _ hadj).trans ih

lemma connected5_of_connected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P Q : Finset V}
    (hbip : Audit.A4123s5.isBipartite G P Q) (hconn : G.Connected) :
    Audit.A4123.connected5 P Q G.Adj := by
  obtain ⟨hdisj, hunion, hadj⟩ := hbip
  intro X hXP Y hYQ hXY
  let S : Set V := {v | v ∈ X ∨ v ∈ Y}
  have hS : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S) := by
    intro u v huv
    rcases hadj u v huv with ⟨huP, hvQ⟩ | ⟨huQ, hvP⟩
    · have huY : u ∉ Y := fun h => Finset.disjoint_left.mp hdisj huP (hYQ h)
      have hvX : v ∉ X := fun h => Finset.disjoint_right.mp hdisj hvQ (hXP h)
      simp only [S, Set.mem_ofPred_eq, huY, hvX, or_false, false_or]
      exact hXY u huP v hvQ huv
    · have huX : u ∉ X := fun h => Finset.disjoint_right.mp hdisj huQ (hXP h)
      have hvY : v ∉ Y := fun h => Finset.disjoint_left.mp hdisj hvP (hYQ h)
      simp only [S, Set.mem_ofPred_eq, huX, hvY, or_false, false_or]
      exact (hXY v hvP u huQ (G.adj_symm huv)).symm
  obtain ⟨v0⟩ := hconn.nonempty
  by_cases hv0 : v0 ∈ S
  · left
    have hall : ∀ v : V, v ∈ S := fun v =>
      (walk_mem_iff hS (hconn.preconnected v0 v).some).mp hv0
    constructor
    · apply Finset.Subset.antisymm hXP
      intro u huP
      rcases hall u with huX | huY
      · exact huX
      · exact absurd (hYQ huY) (Finset.disjoint_left.mp hdisj huP)
    · apply Finset.Subset.antisymm hYQ
      intro v hvQ
      rcases hall v with hvX | hvY
      · exact absurd (hXP hvX) (Finset.disjoint_right.mp hdisj hvQ)
      · exact hvY
  · right
    have hnone : ∀ v : V, v ∉ S := fun v hv =>
      hv0 ((walk_mem_iff hS (hconn.preconnected v0 v).some).mpr hv)
    constructor
    · exact Finset.eq_empty_of_forall_notMem fun u huX => hnone u (Or.inl huX)
    · exact Finset.eq_empty_of_forall_notMem fun v hvY => hnone v (Or.inr hvY)

lemma degree_eq_filter_card_left {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finset V}
    (hbip : Audit.A4123s5.isBipartite G P Q) {u : V} (hu : u ∈ P) :
    (Q.filter (G.Adj u)).card = G.degree u := by
  obtain ⟨hdisj, _, hadj⟩ := hbip
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.2
  · intro huv
    refine ⟨?_, huv⟩
    rcases hadj u v huv with ⟨_, hvQ⟩ | ⟨huQ, _⟩
    · exact hvQ
    · exact absurd huQ (Finset.disjoint_left.mp hdisj hu)

lemma degree_eq_filter_card_right {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finset V}
    (hbip : Audit.A4123s5.isBipartite G P Q) {v : V} (hv : v ∈ Q) :
    (P.filter (fun u => G.Adj u v)).card = G.degree v := by
  obtain ⟨hdisj, _, hadj⟩ := hbip
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => G.adj_symm h.2
  · intro hvu
    have huv := G.adj_symm hvu
    refine ⟨?_, huv⟩
    rcases hadj u v huv with ⟨huP, _⟩ | ⟨_, hvP⟩
    · exact huP
    · exact absurd hvP (Finset.disjoint_right.mp hdisj hv)

theorem solution : Audit.A4123.claim_5 ↔ Audit.A4123s5.claim_1 := by
  constructor
  · intro h V _ _ G _ P Q hbip hbireg c hc P0 Q0 hP0 hQ0 hind
    obtain ⟨⟨dP, hdP⟩, ⟨dQ, hdQ⟩⟩ := hbireg
    have hd : ∀ a ∈ P, (@Finset.filter V (G.Adj a) (fun _ => Classical.propDecidable _) Q).card = dP :=
      fun a ha => by
        convert (degree_eq_filter_card_left hbip ha).trans (hdP a ha)
    have he : ∀ b ∈ Q, (@Finset.filter V (fun a => G.Adj a b) (fun _ => Classical.propDecidable _) P).card = dQ :=
      fun b hb => by
        convert (degree_eq_filter_card_right hbip hb).trans (hdQ b hb)
    have hind' : ∀ a ∈ P0, ∀ b ∈ Q0, ¬ G.Adj a b := fun a ha b hb =>
      hind a (Finset.mem_union_left Q0 ha) b (Finset.mem_union_right P0 hb)
    have hres := h V V P Q G.Adj dP dQ P0 Q0 c hd he hP0 hQ0 hind' hc
    refine ⟨hres.1, fun hconn heq => ?_⟩
    rcases hres.2 (connected5_of_connected hbip hconn) heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp
    · right; simp
  · intro h α β P Q R d e X Y c hd he hXP hYQ hind hc
    classical
    by_cases hempty : P = ∅ ∧ Q = ∅
    · obtain ⟨rfl, rfl⟩ := hempty
      have hX : X = ∅ := Finset.subset_empty.mp hXP
      have hY : Y = ∅ := Finset.subset_empty.mp hYQ
      subst hX; subst hY
      simp
    · let V := {a : α // a ∈ P} ⊕ {b : β // b ∈ Q}
      let G : SimpleGraph V :=
        { Adj := fun u v => match u, v with
            | Sum.inl a, Sum.inr b => R a.1 b.1
            | Sum.inr b, Sum.inl a => R a.1 b.1
            | _, _ => False
          symm := ⟨fun u v huv => by cases u <;> cases v <;> exact huv⟩
          loopless := ⟨fun u hu => by cases u <;> exact hu⟩ }
      let inlEmb : {a : α // a ∈ P} ↪ V := ⟨Sum.inl, Sum.inl_injective⟩
      let inrEmb : {b : β // b ∈ Q} ↪ V := ⟨Sum.inr, Sum.inr_injective⟩
      let Pv : Finset V := Finset.univ.map inlEmb
      let Qv : Finset V := Finset.univ.map inrEmb
      let P0v : Finset V := (Finset.univ.filter (fun a : {a : α // a ∈ P} => a.1 ∈ X)).map inlEmb
      let Q0v : Finset V := (Finset.univ.filter (fun b : {b : β // b ∈ Q} => b.1 ∈ Y)).map inrEmb
      have hbip : Audit.A4123s5.isBipartite G Pv Qv := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro v hvP hvQ
          simp only [Pv, Qv, Finset.mem_map, Finset.mem_univ, true_and, inlEmb, inrEmb,
            Function.Embedding.coeFn_mk] at hvP hvQ
          obtain ⟨a, rfl⟩ := hvP
          obtain ⟨b, hb⟩ := hvQ
          exact Sum.inr_ne_inl hb
        · ext v
          simp only [Pv, Qv, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
            inlEmb, inrEmb, Function.Embedding.coeFn_mk, iff_true]
          cases v with
          | inl a => exact Or.inl ⟨a, rfl⟩
          | inr b => exact Or.inr ⟨b, rfl⟩
        · intro u v huv
          cases u with
          | inl a =>
            cases v with
            | inl a' => exact False.elim huv
            | inr b =>
              left
              simp [Pv, Qv, inlEmb, inrEmb]
          | inr b =>
            cases v with
            | inl a =>
              right
              simp [Pv, Qv, inlEmb, inrEmb]
            | inr b' => exact False.elim huv
      have hbireg : Audit.A4123s5.isBiregular G Pv Qv := by
        constructor
        · refine ⟨d, fun u hu => ?_⟩
          rw [← degree_eq_filter_card_left hbip hu]
          simp only [Pv, Finset.mem_map, Finset.mem_univ, true_and, inlEmb,
            Function.Embedding.coeFn_mk] at hu
          obtain ⟨a, rfl⟩ := hu
          rw [← hd a.1 a.2]
          simp only [Qv, Finset.filter_map, Finset.card_map]
          refine Finset.card_bij (fun (b : {b : β // b ∈ Q}) _ => b.1) ?_ ?_ ?_
          · intro b hb
            exact Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩
          · intro b1 _ b2 _ heq
            exact Subtype.ext heq
          · intro b hb
            obtain ⟨hbQ, hR⟩ := Finset.mem_filter.mp hb
            exact ⟨⟨b, hbQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩
        · refine ⟨e, fun v hv => ?_⟩
          rw [← degree_eq_filter_card_right hbip hv]
          simp only [Qv, Finset.mem_map, Finset.mem_univ, true_and, inrEmb,
            Function.Embedding.coeFn_mk] at hv
          obtain ⟨b, rfl⟩ := hv
          rw [← he b.1 b.2]
          simp only [Pv, Finset.filter_map, Finset.card_map]
          refine Finset.card_bij (fun (a : {a : α // a ∈ P}) _ => a.1) ?_ ?_ ?_
          · intro a ha
            exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
          · intro a1 _ a2 _ heq
            exact Subtype.ext heq
          · intro a ha
            obtain ⟨haP, hR⟩ := Finset.mem_filter.mp ha
            exact ⟨⟨a, haP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩
      have hP0sub : P0v ⊆ Pv := Finset.map_subset_map.mpr (Finset.filter_subset _ _)
      have hQ0sub : Q0v ⊆ Qv := Finset.map_subset_map.mpr (Finset.filter_subset _ _)
      have hindG : Audit.A4123s5.isIndependent G (P0v ∪ Q0v) := by
        intro u hu v hv huv
        simp only [P0v, Q0v, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, inlEmb, inrEmb, Function.Embedding.coeFn_mk] at hu hv
        rcases hu with ⟨a, haX, rfl⟩ | ⟨b, hbY, rfl⟩
        · rcases hv with ⟨a', _, rfl⟩ | ⟨b, hbY, rfl⟩
          · exact huv
          · exact hind a.1 haX b.1 hbY huv
        · rcases hv with ⟨a, haX, rfl⟩ | ⟨b', _, rfl⟩
          · exact hind a.1 haX b.1 hbY huv
          · exact huv
      have hPvCard : Pv.card = P.card := by
        simp [Pv]
      have hQvCard : Qv.card = Q.card := by
        simp [Qv]
      have hP0Card : P0v.card = X.card := by
        rw [Finset.card_map]
        refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha; exact (Finset.mem_filter.mp ha).2
        · intro a1 _ a2 _ heq; exact Subtype.ext heq
        · intro a ha; exact ⟨⟨a, hXP ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      have hQ0Card : Q0v.card = Y.card := by
        rw [Finset.card_map]
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb; exact (Finset.mem_filter.mp hb).2
        · intro b1 _ b2 _ heq; exact Subtype.ext heq
        · intro b hb; exact ⟨⟨b, hYQ hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
      have hres := h V G Pv Qv hbip hbireg c hc P0v Q0v hP0sub hQ0sub hindG
      rw [hPvCard, hQvCard, hP0Card, hQ0Card] at hres
      refine ⟨hres.1, fun hconn heq => ?_⟩
      have hneV : Nonempty V := by
        by_cases hPne : P.Nonempty
        · obtain ⟨a, ha⟩ := hPne; exact ⟨Sum.inl ⟨a, ha⟩⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hPne
          have hQne : Q.Nonempty := by
            by_contra hQe
            rw [Finset.not_nonempty_iff_eq_empty] at hQe
            exact hempty ⟨hPne, hQe⟩
          obtain ⟨b, hb⟩ := hQne; exact ⟨Sum.inr ⟨b, hb⟩⟩
      have : Nonempty V := hneV
      have hGconn : G.Connected := by
        refine ⟨fun u v => ?_⟩
        let Xu : Finset α := P.filter (fun a => ∃ ha : a ∈ P, G.Reachable u (Sum.inl ⟨a, ha⟩))
        let Yu : Finset β := Q.filter (fun b => ∃ hb : b ∈ Q, G.Reachable u (Sum.inr ⟨b, hb⟩))
        have hstep : ∀ a ∈ P, ∀ b ∈ Q, R a b → (a ∈ Xu ↔ b ∈ Yu) := by
          intro a ha b hb hR
          have hadjG : G.Adj (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) := hR
          constructor
          · intro hmem
            obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨hb, hb, hr.trans hadjG.reachable⟩
          · intro hmem
            obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨ha, ha, hr.trans (G.adj_symm hadjG).reachable⟩
        rcases hconn Xu (Finset.filter_subset _ _) Yu (Finset.filter_subset _ _) hstep with
          ⟨hXu, hYu⟩ | ⟨hXu, hYu⟩
        · cases v with
          | inl a =>
            have haXu : a.1 ∈ Xu := hXu.symm ▸ a.2
            obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp haXu
            exact hr
          | inr b =>
            have hbYu : b.1 ∈ Yu := hYu.symm ▸ b.2
            obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hbYu
            exact hr
        · exfalso
          cases u with
          | inl a =>
            have haXu : a.1 ∈ Xu := Finset.mem_filter.mpr ⟨a.2, a.2, SimpleGraph.Reachable.refl _⟩
            rw [hXu] at haXu
            exact Finset.notMem_empty _ haXu
          | inr b =>
            have hbYu : b.1 ∈ Yu := Finset.mem_filter.mpr ⟨b.2, b.2, SimpleGraph.Reachable.refl _⟩
            rw [hYu] at hbYu
            exact Finset.notMem_empty _ hbYu
      rcases hres.2 hGconn heq with hEqP | hEqQ
      · left
        constructor
        · apply Finset.Subset.antisymm hXP
          intro a haP
          have hmem : Sum.inl ⟨a, haP⟩ ∈ P0v ∪ Q0v := by
            rw [hEqP]; simp [Pv, inlEmb]
          simp only [P0v, Q0v, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, inlEmb, inrEmb, Function.Embedding.coeFn_mk] at hmem
          rcases hmem with ⟨a', ha'X, heq'⟩ | ⟨b, _, heq'⟩
          · have hval : a'.1 = a := congrArg Subtype.val (Sum.inl.inj heq')
            rwa [← hval]
          · exact absurd heq' Sum.inr_ne_inl
        · apply Finset.eq_empty_of_forall_notMem
          intro b hbY
          have hmem : Sum.inr ⟨b, hYQ hbY⟩ ∈ P0v ∪ Q0v := by
            apply Finset.mem_union_right
            simp [Q0v, inrEmb, hbY]
          rw [hEqP] at hmem
          simp only [Pv, Finset.mem_map, Finset.mem_univ, true_and, inlEmb,
            Function.Embedding.coeFn_mk] at hmem
          obtain ⟨a, heq'⟩ := hmem
          exact Sum.inl_ne_inr heq'
      · right
        constructor
        · apply Finset.eq_empty_of_forall_notMem
          intro a haX
          have hmem : Sum.inl ⟨a, hXP haX⟩ ∈ P0v ∪ Q0v := by
            apply Finset.mem_union_left
            simp [P0v, inlEmb, haX]
          rw [hEqQ] at hmem
          simp only [Qv, Finset.mem_map, Finset.mem_univ, true_and, inrEmb,
            Function.Embedding.coeFn_mk] at hmem
          obtain ⟨b, heq'⟩ := hmem
          exact Sum.inr_ne_inl heq'
        · apply Finset.Subset.antisymm hYQ
          intro b hbQ
          have hmem : Sum.inr ⟨b, hbQ⟩ ∈ P0v ∪ Q0v := by
            rw [hEqQ]; simp [Qv, inrEmb]
          simp only [P0v, Q0v, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, inlEmb, inrEmb, Function.Embedding.coeFn_mk] at hmem
          rcases hmem with ⟨a, _, heq'⟩ | ⟨b', hb'Y, heq'⟩
          · exact absurd heq' Sum.inl_ne_inr
          · have hval : b'.1 = b := congrArg Subtype.val (Sum.inr.inj heq')
            rwa [← hval]

end Sub.S6345
