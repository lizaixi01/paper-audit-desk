import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8888

open Finset

def complete30 (r : ℕ) : Finset (Fin r × Fin r) :=
  univ.filter (fun e => e.1 < e.2)

def contains30 {r : ℕ} {V I : Type} (F : Finset (Fin r × Fin r)) (H : I → Finset V) : Prop :=
  ∃ f : Fin r ↪ V, ∃ g : (↥F) ↪ I, ∀ e : ↥F,
    f e.val.1 ∈ H (g e) ∧ f e.val.2 ∈ H (g e)

def upper30 : Prop :=
  ∀ r : ℕ, ∀ F : Finset (Fin r × Fin r), F ⊆ complete30 r →
    ∃ C : ℕ, 0 < C ∧ ∀ (V I : Type) [Fintype V] [Fintype I] (H : I → Finset V),
      (∀ i, r ≤ (H i).card) → ¬ contains30 F H →
        ∑ i, (H i).card ≤ C * (Fintype.card V)^2

def lowerB30 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (H : I → Finset V),
      Fintype.card V = n ∧ (∀ i, (H i).card = r) ∧ ¬ contains30 (complete30 r) H ∧
      n^2 ≤ C * ∑ i, (H i).card

def claim_1 : Prop := upper30 ∧ lowerB30

theorem greedy30 {α β : Type} [Fintype α] (s : α → Finset β)
    (h : ∀ a, Fintype.card α ≤ (s a).card) :
    ∃ g : α ↪ β, ∀ a, g a ∈ s a := by
  classical
  cases isEmpty_or_nonempty α with
  | inl empty =>
    exact ⟨⟨isEmptyElim, fun a => isEmptyElim a⟩, fun a => isEmptyElim a⟩
  | inr inhabited =>
    obtain ⟨a₀⟩ := inhabited
    have hc : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
    obtain ⟨b₀, _⟩ := card_pos.mp (hc.trans_le (h a₀))
    have aux (t : Finset α) :
        ∃ f : α → β, Set.InjOn f (↑t) ∧ ∀ a ∈ t, f a ∈ s a := by
      induction t using Finset.induction_on with
      | empty => exact ⟨fun _ => b₀, by simp, by simp⟩
      | @insert a t ha ih =>
        obtain ⟨f, hf, hs⟩ := ih
        have lt : (t.image f).card < (s a).card := by
          have bound := card_le_univ (insert a t)
          rw [card_insert_of_notMem ha] at bound
          exact card_image_le.trans_lt (lt_of_lt_of_le bound (h a))
        obtain ⟨b, hb, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
        refine ⟨fun x => if x = a then b else f x, ?_, ?_⟩
        · intro x hx y hy eq
          rcases mem_insert.mp hx with rfl | hx'
          · rcases mem_insert.mp hy with rfl | hy'
            · rfl
            · have ne : y ≠ x := fun e => ha (e ▸ hy')
              simp [ne] at eq
              exact (fresh (mem_image.mpr ⟨y, hy', eq.symm⟩)).elim
          · have nx : x ≠ a := fun e => ha (e ▸ hx')
            rcases mem_insert.mp hy with rfl | hy'
            · simp [nx] at eq
              exact (fresh (mem_image.mpr ⟨x, hx', eq⟩)).elim
            · have ny : y ≠ a := fun e => ha (e ▸ hy')
              simp [nx,ny] at eq
              exact hf hx' hy' eq
        · intro x hx
          by_cases he : x = a
          · subst x; simpa using hb
          · simpa only [ite_eq_right he] using hs x ((mem_insert.mp hx).resolve_left he)
    obtain ⟨f, hf, hs⟩ := aux univ
    exact ⟨⟨f, fun x y => hf (mem_univ x) (mem_univ y)⟩, fun a => hs a (mem_univ a)⟩

theorem charge30 {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (H : I → Finset V) (r : ℕ) (s : I → Finset (V × V))
    (h : ∀ i, (H i).card ≤ (r+1) * (s i).card)
    (b : ∀ p, (Finset.univ.filter (fun i => p ∈ s i)).card ≤ r^2) :
    ∑ i, (H i).card ≤ ((r+1) * r^2) * (Fintype.card V)^2 := by
  have count : (∑ i, (s i).card) ≤ (Fintype.card V)^2 * r^2 := by
    calc
      _ = ∑ i, ∑ p : V × V, if p ∈ s i then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp
      _ = ∑ p : V × V, ∑ i, if p ∈ s i then 1 else (0 : ℕ) := sum_comm
      _ ≤ ∑ _p : V × V, r^2 := by
        apply sum_le_sum
        intro p _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact b p
      _ = _ := by simp [Fintype.card_prod, pow_two]
  calc
    _ ≤ ∑ i, (r+1) * (s i).card := sum_le_sum fun i _ => h i
    _ = (r+1) * ∑ i, (s i).card := (mul_sum ..).symm
    _ ≤ (r+1) * ((Fintype.card V)^2 * r^2) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

theorem upperProof30 : upper30 := by
  classical
  intro r F hF
  refine ⟨(r+1) * r^2 + 1, Nat.succ_pos _, ?_⟩
  intro V I _ _ H hsize hfree
  let covers := fun p : V × V => univ.filter (fun i => p.1 ∈ H i ∧ p.2 ∈ H i)
  let s := fun i => ((H i) ×ˢ (H i)).filter
    (fun p => p.1 ≠ p.2 ∧ (covers p).card < r^2)
  have hcardF : Fintype.card (↥F) ≤ r^2 := by
    rw [Fintype.card_coe]
    simpa [Fintype.card_prod, pow_two] using (card_le_univ F)
  have small (i : I) : (H i).card ≤ (r+1) * (s i).card := by
    let A := (s i).image Prod.fst
    let B := H i \ A
    have few : B.card < r := by
      by_contra! ge
      let emb : Fin r ↪ ↥B := Classical.choice (Function.Embedding.nonempty_of_card_le
        (by simpa using ge))
      let f : Fin r ↪ V := emb.trans (Function.Embedding.subtype _)
      have inB (j : Fin r) : f j ∈ H i ∧ f j ∉ A := mem_sdiff.mp (emb j).property
      let choices := fun e : ↥F => covers (f e.val.1, f e.val.2)
      have many (e : ↥F) : Fintype.card (↥F) ≤ (choices e).card := by
        apply hcardF.trans
        by_contra! lt
        have ne : e.val.1 ≠ e.val.2 := ((mem_filter.mp (hF e.property)).2).ne
        exact (inB e.val.1).2 (mem_image.mpr ⟨(f e.val.1, f e.val.2),
          mem_filter.mpr ⟨mem_product.mpr ⟨(inB _).1, (inB _).1⟩,
            f.injective.ne ne, lt⟩, rfl⟩)
      obtain ⟨g,hg⟩ := greedy30 choices many
      exact hfree ⟨f,g,fun e => (mem_filter.mp (hg e)).2⟩
    have has : 0 < (s i).card := by
      by_contra! he
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
      simp [B,A,empty] at few
      exact (hsize i).not_gt few
    have bound : (H i).card ≤ B.card + A.card :=
      (card_le_card (show H i ⊆ B ∪ A from fun x hx =>
        mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hx,h⟩))).trans
          (card_union_le _ _)
    rw [add_mul, one_mul]
    exact bound.trans (Nat.add_le_add (few.le.trans (Nat.le_mul_of_pos_right r has)) card_image_le)
  have freq (p : V × V) : (univ.filter (fun i => p ∈ s i)).card ≤ r^2 := by
    by_cases low : (covers p).card < r^2
    · apply le_trans _ low.le
      exact card_le_card fun i hi => mem_filter.mpr
        ⟨mem_univ _,mem_product.mp (mem_filter.mp (mem_filter.mp hi).2).1⟩
    · have e : univ.filter (fun i => p ∈ s i) = ∅ := by
        exact eq_empty_of_forall_notMem fun i hi => low (mem_filter.mp (mem_filter.mp hi).2).2.2
      simp [e]
  exact (charge30 H r s small freq).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem blow30 : lowerB30 := by
  classical
  intro r hr
  refine ⟨4*r, r, by omega, ?_⟩
  intro n hn
  let m := n / r
  have hl : r*m ≤ n := Nat.mul_div_le n r
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa)
  let V := (Fin r × Fin m) ⊕ Fin (n-r*m)
  let I := Fin m × Fin m
  let z : Fin r := ⟨0, by omega⟩
  let o : Fin r := ⟨1, by omega⟩
  let t : Fin r := ⟨2, by omega⟩
  let color : V → Fin r := Sum.elim Prod.fst (fun _ => z)
  let pick : I → Fin r → V := fun i c => Sum.inl (c, if c = z then i.1 else i.2)
  let H : I → Finset V := fun i => univ.image (pick i)
  have recover (i : I) (v : V) (hv : v ∈ H i) : v = pick i (color v) := by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    rfl
  have card (i : I) : (H i).card = r := by
    have hinj : Function.Injective (pick i) := fun _ _ he => congrArg color he
    simpa [H] using card_image_of_injective (univ : Finset (Fin r)) hinj
  refine ⟨V, I, inferInstance, inferInstance, H, ?_, card, ?_, ?_⟩
  · simp [V, Nat.add_sub_of_le hl]
  · rintro ⟨f,g,h⟩
    have pair (a b : Fin r) (hab : a ≠ b) :
        ∃ e : ↥(complete30 r), (e.val = (a,b) ∨ e.val = (b,a)) ∧
          f a ∈ H (g e) ∧ f b ∈ H (g e) := by
      rcases lt_or_gt_of_ne hab with hlt|hgt
      · let e : ↥(complete30 r) := ⟨(a,b), by simp [complete30,hlt]⟩
        exact ⟨e, Or.inl rfl, h e⟩
      · let e : ↥(complete30 r) := ⟨(b,a), by simp [complete30,hgt]⟩
        exact ⟨e, Or.inr rfl, (h e).2, (h e).1⟩
    have inj : Function.Injective (fun a => color (f a)) := by
      intro a b he
      by_contra ne
      obtain ⟨e,_,ha,hb⟩ := pair a b ne
      exact ne (f.injective ((recover _ _ ha).trans
        ((congrArg (pick (g e)) he).trans (recover _ _ hb).symm)))
    have sur := Finite.surjective_of_injective inj
    obtain ⟨a,ha⟩ := sur z
    obtain ⟨b,hb⟩ := sur o
    obtain ⟨c,hc⟩ := sur t
    change color (f a) = z at ha
    change color (f b) = o at hb
    change color (f c) = t at hc
    have ab : a ≠ b := by rintro rfl; exact (show z ≠ o by simp [z,o]) (ha.symm.trans hb)
    have ac : a ≠ c := by rintro rfl; exact (show z ≠ t by simp [z,t]) (ha.symm.trans hc)
    have bc : b ≠ c := by rintro rfl; exact (show o ≠ t by simp [o,t]) (hb.symm.trans hc)
    obtain ⟨e,he,ea,eb⟩ := pair a b ab
    obtain ⟨d,hd,da,dc⟩ := pair a c ac
    obtain ⟨u,_,ub,uc⟩ := pair b c bc
    have h1 := (recover _ _ ea).symm.trans (recover _ _ da)
    have h2 := (recover _ _ eb).symm.trans (recover _ _ ub)
    have h3 := (recover _ _ uc).symm.trans (recover _ _ dc)
    simp [ha,hb,hc,pick,o,t,z] at h1 h2 h3
    have eq : e = d := g.injective (Prod.ext (congrArg Prod.snd (Sum.inl.inj h1)) ((congrArg Prod.snd (Sum.inl.inj h2)).trans (congrArg Prod.snd (Sum.inl.inj h3))))
    subst d
    rcases he with he|he <;> rcases hd with hd|hd <;>
      simp [he,ab.symm,ac,bc] at hd
  · have bound : n ≤ 2*r*m := by
      have h1 : n < (m+1)*r := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (by unfold m; omega)
      have h2 := Nat.mul_le_mul_right r (show m+1 ≤ 2*m by omega)
      exact h1.le.trans (h2.trans_eq (by ring))
    simp_rw [card]
    simp only [sum_const,card_univ,smul_eq_mul]
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.pow_le_pow_left bound 2).trans_eq (by ring)

theorem prove_claim_1 : claim_1 := ⟨upperProof30, blow30⟩

end Audit.A8888
