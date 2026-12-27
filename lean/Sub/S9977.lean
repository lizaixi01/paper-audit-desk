import Audit.A3307
import Audit.A3307s4
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.PNat.Equiv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9977

open Filter Audit.A3307

theorem freeCriterion {α : Type} (u : Ultrafilter α) :
    noAtom u ↔ ∀ a, u ≠ pure a := by
  constructor
  · rintro hu a rfl
    have hm : ({a} : Set α)ᶜ ∈ (pure a : Ultrafilter α) :=
      hu (Set.finite_singleton a).compl_mem_cofinite
    exact (Ultrafilter.mem_pure.mp hm) (Set.mem_singleton a)
  · intro h
    rcases u.le_cofinite_or_eq_pure with hc | ⟨a,he⟩
    · exact hc
    · exact (h a he).elim

theorem pushIter {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : Function.Injective f) (h : ∀ x y, R x y → S (f x) (f y)) :
    iterBox R → iterBox S := by
  rintro ⟨p,q,hp,hq,h1,h2⟩
  refine ⟨Ultrafilter.map f p,Ultrafilter.map f q,?_,?_,?_,?_⟩
  · exact hf.tendsto_cofinite.mono_left hp
  · exact hf.tendsto_cofinite.mono_left hq
  · exact h1.mono (fun b hb => hb.mono (fun c hc => h b c hc))
  · exact h2.mono (fun c hc => hc.mono (fun b hb => h b c hb))

theorem pushBox {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : Function.Injective f) (h : ∀ x y, R x y → S (f x) (f y)) :
    bigBox R → bigBox S := by
  rintro ⟨B,C,hB,hC,hh⟩
  refine ⟨f '' B,f '' C,hB.image hf.injOn,hC.image hf.injOn,?_⟩
  rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  exact h _ _ (hh b hb c hc)

theorem reindexBox {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (e : α ≃ β) (h : ∀ x y, R x y ↔ S (e x) (e y)) :
    (iterBox R ↔ bigBox R) ↔ (iterBox S ↔ bigBox S) := by
  have h' (x y) : S x y → R (e.symm x) (e.symm y) := by
    rw [h,e.apply_symm_apply,e.apply_symm_apply]
    exact id
  have itr : iterBox R ↔ iterBox S :=
    ⟨pushIter e e.injective (fun x y => (h x y).mp),pushIter e.symm e.symm.injective h'⟩
  have box : bigBox R ↔ bigBox S :=
    ⟨pushBox e e.injective (fun x y => (h x y).mp),pushBox e.symm e.symm.injective h'⟩
  rw [itr,box]

theorem translateNat : Audit.A3307s4.claim_1 ↔
    ∀ A : Set ℕ, iterBox (fun b c : ℕ => b+c ∈ A) ↔ bigBox (fun b c : ℕ => b+c ∈ A) := by
  unfold Audit.A3307s4.claim_1 iterBox bigBox
  simp only [freeCriterion]
  apply forall_congr'
  intro A
  apply iff_congr _ Iff.rfl
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀ᶠ c in q.toFilter, ∀ᶠ b in p.toFilter, c+b ∈ A) ↔
    (∀ᶠ c in q.toFilter, ∀ᶠ b in p.toFilter, b+c ∈ A)
  exact eventually_congr (Eventually.of_forall (fun c =>
    eventually_congr (Eventually.of_forall (fun b => by rw [add_comm]))))

theorem solution : Audit.A3307.claim_4 ↔ Audit.A3307s4.claim_1 := by
  rw [translateNat]
  let e := Equiv.pnatEquivNat.symm
  constructor
  · intro hp A
    let B : Set ℕ+ := {t | t.val - 2 ∈ A}
    have hr (b c : ℕ) : b+c ∈ A ↔ e b + e c ∈ B := by
      change b+c ∈ A ↔ (b+1+(c+1))-2 ∈ A
      rw [show b+1+(c+1)-2=b+c by omega]
    exact (reindexBox (R := fun b c => b+c ∈ A) (S := fun b c => b+c ∈ B) e hr).mpr (hp B)
  · intro hn B
    let A : Set ℕ := {t | e (t+1) ∈ B}
    have hr (b c : ℕ) : b+c ∈ A ↔ e b + e c ∈ B := by
      have he : e (b+c+1) = e b + e c := by
        apply Subtype.ext
        change b+c+1+1=b+1+(c+1)
        omega
      change e (b+c+1) ∈ B ↔ _
      rw [he]
    exact (reindexBox (R := fun b c => b+c ∈ A) (S := fun b c => b+c ∈ B) e hr).mp (hn A)

end Sub.S9977
