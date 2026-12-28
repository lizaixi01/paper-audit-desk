import Mathlib
import Audit.A2947
import Audit.A2947s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s5

open Finset Audit.A2947

private noncomputable def occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact univ.filter fun a => StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j)

private theorem mem_occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (a : Fin k → Fin n) :
    a ∈ occ p q ↔ StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j) := by
  simp [occ]

private theorem occ_card {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    (occ p q).card = classicalCount k p n q := by
  classical
  unfold classicalCount meshCount meshOccs
  apply card_bij (fun a _ => univ.image a)
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,?_⟩
    · intro i j
      simpa only [← he] using (hrel i j).symm
    · intro x _
      exact notMem_empty _
  · intro a ha b hb h
    have ma := ((mem_occ p q a).mp ha).1
    have mb := ((mem_occ p q b).mp hb).1
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ ma.injective,card_univ,Fintype.card_fin]
    have ha' := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) ma
    have hb' := orderEmbOfFin_unique hc (f := b) (by intro i; rw [h]; exact mem_image_of_mem b (mem_univ i)) mb
    exact ha'.trans hb'.symm
  · intro S hS
    obtain ⟨hc,hrel,_⟩ := (mem_filter.mp hS).2
    refine ⟨S.orderEmbOfFin hc, (mem_occ _ _ _).mpr ⟨(S.orderEmbOfFin hc).strictMono,?_⟩, S.image_orderEmbOfFin_univ hc⟩
    intro i j
    exact (hrel i j).symm

private theorem transferCard {α β : Type} (e : α ≃ β) (s : Finset α) (t : Set β)
    (h : ∀ x, x ∈ s ↔ e x ∈ t) : s.card = Nat.card {y : β // y ∈ t} := by
  have z : ↥s ≃ {y : β // y ∈ t} := e.subtypeEquiv h
  rw [← Nat.card_congr z, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem byValues {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    Audit.A2947s5.patternCount p q = classicalCount k p n q := by
  rw [← occ_card]
  symm
  exact transferCard (Equiv.refl _) _ {a | StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j)} (mem_occ _ _)

private theorem q1 {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    Q1 p x = ∅ ↔ Audit.A2947s5.Q1 p x = ∅ := by
  simp only [Q1, Audit.A2947s5.Q1, Finset.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h y ⟨i,hi,hv,e⟩ => h i ⟨hi, e.symm ▸ hv⟩,
    fun h i hi => h (p i) ⟨i,hi.1,hi.2,rfl⟩⟩

private theorem q2 {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    Q2 p x = ∅ ↔ Audit.A2947s5.Q2 p x = ∅ := by
  simp only [Q2, Audit.A2947s5.Q2, Finset.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h y ⟨i,hi,hv,e⟩ => h i ⟨hi, e.symm ▸ hv⟩,
    fun h i hi => h (p i) ⟨i,hi.1,hi.2,rfl⟩⟩

private theorem q3 {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    Q3 p x = ∅ ↔ Audit.A2947s5.Q3 p x = ∅ := by
  simp only [Q3, Audit.A2947s5.Q3, Finset.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h y ⟨i,hi,hv,e⟩ => h i ⟨hi, e.symm ▸ hv⟩,
    fun h i hi => h (p i) ⟨i,hi.1,hi.2,rfl⟩⟩

private theorem q4 {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    Q4 p x = ∅ ↔ Audit.A2947s5.Q4 p x = ∅ := by
  simp only [Q4, Audit.A2947s5.Q4, Finset.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h y ⟨i,hi,hv,e⟩ => h i ⟨hi, e.symm ▸ hv⟩,
    fun h i hi => h (p i) ⟨i,hi.1,hi.2,rfl⟩⟩

private theorem fixCount {n : ℕ} (p : Equiv.Perm (Fin n)) :
    sfix p = Audit.A2947s5.sfix p := by
  apply transferCard p _ (Audit.A2947s5.StrongFixedSet p)
  intro i
  simp only [Audit.A2947s5.StrongFixedSet, Audit.A2947s5.IsStrongFixed, Set.mem_ofPred_eq,
    mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, q2, q4]

private theorem skewCount {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ssfix p = Audit.A2947s5.ssfix p := by
  apply transferCard p _ (Audit.A2947s5.SkewStrongFixedSet p)
  intro i
  simp only [SSFPos, Audit.A2947s5.SkewStrongFixedSet, Audit.A2947s5.IsSkewStrongFixed, Set.mem_ofPred_eq,
    mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, q1, q3]

private theorem sign_eq (k : ℕ) : (-1 : ℂ) ^ ((k : ℤ) - 1) = Audit.A2947s5.signCoeff k := by
  cases k with
  | zero => simp [Audit.A2947s5.signCoeff]
  | succ m => simp [Audit.A2947s5.signCoeff]

theorem solution : Audit.A2947.claim_5 ↔ Audit.A2947s5.claim_1 := by
  unfold Audit.A2947.claim_5 Audit.A2947s5.claim_1
  simp only [fixCount, skewCount, byValues, sign_eq]

end Sub.S2947s5
