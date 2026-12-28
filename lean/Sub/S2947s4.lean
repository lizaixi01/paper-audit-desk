import Mathlib
import Audit.A2947
import Audit.A2947s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s4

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

open Audit.A2947s4

private theorem pc4 {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    p4PatternCount k n p q = classicalCount k p n q := by
  rw [← occ_card]
  symm
  apply transferCard (Equiv.refl _) _ {a | StrictMono a ∧ ∀ i j, q (a i) < q (a j) ↔ p i < p j}
  intro x
  simp only [mem_occ, Set.mem_ofPred, Equiv.refl_apply]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => iff_comm

private theorem sign4 (z : ℤ) : p4ParitySign z = (-1 : ℂ) ^ z := by
  rw [p4ParitySign, neg_one_zpow_eq_ite]
  exact if_congr Int.even_iff.symm rfl rfl

private theorem bin4 (u r : ℤ) (h : 0 ≤ u ∨ r < 0) : p4IntBinom u r = zChoose u r := by
  unfold p4IntBinom zChoose
  by_cases hr : 0 ≤ r
  · have hu : 0 ≤ u := h.resolve_right (not_lt.mpr hr)
    rw [ite_eq_left hr]
    by_cases hru : r ≤ u
    · rw [ite_eq_left ⟨hr,hru⟩]
      have he : (∏ i ∈ range r.toNat, ((u - (i : ℤ) : ℤ) : ℂ)) =
          (u.toNat.descFactorial r.toNat : ℂ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine prod_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have he' : u - (i : ℤ) = ((u.toNat - i : ℕ) : ℤ) := by omega
        rw [he',Int.cast_natCast]
      rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
      have hf : (r.toNat.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [mul_div_cancel_left₀ _ hf]
    · rw [ite_eq_right (fun hx => hru hx.2)]
      have hz : (∏ i ∈ range r.toNat, ((u - (i : ℤ) : ℤ) : ℂ)) = 0 := by
        apply prod_eq_zero (mem_range.mpr (show u.toNat < r.toNat by omega))
        rw [Int.toNat_of_nonneg hu,sub_self,Int.cast_zero]
      rw [hz,zero_div]
  · simp [hr]

private theorem quad1 {m : ℕ} (p : Equiv.Perm (Fin m)) (x : Fin m) :
    (p4Q3 p (p x)).card = (Q1 p x).card := by
  symm
  apply card_equiv p
  intro y
  simp only [Q1,p4Q3, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

private theorem quad2 {m : ℕ} (p : Equiv.Perm (Fin m)) (x : Fin m) :
    (p4Q2 p (p x)).card = (Q2 p x).card := by
  symm
  apply card_equiv p
  intro y
  simp only [Q2,p4Q2, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

private theorem quad3 {m : ℕ} (p : Equiv.Perm (Fin m)) (x : Fin m) :
    (p4Q1 p (p x)).card = (Q3 p x).card := by
  symm
  apply card_equiv p
  intro y
  simp only [Q3,p4Q1, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

private theorem quad4 {m : ℕ} (p : Equiv.Perm (Fin m)) (x : Fin m) :
    (p4Q4 p (p x)).card = (Q4 p x).card := by
  symm
  apply card_equiv p
  intro y
  simp only [Q4,p4Q4, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

private theorem ssf4 {m : ℕ} (p : Equiv.Perm (Fin m)) (f : ℤ → ℂ) :
    (∑ x ∈ p4SSF p, f x) = ∑ j ∈ SSFPos p, f (((p j).val : ℤ) + 1) := by
  unfold p4SSF
  rw [sum_image]
  · symm
    refine sum_equiv p ?_ (fun _ _ => rfl)
    intro j
    simp only [SSFPos, mem_filter, mem_univ, true_and, quad1, quad3]
    rw [card_eq_zero,card_eq_zero]
    exact and_comm
  · intro x _ y _ h
    change (x.val : ℤ) + 1 = (y.val : ℤ) + 1 at h
    exact Fin.ext (by omega)

private theorem countK4 {m : ℕ} (p : Equiv.Perm (Fin m)) (k : ℤ) :
    p4ExactExcessCount k m p = excK k p := by
  symm
  apply card_equiv p
  intro j
  rw [mem_filter, mem_filter]
  simp only [p4Excess,mem_univ,true_and,quad2,quad4]

private theorem countF4 {m : ℕ} (p : Equiv.Perm (Fin m)) :
    p4FixedPointCount m p = fixCount p := by
  symm
  apply card_equiv p
  intro j
  simp only [mem_filter,mem_univ,true_and,quad2,quad4]

private theorem countE4 {m : ℕ} (p : Equiv.Perm (Fin m)) :
    p4ExcedanceTopCount m p = excCount p := by
  symm
  apply card_equiv p
  intro j
  simp only [mem_filter,mem_univ,true_and,quad2,quad4]

private theorem zk {m : ℕ} (p : Equiv.Perm (Fin m)) (k : ℤ) :
    p4CoeffExcK k m p =
    (-1 : ℂ) ^ ((m : ℤ)-k-1) * ∑ j ∈ SSFPos p, zChoose ((m : ℤ)-1) (((p j).val+1 : ℤ)-k-1) := by
  rw [p4CoeffExcK, sign4, ssf4]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  exact bin4 _ _ (.inl (by omega))

private theorem zf {m : ℕ} (p : Equiv.Perm (Fin m)) :
    p4CoeffFix m p =
    (-1 : ℂ) ^ ((m : ℤ)-1) * ∑ j ∈ SSFPos p, zChoose ((m : ℤ)-1) (((p j).val+1 : ℤ)-1) := by
  rw [p4CoeffFix, sign4, ssf4]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  exact bin4 _ _ (.inl (by omega))

private theorem ze {m : ℕ} (p : Equiv.Perm (Fin m)) :
    p4CoeffExc m p =
    (-1 : ℂ) ^ ((m : ℤ)-2) * ∑ j ∈ SSFPos p, zChoose ((m : ℤ)-2) (((p j).val+1 : ℤ)-2) := by
  rw [p4CoeffExc, sign4, ssf4]
  congr 1
  apply sum_congr rfl
  intro i _
  have h := (p i).isLt
  exact bin4 _ _ (by omega)

theorem solution : Audit.A2947.claim_4 ↔ Audit.A2947s4.claim_1 := by
  unfold Audit.A2947.claim_4 Audit.A2947s4.claim_1
  simp only [countK4,countF4,countE4,p4EvalK,p4EvalFix,p4EvalExc,zk,zf,ze,pc4]

end Sub.S2947s4
