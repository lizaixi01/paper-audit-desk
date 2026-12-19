import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8478

open Audit.A4248

open Finset Filter
open scoped Classical

variable {F : Type} [Field F] {k r : ℕ}

private abbrev Rows (F : Type) [Field F] := {s : F // s ≠ 0 ∧ s ≠ 1}

-- Columns range over the field and rows omit 0 and 1. The homogeneous
-- solutions include every affine function, so any two entries can be fixed.
private noncomputable def constraints (e : Fin r ≃ F) (l : Fin k ≃ Rows F) :=
  fun i j => (if j = e.symm (l i).val then (1:F) else 0) -
    (if j = e.symm 0 then 1-(l i).val else 0) -
    (if j = e.symm 1 then (l i).val else 0)

private def target (l : Fin k ≃ Rows F) := fun i => (l i).val - 1

private def deletionRank (A : Fin k → Fin r → F) : Prop :=
  Function.Surjective (stLinearValue A) ∧
    ∀ i j : Fin r, i ≠ j → ∀ b : Fin k → F, ∃ x : Fin r → F,
      x i = 0 ∧ x j = 0 ∧ stLinearValue A x = b

private lemma row_eval (e : Fin r ≃ F) (l : Fin k ≃ Rows F)
    (x : Fin r → F) (i : Fin k) :
    stLinearValue (constraints e l) x i =
      x (e.symm (l i).val) - (1-(l i).val)*x (e.symm 0) - (l i).val*x (e.symm 1) := by
  simp [stLinearValue,constraints,sub_mul,sum_sub_distrib,ite_mul]

private noncomputable def extendValues (l : Fin k ≃ Rows F) (b : Fin k → F) (s : F) :=
  if h : s ≠ 0 ∧ s ≠ 1 then b (l.symm ⟨s,h⟩) else 0

private lemma prescribed (e : Fin r ≃ F) (l : Fin k ≃ Rows F)
    (b : Fin k → F) (u v : F) :
    stLinearValue (constraints e l) (fun j => extendValues l b (e j) + u + e j*v) = b := by
  funext i
  rw [row_eval]
  simp only [Equiv.apply_symm_apply,extendValues]
  rw [dite_eq_left (l i).property]
  simp
  ring

private lemma delete_two (e : Fin r ≃ F) (l : Fin k ≃ Rows F) :
    deletionRank (constraints e l) := by
  refine ⟨fun b => ⟨_,prescribed e l b 0 0⟩,?_⟩
  intro i j h b
  let v := (extendValues l b (e i) - extendValues l b (e j))/(e j-e i)
  let u := -(extendValues l b (e i))-e i*v
  have hv : (e j-e i)*v = extendValues l b (e i) - extendValues l b (e j) :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (fun he => h (e.injective he.symm)))
  refine ⟨_,?_,?_,prescribed e l b u v⟩
  · unfold u; ring
  · unfold u; linear_combination hv

private def separated (S : Finset F) : Prop := ∀ a ∈ S, a+1 ∉ S

private lemma no_pair (e : Fin r ≃ F) (l : Fin k ≃ Rows F)
    {S : Finset F} (hs : stSolutionFree (constraints e l) (target l) S) :
    separated S := by
  intro a ha ha'
  let x : Fin r → F := fun j => if e j = 0 then a+1 else a
  apply hs x (fun j => by unfold x; split <;> assumption)
  funext i
  rw [row_eval]
  simp [x,(l i).property.1,target]
  ring

variable [Fintype F]

private lemma every_solution (hN : 3 ≤ Fintype.card F) (e : Fin r ≃ F)
    (l : Fin k ≃ Rows F) {S : Finset F} (hs : separated S) :
    stSolutionFree (constraints e l) (target l) S := by
  intro x hx he
  let u := x (e.symm 0)-1
  let v := x (e.symm 1)-u
  have hline (s : F) (h0 : s ≠ 0) : x (e.symm s) = u + s*v := by
    by_cases h1 : s = 1
    · subst s; unfold v; ring
    let t : Rows F := ⟨s,h0,h1⟩
    have h := congrFun he (l.symm t)
    rw [row_eval,target,Equiv.apply_symm_apply] at h
    dsimp only [t] at h
    unfold v u
    linear_combination h
  have hm (s : F) (h0 : s ≠ 0) : u+s*v ∈ S := (hline s h0) ▸ hx _
  by_cases hv : v = 0
  · have hu := hm 1 one_ne_zero
    rw [hv,mul_zero,add_zero] at hu
    apply hs u hu
    simpa [u] using hx (e.symm 0)
  have hsmall : ({0,-v⁻¹} : Finset F).card < (univ : Finset F).card := by
    rw [card_univ]
    have h := card_insert_le (0:F) ({-v⁻¹} : Finset F)
    rw [card_singleton] at h
    omega
  obtain ⟨s,_,h⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hs0 : s ≠ 0 := fun h0 => h (mem_insert.mpr (Or.inl h0))
  have hs1 : s+v⁻¹ ≠ 0 := fun h0 => h
    (mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left h0))))
  apply hs (u+s*v) (hm s hs0)
  simpa only [add_mul,inv_mul_cancel₀ hv,add_assoc] using hm _ hs1

private noncomputable def admissible (e : Fin r ≃ F) (l : Fin k ≃ Rows F) :=
  (univ : Finset F).powerset.filter (stSolutionFree (constraints e l) (target l))

private lemma max_admissible (e : Fin r ≃ F) (l : Fin k ≃ Rows F) :
    2 * (admissible e l).sup card ≤ Fintype.card F := by
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro S hS
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm]
  have hs := no_pair e l (mem_filter.mp hS).2
  have hd : Disjoint S (S.image (· + 1)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact hs _ hx hy
  have h := card_le_univ (S ∪ S.image (·+1))
  rw [card_union_of_disjoint hd,card_image_of_injective _ (add_left_injective (1:F))] at h
  simpa only [two_mul] using h

variable [CharP F 2]

omit [Fintype F] in
private lemma twice (x : F) : x+1+1 = x := by rw [add_assoc, CharTwo.add_self_eq_zero,add_zero]

private noncomputable def leaders (F : Type) [Field F] [Fintype F] :=
  (univ : Finset F).filter fun x => Fintype.equivFin F x < Fintype.equivFin F (x+1)

private lemma lead_iff (x : F) : x+1 ∈ leaders F ↔ x ∉ leaders F := by
  have hn : Fintype.equivFin F x ≠ Fintype.equivFin F (x+1) := by
    intro he
    have := (Fintype.equivFin F).injective he
    simp at this
  simp only [leaders,mem_filter,mem_univ,true_and,twice,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hn.symm⟩

private lemma double_leaders (F : Type) [Field F] [Fintype F] [CharP F 2] :
    2*(leaders F).card = Fintype.card F := by
  have hd : Disjoint (leaders F) ((leaders F).image (·+1)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact (lead_iff _).mp hx hy
  have he : leaders F ∪ (leaders F).image (·+1) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ leaders F
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨x+1,(lead_iff _).mpr h,twice x⟩)
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_image_of_injective _ (add_left_injective (1:F)),
    card_univ,← two_mul] at h
  exact h

private noncomputable def selectPair (c : leaders F → Fin 3) :=
  (univ : Finset F).filter fun x =>
    ∃ i : leaders F, (c i = 1 ∧ x = i.val) ∨ (c i = 2 ∧ x = i.val+1)

private lemma leader_in (c : leaders F → Fin 3) (i : leaders F) :
    i.val ∈ selectPair c ↔ c i = 1 := by
  constructor
  · intro hi
    obtain ⟨j,h|h⟩ := (mem_filter.mp hi).2
    · rw [show i = j from Subtype.ext h.2]
      exact h.1
    have h' : j.val+1 ∈ leaders F := h.2 ▸ i.property
    exact ((lead_iff _).mp h' j.property).elim
  exact fun h => mem_filter.mpr ⟨mem_univ _,i,Or.inl ⟨h,rfl⟩⟩

private lemma partner_in (c : leaders F → Fin 3) (i : leaders F) :
    i.val+1 ∈ selectPair c ↔ c i = 2 := by
  constructor
  · intro hi
    obtain ⟨j,h|h⟩ := (mem_filter.mp hi).2
    · have h' : i.val+1 ∈ leaders F := h.2.symm ▸ j.property
      exact ((lead_iff _).mp h' i.property).elim
    rw [show i = j from Subtype.ext (add_right_cancel h.2)]
    exact h.1
  exact fun h => mem_filter.mpr ⟨mem_univ _,i,Or.inr ⟨h,rfl⟩⟩

private lemma selected_free (c : leaders F → Fin 3) : separated (selectPair c) := by
  intro x hx hx'
  by_cases h : x ∈ leaders F
  · have h1 := (leader_in c ⟨x,h⟩).mp hx
    have h2 := (partner_in c ⟨x,h⟩).mp hx'
    exact (show (1:Fin 3) ≠ 2 by decide) (h1.symm.trans h2)
  let i : leaders F := ⟨x+1,(lead_iff _).mpr h⟩
  have h1 := (leader_in c i).mp hx'
  have h2 := (partner_in c i).mp (by simpa [i,twice] using hx)
  exact (show (1:Fin 3) ≠ 2 by decide) (h1.symm.trans h2)

private lemma selected_injective : Function.Injective (selectPair (F := F)) := by
  intro c d h
  funext i
  have h1 : c i = 1 ↔ d i = 1 := by rw [← leader_in,h,leader_in]
  have h2 : c i = 2 ↔ d i = 2 := by rw [← partner_in,h,partner_in]
  omega

private lemma many_sets (hN : 3 ≤ Fintype.card F) (e : Fin r ≃ F) (l : Fin k ≃ Rows F) :
    3^(leaders F).card ≤ (admissible e l).card := by
  let g : (leaders F → Fin 3) → admissible e l := fun c =>
    ⟨selectPair c,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
     every_solution hN e l (selected_free c)⟩⟩
  have hi : Function.Injective g := fun _ _ h => selected_injective (congrArg Subtype.val h)
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective _ hi

private lemma gap {N p M : ℕ} {x : ℝ} (hN : 3 ≤ N) (hp : 2*p = N) (hm : 2*M ≤ N)
    (hx : x / N < 1/4) :
    (2:ℝ)^((M:ℝ)+x) < (3:ℝ)^p := by
  have hp0 : 0 < p := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hn] at hx
  have hp' : 2*(p:ℝ) = N := by exact_mod_cast hp
  have hm' : 2*(M:ℝ) ≤ N := by exact_mod_cast hm
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = (2:ℝ)^(((M:ℝ)+x)*2) := by rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    _ < 2^((3*p:ℕ):ℝ) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      push_cast
      linarith
    _ = 8^p := by rw [Real.rpow_natCast,pow_mul]; norm_num
    _ < 9^p := pow_lt_pow_left₀ (by norm_num) (by norm_num) hp0.ne'
    _ = ((3:ℝ)^p)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num

-- The single error function is quantified before the dimensions. Here both
-- dimensions grow with the order of the field. No fixed-size bound is used.
theorem refute_claim_18 : ¬ Audit.A4248.claim_18 := by
  rintro ⟨f,hf,h⟩
  change Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (nhds 0) at hf
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  let K := GaloisField 2 (n+3)
  letI : Fintype K := Fintype.ofFinite _
  have ht : n+3 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by omega)]
    exact Nat.lt_two_pow_self
  have hN : 3 ≤ Fintype.card K := by omega
  let e := (Fintype.equivFin K).symm
  let l := (Fintype.equivFin (Rows K)).symm
  have hu := h K _ (Fintype.card K) (by omega) (constraints e l) (target l) (delete_two e l)
  change ((admissible e l).card:ℝ) ≤
    (2:ℝ)^((↑((admissible e l).sup card):ℝ)+f (Fintype.card K)) at hu
  have hb := gap hN (double_leaders K) (max_admissible e l) (hn _ (by omega : n ≤ Fintype.card K))
  exact (hu.trans_lt hb).not_ge (by exact_mod_cast many_sets hN e l)

end Sub.S8478
