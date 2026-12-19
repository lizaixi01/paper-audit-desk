import Mathlib
import Audit.A7085

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8357

open Audit.A7085

noncomputable def a7085_Ffam : Audit.A7085.EgGroupFamily where
  Idx := Unit
  Grp := fun _ => Multiplicative (ZMod 2)
  grpInst := fun _ => inferInstance
  fintypeInst := fun _ => inferInstance
  deceqInst := fun _ => inferInstance
  gens := fun _ => {Multiplicative.ofAdd 1}
  symm := by
    intro i s hs
    rw [Finset.mem_singleton] at hs
    rw [hs]
    decide

noncomputable def a7085_Bfam : Audit.A7085.EgGroupFamily where
  Idx := Unit
  Grp := fun _ => Multiplicative (ZMod 2)
  grpInst := fun _ => inferInstance
  fintypeInst := fun _ => inferInstance
  deceqInst := fun _ => inferInstance
  gens := fun _ => {1}
  symm := by
    intro i s hs
    rw [Finset.mem_singleton] at hs
    rw [hs]
    simp

noncomputable def a7085_Fgraph : Audit.A7085.EgGraph (Multiplicative (ZMod 2)) :=
  Audit.A7085.egCayley ({Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2)))
    (by intro s hs; rw [Finset.mem_singleton] at hs; rw [hs]; decide)

theorem a7085_F_expander_aux : Audit.A7085.egExpander a7085_Fgraph (1 : ℝ) := by
  intro Y hY
  have h2 : 2 * Y.card ≤ 2 := hY
  have hinv : ∀ x : Multiplicative (ZMod 2), x⁻¹ = x := by decide
  rcases Nat.lt_or_ge Y.card 1 with h0 | h1
  · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hY0]
    simp
  · have hY1 : Y.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hY1
    set g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1 with hg
    have hg1 : g ≠ 1 := by decide
    have haa : a * a = 1 := by
      have h := mul_inv_cancel a
      rwa [hinv a] at h
    have hprod : a * (a * g)⁻¹ = g := by
      rw [mul_inv_rev, hinv a, hinv g, mul_comm a (g * a), mul_assoc, haa, mul_one]
    have hbY : a * g ∉ Y := by
      rw [ha]
      simp only [Finset.mem_singleton]
      intro hba
      have h3 : a * g = a * 1 := by rw [hba, mul_one]
      exact hg1 (mul_left_cancel h3)
    have hadj : a7085_Fgraph.adj (a * g) a ≠ 0 := by
      show (if a * (a * g)⁻¹ ∈ ({g} : Finset (Multiplicative (ZMod 2))) then (1 : ℕ) else 0) ≠ 0
      rw [hprod]
      simp
    have hbmem : a * g ∈ Audit.A7085.egBoundary a7085_Fgraph Y := by
      rw [Audit.A7085.egBoundary, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hbY, a, by rw [ha]; exact Finset.mem_singleton_self a, hadj⟩
    have hcard : 1 ≤ (Audit.A7085.egBoundary a7085_Fgraph Y).card :=
      Finset.card_pos.mpr ⟨a * g, hbmem⟩
    rw [hY1]
    simp only [Nat.cast_one, one_mul]
    exact_mod_cast hcard

theorem a7085_F_expander : Audit.A7085.EgUniformExpander a7085_Ffam :=
  ⟨1, 1, one_pos, fun _ => ⟨by simp [a7085_Ffam], a7085_F_expander_aux⟩⟩

noncomputable def a7085_Bgraph : Audit.A7085.EgGraph (Multiplicative (ZMod 2)) :=
  Audit.A7085.egCayley ({1} : Finset (Multiplicative (ZMod 2)))
    (by intro s hs; rw [Finset.mem_singleton] at hs; rw [hs]; simp)

theorem a7085_prod_aux (g : Multiplicative (ZMod 2)) :
    g = (List.ofFn fun t : Fin 1 => id g).prod := by
  simp [List.ofFn_succ, List.ofFn_zero]

theorem a7085_B_bounded : Audit.A7085.EgBoundedProduct a7085_Ffam a7085_Bfam := by
  refine ⟨1, fun _ => ⟨fun _ => (), fun _ => id, ?_, ?_⟩⟩
  · intro t a b
    rfl
  · intro g
    refine ⟨fun _ => g, ?_⟩
    exact a7085_prod_aux g

theorem refute_claim_2 : ¬ Audit.A7085.claim_2 := by
  intro h
  obtain ⟨k, eps, heps, hcon⟩ :=
    h a7085_Ffam a7085_Bfam a7085_F_expander a7085_B_bounded
  obtain ⟨-, hexp⟩ := hcon ()
  have hY : 2 * ({1} : Finset (Multiplicative (ZMod 2))).card ≤
      Fintype.card (Multiplicative (ZMod 2)) := by decide
  have hexpY := hexp ({1} : Finset (Multiplicative (ZMod 2))) hY
  have hbound : Audit.A7085.egBoundary a7085_Bgraph
      ({1} : Finset (Multiplicative (ZMod 2))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [Audit.A7085.egBoundary, Finset.mem_filter] at hv
    obtain ⟨-, hvnot, y, hy, hadj⟩ := hv
    rw [Finset.mem_singleton] at hy
    subst hy
    simp only [Finset.mem_singleton] at hvnot
    have hadj0 : a7085_Bgraph.adj v 1 = 0 := by
      show (if (1 : Multiplicative (ZMod 2)) * v⁻¹ ∈ ({1} : Finset (Multiplicative (ZMod 2)))
        then (1 : ℕ) else 0) = 0
      rw [if_neg]
      simp only [Finset.mem_singleton]
      intro hcon2
      rw [one_mul] at hcon2
      exact hvnot (inv_eq_one.mp hcon2)
    exact hadj hadj0
  have hexpY2 : eps * ((({1} : Finset (Multiplicative (ZMod 2))).card : ℝ)) ≤
      ((Audit.A7085.egBoundary a7085_Bgraph ({1} : Finset (Multiplicative (ZMod 2)))).card : ℝ) :=
    hexpY
  rw [hbound] at hexpY2
  simp at hexpY2
  linarith

noncomputable def a7085_B : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1) :=
  ⟨!![(1 : GaloisField 2 1), 1; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def a7085_C : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1) :=
  ⟨!![(1 : GaloisField 2 1), 0; 1, 1], by simp [Matrix.det_fin_two]⟩

theorem a7085_B_ne_one : a7085_B ≠ 1 := by
  intro h
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField 2 1) => M 0 1)
    (congrArg Subtype.val h)
  simp [a7085_B] at h2

theorem a7085_C_ne_one : a7085_C ≠ 1 := by
  intro h
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField 2 1) => M 1 0)
    (congrArg Subtype.val h)
  simp [a7085_C] at h2

theorem a7085_B_ne_C : a7085_B ≠ a7085_C := by
  intro h
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField 2 1) => M 0 1)
    (congrArg Subtype.val h)
  simp [a7085_B, a7085_C] at h2

theorem a7085_SL0_subsingleton :
    ∀ x y : Matrix.SpecialLinearGroup (Fin 0) (GaloisField 2 1), x = y := by
  intro x y
  obtain ⟨M, hM⟩ := x
  obtain ⟨N, hN⟩ := y
  congr 1
  ext i
  exact Fin.elim0 i

theorem refute_claim_4 : ¬ Audit.A7085.claim_4 := by
  rintro ⟨k, eps, heps, h⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S0, -, hS0card, -, -⟩ := h 0 2 1 (by norm_num)
  have hk : k ≤ 1 := by
    rw [← hS0card]
    have hsub : S0 ⊆ {1} := by
      intro x _
      simp only [Finset.mem_singleton]
      exact a7085_SL0_subsingleton x 1
    calc S0.card ≤ ({1} : Finset (Matrix.SpecialLinearGroup (Fin 0) (GaloisField 2 1))).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 1
  obtain ⟨S2, hS2symm, hS2card, hS2clos, -⟩ := h 2 2 1 (by norm_num)
  have hcard2 : S2.card ≤ 1 := by rw [hS2card]; exact hk
  have hBmem : a7085_B ∈ Subgroup.closure (S2 : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1))) := by
    rw [hS2clos]; exact Subgroup.mem_top _
  have hCmem : a7085_C ∈ Subgroup.closure (S2 : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1))) := by
    rw [hS2clos]; exact Subgroup.mem_top _
  rcases Finset.eq_empty_or_nonempty S2 with hS2empty | ⟨a, ha⟩
  ·
    rw [hS2empty] at hBmem
    simp only [Finset.coe_empty, Subgroup.closure_empty] at hBmem
    exact a7085_B_ne_one (Subgroup.mem_bot.mp hBmem)
  · have hS2eq : S2 = {a} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨ha, fun b hb => ?_⟩
      exact (Finset.card_le_one.mp hcard2) b hb a ha
    have ha_inv : a⁻¹ = a := by
      have hmem := hS2symm a ha
      rw [hS2eq] at hmem
      simpa using hmem
    have ha2 : a * a = 1 := by
      have h1 : a * a⁻¹ = 1 := mul_inv_cancel a
      rwa [ha_inv] at h1
    let K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1)) :=
      { carrier := {1, a}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro x y hx hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [ha2]
        inv_mem' := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl
          · simp
          · simp [ha_inv] }
    have hle : Subgroup.closure (S2 : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1))) ≤ K := by
      rw [hS2eq, Subgroup.closure_le]
      intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      exact Or.inr rfl
    have hB : a7085_B = 1 ∨ a7085_B = a := hle hBmem
    have hC : a7085_C = 1 ∨ a7085_C = a := hle hCmem
    rcases hB with hB | hB <;> rcases hC with hC | hC
    · exact a7085_B_ne_one hB
    · exact a7085_B_ne_one hB
    · exact a7085_C_ne_one hC
    · exact a7085_B_ne_C (by rw [hB, hC])

end Sub.S8357
