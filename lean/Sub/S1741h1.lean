import Mathlib
import Audit.A1741

set_option autoImplicit false

namespace Sub.S1741h1

theorem solution : ¬ Audit.A1741.claim_1 := by
  intro hclaim
  obtain ⟨c, hc⟩ := hclaim
  have hadj : Audit.A1741.simpleAdj (fun u v : Fin 4 => decide (u.val + v.val = 3)) := by
    unfold Audit.A1741.simpleAdj
    refine ⟨?_, ?_⟩
    · intro u
      fin_cases u <;> rfl
    · intro u v
      fin_cases u <;> fin_cases v <;> rfl
  have hdeg : ∀ u : Fin 4, Audit.A1741.vertexDegree (fun u v : Fin 4 => decide (u.val + v.val = 3)) u ≤ 1 := by
    intro u
    fin_cases u <;> decide
  have hex : ∃ u : Fin 4, Audit.A1741.vertexDegree (fun u v : Fin 4 => decide (u.val + v.val = 3)) u = 1 := by
    exact ⟨0, by decide⟩
  have hbound : (2 : ℝ) ^ (c * ((1 : Nat) : ℝ) * Real.logb 2 ((1 : Nat) : ℝ)) * ((4 : Nat) : ℝ) ≤ ((4 : Nat) : ℝ) := by
    have hz : Real.logb 2 ((1 : Nat) : ℝ) = 0 := by simp
    rw [hz]
    simp
  have hcolsym : ∀ u v : Fin 4, (fun u v : Fin 4 => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))) u v = (fun u v : Fin 4 => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))) v u := by
    intro u v
    fin_cases u <;> fin_cases v <;> rfl
  have hmono := hc 4 1 4 (fun u v : Fin 4 => decide (u.val + v.val = 3)) hadj hdeg hex hbound (fun u v : Fin 4 => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))) hcolsym
  unfold Audit.A1741.monochromaticCopy at hmono
  obtain ⟨place, hinj, hue, hcol⟩ := hmono
  have h03 : decide (((place 0).val = 0 ∧ (place 3).val ≠ 0) ∨ ((place 3).val = 0 ∧ (place 0).val ≠ 0)) = hue := hcol 0 3 (by decide)
  have h12 : decide (((place 1).val = 0 ∧ (place 2).val ≠ 0) ∨ ((place 2).val = 0 ∧ (place 1).val ≠ 0)) = hue := hcol 1 2 (by decide)
  have hne : ∀ a b : Fin 4, a ≠ b → place a ≠ place b := by
    intro a b hab heq
    exact hab (hinj heq)
  have hnz : ∀ x y : Fin 4, x ≠ y → x.val = 0 → y.val ≠ 0 := by
    intro x y hxy hx hy
    exact hxy (Fin.ext (by rw [hx, hy]))
  have htrue : ∀ x y : Fin 4, x ≠ y → x.val = 0 → decide ((x.val = 0 ∧ y.val ≠ 0) ∨ (y.val = 0 ∧ x.val ≠ 0)) = true := by
    intro x y hxy hx
    have hy : y.val ≠ 0 := hnz x y hxy hx
    simp [hx, hy]
  have htrue' : ∀ x y : Fin 4, x ≠ y → y.val = 0 → decide ((x.val = 0 ∧ y.val ≠ 0) ∨ (y.val = 0 ∧ x.val ≠ 0)) = true := by
    intro x y hxy hy
    have hx : x.val ≠ 0 := by
      intro hx
      exact hxy (Fin.ext (by rw [hx, hy]))
    simp [hx, hy]
  have hfalse : ∀ x y : Fin 4, x.val ≠ 0 → y.val ≠ 0 → decide ((x.val = 0 ∧ y.val ≠ 0) ∨ (y.val = 0 ∧ x.val ≠ 0)) = false := by
    intro x y hx hy
    simp [hx, hy]
  have hkey : ∀ a b e d : Fin 4, a ≠ b → a ≠ e → a ≠ d → b ≠ e → b ≠ d → e ≠ d → decide ((a.val = 0 ∧ d.val ≠ 0) ∨ (d.val = 0 ∧ a.val ≠ 0)) ≠ decide ((b.val = 0 ∧ e.val ≠ 0) ∨ (e.val = 0 ∧ b.val ≠ 0)) := by
    intro a b e d hab hae had hbe hbd hed
    have hcover : a.val = 0 ∨ b.val = 0 ∨ e.val = 0 ∨ d.val = 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨ha0, hb0, he0, hd0⟩ := hcon
      have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have haev : a.val ≠ e.val := fun h => hae (Fin.ext h)
      have hadv : a.val ≠ d.val := fun h => had (Fin.ext h)
      have hbev : b.val ≠ e.val := fun h => hbe (Fin.ext h)
      have hbdv : b.val ≠ d.val := fun h => hbd (Fin.ext h)
      have hedv : e.val ≠ d.val := fun h => hed (Fin.ext h)
      have ha4 : a.val < 4 := a.isLt
      have hb4 : b.val < 4 := b.isLt
      have he4 : e.val < 4 := e.isLt
      have hd4 : d.val < 4 := d.isLt
      omega
    rcases hcover with ha | hb | he | hd
    · have hb0 : b.val ≠ 0 := hnz a b hab ha
      have he0 : e.val ≠ 0 := hnz a e hae ha
      rw [htrue a d had ha, hfalse b e hb0 he0]
      simp
    · have ha0 : a.val ≠ 0 := by
        intro ha
        exact hab (Fin.ext (by rw [ha, hb]))
      have he0 : e.val ≠ 0 := hnz b e hbe hb
      have hd0 : d.val ≠ 0 := hnz b d hbd hb
      rw [hfalse a d ha0 hd0, htrue b e hbe hb]
      simp
    · have ha0 : a.val ≠ 0 := by
        intro ha
        exact hae (Fin.ext (by rw [ha, he]))
      have hb0 : b.val ≠ 0 := by
        intro hb
        exact hbe (Fin.ext (by rw [hb, he]))
      have hd0 : d.val ≠ 0 := hnz e d hed he
      rw [hfalse a d ha0 hd0, htrue' b e hbe he]
      simp
    · have ha0 : a.val ≠ 0 := by
        intro ha
        exact had (Fin.ext (by rw [ha, hd]))
      have hb0 : b.val ≠ 0 := by
        intro hb
        exact hbd (Fin.ext (by rw [hb, hd]))
      have he0 : e.val ≠ 0 := by
        intro he
        exact hed (Fin.ext (by rw [he, hd]))
      rw [htrue' a d had hd, hfalse b e hb0 he0]
      simp
  have hcontra := hkey (place 0) (place 1) (place 2) (place 3) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
  apply hcontra
  rw [h03, h12]

end Sub.S1741h1
