import Mathlib
import Audit.A1980

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9352

open Finset
open scoped Sym2

noncomputable def auxW {n m : ℕ} (v : Fin m → Fin n → ℝ) (i : Fin m) :
    Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun x y => (if x = y then 1 else Real.sqrt 2) * v i x * v i y, by
    intro x y
    by_cases h : x = y
    · subst h
      simp
    · have h' : y ≠ x := fun hh => h hh.symm
      simp [h, h', mul_comm, mul_left_comm]⟩

theorem auxW_mk {n m : ℕ} (v : Fin m → Fin n → ℝ) (i : Fin m) (x y : Fin n) :
    auxW v i (Sym2.mk x y) = (if x = y then 1 else Real.sqrt 2) * v i x * v i y :=
  Sym2.lift_mk _ x y

theorem auxGram {n m : ℕ} (v : Fin m → Fin n → ℝ) (i j : Fin m) :
    ∑ s : Sym2 (Fin n), auxW v i s * auxW v j s =
      (Audit.A1980.dot (v i) (v j)) ^ 2 := by
  classical
  set d : Fin n → ℝ := fun x => v i x * v j x with hd
  have hterm : ∀ x y : Fin n,
      auxW v i (Sym2.mk x y) * auxW v j (Sym2.mk x y) =
        (if x = y then 1 else 2) * (d x * d y) := by
    intro x y
    rw [auxW_mk, auxW_mk]
    by_cases h : x = y
    · simp [h, hd, mul_comm, mul_left_comm, mul_assoc]
    · have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
      simp only [h, if_false]
      calc (Real.sqrt 2 * v i x * v i y) * (Real.sqrt 2 * v j x * v j y)
          = (Real.sqrt 2 * Real.sqrt 2) * (d x * d y) := by
            rw [hd]; dsimp only; ring
        _ = 2 * (d x * d y) := by rw [hsqrt]
  have hdiag : ∑ s ∈ univ.filter Sym2.IsDiag, auxW v i s * auxW v j s =
      ∑ x : Fin n, d x ^ 2 := by
    symm
    apply Finset.sum_bij (fun x _ => Sym2.mk x x)
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, Sym2.mk_isDiag_iff.mpr rfl⟩
    · intro x _ y _ hxy
      have hmem : x ∈ (Sym2.mk x x).toFinset := by simp
      rw [hxy] at hmem
      simpa using hmem
    · intro s hs
      rw [mem_filter] at hs
      obtain ⟨x, y, rfl⟩ := Sym2.exists.mp ⟨s, rfl⟩
      have hxy : x = y := Sym2.mk_isDiag_iff.mp hs.2
      subst hxy
      exact ⟨x, mem_univ x, rfl⟩
    · intro x _
      rw [hterm x x]
      simp [sq]
  have hoff : ∑ s ∈ univ.filter (fun s => ¬ Sym2.IsDiag s),
        auxW v i s * auxW v j s =
      2 * ∑ p ∈ univ.offDiag.filter (fun p => p.1 < p.2), d p.1 * d p.2 := by
    have h1 : (univ : Finset (Sym2 (Fin n))).filter
          (fun s : Sym2 (Fin n) => ¬ Sym2.IsDiag s) =
        univ.sym2.filter (fun s : Sym2 (Fin n) => ¬ Sym2.IsDiag s) := by
      rw [Finset.sym2_univ]
    rw [h1, Finset.sum_sym2_filter_not_isDiag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_filter, mem_offDiag] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp.2
    rw [hterm p.1 p.2]
    simp [hne]
  have hgram : ∑ s : Sym2 (Fin n), auxW v i s * auxW v j s =
      (∑ x : Fin n, d x ^ 2) +
        2 * ∑ p ∈ univ.offDiag.filter (fun p => p.1 < p.2), d p.1 * d p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not univ Sym2.IsDiag
      (fun s => auxW v i s * auxW v j s), hdiag, hoff]
  have hoff2 : ∑ p ∈ univ.offDiag, d p.1 * d p.2 =
      2 * ∑ p ∈ univ.offDiag.filter (fun p => p.1 < p.2), d p.1 * d p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not univ.offDiag (fun p => p.1 < p.2)
      (fun p => d p.1 * d p.2)]
    have hswap : ∑ p ∈ univ.offDiag.filter (fun p => ¬ p.1 < p.2), d p.1 * d p.2 =
        ∑ p ∈ univ.offDiag.filter (fun p => p.1 < p.2), d p.1 * d p.2 := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp
        rw [mem_filter, mem_offDiag] at hp ⊢
        refine ⟨⟨mem_univ _, mem_univ _, fun h => hp.1.2.2 h.symm⟩, ?_⟩
        exact lt_of_le_of_ne (le_of_not_gt hp.2) (fun h => hp.1.2.2 h.symm)
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        rw [mem_filter, mem_offDiag] at hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        rw [mem_filter, mem_offDiag]
        refine ⟨⟨mem_univ _, mem_univ _, fun h => hp.1.2.2 h.symm⟩, ?_⟩
        exact not_lt.mpr (le_of_lt hp.2)
      · intro p _
        simp [mul_comm]
    rw [hswap]
    ring
  have hsq : (Audit.A1980.dot (v i) (v j)) ^ 2 =
      (∑ x : Fin n, d x ^ 2) + ∑ p ∈ univ.offDiag, d p.1 * d p.2 := by
    have hprod : (∑ x : Fin n, d x) * (∑ y : Fin n, d y) =
        ∑ p ∈ univ ×ˢ univ, d p.1 * d p.2 := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have hsplit : ∑ p ∈ univ ×ˢ univ, d p.1 * d p.2 =
        (∑ p ∈ (univ ×ˢ univ).filter (fun p => p.1 = p.2), d p.1 * d p.2) +
          ∑ p ∈ univ.offDiag, d p.1 * d p.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ ×ˢ univ)
        (fun p => p.1 = p.2) (fun p => d p.1 * d p.2)]
      congr 1
      apply Finset.sum_congr _ (fun p _ => rfl)
      ext p
      simp only [mem_filter, mem_product, mem_univ, true_and, Finset.mem_offDiag]
    have hdiag2 : ∑ p ∈ (univ ×ˢ univ).filter (fun p => p.1 = p.2), d p.1 * d p.2 =
        ∑ x : Fin n, d x ^ 2 := by
      symm
      apply Finset.sum_bij (fun x _ => (x, x))
      · intro x _
        simp
      · intro x _ y _ h
        simpa using congrArg Prod.fst h
      · intro p hp
        rw [mem_filter, mem_product] at hp
        obtain ⟨x, y⟩ := p
        have hxy : x = y := hp.2
        subst hxy
        exact ⟨x, mem_univ x, rfl⟩
      · intro x _
        simp [sq]
    unfold Audit.A1980.dot
    rw [sq, hprod, hsplit, hdiag2]
  rw [hgram, hsq, hoff2]

theorem prove_claim_1 : Audit.A1980.claim_1 := by
  intro n m v a ha hnorm hoff
  classical
  have hgram : ∀ i j : Fin m,
      ∑ s : Sym2 (Fin n), auxW v i s * auxW v j s =
        if i = j then 1 else a ^ 2 := by
    intro i j
    rw [auxGram]
    by_cases h : i = j
    · subst h
      simp [hnorm i]
    · simp [h, hoff i j h]
  have hindep : LinearIndependent ℝ (auxW v) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hinner : ∀ t : Fin m, t ∈ s →
        ∑ i ∈ s, g i * (if t = i then 1 else a ^ 2) = 0 := by
      intro t ht
      have hsum : ∑ x : Sym2 (Fin n), auxW v t x *
          (∑ i ∈ s, g i • auxW v i) x = 0 := by
        rw [hg]
        simp
      have hexpand : ∑ x : Sym2 (Fin n), auxW v t x *
            (∑ i ∈ s, g i • auxW v i) x =
          ∑ i ∈ s, g i * (∑ x : Sym2 (Fin n), auxW v t x * auxW v i x) := by
        calc ∑ x : Sym2 (Fin n), auxW v t x * (∑ i ∈ s, g i • auxW v i) x
            = ∑ x : Sym2 (Fin n), ∑ i ∈ s, g i * (auxW v t x * auxW v i x) := by
              apply Finset.sum_congr rfl
              intro x _
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
          _ = ∑ i ∈ s, ∑ x : Sym2 (Fin n), g i * (auxW v t x * auxW v i x) :=
              Finset.sum_comm
          _ = ∑ i ∈ s, g i * (∑ x : Sym2 (Fin n), auxW v t x * auxW v i x) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
      rw [hexpand] at hsum
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hgram t i]
    have hterm : ∀ t : Fin m, t ∈ s →
        (1 - a ^ 2) * g t + a ^ 2 * (∑ i ∈ s, g i) = 0 := by
      intro t ht
      have h1 := hinner t ht
      have hsplit : ∑ i ∈ s, g i * (if t = i then 1 else a ^ 2) =
          g t + a ^ 2 * ((∑ i ∈ s, g i) - g t) := by
        have hrest : ∑ i ∈ s.erase t, g i * (if t = i then (1:ℝ) else a ^ 2) =
            a ^ 2 * ((∑ i ∈ s, g i) - g t) := by
          have hdiff : (∑ i ∈ s, g i) - g t = ∑ i ∈ s.erase t, g i := by
            have h := Finset.add_sum_erase s g ht
            linarith
          rw [hdiff, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [mem_erase] at hi
          have hne : t ≠ i := fun h => hi.1 h.symm
          simp [hne, mul_comm]
        have h := Finset.add_sum_erase s
          (fun i => g i * (if t = i then (1:ℝ) else a ^ 2)) ht
        rw [hrest] at h
        rw [← h]
        simp
      rw [hsplit] at h1
      linarith
    have hG : ∑ i ∈ s, g i = 0 := by
      have hsum := Finset.sum_congr rfl (fun t ht => hterm t ht)
      have htotal : ∑ t ∈ s, ((1 - a ^ 2) * g t + a ^ 2 * (∑ i ∈ s, g i)) = 0 := by
        rw [Finset.sum_congr rfl (fun t ht => hterm t ht)]
        simp
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at htotal
      have hcard : (1:ℝ) ≤ s.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hfactor : (0:ℝ) < (1 - a ^ 2) + s.card * a ^ 2 := by
        nlinarith [ha, ha2, hcard]
      have : ((1 - a ^ 2) + s.card * a ^ 2) * (∑ i ∈ s, g i) = 0 := by
        linear_combination htotal
      exact (mul_eq_zero.mp this).resolve_left hfactor.ne'
    have hjterm := hterm j hj
    rw [hG, mul_zero, add_zero] at hjterm
    have hfactor : (0:ℝ) < 1 - a ^ 2 := by linarith
    exact (mul_eq_zero.mp hjterm).resolve_left hfactor.ne'
  have hle := hindep.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin,
    Fintype.card_fin] at hle
  exact hle

end Sub.S9352
