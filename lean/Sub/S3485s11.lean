import Mathlib
import Audit.A3485
import Audit.A3485s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s11

theorem solution : Audit.A3485.claim_11 ↔ Audit.A3485s11.claim_1 := by
  have hIoc : ∀ n : ℕ, Finset.Ioc (0 : ℕ) n = Finset.Icc 1 n := by
    intro n
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hfold : ∀ (k : ℕ) (f : Fin k → ℕ),
      Audit.A3485s11.foldGcd k f = (Finset.univ : Finset (Fin k)).gcd f := by
    intro k
    induction k with
    | zero =>
      intro f
      apply Nat.dvd_antisymm
      · rw [Audit.A3485s11.foldGcd, Finset.dvd_gcd_iff]
        intro i _
        exact Fin.elim0 i
      · rw [Audit.A3485s11.foldGcd]
        exact dvd_zero _
    | succ m ih =>
      intro f
      rw [Audit.A3485s11.foldGcd, ih]
      apply Nat.dvd_antisymm
      · rw [Finset.dvd_gcd_iff]
        intro i _
        refine Fin.cases ?_ ?_ i
        · exact Nat.gcd_dvd_left _ _
        · intro j
          exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ j))
      · refine Nat.dvd_gcd ?_ ?_
        · exact Finset.gcd_dvd (Finset.mem_univ 0)
        · rw [Finset.dvd_gcd_iff]
          intro j _
          exact Finset.gcd_dvd (Finset.mem_univ j.succ)
  have hsum_eq : ∀ (n k : ℕ) (χ : DirichletCharacter ℂ n),
      Finset.sum (Finset.Ioc 0 n) (fun a =>
        Finset.sum (Audit.A3485.box n k) (fun b =>
          (↑(n.gcd ((((a : ℕ) : ℤ) - 1).natAbs.gcd (Finset.univ.gcd b))) : ℂ) * χ a)) =
      Finset.sum (Finset.Icc 1 n) (fun a =>
        Finset.sum (Finset.univ : Finset (Fin k → Fin n)) (fun b =>
          (Nat.gcd (a - 1)
            (Nat.gcd (Audit.A3485s11.foldGcd k (fun ℓ : Fin k => (b ℓ).val + 1)) n) : ℂ) *
              χ (a : ZMod n))) := by
    intro n k χ
    rw [hIoc n]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsub : (((a : ℕ) : ℤ) - 1).natAbs = a - 1 := by omega
    symm
    refine Finset.sum_bij (fun (b : Fin k → Fin n) _ => fun ℓ : Fin k => (b ℓ).val + 1) ?_ ?_ ?_ ?_
    · intro b _
      rw [Audit.A3485.box, Fintype.mem_piFinset]
      intro ℓ
      rw [Finset.mem_Ioc]
      exact ⟨Nat.succ_pos _, (b ℓ).isLt⟩
    · intro b₁ _ b₂ _ h
      funext ℓ
      exact Fin.ext (Nat.succ.inj (congrFun h ℓ))
    · intro f hf
      rw [Audit.A3485.box, Fintype.mem_piFinset] at hf
      refine ⟨fun ℓ => ⟨f ℓ - 1, ?_⟩, Finset.mem_univ _, ?_⟩
      · have hℓ := Finset.mem_Ioc.mp (hf ℓ)
        omega
      · funext ℓ
        have hℓ := Finset.mem_Ioc.mp (hf ℓ)
        change f ℓ - 1 + 1 = f ℓ
        omega
    · intro b _
      rw [hfold k (fun ℓ : Fin k => (b ℓ).val + 1), hsub, Nat.gcd_comm n, Nat.gcd_assoc]
  have hcl_unit : ∀ (n d : ℕ) (hd : d ∣ n) (ψ : DirichletCharacter ℂ d) (u : (ZMod n)ˣ),
      DirichletCharacter.changeLevel hd ψ (u : ZMod n) =
        ψ (ZMod.castHom hd (ZMod d) (u : ZMod n)) := by
    intro n d hd ψ u
    simp [DirichletCharacter.changeLevel, ZMod.unitsMap]
  have hcl_isUnit : ∀ (n d : ℕ) (hd : d ∣ n) (ψ : DirichletCharacter ℂ d)
      (x : ZMod n), IsUnit x →
      DirichletCharacter.changeLevel hd ψ x = ψ (ZMod.castHom hd (ZMod d) x) := by
    intro n d hd ψ x hx
    obtain ⟨u, rfl⟩ := hx
    exact hcl_unit n d hd ψ u
  have hcond_set : ∀ (n d : ℕ), 0 < n → ∀ (χ : DirichletCharacter ℂ n),
      Audit.A3485s11.inducedMod n d χ ↔ d ∈ χ.conductorSet := by
    intro n d hn χ
    haveI : NeZero n := ⟨hn.ne'⟩
    constructor
    · rintro ⟨hd, ψ, hψ⟩
      have hcl_eq : DirichletCharacter.changeLevel hd ψ = χ := by
        refine DFunLike.ext _ _ (fun x => ?_)
        by_cases hx : IsUnit x
        · have hxval : (x.val : ZMod n) = x := ZMod.natCast_zmod_val x
          have hcop : Nat.Coprime x.val n := by
            rw [← ZMod.isUnit_iff_coprime, hxval]
            exact hx
          rw [hcl_isUnit n d hd ψ x hx, ← hxval, map_natCast, hψ x.val hcop]
        · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]
      refine ⟨hd, ψ, by simp only [hcl_eq]⟩
    · rintro ⟨hd, ψ, hψ⟩
      have hcl_eq : DirichletCharacter.changeLevel hd ψ = χ := by simp only [hψ]
      refine ⟨hd, ψ, fun a ha => ?_⟩
      have hunit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr ha
      rw [← hcl_eq, hcl_isUnit n d hd ψ (a : ZMod n) hunit, map_natCast]
  have hcond : ∀ (n d : ℕ), 0 < n → ∀ (χ : DirichletCharacter ℂ n),
      Audit.A3485s11.isConductor n d χ ↔ d = χ.conductor := by
    intro n d hn χ
    have hne : χ.conductorSet.Nonempty := by
      refine ⟨n, (hcond_set n n hn χ).mp ?_⟩
      refine ⟨dvd_refl n, χ, fun a _ => rfl⟩
    have hdef : χ.conductor = sInf χ.conductorSet := rfl
    rw [hdef]
    constructor
    · rintro ⟨hd, hmin⟩
      apply le_antisymm
      · exact le_csInf hne (fun d' hd' => hmin d' ((hcond_set n d' hn χ).mpr hd'))
      · exact Nat.sInf_le ((hcond_set n d hn χ).mp hd)
    · intro heq
      rw [heq]
      refine ⟨(hcond_set n _ hn χ).mpr (Nat.sInf_mem hne), fun d' hd' => ?_⟩
      exact Nat.sInf_le ((hcond_set n d' hn χ).mp hd')
  constructor
  · intro h n d k hn _ χ hcd
    have heq : d = DirichletCharacter.conductor χ := (hcond n d hn χ).mp hcd
    subst heq
    have horig := h n k hn χ
    rw [hsum_eq n k χ, Audit.A3485.powerSum] at horig
    exact horig
  · intro h n k hn χ
    have hcd : Audit.A3485s11.isConductor n χ.conductor χ := (hcond n χ.conductor hn χ).mpr rfl
    have hdvd : χ.conductor ∣ n := hcd.1.1
    have hnew := h n χ.conductor k hn hdvd χ hcd
    rw [hsum_eq n k χ, Audit.A3485.powerSum]
    exact hnew

end Sub.S3485s11
