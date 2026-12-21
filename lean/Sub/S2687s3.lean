import Mathlib
import Audit.A2687
import Audit.A2687s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s3

theorem solution : Audit.A2687.claim_3 ↔ Audit.A2687s3.claim_1 := by
  let S (ψ : ℕ → ℝ) := {β : ℝ | 0 ≤ β ∧ Summable (fun n : ℕ =>
    if n = 0 then (0 : ℝ) else (Nat.totient n : ℝ) * (ψ n / (n : ℝ)) ^ β)}
  have bridge (f g : ℕ → ℝ) (hg : ∀ q : ℕ, 1 ≤ q → 0 ≤ g q ∧ g q ≤ (1 : ℝ)/2)
      (he : ∀ q : ℕ, 0 < q → f q = g q) :
      ENNReal.ofReal (min (sInf {b : ℝ | 0 ≤ b ∧ Summable (fun q : ℕ =>
        ((q+1).totient : ℝ) * (f (q+1) / ((q+1 : ℕ) : ℝ)) ^ b)}) 1) =
      min (sInf (Set.image ENNReal.ofReal (S g))) 1 := by
    have h : {b : ℝ | 0 ≤ b ∧ Summable (fun q : ℕ =>
        ((q+1).totient : ℝ) * (f (q+1) / ((q+1 : ℕ) : ℝ)) ^ b)} = S g := by
      ext b
      simp only [S, Set.mem_ofPred_eq]
      apply and_congr Iff.rfl
      rw [← summable_nat_add_iff 1 (f := fun n : ℕ => if n = 0 then (0 : ℝ) else
        (Nat.totient n : ℝ) * (g n / (n : ℝ)) ^ b)]
      simp only [he _ (Nat.succ_pos _), Nat.succ_ne_zero, ↓reduceIte]
    have hs : (3 : ℝ) ∈ S g := by
      refine ⟨by norm_num, Summable.of_nonneg_of_le ?_ ?_ (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))⟩
      · intro n
        split
        · exact le_rfl
        · have := (hg n (by omega)).1
          positivity
      · intro n
        split
        · positivity
        · have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hl := hg n (by omega)
          have hpow : g n ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ hl.1 (by linarith [hl.2]) 3
          have ht : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
          calc
            _ ≤ (n : ℝ) * (1 ^ 3 / (n : ℝ) ^ 3) := by have := hl.1; gcongr
            _ = _ := by field_simp
    letI : Nonempty (S g) := ⟨⟨3,hs⟩⟩
    have rr : Set.range (fun u : S g => (u : ℝ)) = S g := by
      ext x
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    have ri : Set.range (fun u : S g => ENNReal.ofReal u.val) = Set.image ENNReal.ofReal (S g) := by
      ext z
      exact ⟨fun ⟨u, hu⟩ => ⟨u.val,u.property,hu⟩, fun ⟨x,hx,heq⟩ => ⟨⟨x,hx⟩,heq⟩⟩
    rw [h, ENNReal.ofReal_min, ENNReal.ofReal_one, ← ri]
    have hh := ENNReal.ofReal_iInf (fun u : S g => (u : ℝ))
    unfold iInf at hh
    rw [rr] at hh
    exact congrArg (fun a => min a 1) hh
  have ha (f g : ℕ → ℝ) (he : ∀ q : ℕ, 0 < q → f q = g q) :
      Audit.A2687.printedA f = {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        Set.Infinite { p : ℤ × ℕ | 1 ≤ p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
          |x - (p.1 : ℝ) / (p.2 : ℝ)| ≤ g p.2 / (p.2 : ℝ) }} := by
    ext x
    apply and_congr Iff.rfl
    apply iff_of_eq
    apply congrArg Set.Infinite
    ext z
    by_cases hz : 0 < z.2
    · simp [Audit.A2687.solutionsLe,hz,show 1 ≤ z.2 by omega,he _ hz,Int.gcd,Nat.Coprime]
    · simp [Audit.A2687.solutionsLe,hz,show ¬1 ≤ z.2 by omega]
  constructor
  · intro h g hg
    let f := fun q : ℕ => if q = 0 then (0 : ℝ) else g q
    have he : ∀ q : ℕ, 0 < q → f q = g q := fun q hq => if_neg (by omega)
    have h1 := h f (fun q => by
      by_cases hq : q = 0
      · simp [f,hq]
      · rw [he q (by omega)]; exact hg q (by omega))
    exact (congrArg dimH (ha f g he)).symm.trans (h1.trans (bridge f g hg he))
  · intro h f hf
    have hg := fun q (_ : 1 ≤ q) => hf q
    exact (congrArg dimH (ha f f (fun _ _ => rfl))).trans ((h f hg).trans (bridge f f hg (fun _ _ => rfl)).symm)

end Sub.S2687s3
