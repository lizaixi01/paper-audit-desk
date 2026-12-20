import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.OrderOfElement
import Audit.A5956
import Audit.A5956s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8872

open Audit.A5956 Audit.A5956s2 Polynomial

theorem genBridge {F : Type} [Field F] [Finite F] (ξ : Fˣ) :
    Subgroup.closure ({ξ} : Set Fˣ) = ⊤ ↔
      ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = (ξ : F) ^ i := by
  constructor
  · intro h a ha
    let H : Subgroup Fˣ := {
      carrier := {u | ∃ i : ℕ, u = ξ ^ i}
      one_mem' := ⟨0, (pow_zero ξ).symm⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact ⟨i+j, (pow_add ξ i j).symm⟩
      inv_mem' := by
        rintro _ ⟨i, rfl⟩
        refine ⟨i * (orderOf (ξ ^ i) - 1), ?_⟩
        rw [pow_mul]
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos (ξ ^ i)), pow_orderOf_eq_one]
    }
    have hle : Subgroup.closure ({ξ} : Set Fˣ) ≤ H := by
      rw [Subgroup.closure_le]
      intro u hu
      have eq : u = ξ := hu
      subst u
      exact ⟨1, (pow_one ξ).symm⟩
    rw [h] at hle
    obtain ⟨i, hi⟩ : ∃ i : ℕ, Units.mk0 a ha = ξ ^ i :=
      hle (show Units.mk0 a ha ∈ (⊤ : Subgroup Fˣ) from trivial)
    exact ⟨i, by simpa using congrArg (fun u : Fˣ => (u : F)) hi⟩
  · intro h
    apply top_unique
    intro u _
    obtain ⟨i, hi⟩ := h u u.ne_zero
    have hu : u = ξ ^ i := Units.ext (by simpa using hi)
    rw [hu]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_singleton ξ)) _



private theorem coeffWeight27 {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (b : F)
    {f g : Polynomial F} (hf : f.natDegree < n) (hg : g.natDegree < n) :
    hamW n b (Ideal.Quotient.mk _ f - Ideal.Quotient.mk _ g) =
      coeffDistance n f g := by
  classical
  have hd : (f - g).natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le f g) (max_lt hf hg)
  rw [← map_sub, hamW_mk_of_natDegree_lt hn hd]
  unfold coeffDistance
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp _ h) hd, ?_⟩
    simpa only [Polynomial.mem_support_iff, Polynomial.coeff_sub, sub_ne_zero] using h
  · intro h
    simpa only [Polynomial.mem_support_iff, Polynomial.coeff_sub, sub_ne_zero] using h.2

theorem weightBridge {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam nu a : F}
    (ha : a ≠ 0) (φ : QAlg F n nu ≃ₐ[F] QAlg F n lam)
    (hp : ∀ p, φ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X))) :
    (∀ x y, hamW n lam (φ x - φ y) = hamW n nu (x - y)) ↔
    (∀ f g : Polynomial F, f.natDegree < n → g.natDegree < n →
      coeffDistance n (f.comp (C a * X)) (g.comp (C a * X)) = coeffDistance n f g) := by
  have key (f g : Polynomial F) (hf : f.natDegree < n) (hg : g.natDegree < n) :
      (hamW n lam (φ (Ideal.Quotient.mk _ f) - φ (Ideal.Quotient.mk _ g)) =
        hamW n nu (Ideal.Quotient.mk _ f - Ideal.Quotient.mk _ g)) ↔
      coeffDistance n (f.comp (C a * X)) (g.comp (C a * X)) = coeffDistance n f g := by
    have low (p : Polynomial F) (h : p.natDegree < n) :
        (p.comp (C a * X)).natDegree < n := by
      rw [Audit.A5956.natDegree_comp_C_mul_X ha]
      exact h
    rw [hp, hp, coeffWeight27 hn lam (low f hf) (low g hg), coeffWeight27 hn nu hf hg]
  constructor
  · intro h f g hf hg
    exact (key f g hf hg).mp (h _ _)
  · intro h x y
    have hx := repOf_natDegree_lt hn nu x
    have hy := repOf_natDegree_lt hn nu y
    have he := (key _ _ hx hy).mpr (h _ _ hx hy)
    rw [repOf_spec, repOf_spec] at he
    exact he

theorem solution : Audit.A5956.claim_2 ↔ Audit.A5956s2.claim_1 := by
  constructor
  · intro h F _ _ ξ hgen n hn lam mu hc
    let _ := Fintype.ofFinite F
    have mk (u : Fˣ) : Units.mk0 (u : F) u.ne_zero = u := Units.ext rfl
    obtain ⟨k, a, hk, hkn, hcop, ha, he, φ, hp, hw⟩ :=
      h F ξ ξ.ne_zero ((genBridge ξ).mp hgen) n hn lam mu lam.ne_zero mu.ne_zero (by rw [mk, mk, mk]; exact hc)
    refine ⟨k, Units.mk0 a ha, hk, hkn, hcop, Units.ext ?_, φ, hp, ?_⟩
    · simpa using he
    · have bridge := weightBridge hn ha φ hp
      exact fun f g hf hg => bridge.mp hw f g hf hg
  · intro h F _ _ ξ hξ hgen n hn lam mu hlam hmu hc
    obtain ⟨k, a, hk, hkn, hcop, he, φ, hp, hw⟩ :=
      h F (Units.mk0 ξ hξ) ((genBridge _).mpr hgen) n hn
        (Units.mk0 lam hlam) (Units.mk0 mu hmu) hc
    refine ⟨k, a, hk, hkn, hcop, a.ne_zero, ?_, φ, hp, ?_⟩
    · simpa using congrArg (fun u : Fˣ => (u : F)) he
    · have bridge := weightBridge hn (lam := lam) (nu := mu ^ k) a.ne_zero φ hp
      exact Iff.mpr bridge hw

end Sub.S8872
