import Mathlib
import Audit.A6726

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7482

lemma proof_prod_finRange {M : Type} [CommMonoid M] {N : ℕ} (f : Fin N → M) :
    (List.map f (List.finRange N)).prod = ∏ i, f i := by
  rw [Finset.prod_eq_multiset_prod, Finset.val_univ_fin, Multiset.map_coe, Multiset.prod_coe]

lemma proof_evalPoly_mulLeft {F A : Type} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (a : Fin N → A) (σ : Equiv.Perm (Fin N)) :
    Audit.A6726.evalPoly (fun ρ => c (σ⁻¹ * ρ)) a = Audit.A6726.evalPoly c (fun k => a (σ k)) := by
  simp only [Audit.A6726.evalPoly]
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)
    (fun ρ => c (σ⁻¹ * ρ) • ((List.finRange N).map (fun k => a (ρ k))).prod)]
  simp

lemma proof_map_idSub {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (p : Fin N → G) (σ : Equiv.Perm (Fin N)) :
    Submodule.map (↑(LinearEquiv.funCongrLeft F F (Equiv.mulLeft σ⁻¹)) :
        (Equiv.Perm (Fin N) → F) →ₗ[F] (Equiv.Perm (Fin N) → F))
      (Audit.A6726.idSub S (p ∘ σ)) = Audit.A6726.idSub S p := by
  ext c
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩ a ha
    have h1 : Audit.A6726.evalPoly d (fun k => a (σ k)) = 0 := hd (fun k => a (σ k)) (fun k => ha (σ k))
    rwa [← proof_evalPoly_mulLeft d a σ] at h1
  · intro hc
    refine ⟨fun ρ => c (σ * ρ), ?_, ?_⟩
    · intro b hb
      have h2 : ∀ k, b (σ⁻¹ k) ∈ S (p k) := by
        intro k
        have hk := hb (σ⁻¹ k)
        simpa using hk
      have h3 : Audit.A6726.evalPoly c (fun k => b (σ⁻¹ k)) = 0 := hc (fun k => b (σ⁻¹ k)) h2
      have h4 : Audit.A6726.evalPoly (fun ρ => c (σ * ρ)) b
          = Audit.A6726.evalPoly c (fun k => b (σ⁻¹ k)) := by
        have h5 := proof_evalPoly_mulLeft c b σ⁻¹
        simpa using h5
      rw [h4]
      exact h3
    · ext x
      simp [LinearEquiv.funCongrLeft]

lemma proof_finrank_idSub {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (p : Fin N → G) (σ : Equiv.Perm (Fin N)) :
    Module.finrank F (Audit.A6726.idSub S (p ∘ σ)) = Module.finrank F (Audit.A6726.idSub S p) := by
  have h := LinearEquiv.finrank_eq (LinearEquiv.submoduleMap
    (LinearEquiv.funCongrLeft F F (Equiv.mulLeft σ⁻¹)) (Audit.A6726.idSub S (p ∘ σ)))
  rw [proof_map_idSub] at h
  exact h

lemma proof_exists_perm {G : Type} [Fintype G] [DecidableEq G] {N : ℕ} {p q : Fin N → G}
    (h : ∀ g : G, (Finset.univ.filter (fun i => p i = g)).card =
                 (Finset.univ.filter (fun i => q i = g)).card) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, q (σ i) = p i := by
  classical
  let e : (g : G) → {i : Fin N // p i = g} ≃ {i : Fin N // q i = g} :=
    fun g => Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h g)
  refine ⟨((Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv q), ?_⟩
  intro i
  have h1 : (((Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv q)) i
      = (e (p i) ⟨i, rfl⟩).val := by
    rw [Equiv.trans_apply, Equiv.trans_apply]
    simp [Equiv.sigmaFiberEquiv]
  rw [h1]
  exact (e (p i) ⟨i, rfl⟩).property

theorem prove_claim_14 : Audit.A6726.claim_14 := by
  classical
  intro F G A _ _ _ _ _ _ _ S N hN p q hpq
  show Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ Audit.A6726.idSub S p)
    = Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ Audit.A6726.idSub S q)
  obtain ⟨σ, hσ⟩ := proof_exists_perm (p := p) (q := q) hpq
  let τ : Equiv.Perm (Fin N) := σ⁻¹
  have hq : q = p ∘ τ := by
    funext i
    show q i = p (τ i)
    rw [show τ i = σ⁻¹ i from rfl, ← hσ (σ⁻¹ i)]
    simp
  rw [hq]
  have hM : Module.finrank F (Equiv.Perm (Fin N) → F) = Nat.factorial N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
  have h1 : Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ Audit.A6726.idSub S (p ∘ τ)) +
      Module.finrank F (Audit.A6726.idSub S (p ∘ τ)) = Nat.factorial N := by
    rw [Submodule.finrank_quotient_add_finrank, hM]
  have h2 : Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ Audit.A6726.idSub S p) +
      Module.finrank F (Audit.A6726.idSub S p) = Nat.factorial N := by
    rw [Submodule.finrank_quotient_add_finrank, hM]
  have h3 : Module.finrank F (Audit.A6726.idSub S (p ∘ τ)) = Module.finrank F (Audit.A6726.idSub S p) :=
    proof_finrank_idSub S p τ
  omega

end Sub.S7482
