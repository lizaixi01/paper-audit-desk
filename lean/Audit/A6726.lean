import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6726

open scoped Classical
open scoped TensorProduct

def evalPoly {F A : Type} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (a : Fin N → A) : A :=
  ∑ π : Equiv.Perm (Fin N), c π • ((List.finRange N).map (fun k => a (π k))).prod

def idSub {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G) :
    Submodule F (Equiv.Perm (Fin N) → F) where
  carrier := {c | ∀ a : Fin N → A, (∀ k, a k ∈ S (deg k)) → evalPoly c a = 0}
  add_mem' := by
    intro c d hc hd a ha
    have h1 := hc a ha
    have h2 := hd a ha
    simp only [evalPoly] at h1 h2 ⊢
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1, h2]
  zero_mem' := by
    intro a ha
    simp [evalPoly]
  smul_mem' := by
    intro s c hc a ha
    have h1 := hc a ha
    simp only [evalPoly] at h1 ⊢
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h1]

noncomputable def codimPattern {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G) : ℕ :=
  Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg)

def modelDeg {G : Type} [Group G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (h : H) (i j : Fin r) : G :=
  (gs i)⁻¹ * (h : G) * (gs j)

def modelComp {F G : Type} [Field F] [Group G] [DecidableEq G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (γ : G) : Submodule F (H × Fin r × Fin r → F) :=
  Submodule.span F
    {f | ∃ (h : H) (i j : Fin r), modelDeg gs h i j = γ ∧ f = Pi.single (h, i, j) 1}

def claim_2 : Prop :=
  ∀ (F G : Type) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (r : ℕ) (gs : Fin r → G),
    (∀ i j : Fin r, Pi.single ((1 : H), i, j) (1 : F) ∈ modelComp (H := H) gs (1 : G)) ∧
      (∑ i : Fin r, Pi.single ((1 : H), i, i) (1 : F)) ∈ modelComp (H := H) gs (1 : G)

def claim_13 : Prop :=
  ∀ (F G A : Type) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [Ring A] [Algebra F A] (S : G → Submodule F A) (N : ℕ), 1 ≤ N →
    ∀ deg : Fin N → G, codimPattern S deg ≤ Nat.factorial N

def claim_14 : Prop :=
  ∀ (F G A : Type) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [Ring A] [Algebra F A] (S : G → Submodule F A) (N : ℕ), 1 ≤ N →
    ∀ p q : Fin N → G,
      (∀ g : G, (Finset.univ.filter (fun i => p i = g)).card =
                (Finset.univ.filter (fun i => q i = g)).card) →
      codimPattern S p = codimPattern S q

noncomputable def wordDim (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A] {d : ℕ}
    (g : Fin d → A) (n : ℕ) : ℕ :=
  Module.finrank F (Submodule.span F {x | ∃ w : List (Fin d),
    1 ≤ w.length ∧ w.length ≤ n ∧ x = (w.map g).prod})

def claim_17 : Prop :=
  ∀ (F W L : Type) [Field F] [CharZero F] [IsAlgClosed F] [Ring W] [Algebra F W] [Ring L] [Algebra F L]
    (k l s m : ℕ), l ≤ k → 0 < s →
    ∀ (b : Module.Basis (Fin m) F W) (u : Fin ((k+l)*s) → L),
    let g : Fin ((k+l)*s) → W ⊗[F] MvPolynomial (Fin ((k+l)*s) × Fin m) F :=
      fun j => ∑ i : Fin m, b i ⊗ₜ[F] (MvPolynomial.X (j, i) : MvPolynomial (Fin ((k+l)*s) × Fin m) F)
    (∀ (w : (List (Fin ((k+l)*s)) →₀ F)),
      (∀ i ∈ w.support, i ≠ []) →
      w.sum (fun i a => a • (i.map g).prod) = 0 →
      w.sum (fun i a => a • (i.map u).prod) = 0) →
    ∃ (C t : ℕ), ∀ n : ℕ, 1 ≤ n →
      wordDim F u n ≤ wordDim F g n ∧
      wordDim F g n ≤ m * (n + (k+l)*s)^((k+l)*s*m) ∧
      m * (n + (k+l)*s)^((k+l)*s*m) ≤ C * n ^ t

theorem prove_claim_13 : claim_13 := by
  intro F G A _ _ _ _ _ _ _ S N hN deg
  have hle : Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg) ≤
      Module.finrank F (Equiv.Perm (Fin N) → F) := Submodule.finrank_quotient_le _
  have hfin : Module.finrank F (Equiv.Perm (Fin N) → F) = Nat.factorial N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
  show Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg) ≤ Nat.factorial N
  omega

end Audit.A6726
