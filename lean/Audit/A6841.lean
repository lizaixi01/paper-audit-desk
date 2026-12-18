import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6841

/-- Degree counted as a subtype card. -/
noncomputable def degOf {V : Type*} {s : ℕ} (G : Fin s → SimpleGraph V) (i : Fin s) (v : V) : ℕ :=
  Nat.card {w : V // (G i).Adj v w}

/-- Minimum degree at least half the vertex count, written as n ≤ 2 * deg. -/
def MinDegHalf {V : Type*} {s n : ℕ} (G : Fin s → SimpleGraph V) : Prop :=
  ∀ i v, n ≤ 2 * degOf G i v

/-- Matching transversal of size below the maximum: an involution on the
covered vertices whose non-fixed orbits are the matching edges, with a colour
for each orbit. -/
def MatchTrans {V : Type*} [DecidableEq V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) : Prop :=
  (∀ x, p (p x) = x) ∧
  (∀ x, p x ≠ x → (G (κ x)).Adj x (p x)) ∧
  (∀ x, p x ≠ x → κ (p x) = κ x) ∧
  (∀ x y, p x ≠ x → p y ≠ y → κ x = κ y → y = x ∨ y = p x)

/-- Number of covered vertices. -/
noncomputable def coveredCard {V : Type*} [Fintype V] (p : V → V) : ℕ :=
  Nat.card {x : V // p x ≠ x}

/-- Outdegree in the auxiliary digraph: targets w different from the partner of u
with the edge u-w in the graph coloured u. -/
noncomputable def outdegM {V : Type*} [Fintype V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) (u : V) : ℕ :=
  Nat.card {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}

/-- Number of arcs of the auxiliary digraph. -/
noncomputable def arcCardM {V : Type*} [Fintype V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) : ℕ :=
  Nat.card {q : V × V // p q.1 ≠ q.1 ∧ q.2 ≠ p q.1 ∧ (G (κ q.1)).Adj q.1 q.2}

theorem coveredCard_eq_filterCard {V : Type*} [Fintype V] [DecidableEq V] (p : V → V) :
    coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
  classical
  rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_outdegM_eq_arcCardM {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    (G : Fin s → SimpleGraph V) (p : V → V) (κ : V → Fin s) :
    ∑ u, outdegM G p κ u = arcCardM G p κ := by
  classical
  have e : ({q : V × V // p q.1 ≠ q.1 ∧ q.2 ≠ p q.1 ∧ (G (κ q.1)).Adj q.1 q.2} ≃
      Σ u : V, {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
    { toFun := fun q => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩,
      invFun := fun t => ⟨(t.1, t.2.1), t.2.2⟩,
      left_inv := fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; rfl,
      right_inv := fun t => by obtain ⟨u, ⟨w, h⟩⟩ := t; rfl }
  calc ∑ u, outdegM G p κ u
      = ∑ u, Fintype.card {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w} := by
        apply Finset.sum_congr rfl
        intro u _
        rw [outdegM, Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ u : V, {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
        Fintype.card_sigma.symm
    _ = arcCardM G p κ := by
        rw [arcCardM, Nat.card_eq_fintype_card]
        exact (Fintype.card_congr e).symm

theorem outdegM_eq_degOf_sub_one {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    {G : Fin s → SimpleGraph V} {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ)
    {u : V} (hu : p u ≠ u) :
    outdegM G p κ u = degOf G (κ u) u - 1 := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have h1 : outdegM G p κ u =
      (Finset.univ.filter (fun w => p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w)).card := by
    rw [outdegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : degOf G (κ u) u =
      (Finset.univ.filter (fun w => (G (κ u)).Adj u w)).card := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : Finset.univ.filter (fun w => p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w) =
      (Finset.univ.filter (fun w => (G (κ u)).Adj u w)).erase (p u) := by
    ext w
    simp [hu, Finset.mem_erase, and_comm, and_left_comm]
  have hmem : p u ∈ Finset.univ.filter (fun w => (G (κ u)).Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj u hu⟩
  rw [h1, h2, hset, Finset.card_erase_of_mem hmem]

theorem outdegM_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    {u : V} (hu : p u ≠ u) : ℓ ≤ outdegM G p κ u := by
  rw [outdegM_eq_degOf_sub_one h hu]
  have hd := hdeg (κ u) u
  omega

theorem arcCardM_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) : 2 * ℓ * ℓ ≤ arcCardM G p κ := by
  have hsum := sum_outdegM_eq_arcCardM G p κ
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← coveredCard_eq_filterCard p]
    exact hc
  have hle1 : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), ℓ ≤
      ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), outdegM G p κ u :=
    Finset.sum_le_sum (fun u hu => outdegM_ge h hdeg (Finset.mem_filter.mp hu).2)
  have hle2 : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), outdegM G p κ u ≤
      ∑ u, outdegM G p κ u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => Nat.zero_le _)
  have hconst : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), ℓ = 2 * ℓ * ℓ := by
    rw [Finset.sum_const, smul_eq_mul, hScard]
  omega

/-- Step in the proof of Claim 3 of Theorem 2: every vertex covered by the
matching has outdegree at least l in the auxiliary digraph, and the digraph has
at least 2 * l * l arcs. -/
def claim_1 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G →
    ∀ (p : V → V) (κ : V → Fin (ℓ + 1)),
    MatchTrans G p κ → coveredCard p = 2 * ℓ →
    (∀ {u : V}, p u ≠ u → ℓ ≤ outdegM G p κ u) ∧ 2 * ℓ * ℓ ≤ arcCardM G p κ

theorem prove_claim_1 : claim_1 := by
  intro ℓ V _ _ hcard G hdeg p κ hm hc
  exact ⟨fun {u} hu => outdegM_ge hm hdeg hu, arcCardM_ge hm hdeg hc⟩

end Audit.A6841
