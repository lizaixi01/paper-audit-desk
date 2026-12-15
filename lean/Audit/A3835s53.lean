import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s53

universe u

noncomputable def commonN {V : Type u} (G : SimpleGraph V) (u v : V) [DecidableRel G.Adj] [Fintype V] : ℕ :=
  (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

noncomputable def maxDegree {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  if h : (Finset.univ.image (fun v => G.degree v)).Nonempty then
    (Finset.univ.image (fun v => G.degree v)).max' h
  else 0

def IsIrregular {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ x y : V, G.degree x ≠ G.degree y

def conditionII {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : Prop :=
  let n := Fintype.card V
  let Δ := maxDegree G
  (Δ : ℤ) ^ 2 - (Δ : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1) ∧
  (∀ x y : V, x ≠ y →
    (G.Adj x y → commonN G x y = k) ∧
    (¬ G.Adj x y → commonN G x y = l))

def IsStronglyRegular {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k l : ℕ) : Prop :=
  (∀ v : V, G.degree v = d) ∧
  (∀ x y : V, x ≠ y →
    (G.Adj x y → commonN G x y = k) ∧
    (¬ G.Adj x y → commonN G x y = l))

def starGraph (n : ℕ) (hn : 0 < n) : SimpleGraph (Fin n) where
  Adj x y := (x = ⟨0, hn⟩ ∧ y ≠ ⟨0, hn⟩) ∨ (y = ⟨0, hn⟩ ∧ x ≠ ⟨0, hn⟩)
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with h | h
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl ⟨h.1, h.2⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with h | h
    · exact h.2 h.1
    · exact h.2 h.1

instance starGraphDecidableRel (n : ℕ) (hn : 0 < n) : DecidableRel (starGraph n hn).Adj :=
  fun x y => inferInstanceAs (Decidable ((x = ⟨0, hn⟩ ∧ y ≠ ⟨0, hn⟩) ∨ (y = ⟨0, hn⟩ ∧ x ≠ ⟨0, hn⟩)))

def friendshipCenter (t : ℕ) : Fin (2 * t + 1) := ⟨0, by omega⟩

def friendshipGraph (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) where
  Adj x y := x ≠ y ∧ (x = friendshipCenter t ∨ y = friendshipCenter t ∨ (x.val ≥ 1 ∧ y.val ≥ 1 ∧ (x.val + 1) / 2 = (y.val + 1) / 2))
  symm := by
    refine ⟨?_⟩
    intro a b h
    refine ⟨fun he => h.1 he.symm, ?_⟩
    rcases h.2 with h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨h2.2.1, h2.1, h2.2.2.symm⟩)
  loopless := by
    refine ⟨?_⟩
    intro a h
    exact h.1 rfl

instance friendshipGraphDecidableRel (t : ℕ) : DecidableRel (friendshipGraph t).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x = friendshipCenter t ∨ y = friendshipCenter t ∨ (x.val ≥ 1 ∧ y.val ≥ 1 ∧ (x.val + 1) / 2 = (y.val + 1) / 2))))

def claim_1 : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k l : ℕ),
    IsStronglyRegular G d k l → conditionII G k l) ∧
  (∀ n : ℕ, ∀ hn : 0 < n, 3 ≤ n → IsIrregular (starGraph n hn) ∧ conditionII (starGraph n hn) 0 1) ∧
  (∀ t : ℕ, 2 ≤ t → IsIrregular (friendshipGraph t) ∧ conditionII (friendshipGraph t) 1 1)

end Audit.A3835s53
