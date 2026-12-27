import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s6

structure FiniteSignedGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  sgn : Fin n → Fin n → ℤ
  adj_symm : ∀ u v : Fin n, adj u v = adj v u
  adj_loopless : ∀ u : Fin n, adj u u = false
  sgn_symm : ∀ u v : Fin n, sgn u v = sgn v u
  sgn_of_adj : ∀ u v : Fin n, adj u v = true → sgn u v = 1 ∨ sgn u v = -1
  sgn_of_not_adj : ∀ u v : Fin n, adj u v = false → sgn u v = 0

def SgAdjRel {n : ℕ} (sg : FiniteSignedGraph n) (u v : Fin n) : Prop :=
  sg.adj u v = true

def SgReachable {n : ℕ} (sg : FiniteSignedGraph n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (SgAdjRel sg) u v

def SgDegree {n : ℕ} (sg : FiniteSignedGraph n) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun w : Fin n => sg.adj v w = true)).card

def SgRegular {n : ℕ} (sg : FiniteSignedGraph n) (k : ℕ) : Prop :=
  ∀ v : Fin n, SgDegree sg v = k

def SgIsolatedVertexCount {n : ℕ} (sg : FiniteSignedGraph n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun v : Fin n => SgDegree sg v = 0)).card

noncomputable def SgComponentVertexSet {n : ℕ} (sg : FiniteSignedGraph n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun w : Fin n => SgReachable sg v w))

noncomputable def SgComponentOrder {n : ℕ} (sg : FiniteSignedGraph n) (v : Fin n) : ℕ :=
  (SgComponentVertexSet sg v).card

def SgComponentMinimum {n : ℕ} (sg : FiniteSignedGraph n) (v : Fin n) : Prop :=
  ∀ w : Fin n, SgReachable sg v w → v ≤ w

def SgNextFin {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m,
    Nat.mod_lt (i.val + 1) (lt_of_lt_of_le (Nat.succ_pos 2) hm)⟩

def SgIsCycle {n : ℕ} (sg : FiniteSignedGraph n)
    (m : ℕ) (hm : 3 ≤ m) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧
    ∀ i : Fin m, sg.adj (f i) (f (SgNextFin hm i)) = true

def SgComponentBalancedWith {n : ℕ} (sg : FiniteSignedGraph n)
    (s : Fin n → Fin n → ℤ) (v : Fin n) : Prop :=
  ∀ (m : ℕ) (hm : 3 ≤ m) (f : Fin m → Fin n),
    (∀ i : Fin m, SgReachable sg v (f i)) →
    SgIsCycle sg m hm f →
    Finset.prod (Finset.univ : Finset (Fin m))
      (fun i : Fin m => s (f i) (f (SgNextFin hm i))) = 1

noncomputable def SgBalancedComponentCountWith {n : ℕ} (sg : FiniteSignedGraph n)
    (s : Fin n → Fin n → ℤ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => SgComponentMinimum sg v ∧ SgComponentBalancedWith sg s v)).card

noncomputable def SgComponentsAtLeastThreeCount {n : ℕ} (sg : FiniteSignedGraph n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => SgComponentMinimum sg v ∧ 3 ≤ SgComponentOrder sg v)).card

noncomputable def SgBCount {n : ℕ} (sg : FiniteSignedGraph n) : ℕ :=
  SgBalancedComponentCountWith sg sg.sgn

noncomputable def SgNegBCount {n : ℕ} (sg : FiniteSignedGraph n) : ℕ :=
  SgBalancedComponentCountWith sg (fun u v => - sg.sgn u v)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (sg : FiniteSignedGraph n),
    (¬ (SgIsolatedVertexCount sg > SgComponentsAtLeastThreeCount sg) →
        SgNegBCount sg + SgBCount sg ≤ n) ∧
    (∀ k : ℕ, SgRegular sg k →
        SgNegBCount sg + SgBCount sg > n → k = 0)

end Audit.A3636s6
