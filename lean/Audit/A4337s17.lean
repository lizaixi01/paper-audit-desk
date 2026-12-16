import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337s17

open scoped Classical

universe u

def IsDom {V : Type u} (R : V → V → Prop) (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ u ∈ D, R u v

def IsTDom {V : Type u} (R : V → V → Prop) (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, R u v

noncomputable def gamma {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, IsDom R D ∧ D.card = n}

noncomputable def gammaT {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, IsTDom R D ∧ D.card = n}

def prism {V : Type u} (R : V → V → Prop) : V × Bool → V × Bool → Prop :=
  fun x y => (x.2 = y.2 ∧ R x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)

def cubeAdj {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

def GkAdj (k : ℕ) (u v : Fin (5 * k)) : Prop :=
  let a := u.val / 5
  let b := v.val / 5
  let r := u.val % 5
  let s := v.val % 5
  (a = b ∧ ((r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨
            (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) ∨
            (r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 3) ∨
            (r = 4 ∧ s = 2) ∨ (r = 2 ∧ s = 4) ∨
            (r = 2 ∧ s = 0) ∨ (r = 0 ∧ s = 2))) ∨
  (a + 1 = b ∧ r = 4 ∧ s = 0) ∨ (b + 1 = a ∧ s = 4 ∧ r = 0)

def helper_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : V → V → Prop),
      (∀ u v : V, R u v → R v u) ∧ (∀ u : V, ¬ R u u) ∧
      (∀ u v : V, Relation.ReflTransGen R u v) ∧
      gammaT (prism R) - 2 * gamma R = k

def helper_15 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    gamma (cubeAdj (n := 2 ^ k - 1)) = 2 ^ (2 ^ k - k - 1) ∧
    gamma (@cubeAdj (2 ^ k)) = 2 ^ (2 ^ k - k)

def helper_16 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    gammaT (@cubeAdj (2 ^ k + 1)) = 2 ^ (2 ^ k - k + 1) ∧
    gammaT (@cubeAdj (2 ^ k)) = 2 ^ (2 ^ k - k)

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → gammaT (prism (GkAdj k)) = 3 * k
def part {V : Type u} (c : V → Bool) (x : V × Bool) : Prop :=
  c x.1 ≠ x.2

def IsProper {V : Type u} (R : V → V → Prop) (c : V → Bool) : Prop :=
  ∀ u v : V, R u v → c u ≠ c v

def ConnRel {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen R u v

noncomputable def hXEdges {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (c : V → Bool) : Finset (Finset (V × Bool)) :=
  (Finset.univ.filter (fun w : V × Bool => ¬ part c w)).image
    (fun w => Finset.univ.filter (fun u : V × Bool => prism R u w ∧ part c u))

noncomputable def hYEdges {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (c : V → Bool) : Finset (Finset (V × Bool)) :=
  (Finset.univ.filter (fun w : V × Bool => part c w)).image
    (fun w => Finset.univ.filter (fun u : V × Bool => prism R u w ∧ ¬ part c u))

def Hits {V : Type u} [DecidableEq V] (E : Finset (Finset V))
    (T : Finset V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ T, v ∈ e

noncomputable def tauH {V : Type u} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset V, Hits E T ∧ T.card = n}

def hyperIso {V : Type u} [Fintype V] [DecidableEq V] (c : V → Bool)
    (E F : Finset (Finset (V × Bool))) : Prop :=
  ∃ f : V × Bool → V × Bool,
    (∀ x, part c x → ¬ part c (f x)) ∧
    (∀ y, ¬ part c y → ∃! x, part c x ∧ f x = y) ∧
    F = E.image (fun e => e.image f)

def helper_12 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (c : V → Bool),
    IsProper R c → ConnRel R → 2 ≤ Fintype.card V →
    gammaT (prism R) = 2 * tauH (hXEdges R c)

def helper_13 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (c : V → Bool),
    IsProper R c → ConnRel R → 2 ≤ Fintype.card V →
    gamma R ≤ tauH (hXEdges R c)

def helper_14 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (c : V → Bool),
    IsProper R c → ConnRel R → 2 ≤ Fintype.card V →
    hyperIso c (hXEdges R c) (hYEdges R c)

def IsPaired {V : Type u} [DecidableEq V] (R : V → V → Prop)
    (S : Finset V) : Prop :=
  IsTDom R S ∧ ∃ m : V → V,
    (∀ v ∈ S, m v ∈ S) ∧ (∀ v ∈ S, R v (m v)) ∧
    (∀ v ∈ S, m (m v) = v) ∧ (∀ v ∈ S, m v ≠ v)

noncomputable def gammaPR {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, IsPaired R S ∧ S.card = n}

def IsRestrained {V : Type u} (R : V → V → Prop) (S : Finset V) : Prop :=
  IsTDom R S ∧ ∀ v : V, v ∉ S → ∃ u : V, u ∉ S ∧ R u v

noncomputable def gammaTR {V : Type u} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, IsRestrained R S ∧ S.card = n}

def helper_11 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    gammaT (@cubeAdj n) = gammaPR (@cubeAdj n) ∧
    gammaPR (@cubeAdj n) = gammaTR (@cubeAdj n)

end Audit.A4337s17
