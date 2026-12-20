import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s12

open scoped BigOperators Classical
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def association {n d : ℕ} (A : Fin (d + 1) → Mat n) : Prop :=
  (∀ i x y,A i x y=0 ∨ A i x y=1) ∧ A 0=1 ∧
  (∀ i,(A i).transpose=A i) ∧ (∑ i,A i)=Matrix.of (fun _ _ => (1:ℂ)) ∧
  (∀ i j,∃ p : Fin (d + 1) → ℤ,A i*A j=∑ k,(p k:ℂ) • A k)
def eig {n d : ℕ} (A E : Fin (d + 1) → Mat n)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  association A ∧ (∀ j,E j*E j=E j) ∧
  (∀ i j,i ≠ j → E i*E j=0) ∧ (∑ j : Fin (d + 1),E j=1) ∧ (∀ j,E j ≠ 0) ∧
  (∀ i,A i=∑ j,(P j i:ℂ) • E j) ∧
  (∀ j,E j=((n:ℂ)⁻¹) • ∑ i : Fin (d + 1),(Q i j:ℂ) • A i)
def metric {n d : ℕ} (A : Fin (d + 1) → Mat n) : Prop :=
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    (∀ i j,A i*A j=∑ k : Fin (d + 1),(p i j k:ℂ) • A k) ∧
    (∀ i j k : Fin (d + 1),p i j k ≠ 0 → k.val ≤ i.val + j.val) ∧
    (∀ i j : Fin (d + 1),∀ h : i.val + j.val ≤ d,p i j ⟨i.val + j.val,Nat.lt_succ_of_le h⟩ ≠ 0)
def polyRow {n d : ℕ} (hd : 1  ≤  d) (A : Fin (d + 1) → Mat n) : Prop :=
  ∃ E : Fin (d + 1) → Mat n,∃ (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    eig A E P Q ∧ ∀ k : Fin (d + 1),∃ f : Polynomial ℝ,f.natDegree=k.val ∧
      ∀ j : Fin (d + 1),P k j=f.eval (P j ⟨1,Nat.lt_succ_of_le hd⟩)
def diameter {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ u v,G.dist u v ≤ d) ∧ (∃ u v,G.dist u v=d)
noncomputable def distanceRegular {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (b c : ℕ → ℕ) : Prop :=
  G.Connected ∧ diameter G d ∧
  (∀ i ≤ d,∀ u v : V,G.dist u v=i →
    (Finset.univ.filter (fun w : V => G.Adj v w ∧ G.dist u w=i + 1)).card=b i) ∧
  (∀ i,1  ≤  i → i ≤ d → ∀ u v : V,G.dist u v=i →
    (Finset.univ.filter (fun w : V => G.Adj v w ∧ G.dist u w=i-1)).card=c i)
noncomputable def distanceMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : Mat n :=
  Matrix.of (fun u v => if G.dist u v=i then (1:ℂ) else 0)
def claim_1 : Prop :=
  ∀ n d : ℕ,∀ hd : 1  ≤  d,∀ A : Fin (d + 1) → Mat n,
    association A → (metric A ↔ polyRow hd A) ∧
      (polyRow hd A ↔ ∃ (G : SimpleGraph (Fin n)) (b c : ℕ → ℕ),
        distanceRegular G d b c ∧ ∀ i : Fin (d + 1),distanceMatrix G i.val=A i)

end Audit.A3528s12
