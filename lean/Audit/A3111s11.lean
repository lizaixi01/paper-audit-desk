import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s11

def EdgePair (n : ℕ) (H : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ H.Adj p.1 p.2}

def skipVertex (n : ℕ) (i : Fin n) (a : Fin (n - 1)) : Fin n :=
  match n with
  | 0 => Fin.elim0 i
  | m + 1 => Fin.succAbove i a

noncomputable def edgesInside {n : ℕ} (H : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  letI : DecidableRel H.Adj := fun u v => Classical.propDecidable (H.Adj u v)
  Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∈ T)

noncomputable def IsTreeComponent {n : ℕ} (H : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Prop :=
  (∃ v : Fin n, v ∈ T) ∧
  (∀ u, u ∈ T → ∀ v, H.Adj u v → v ∈ T) ∧
  (∀ u, u ∈ T → ∀ v, v ∈ T →
    Relation.ReflTransGen
      (fun a b : Fin n => a ∈ T ∧ b ∈ T ∧ H.Adj a b) u v) ∧
  (edgesInside H T).card = T.card - 1

def HasEdgeNotOnTree {n : ℕ} (H : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Prop :=
  ∃ u v : Fin n, H.Adj u v ∧ ¬ (u ∈ T ∧ v ∈ T)

noncomputable def incMatrix {n : ℕ} (H : SimpleGraph (Fin n))
    (e : Fin (n - 1) ≃ EdgePair n H) :
    Matrix (Fin n) (Fin (n - 1)) ℤ :=
  fun v j =>
    let p : Fin n × Fin n := (e j).val
    if v = p.1 ∨ v = p.2 then (1 : ℤ) else 0

noncomputable def deleteRow {n : ℕ}
    (N : Matrix (Fin n) (Fin (n - 1)) ℤ) (i : Fin n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  fun a b => N (skipVertex n i a) b

noncomputable def detAfterDelete {n : ℕ} (H : SimpleGraph (Fin n))
    (e : Fin (n - 1) ≃ EdgePair n H) (i : Fin n) : ℤ :=
  Matrix.det (deleteRow (incMatrix H e) i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n))
    (e : Fin (n - 1) ≃ EdgePair n H),
    ∀ (T : Finset (Fin n)),
      IsTreeComponent H T →
      HasEdgeNotOnTree H T →
      ∀ (i : Fin n), i ∉ T → detAfterDelete H e i = 0

end Audit.A3111s11
