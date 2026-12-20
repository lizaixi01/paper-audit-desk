import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s20

open scoped BigOperators Classical
abbrev Edge (n : ℕ) := Fin n×Fin n
noncomputable def edges {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1<e.2 ∧ 0<w e.1 e.2)
def connected {n : ℕ} (T : Finset (Edge n)) : Prop :=
  ∀ u v : Fin n,Relation.ReflTransGen (fun x y => (x,y)∈T ∨ (y,x)∈T) u v
def isTree {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Edge n)) : Prop :=
  T ⊆ edges w ∧ T.card+1=n ∧ connected T
noncomputable def treeMass {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Edge n)) : ℝ :=
  if isTree w T then ∏ e∈T,w e.1 e.2 else 0
noncomputable def probability {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (e : Edge n) : ℝ :=
  ∑ T,if e∈T then treeMass w T/(∑ U,treeMass w U) else 0
noncomputable def laplacian {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i=j then ∑ v,w i v else -w i j
def inverseMP {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A*P*A=A ∧ P*A*P=P ∧ (A*P).transpose=A*P ∧ (P*A).transpose=P*A
noncomputable def resistance {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) : ℝ :=
  ∑ i,∑ j,((if i=u then 1 else 0)-(if i=v then 1 else 0))*P i j*((if j=u then 1 else 0)-(if j=v then 1 else 0))
def claim_1 : Prop :=
  ∀ (n : ℕ) (w P : Matrix (Fin n) (Fin n) ℝ),
    (∀ u v,w u v=w v u) → (∀ u,w u u=0) → (∀ u v,0≤w u v) →
    (0<n ∧ ∀ u v,Relation.ReflTransGen (fun a b => 0<w a b) u v) →
    inverseMP (laplacian w) P →
      ∀ e∈edges w,resistance P e.1 e.2=probability w e

end Audit.A3808s20
