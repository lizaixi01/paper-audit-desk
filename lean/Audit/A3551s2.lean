import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s2

open scoped BigOperators Classical
abbrev HG (n : ℕ) := Finset (Finset (Fin n))
def uniform {n : ℕ} (r : ℕ) (G : HG n) : Prop := ∀ E∈G,E.card=r
noncomputable def density {n : ℕ} (r : ℕ) (G : HG n) : ℝ := (G.card:ℝ)/(n.choose r:ℝ)
def common {n : ℕ} (G : HG n) (A : HG n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ S∈A,v∉S ∧ insert v S∈G)
def typical {n : ℕ} (G : HG n) (r h : ℕ) (c : ℝ) : Prop :=
  ∀ A : HG n,(∀ S∈A,S.card=r-1) → A.card≤h →
    let d := density r G
    (1-(A.card:ℝ)*c)*d^A.card*(n:ℝ)≤((common G A).card:ℝ) ∧
    ((common G A).card:ℝ)≤(1+(A.card:ℝ)*c)*d^A.card*(n:ℝ)
def extension {m n : ℕ} (r : ℕ) (H : HG m) (F : Finset (Fin m)) (φ : F → Fin n) : Prop :=
  uniform r H ∧ (∀ v : Fin m,∃ E∈H,v∈E) ∧ Function.Injective φ
def newEdges {m : ℕ} (H : HG m) (F : Finset (Fin m)) : HG m :=
  H \ H.filter (fun E => E⊆F)
noncomputable def embeddings {m n : ℕ} (G : HG n) (H : HG m) (F : Finset (Fin m))
    (φ : F → Fin n) : Finset (Fin m → Fin n) :=
  Finset.univ.filter (fun ψ : Fin m → Fin n =>
    Function.Injective ψ ∧ (∀ i : F,ψ i.val=φ i) ∧
    (∀ E∈newEdges H F,E.image ψ∈G))
def claim_1 : Prop :=
  ∀ (r n h m : ℕ) (c : ℝ) (G : HG n) (H : HG m) (F : Finset (Fin m)) (φ : F → Fin n),
    1 ≤ r → r≤n → 1 ≤ h → 0 ≤ c →
    uniform r G → typical G r h c → c<((h:ℝ)^2)⁻¹ →
    extension r H F φ → H.card≤h →
    let e := (newEdges H F).card
    let v := (Finset.univ \ F).card
    let d := density r G
    let x := ((embeddings G H F φ).card:ℝ)
    (1-((e:ℝ)+1)*c)*d^e*(n:ℝ)^v≤x ∧ x≤(1+((e:ℝ)+1)*c)*d^e*(n:ℝ)^v

end Audit.A3551s2
