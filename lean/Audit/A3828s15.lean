import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s15

open scoped BigOperators Classical
abbrev Word (d n : ℕ) := Fin n → Fin d
def distribution {d : ℕ} (p : Fin d → ℝ) : Prop := (∀ x,0≤p x) ∧ ∑ x,p x=1
noncomputable def entropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  (∑ x,Real.negMulLog (p x))/Real.log 2
noncomputable def mutualInfo {d e : ℕ} (p : Fin d → ℝ) (W : Fin d → Fin e → ℝ) : ℝ :=
  entropy (fun y => ∑ x,p x*W x y) - ∑ x,p x*entropy (W x)
noncomputable def capacity {d e : ℕ} (W : Fin d → Fin e → ℝ) : ℝ :=
  sSup {c | ∃ p,distribution p ∧ c=mutualInfo p W}
def typeCounts {d n : ℕ} (x : Word d n) (a : Fin d) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => x i=a)).card,by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => x i=a) Finset.univ)
    simpa using Nat.lt_succ_of_le h⟩
def typeClass {d n : ℕ} (x : Word d n) : Finset (Word d n) :=
  Finset.univ.filter (fun z => typeCounts z=typeCounts x)
noncomputable def uniformType {d n : ℕ} (x z : Word d n) : ℝ :=
  if z∈typeClass x then ((typeClass x).card:ℝ)⁻¹ else 0
noncomputable def index (d n : ℕ) : Word d n ≃ Fin (d^n) :=
  (Fintype.equivFin (Word d n)).trans (finCongr (by simp [Word]))
noncomputable def block {d e : ℕ} (n : ℕ) (W : Fin d → Fin e → ℝ) :
    Fin (d^n) → Fin (e^n) → ℝ :=
  fun x y => ∏ i, W ((index d n).symm x i) ((index e n).symm y i)
noncomputable def rate {d e n : ℕ} (W : Fin d → Fin e → ℝ) (x : Word d n) : ℝ :=
  mutualInfo (fun z => uniformType x ((index d n).symm z)) (block n W)/n
def claim_1 : Prop :=
  ∀ d e : ℕ,0<d → 0<e → ∀ W : Fin d → Fin e → ℝ,
    (∀ x y,0≤W x y) → (∀ x,∑ y,W x y=1) →
      ∀ n : ℕ,0<n → ∀ x : Word d n,rate W x<capacity W

end Audit.A3828s15
