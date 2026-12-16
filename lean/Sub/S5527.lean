import Audit.A4336
import Audit.A4336s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5527

open Audit.A4336 Audit.A4336s12 Matrix Finset
open scoped Classical

variable {V W : Type}

def trimE (E : V → V → Prop) : V → V → Prop := fun u v => u ≠ v ∧ E u v

theorem cleanE (E : V → V → Prop) : ∀ x, ¬trimE E x x :=
  fun _ h => h.1 rfl

theorem matTrim [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    hermAdj E = herm (trimE E) := by
  ext u v
  by_cases e : u = v
  · subst v
    simp [hermAdj,herm,trimE]
  · by_cases h : E u v <;> by_cases k : E v u <;>
      simp [hermAdj,herm,trimE,e,Ne.symm e,h,k]

theorem matClean [Fintype V] [DecidableEq V] {E : V → V → Prop} (h : ∀ x, ¬ E x x) :
    hermAdj E = herm E := by
  rw [matTrim]
  congr 1
  funext u v
  exact propext ⟨And.right,fun k => ⟨fun e => h u (e ▸ k), k⟩⟩

theorem matchCount [Fintype V] [DecidableEq V] {E F : V → V → Prop}
    (e : hermAdj E = herm F) :
    nonnegCount E = (univ.filter fun i => 0 ≤ hs F i).card ∧
    nonposCount E = (univ.filter fun i => hs F i ≤ 0).card := by
  have a : (hermAdj E).charpoly.roots =
      Multiset.map (fun i => (hs F i : ℂ)) univ.val := by
    have h := hermAdj_hermitian E
    rw [e] at h ⊢
    exact h.roots_charpoly_eq_eigenvalues₀
  unfold nonnegCount nonposCount
  rw [a,Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map]
  exact ⟨rfl,rfl⟩

theorem solution : Audit.A4336.claim_12 ↔ Audit.A4336s12.claim_1 := by
  constructor
  · intro a V _ E h S p
    have k := a V E S.card ⟨S,rfl,fun x hx y hy d =>
      d.2.elim (p x hx y hy) (p y hy x hx)⟩
    have b := matchCount (matClean h)
    rw [b.1,b.2] at k
    exact k
  · rintro a V _ d E _ ⟨S,rfl,p⟩
    have b := matchCount (matTrim E)
    rw [b.1,b.2]
    exact a V (trimE E) (cleanE E) S
      (fun x hx y hy e => p x hx y hy ⟨e.1,Or.inl e.2⟩)

end Sub.S5527
