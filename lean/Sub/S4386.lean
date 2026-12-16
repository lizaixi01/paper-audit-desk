import Audit.A4292
import Audit.A4292s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4386

open Audit.A4292.Friedman0405020LateReadback Audit.A4292.Friedman0405020TangleReadback
open Audit.A4292s15 Finset Matrix
open scoped Classical

theorem paired_adjacency {n d : ℕ} (g : Draw n d) :
    adjacency (permutationGraph g) = mat g := by
  ext u v
  let H := permutationGraph g
  have goal : adjacency H u v = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = v).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  change adjacency H u v = occurrence g u v + occurrence g v u
  rw [goal,← sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [H,Fintype.sum_bool,PairedGraph.target,permutationGraph,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,add_comm]
  have inner (u v : Fin n) (j : Fin (d/2)) :
      (∑ x : Fin n, if x = u ∧ g j x = v then (1 : ℝ) else 0) =
        if g j u = v then 1 else 0 := by simp [ite_and]
  congr 1
  · exact sum_congr rfl (fun j _ => inner u v j)
  · refine sum_congr rfl (fun j _ => ?_)
    simp_rw [and_comm]
    exact inner v u j

theorem same_eig {n d : ℕ} (g : Draw n d) (j : Fin n) :
    sortedSpectrum (permutationGraph g) j = eig g j := by
  unfold sortedSpectrum eig
  have match_e {A B : Matrix (Fin n) (Fin n) ℝ} (e : A = B)
      (a : A.IsHermitian) (b : B.IsHermitian) : a.eigenvalues₀ = b.eigenvalues₀ := by
    subst B
    rfl
  rw [match_e (paired_adjacency g) (adjacencyHermitian _) (symmetricDraw g)]

theorem uniform_perm (d n : ℕ) (R : SpectralEvent) :
    modelEvent .permutations d n R =
      proportion (univ : Finset (Draw (n+2) d)) (fun g => R.admits n (eig g)) := by
  have eq : ∀ g : Draw (n+2) d, sortedSpectrum (permutationGraph g) = eig g :=
    fun g => funext (same_eig g)
  simp only [modelEvent,permutationEvent,uniformOf,proportion,Bool.false_eq_true,
    false_implies,Finset.filter_true,eq]

def on_samples (d m : ℕ) (pred : ℝ → Prop) :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hn : 2 ≤ n,
    proportion (univ : Finset (Draw n d)) (fun g => pred (eig g ⟨1,hn⟩)) ≥
      (n:ℝ)^(1-(m:ℤ)) - (1/2)*(n:ℝ)^(2-2*(m:ℤ))

theorem same_second (d m : ℕ) (P : ℝ → Prop) :
    lowerFixedPointProbability d m ⟨fun _ v => P (v 1)⟩ ↔ on_samples d m P := by
  have e (n : ℕ) : (1 : Fin (n+2)) = ⟨1,by omega⟩ := by ext; simp
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro n hN hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have g := h k hN
    rw [uniform_perm] at g
    push_cast
    simpa only [e k] using g
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro n hN
    rw [uniform_perm]
    have g := h (n+2) hN (by omega)
    push_cast at g
    simpa only [e n] using g

theorem solution : Audit.A4292.claim_15 ↔ Audit.A4292s15.claim_1 := by
  constructor
  · intro h d m he hd hm hl cond
    have eq : 2 * (d/2) = d := by have := Nat.even_iff.mp he; omega
    have g := h (d/2) m (by omega) hm hl
    rw [eq] at g
    exact (same_second d m (fun r => rootEdge d < r)).mp (g cond)
  · intro h s m hs hm hl cond
    exact (same_second _ m (fun r => rootEdge (2*s) < r)).mpr
      (h _ m (even_two_mul s) (by omega) hm (by omega) cond)

end Sub.S4386
