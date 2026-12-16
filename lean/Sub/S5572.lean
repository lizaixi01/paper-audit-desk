import Audit.A4292
import Audit.A4292s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5572

open Audit.A4292.Friedman0405020SpectrumReadback
open Audit.A4292s5 Finset Filter
open scoped Classical

theorem adj_eq {n d : ℕ} (p : Draw (n+2) d) :
    regularAdj (m := d/2) (n := n) p = mat (d := d) p := by
  ext i j
  simp only [regularAdj,Matrix.sum_apply,Matrix.add_apply,mat,Matrix.of_apply,
    occurrence,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← permTranspose22]
  rfl

theorem index_change {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    {N : ℕ} (e : n = N) (f : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = N) (i : Fin n) :
    orderedEig h i = (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues f (Fin.cast e i) := by
  subst N
  rfl

theorem eig_eq {n d : ℕ} (p : Draw (n+2) d) (i : Fin (n+2)) :
    orderedEig (regularAdj_hermitian (n := n) (m := d/2) p) i = eig (d := d) p i := by
  unfold eig Matrix.IsHermitian.eigenvalues₀
  rw [← index_change (symmetricDraw (d := d) p)]
  exact congrFun (sameOrderedEig22 (adj_eq (n := n) (d := d) p) _ _) i


noncomputable def gapMass (d n : ℕ) (hn : 2 ≤ n) (η : ℝ) : ℝ :=
  proportion (n := n) (d := d) univ (fun g => max (eig (d := d) g ⟨1,hn⟩)
    (-eig (d := d) g ⟨n-1,by omega⟩) ≤ (d:ℝ)-η)

noncomputable def equalMass (d n : ℕ) (hn : 2 ≤ n) : ℝ :=
  proportion (n := n) (d := d) univ (fun g => eig (d := d) g ⟨1,hn⟩ = (d:ℝ))

theorem probs (m d n : ℕ) (e : d = 2*m) (η : ℝ) :
    permutationProbability (spectralGapEvent22 (m := m) (n := n) η) =
      gapMass d (n+2) (by omega) η ∧
    permutationProbability (equalityEvent22 (m := m) (n := n)) =
      equalMass d (n+2) (by omega) := by
  have key : m = d/2 := by omega
  subst m
  have u : (1 : Fin (n+2)) = ⟨1,by omega⟩ := Fin.ext (Fin.val_one _)
  have v : Fin.last (n+1) = (⟨n+2-1,by omega⟩ : Fin (n+2)) := Fin.ext (by simp)
  unfold gapMass equalMass spectralGapEvent22 equalityEvent22 permutationProbability proportion
  simp only [card_univ,eig_eq (d := d) (n := n),← e,u,v]
  exact ⟨trivial,trivial⟩


theorem solution : Audit.A4292.claim_5 ↔ Audit.A4292s5.claim_1 := by
  change Audit.A4292.claim_5 ↔ ∀ d : ℕ, 4 ≤ d → Even d → ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      |gapMass d n hn η - (1 - 1 / (n:ℝ)^(d-1))| ≤ C/(n:ℝ)^(2*d-2) ∧
      |equalMass d n hn - 1/(n:ℝ)^(d-1)| ≤ C/(n:ℝ)^(2*d-2)
  constructor
  · intro h d hd he
    obtain ⟨m,em⟩ := he
    have e : d = 2*m := by omega
    obtain ⟨η,hη,⟨A,hA,x,f⟩,B,_,y,g⟩ := h m (by omega)
    refine ⟨η,max A B,hη,hA.trans (le_max_left _ _),eventually_atTop.2 ⟨max x y+2,?_⟩⟩
    intro N hN hn
    obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
    have p := f n (by omega)
    have q := g n (by omega)
    have z := probs m d n e η
    rw [z.1, ← e,show 4*m-2 = 2*d-2 by omega] at p
    rw [z.2, ← e,show 4*m-2 = 2*d-2 by omega] at q
    rw [show ((n+2:ℕ):ℝ) = n+2 by norm_num]
    exact ⟨p.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      q.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · intro h m hm
    obtain ⟨η,C,hη,hC,a⟩ := h (2*m) (by omega) (even_two_mul _)
    obtain ⟨N,u⟩ := eventually_atTop.1 a
    refine ⟨η,hη,⟨C,hC,N,?_⟩,C,hC,N,?_⟩
    · intro n k
      have p := (u (n+2) (by omega) (by omega)).1
      rw [← (probs m (2*m) n rfl η).1,show ((n+2:ℕ):ℝ) = n+2 by norm_num,
        show 2*(2*m)-2 = 4*m-2 by omega] at p
      exact p
    · intro n k
      have p := (u (n+2) (by omega) (by omega)).2
      rw [← (probs m (2*m) n rfl η).2,show ((n+2:ℕ):ℝ) = n+2 by norm_num,
        show 2*(2*m)-2 = 4*m-2 by omega] at p
      exact p

end Sub.S5572
