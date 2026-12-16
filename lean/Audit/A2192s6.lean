import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s6

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V)
    (k : ℕ) (hk : 2 ≤ k)
    (hTree : G.IsTree)
    (hLevelBound : ∀ v : V, G.dist v root < k)
    (hLevelMax : ∃ v : V, G.dist v root = k - 1)
    (hSameDeg : ∀ u v : V, G.dist u root = G.dist v root → G.degree u = G.degree v)
    (n d : ℕ → ℕ)
    (hn : ∀ s, 1 ≤ s → s ≤ k → n s = (Finset.univ.filter (fun v : V => G.dist v root = k - s)).card)
    (hd : ∀ s, 1 ≤ s → s ≤ k → ∀ v : V, G.dist v root = k - s → G.degree v = d s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1),
    let Aα : Matrix V V ℝ := α • Matrix.diagonal (fun v => (G.degree v : ℝ)) + (1 - α) • G.adjMatrix ℝ
    let T : ∀ j : ℕ, Matrix (Fin j) (Fin j) ℝ := fun j =>
      Matrix.of (fun a b =>
        if (a : ℕ) = (b : ℕ) then α * (d ((a : ℕ) + 1) : ℝ)
        else if (a : ℕ) + 1 = (b : ℕ) then
          if (a : ℕ) + 2 = k then (1 - α) * Real.sqrt (d k : ℝ)
          else (1 - α) * Real.sqrt ((d ((a : ℕ) + 2) : ℝ) - 1)
        else if (b : ℕ) + 1 = (a : ℕ) then
          if (b : ℕ) + 2 = k then (1 - α) * Real.sqrt (d k : ℝ)
          else (1 - α) * Real.sqrt ((d ((b : ℕ) + 2) : ℝ) - 1)
        else 0)
    ∃ (hAα : Aα.IsHermitian)
      (hT : ∀ j, 1 ≤ j → j ≤ k → (T j).IsHermitian),
      let specA : Multiset ℝ := Finset.univ.val.map hAα.eigenvalues
      let specT : ∀ j (hj1 : 1 ≤ j) (hjk : j ≤ k), Multiset ℝ :=
        fun j hj1 hjk => Finset.univ.val.map (hT j hj1 hjk).eigenvalues
      (specA = (Finset.Icc 1 k).attach.sum (fun j =>
        (if j.1 = k then 1 else n j.1 - n (j.1 + 1)) •
          specT j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) (μ : ℝ),
        μ ∈ specT j hj1 hjk →
        specA.count μ = (Finset.Icc 1 k).attach.sum (fun i =>
          if μ ∈ specT i.1 (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 then
            if i.1 = k then 1 else n i.1 - n (i.1 + 1)
          else 0)) ∧
      (∃ μ : ℝ,
        μ ∈ specT k (by omega) le_rfl ∧
        (∀ ν ∈ specT k (by omega) le_rfl, ν ≤ μ) ∧
        μ ∈ specA ∧
        (∀ ν ∈ specA, ν ≤ μ))

end Audit.A2192s6
