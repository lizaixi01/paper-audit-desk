import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7259

open scoped BigOperators

variable {σ : Type*} [DecidableEq σ]

abbrev Mon := σ →₀ ℕ

noncomputable def monDeg (m : Mon (σ := σ)) : ℕ := m.sum (fun _ e => e)

noncomputable def monLcm (S : Finset (Mon (σ := σ))) : Mon (σ := σ) := S.sup id

def gensSubsets (gens : Finset (Mon (σ := σ))) (i : ℕ) : Finset (Finset (Mon (σ := σ))) :=
  gens.powerset.filter (fun S => S.card = i + 1)

noncomputable def chainIdx (gens : Finset (Mon (σ := σ))) (i : ℕ) (α : Mon (σ := σ)) :
    Finset (Finset (Mon (σ := σ))) :=
  (gensSubsets gens i).filter (fun S => monLcm S = α)

noncomputable def sign (S : Finset (Mon (σ := σ))) (t : Mon (σ := σ)) : ℚ :=
  (-1) ^ (S.toList.idxOf t)

lemma erase_mem_chainIdx {gens : Finset (Mon (σ := σ))} {i : ℕ} {α : Mon (σ := σ)}
    {S : Finset (Mon (σ := σ))} (hS : S ∈ chainIdx gens (i + 1) α)
    {t : Mon (σ := σ)} (ht : t ∈ S) (h : monLcm (S.erase t) = α) :
    S.erase t ∈ chainIdx gens i α := by
  simp only [chainIdx, gensSubsets, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  obtain ⟨⟨hsub, hcard⟩, _⟩ := hS
  refine ⟨⟨(Finset.erase_subset t S).trans hsub, ?_⟩, h⟩
  rw [Finset.card_erase_of_mem ht, hcard]
  omega

noncomputable def taylorD (gens : Finset (Mon (σ := σ))) (i : ℕ) (α : Mon (σ := σ)) :
    ((↥(chainIdx gens (i+1) α)) →₀ ℚ) →ₗ[ℚ] ((↥(chainIdx gens i α)) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun S : ↥(chainIdx gens (i+1) α) =>
    S.1.attach.sum (fun t =>
      if h : monLcm (S.1.erase t.1) = α then
        (Finsupp.single ⟨S.1.erase t.1, erase_mem_chainIdx S.2 t.2 h⟩ (sign S.1 t.1) :
          (↥(chainIdx gens i α)) →₀ ℚ)
      else 0))

noncomputable def taylorBetti (gens : Finset (Mon (σ := σ))) (i : ℕ) (α : Mon (σ := σ)) : ℤ :=
  (Module.finrank ℚ (LinearMap.ker (taylorD gens i α)) : ℤ)
    - (Module.finrank ℚ (LinearMap.range (taylorD gens (i+1) α)) : ℤ)

noncomputable def lcmImage (gens : Finset (Mon (σ := σ))) : Finset (Mon (σ := σ)) :=
  gens.powerset.image monLcm

noncomputable def taylorReg (gens : Finset (Mon (σ := σ))) : ℕ :=
  (Finset.range (gens.card + 1)).sup (fun i =>
    (lcmImage gens).sup (fun α =>
      if taylorBetti gens i α ≠ 0 then monDeg α - i else 0))

noncomputable def reg (gens : Finset (Mon (σ := σ))) : ℕ :=
  if gens = ∅ then 0
  else if (0 : Mon (σ := σ)) ∈ gens then 0
  else taylorReg gens + 1
noncomputable def edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)

noncomputable def edgeGens {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Mon (σ := Fin n)) := by
  classical
  exact (edgePairs G).image (fun p : Fin n × Fin n =>
    (Finsupp.single p.1 1 + Finsupp.single p.2 1 : Fin n →₀ ℕ))

noncomputable def powGens {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : Finset (Mon (σ := Fin n)) := by
  classical
  exact Finset.univ.image (fun f : Fin s → ↥(edgePairs G) =>
    (∑ i : Fin s, (Finsupp.single (f i).1.1 1 + Finsupp.single (f i).1.2 1 : Fin n →₀ ℕ)))

def IsInducedMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e ∈ edgePairs G) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    ¬ G.Adj e.1 f.1 ∧ ¬ G.Adj e.1 f.2 ∧ ¬ G.Adj e.2 f.1 ∧ ¬ G.Adj e.2 f.2)

noncomputable def inducedMatchingNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((edgePairs G).powerset.filter (IsInducedMatching G)).sup Finset.card

noncomputable def gradedBetti (gens : Finset (Mon (σ := σ))) (i j : ℕ) : ℤ :=
  (lcmImage gens).sum (fun α => if monDeg α = j then taylorBetti gens i α else 0)

noncomputable def gensOfDeg (gens : Finset (Mon (σ := σ))) (j : ℕ) : ℕ :=
  (gens.filter (fun m => monDeg m = j)).card

noncomputable def idealBetti (gens : Finset (Mon (σ := σ))) (i j : ℕ) : ℤ :=
  if i = 0 then (gensOfDeg gens j : ℤ) else gradedBetti gens i j

def IsInducedSubgraph {n : ℕ} (H G : SimpleGraph (Fin n)) : Prop :=
  ∃ W : Finset (Fin n), ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W

def IsCyclicOrdering {n : ℕ} (G : SimpleGraph (Fin n)) (c : ZMod n → Fin n) : Prop :=
  Function.Bijective c ∧ ∀ i : ZMod n, G.Adj (c i) (c (i + 1))

def HasChordOfLengthThree {n : ℕ} (G : SimpleGraph (Fin n)) (c : ZMod n → Fin n) : Prop :=
  ∃ t : ZMod n, G.Adj (c (t - 1)) (c (t + 2))

def forestReg (n s : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  reg (powGens G s) = 2 * s + inducedMatchingNumber G - 1

def cycleReg (n s : ℕ) : Prop :=
  reg (powGens (SimpleGraph.cycleGraph n) s) = 2 * s + n / 3 - 1

def cycleRegOne (n : ℕ) : Prop :=
  reg (powGens (SimpleGraph.cycleGraph n) 1) =
    (if n % 3 = 2 then n / 3 + 2 else n / 3 + 1)

def cycleTheorem (n : ℕ) : Prop :=
  cycleRegOne n ∧ ∀ s : ℕ, 2 ≤ s → cycleReg n s

def claim_1 : Prop :=
  ∀ (n s : ℕ) (G : SimpleGraph (Fin n)), G.IsAcyclic → 1 ≤ s → forestReg n s G

def claim_2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → cycleTheorem n

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ (a b : Fin n) (p : G.Walk a b), p.IsHamiltonian) →
    reg (powGens G 1) ≤ (n + 1) / 3 + 1

def claim_4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ (a : Fin n) (p : G.Walk a a), p.IsHamiltonianCycle) →
    reg (powGens G 1) ≤ n / 3 + 1

def claim_5 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ (a b : Fin n) (p : G.Walk a b), p.IsHamiltonian) →
    reg (powGens G 1) ≤ (n + 1) / 3 + 1

def claim_6 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (c : ZMod n → Fin n),
    3 ≤ n → IsCyclicOrdering G c → HasChordOfLengthThree G c →
    reg (powGens G 1) ≤ n / 3 + 1

def claim_7 : Prop :=
  ∀ (n s i j : ℕ) (H G : SimpleGraph (Fin n)),
    IsInducedSubgraph H G → 1 ≤ s → idealBetti (powGens H s) i j ≤ idealBetti (powGens G s) i j

def claim_8 : Prop :=
  ∀ (n s : ℕ) (H G : SimpleGraph (Fin n)),
    IsInducedSubgraph H G → 1 ≤ s → reg (powGens H s) ≤ reg (powGens G s)

def claim_9 : Prop :=
  ∀ (n s : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ s →
    2 * s + inducedMatchingNumber G - 1 ≤ reg (powGens G s)

def claim_10 : Prop :=
  ∀ (n s : ℕ) (K G H : SimpleGraph (Fin n)),
    K.IsAcyclic → IsInducedSubgraph G K → IsInducedSubgraph H K →
    (∀ u v, K.Adj u v ↔ H.Adj u v ∨ G.Adj u v) →
    (∀ u v, ¬ (H.Adj u v ∧ G.Adj u v)) → 1 ≤ s →
    reg (edgeGens H ∪ powGens G s) ≤ 2 * s + inducedMatchingNumber K - 1

def claim_11 : Prop :=
  ∀ (n s : ℕ) (G : SimpleGraph (Fin n)), G.IsAcyclic → 1 ≤ s → forestReg n s G

def claim_12 : Prop :=
  ∀ n : ℕ, 3 ≤ n → cycleTheorem n
noncomputable def vertex {n : ℕ} (i : Fin n) : Fin n →₀ ℕ := Finsupp.single i 1

noncomputable def inPow {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (m : Fin n →₀ ℕ) : Prop :=
  ∃ f : Fin s → ↥(edgePairs G),
    (∑ i : Fin s, (Finsupp.single (f i).1.1 1 + Finsupp.single (f i).1.2 1 : Fin n →₀ ℕ)) = m

noncomputable def prefixSum (n l : ℕ) (hn : n = 2 * l + 1) : Fin n →₀ ℕ :=
  ∑ i : Fin l, (vertex ⟨2 * i.1, by omega⟩ + vertex ⟨2 * i.1 + 1, by omega⟩)

def IsMinGen {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (M : Fin n →₀ ℕ) : Prop :=
  inPow G s M ∧ ∀ N, inPow G s N → N ≤ M → M ≤ N

noncomputable def colonConclusion (n s : ℕ) (M : Fin n →₀ ℕ) : Prop :=
  ∃ (l : ℕ), 1 ≤ l ∧ l ≤ s ∧ ∃ (hn : n = 2 * l + 1),
    ∃ N : Fin n →₀ ℕ,
      inPow (SimpleGraph.cycleGraph n) (s - l) N ∧ M = prefixSum n l hn + N

def claim_13 : Prop :=
  ∀ (n s : ℕ) (h : 3 ≤ n) (M : Fin n →₀ ℕ),
    IsMinGen (SimpleGraph.cycleGraph n) s M →
    (inPow (SimpleGraph.cycleGraph n) (s + 1) (vertex (n := n) ⟨n - 1, by omega⟩ + vertex (n := n) ⟨n - 1, by omega⟩ + M) ↔
      colonConclusion n s M) ∧
    (colonConclusion n s M →
      ∀ j : Fin n,
        inPow (SimpleGraph.cycleGraph n) (s + 1) (vertex (n := n) ⟨n - 1, by omega⟩ + vertex j + M))

end Audit.A7259
