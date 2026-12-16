import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4416

/-!
  Faithful formal statement draft for arXiv:0905.4100v1.
  Paper: Feldman, Mehta, Mirrokni, Muthukrishnan, Online Stochastic Matching: Beating 1 - 1/e.
  This file contains definitions and proposition-valued claims only; no proofs of nontrivial claims.
-/

/-- Three states used for an edge of the boosted flow graph in the TSM algorithm.
    blue and red are the two colors assigned to positive-flow edges, uncolored is a zero-flow edge. -/
inductive TSMColor : Type
  | uncolored : TSMColor
  | blue : TSMColor
  | red : TSMColor
deriving DecidableEq

/-- Count the blue edges of a coloring incident with an advertiser. -/
noncomputable def tsmBlueAd {A I : Type*} [Fintype I]
    (col : A → I → TSMColor) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : I => col a i = TSMColor.blue)).card

/-- Count the red edges of a coloring incident with an advertiser. -/
noncomputable def tsmRedAd {A I : Type*} [Fintype I]
    (col : A → I → TSMColor) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : I => col a i = TSMColor.red)).card

/-- Count the blue edges of a coloring incident with an impression type. -/
noncomputable def tsmBlueImp {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => col a i = TSMColor.blue)).card

/-- Count the red edges of a coloring incident with an impression type. -/
noncomputable def tsmRedImp {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => col a i = TSMColor.red)).card

/-- Total number of positive-flow edges incident with an advertiser. -/
noncomputable def tsmDegAd {A I : Type*} [Fintype I]
    (col : A → I → TSMColor) (a : A) : ℕ :=
  tsmBlueAd col a + tsmRedAd col a

/-- Total number of positive-flow edges incident with an impression type. -/
noncomputable def tsmDegImp {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : ℕ :=
  tsmBlueImp col i + tsmRedImp col i

/-- The coloring induced by the boosted-flow solution. -/
def TSMSupport {A I : Type*} (col : A → I → TSMColor) : A → I → Prop :=
  fun a i => col a i ≠ TSMColor.uncolored

/-- Allowed colored incidences at an impression type: none, one blue, or blue plus red. -/
def TSMImpPattern {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : Prop :=
  (tsmBlueImp col i = 0 ∧ tsmRedImp col i = 0) ∨
  (tsmBlueImp col i = 1 ∧ tsmRedImp col i = 0) ∨
  (tsmBlueImp col i = 1 ∧ tsmRedImp col i = 1)

/-- Allowed colored incidences at an advertiser: none, blue only, red only,
    blue plus red, or two blue edges. -/
def TSMAdPattern {A I : Type*} [Fintype I]
    (col : A → I → TSMColor) (a : A) : Prop :=
  (tsmBlueAd col a = 0 ∧ tsmRedAd col a = 0) ∨
  (tsmBlueAd col a = 1 ∧ tsmRedAd col a = 0) ∨
  (tsmBlueAd col a = 0 ∧ tsmRedAd col a = 1) ∨
  (tsmBlueAd col a = 1 ∧ tsmRedAd col a = 1) ∨
  (tsmBlueAd col a = 2 ∧ tsmRedAd col a = 0)

/-- An advertiser incident with two blue positive-flow edges. -/
def TSMBlueBlue {A I : Type*} [Fintype I]
    (col : A → I → TSMColor) (a : A) : Prop :=
  tsmBlueAd col a = 2 ∧ tsmRedAd col a = 0

/-- F-adjacency in the bipartite support of a coloring. -/
def TSMFAdj {A I : Type*} (col : A → I → TSMColor) :
    (A ⊕ I) → (A ⊕ I) → Prop
  | Sum.inl a, Sum.inr i => col a i ≠ TSMColor.uncolored
  | Sum.inr i, Sum.inl a => col a i ≠ TSMColor.uncolored
  | _, _ => False

/-- Connectedness in the support graph of positive-flow edges. -/
def TSMFConn {A I : Type*} (col : A → I → TSMColor) (x y : A ⊕ I) : Prop :=
  Relation.ReflTransGen (TSMFAdj col) x y

/-- A coloring is a TSM coloring when it has the allowed local incidences and:
    a blue-blue advertiser is adjacent to an impression endpoint of the support graph;
    no blue-blue advertiser lies in a support component containing an advertiser endpoint. -/
def IsTSMColoring {A I : Type*} [Fintype A] [Fintype I]
    (col : A → I → TSMColor) : Prop :=
  (∀ i : I, TSMImpPattern col i) ∧
  (∀ a : A, TSMAdPattern col a) ∧
  (∀ a : A, TSMBlueBlue col a →
    ∃ i : I, col a i ≠ TSMColor.uncolored ∧ tsmDegImp col i = 1) ∧
  (∀ a : A, TSMBlueBlue col a →
    ∀ a' : A, TSMFConn col (Sum.inl a) (Sum.inl a') → tsmDegAd col a' ≠ 1)

/-- Feasibility of a 0-1 integral flow on the bipartite edges. -/
noncomputable def TSMFeasible {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (F : A → I → Prop) : Prop :=
  (∀ a i, F a i → E a i) ∧
  (∀ a : A, (by classical exact (Finset.univ.filter (fun i : I => F a i)).card) ≤ 2) ∧
  (∀ i : I, (by classical exact (Finset.univ.filter (fun a : A => F a i)).card) ≤ 2)

/-- Number of unit-flow edges. -/
noncomputable def tsmFlowCard {A I : Type*} [Fintype A] [Fintype I]
    (F : A → I → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : A × I => F p.1 p.2)).card

/-- F is an integral maximum flow in the boosted network with capacities 2 on both sides. -/
noncomputable def TSMIsMaxFlow {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (F : A → I → Prop) : Prop :=
  TSMFeasible E F ∧
  ∀ F' : A → I → Prop, TSMFeasible E F' → tsmFlowCard F' ≤ tsmFlowCard F

/-- A coloring is a TSM maximum-flow coloring when it obeys the coloring rules
    and its positive-flow support is an integral maximum flow. -/
noncomputable def TSMIsMaximumColoring {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) : Prop :=
  IsTSMColoring col ∧ TSMIsMaxFlow E (TSMSupport col)

/-- Residual reachability from the source, as an inductive closure.
    The nodes are the source (none), advertisers (inl), and impressions (inr).
    The sink is not included; maximality of the flow makes it unreachable. -/
inductive TSMReach {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) : Option (A ⊕ I) → Prop
  | source : TSMReach E col none
  | toAd (a : A) : tsmDegAd col a < 2 → TSMReach E col (some (Sum.inl a))
  | toImp (a : A) (i : I) : TSMReach E col (some (Sum.inl a)) → E a i →
      col a i = TSMColor.uncolored → TSMReach E col (some (Sum.inr i))
  | fromImp (a : A) (i : I) : TSMReach E col (some (Sum.inr i)) →
      col a i ≠ TSMColor.uncolored → TSMReach E col (some (Sum.inl a))

/-- The set I_S after the surgery: reachable impressions plus every unreached impression
    incident with more than one reachable advertiser in the original graph G. -/
noncomputable def TSMImpS {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) (i : I) : Prop :=
  TSMReach E col (some (Sum.inr i)) ∨
  (¬ TSMReach E col (some (Sum.inr i)) ∧
    (by classical exact (Finset.univ.filter (fun a : A =>
      TSMReach E col (some (Sum.inl a)) ∧ E a i)).card) ≥ 2)

/-- The crossing edge set E_delta from A_S to I_T after the surgery. -/
noncomputable def TSMDel {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) (a : A) (i : I) : Prop :=
  E a i ∧ TSMReach E col (some (Sum.inl a)) ∧ ¬ TSMImpS E col i

/-- Advertisers incident with one blue and one red edge. -/
def TSMABR {A I : Type*} [Fintype I] (col : A → I → TSMColor) (a : A) : Prop :=
  tsmBlueAd col a = 1 ∧ tsmRedAd col a = 1

/-- Advertisers incident with two blue edges. -/
def TSMABB {A I : Type*} [Fintype I] (col : A → I → TSMColor) (a : A) : Prop :=
  tsmBlueAd col a = 2 ∧ tsmRedAd col a = 0

/-- Advertisers incident with only a blue edge. -/
def TSMAB {A I : Type*} [Fintype I] (col : A → I → TSMColor) (a : A) : Prop :=
  tsmBlueAd col a = 1 ∧ tsmRedAd col a = 0

/-- Advertisers incident with only a red edge. -/
def TSMAR {A I : Type*} [Fintype I] (col : A → I → TSMColor) (a : A) : Prop :=
  tsmBlueAd col a = 0 ∧ tsmRedAd col a = 1

/-- Cardinality of the advertisers of one incidence type. -/
noncomputable def tsmAdClassCard {A I : Type*} [Fintype A] [Fintype I]
    (col : A → I → TSMColor) (p : (A → I → TSMColor) → A → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => p col a)).card

/-- Cardinality of the crossing edge set E_delta. -/
noncomputable def tsmDeltaCard {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : A × I => TSMDel E col p.1 p.2)).card

/-- Lemma 1 (paper label lemma:deltabound): the crossing edges of the post-surgery
    reachability cut satisfy the component-wise bound in terms of advertiser color types. -/
def claim_4 : Prop :=
  ∀ {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor),
    TSMIsMaximumColoring E col →
      let d := tsmDeltaCard E col
      let br := tsmAdClassCard col TSMABR
      let bb := tsmAdClassCard col TSMABB
      let b := tsmAdClassCard col TSMAB
      let r := tsmAdClassCard col TSMAR
      (d : ℚ) ≤ (2 / 3 : ℚ) * br + (4 / 3 : ℚ) * bb + b + (1 / 3 : ℚ) * r

/-! ## Shared probabilistic and online-algorithm definitions -/

/-- A finitely supported real probability distribution.  A randomized online algorithm
    over a finite instance is a distribution over pure deterministic policies; this is
    without loss of generality for a finite horizon with finitely many actions. -/
structure FiniteMix (α : Type*) where
  support : Finset α
  weight : α → ℝ
  weight_nonneg : ∀ x : α, 0 ≤ weight x
  weight_zero_of_not_mem : ∀ x : α, x ∉ support → weight x = 0
  total_weight : ∑ x ∈ support, weight x = 1

/-- A pure deterministic online policy: it sees the history of arrivals seen so far and
    returns an advertiser to try, or no advertiser. -/
structure OnlinePolicy (I A : Type*) where
  choice : List I → Option A

/-- Execute a pure online policy on a finite sequence of arrivals.  A proposal to an
    occupied or nonadjacent advertiser is not matched. -/
noncomputable def onlineRunAux {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : OnlinePolicy I A) :
    (used : Finset A) → (matched : ℕ) → (seen : List I) → (todo : List I) →
      Finset A × ℕ
  | used, matched, seen, [] => (used, matched)
  | used, matched, seen, i :: rest =>
      match p.choice (seen ++ [i]) with
      | none => onlineRunAux E p used matched (seen ++ [i]) rest
      | some a =>
          if a ∈ used ∨ ¬ E a i then
            onlineRunAux E p used matched (seen ++ [i]) rest
          else
            onlineRunAux E p (insert a used) (matched + 1) (seen ++ [i]) rest

/-- Number of matches made by a pure online policy on a scenario. -/
noncomputable def onlineAlgSize {A I : Type*} [DecidableEq A]
    (E : A → I → Prop) [DecidableRel E] (p : OnlinePolicy I A) (s : List I) : ℕ :=
  (onlineRunAux E p ∅ 0 [] s).2

/-- A feasible matching between arrival positions of a scenario and advertisers. -/
def RealizationMatching {A I : Type*} (E : A → I → Prop) (s : List I)
    (f : Fin s.length → Option A) : Prop :=
  (∀ t a, f t = some a → E a (s.get t)) ∧
  (∀ t₁ t₂ a, f t₁ = some a → f t₂ = some a → t₁ = t₂)

/-- Cardinality of a feasible realization matching, or zero if infeasible. -/
noncomputable def realizationScore {A I : Type*} [Fintype A]
    (E : A → I → Prop) [DecidableRel E] (s : List I) (f : Fin s.length → Option A) : ℕ := by
  classical
  exact if RealizationMatching E s f then
    (Finset.univ.filter (fun t : Fin s.length => (f t).isSome)).card
  else 0

/-- Maximum matching size in the realization graph of a scenario (OPT). -/
noncomputable def optSize {A I : Type*} [Fintype A]
    (E : A → I → Prop) [DecidableRel E] (s : List I) : ℕ := by
  classical
  exact Finset.univ.sup (fun f : Fin s.length → Option A => realizationScore E s f)

/-- Ratio ALG/OPT for one deterministic policy and scenario.  If OPT is zero we use
    the neutral value one; the quantified positive-ratio events below never use it. -/
noncomputable def policyRatio {A I : Type*} [Fintype A]
    (E : A → I → Prop) [DecidableRel E] (p : OnlinePolicy I A) (s : List I) : ℝ := by
  classical
  let alg := onlineAlgSize E p s
  let opt := optSize E s
  exact if opt = 0 then 1 else (alg : ℝ) / (opt : ℝ)

/-- Probability of one length-n arrival sequence under Pr[i] = e_i/n. -/
noncomputable def sequenceWeight {I : Type*} (e : I → ℕ) (n : ℕ) (s : Fin n → I) : ℝ :=
  ∏ t : Fin n, (e (s t) : ℝ) / (n : ℝ)

/-- Expected approximation factor E[ALG/OPT] of a randomized online algorithm on an
    i.i.d. instance with expected counts e. -/
noncomputable def expectedPolicyRatio {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (μ : FiniteMix (OnlinePolicy I A)) : ℝ := by
  classical
  exact ∑ s : Fin n → I, sequenceWeight e n s *
    ∑ p ∈ μ.support, μ.weight p * policyRatio E p (List.ofFn s)

/-! ## Theorem 3: hardness on one 6-cycle and on copies of it -/

/-- Advertiser labels a,b,c are 0,1,2. -/
abbrev SixAd : Type := Fin 3

/-- Impression type labels x,y,z are 0,1,2. -/
abbrev SixImp : Type := Fin 3

/-- The 6-cycle with edges (a,x), (a,y), (b,y), (b,z), (c,z), (c,x). -/
def sixAdj (a i : SixAd) : Prop :=
  (a = 0 ∧ (i = 0 ∨ i = 1)) ∨
  (a = 1 ∧ (i = 1 ∨ i = 2)) ∨
  (a = 2 ∧ (i = 2 ∨ i = 0))

/-- Expected approximation factor on the 6-cycle instance with n=3 and uniform updates. -/
noncomputable def sixExpectedFactor (μ : FiniteMix (OnlinePolicy SixImp SixAd)) : ℝ := by
  classical
  exact expectedPolicyRatio sixAdj (fun _ => 1) 3 μ

/-- k disjoint labelled copies of the 6-cycle: each advertiser and each impression
    type is tagged by its cycle in Fin k. -/
def multiAdj (k : ℕ) : (Fin k × SixAd) → (Fin k × SixImp) → Prop :=
  fun a i => a.1 = i.1 ∧ sixAdj a.2 i.2

/-- Expected approximation factor for k copies, with n=3k and uniform updates. -/
noncomputable def multiExpectedFactor (k : ℕ)
    (μ : FiniteMix (OnlinePolicy (Fin k × SixImp) (Fin k × SixAd))) : ℝ := by
  classical
  exact expectedPolicyRatio (multiAdj k) (fun _ => 1) (3 * k) μ

/-- Theorem 3 (paper label thm:hardness).  The first conjunct is the exact expected
    factor bound for every randomized algorithm on the single 6-cycle.  The second
    says the disjoint-copy family has a uniform constant gap below one for every
    randomized online algorithm, so in particular no algorithms on this family can
    have expected approximation factor 1-o(1). -/
noncomputable def claim_1 : Prop := by
  classical
  exact (∀ μ : FiniteMix (OnlinePolicy SixImp SixAd),
      sixExpectedFactor μ ≤ (26 : ℝ) / 27) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 0 < k →
      ∀ μ : FiniteMix (OnlinePolicy (Fin k × SixImp) (Fin k × SixAd)),
        multiExpectedFactor k μ ≤ 1 - δ)

/-! ## Theorem 4: Suggested Matching -/

/-- Number of advertisers carrying positive integral flow into impression type i. -/
noncomputable def suggestedPosCount {A I : Type*} [Fintype A]
    (f : A → I → Prop) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => f a i)).card

/-- Distribution of the advertised proposal for one arrival of type i: each positive
    flow edge (a,i) is proposed with probability 1/e_i. -/
noncomputable def suggestedChoiceWeight {A I : Type*} [Fintype A]
    (f : A → I → Prop) (e : I → ℕ) (i : I) (choice : Option A) : ℝ := by
  classical
  cases choice with
  | none => exact 1 - (suggestedPosCount f i : ℝ) / (e i : ℝ)
  | some a => exact if f a i then (1 : ℝ) / (e i : ℝ) else 0

/-- Joint probability of an arrival sequence s and an independent proposal sequence r
    for the suggested matching algorithm. -/
noncomputable def suggestedSampleWeight {A I : Type*} [Fintype A]
    (f : A → I → Prop) (e : I → ℕ) (n : ℕ) (s : Fin n → I)
    (r : Fin n → Option A) : ℝ := by
  classical
  exact ∏ t : Fin n, ((e (s t) : ℝ) / (n : ℝ)) *
    suggestedChoiceWeight f e (s t) (r t)

/-- Number of distinct advertisers proposed at least once.  The suggested matching
    algorithm matches exactly these advertisers. -/
noncomputable def suggestedMatchedCount {A : Type*} [Fintype A] {n : ℕ}
    (r : Fin n → Option A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => ∃ t : Fin n, r t = some a)).card

/-- Number |A*| of advertisers selected by the integral flow f. -/
noncomputable def suggestedSelectedCount {A I : Type*} [Fintype A]
    (f : A → I → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => ∃ i : I, f a i)).card

/-- Feasibility of a 0-1 flow from a unit-capacity source side to sink capacities e_i. -/
noncomputable def SuggestedFeasible {A I : Type*} [Fintype A] [Fintype I]
    (E f : A → I → Prop) (e : I → ℕ) : Prop :=
  (∀ a i, f a i → E a i) ∧
  (∀ a : A, (by classical exact (Finset.univ.filter (fun i : I => f a i)).card) ≤ 1) ∧
  (∀ i : I, (by classical exact (Finset.univ.filter (fun a : A => f a i)).card) ≤ e i)

/-- Cardinality (integral flow value) of a 0-1 flow f. -/
noncomputable def suggestedFlowValue {A I : Type*} [Fintype A] [Fintype I]
    (f : A → I → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : A × I => f p.1 p.2)).card

/-- f is an integral maximum flow in the suggested-matching flow network. -/
noncomputable def SuggestedIsMaxFlow {A I : Type*} [Fintype A] [Fintype I]
    (E f : A → I → Prop) (e : I → ℕ) : Prop :=
  SuggestedFeasible E f e ∧
  ∀ g : A → I → Prop, SuggestedFeasible E g e → suggestedFlowValue g ≤ suggestedFlowValue f

/-- Probability under the random arrivals and the algorithm's independent proposals. -/
noncomputable def suggestedEventProb {A I : Type*} [Fintype A] [Fintype I]
    (f : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (event : (Fin n → I) → (Fin n → Option A) → Prop) : ℝ := by
  classical
  exact ∑ s : Fin n → I, ∑ r : Fin n → Option A,
    suggestedSampleWeight f e n s r * if event s r then (1 : ℝ) else 0

/-- Expected approximation factor E[ALG/OPT] of the suggested matching algorithm. -/
noncomputable def suggestedExpectedFactor {A I : Type*} [Fintype A] [Fintype I]
    (E f : A → I → Prop) (e : I → ℕ) (n : ℕ) : ℝ := by
  classical
  exact ∑ s : Fin n → I, ∑ r : Fin n → Option A,
    suggestedSampleWeight f e n s r *
      (if optSize E (List.ofFn s) = 0 then 1 else
        (suggestedMatchedCount r : ℝ) / (optSize E (List.ofFn s) : ℝ))

/-- Quantitative high-probability guarantee for Suggested Matching: for every positive
    error ε, the two displayed concentration bounds of the paper hold simultaneously
    with probability at least 1 - exp(-c n) for some c>0 and all sufficiently large n. -/
noncomputable def suggestedGuarantee : Prop := by
  classical
  exact ∀ (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ (n : ℕ), N₀ ≤ n → ∀ {A I : Type} [Fintype A] [Fintype I],
      ∀ (E f : A → I → Prop) (e : I → ℕ),
        (∀ i : I, 0 < e i) → (∑ i : I, e i) = n → SuggestedIsMaxFlow E f e →
          (suggestedEventProb f e n (fun s r =>
            (1 - Real.exp (-1)) * (suggestedSelectedCount f : ℝ) - ε * (n : ℝ) ≤
              (suggestedMatchedCount r : ℝ) ∧
            (optSize E (List.ofFn s) : ℝ) ≤ (suggestedSelectedCount f : ℝ) + ε * (n : ℝ))) ≥
            1 - Real.exp (-c * (n : ℝ))

/-- Expected factor of Suggested Matching on the complete bipartite graph with n unit
    types and the identity perfect matching as its flow. -/
noncomputable def suggestedCompleteFactor (n : ℕ) : ℝ := by
  classical
  exact suggestedExpectedFactor (fun (_ : Fin n) (_ : Fin n) => True)
    (fun (a : Fin n) (i : Fin n) => a = i) (fun _ => 1) n

/-- Tightness in expectation: the expected approximation factor of the complete
    bipartite unit-type family converges to 1-1/e as n tends to infinity. -/
def suggestedAsymptoticTight : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    |suggestedCompleteFactor n - (1 - Real.exp (-1))| < ε

/-- Theorem 4 (paper label thm:mainfrac).  The high-probability statement is encoded
    by the explicit finite-n error bounds used to prove it, and tightness even in
    expectation by the limit of the complete bipartite unit-type family. -/
def claim_2 : Prop := suggestedGuarantee ∧ suggestedAsymptoticTight

/-! ## Theorem 5: Two Suggested Matchings -/

/-- The blue advertiser suggested for an impression type i, if one exists. -/
noncomputable def tsmBlueTarget {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : Option A := by
  classical
  exact if h : ∃ a : A, col a i = TSMColor.blue then some (Classical.choose h) else none

/-- The red advertiser suggested for an impression type i, if one exists. -/
noncomputable def tsmRedTarget {A I : Type*} [Fintype A]
    (col : A → I → TSMColor) (i : I) : Option A := by
  classical
  exact if h : ∃ a : A, col a i = TSMColor.red then some (Classical.choose h) else none

/-- Deterministic online execution of TSM on a unit-type instance: first arrival of i
    tries its blue target, second arrival tries its red target, later arrivals and
    already occupied targets are unmatched. -/
noncomputable def tsmRunAux {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (col : A → I → TSMColor) :
    (used : Finset A) → (counts : I → ℕ) → (matched : ℕ) → (todo : List I) →
      Finset A × ℕ
  | used, counts, matched, [] => (used, matched)
  | used, counts, matched, i :: rest =>
      let x := counts i
      let nextCounts := Function.update counts i (x + 1)
      let proposal := if x = 0 then tsmBlueTarget col i
        else if x = 1 then tsmRedTarget col i else none
      match proposal with
      | none => tsmRunAux col used nextCounts matched rest
      | some a =>
          if a ∈ used then tsmRunAux col used nextCounts matched rest
          else tsmRunAux col (insert a used) nextCounts (matched + 1) rest

/-- Number of matches made by TSM on a concrete arrival sequence. -/
noncomputable def tsmAlgSize {A I : Type*} [Fintype A] [Fintype I]
    (col : A → I → TSMColor) (s : List I) : ℕ := by
  classical
  exact (tsmRunAux col ∅ (fun _ => 0) 0 s).2

/-- The approximation constant alpha in Theorem 5. -/
noncomputable def tsmAlpha : ℝ :=
  (1 - (2 : ℝ) / (Real.exp 1) ^ 2) / ((4 : ℝ) / 3 - (2 : ℝ) / (3 * Real.exp 1))

/-- Uniform probability of the good event: OPT is at least gamma n, and
    ALG/OPT - epsilon is at least alpha. -/
noncomputable def tsmGoodProb {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) (ε γ : ℝ) : ℝ := by
  classical
  let n := Fintype.card I
  exact ∑ s : Fin n → I, ((1 : ℝ) / (n : ℝ)) ^ n *
    if γ * (n : ℝ) ≤ (optSize E (List.ofFn s) : ℝ) ∧
        (tsmAlgSize col (List.ofFn s) : ℝ) / (optSize E (List.ofFn s) : ℝ) - ε ≥ tsmAlpha
      then (1 : ℝ) else 0

/-- Expected approximation factor of TSM on a unit-type instance under the uniform
    distribution over its n impression types. -/
noncomputable def tsmUniformExpectedFactor {A I : Type*} [Fintype A] [Fintype I]
    (E : A → I → Prop) (col : A → I → TSMColor) : ℝ := by
  classical
  let n := Fintype.card I
  exact ∑ s : Fin n → I, ((1 : ℝ) / (n : ℝ)) ^ n *
    ((tsmAlgSize col (List.ofFn s) : ℝ) / (optSize E (List.ofFn s) : ℝ))

/-- Quantitative high-probability performance: for every epsilon>0 there are c>0,
    gamma>0 and N0 such that every unit-type instance with n>=N0 and every maximum
    boosted-flow coloring satisfies the stated ratio bound with probability at least
    1-exp(-c n), jointly with OPT >= gamma n. -/
def tsmPerformance : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ (n : ℕ), N₀ ≤ n → ∀ {A I : Type} [Fintype A] [Fintype I],
      Fintype.card I = n → ∀ (E : A → I → Prop) (col : A → I → TSMColor),
        TSMIsMaximumColoring E col →
          tsmGoodProb E col ε γ ≥ 1 - Real.exp (-c * (n : ℝ))

/-- Advertisers in the tightness construction, indexed by q with n=4q:
    inl k is k in K; inr (0,i), inr (1,i), inr (2,i) are u_i, v_i, w_i. -/
abbrev TightAd (q : ℕ) : Type := Sum (Fin q) (Fin 3 × Fin q)

/-- Impression types in the tightness construction: inl l is l in L;
    inr (0,i), inr (1,i), inr (2,i) are x_i, y_i, z_i. -/
abbrev TightImp (q : ℕ) : Type := Sum (Fin q) (Fin 3 × Fin q)

/-- The printed tightness graph: disjoint 6-cycles, complete bipartite K-X and L-W,
    and no other edges. -/
def tightAdj (q : ℕ) : TightAd q → TightImp q → Prop
  | Sum.inl _, Sum.inr (c, _) => c = 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr (c, _), Sum.inl _ => c = 2
  | Sum.inr (c, i), Sum.inr (d, j) =>
      i = j ∧ ((c = 0 ∧ (d = 0 ∨ d = 2)) ∨ (c = 1 ∧ (d = 0 ∨ d = 1)) ∨
        (c = 2 ∧ (d = 1 ∨ d = 2)))

/-- Tightness of TSM: one sequence of valid maximum-flow colorings on the printed
    family has expected approximation factor eventually at most alpha+epsilon for
    every epsilon>0, equivalently a limit superior at most alpha. -/
def tsmTightness : Prop :=
  ∃ col : ∀ q : ℕ, TightAd q → TightImp q → TSMColor,
    (∀ q : ℕ, 1 ≤ q → TSMIsMaximumColoring (tightAdj q) (col q)) ∧
    ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ q : ℕ, N₀ ≤ q →
      tsmUniformExpectedFactor (tightAdj q) (col q) ≤ tsmAlpha + ε

/-- Theorem 5 (paper label thm:mainuniform). -/
def claim_3 : Prop := tsmPerformance ∧ tsmTightness

end Audit.A4416
