import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8657

-- Auxiliary definitions encoding the paper objects.
-- sylowNu p G is the number of Sylow p-subgroups of G.
-- sylowSigma p G is the p-part of the group order, equal to the common
-- order of the Sylow p-subgroups, and equal to 1 when p does not divide
-- the group order, matching the neutral convention (2.1) of the paper.
-- sylowGamma G is the Sylow-integral invariant gamma(G) of (1.1), written
-- as the sum over prime divisors p of the group order of nu_p/(sigma_p+1).

noncomputable def sylowNu (p : ℕ) (G : Type) [Group G] : ℕ :=
  Nat.card (Sylow p G)

noncomputable def sylowSigma (p : ℕ) (G : Type) [Group G] : ℕ :=
  p ^ (Nat.card G).factorization p

noncomputable def sylowGamma (G : Type) [Group G] : ℚ :=
  ∑ p ∈ (Nat.card G).primeFactors,
    (sylowNu p G : ℚ) / ((sylowSigma p G : ℚ) + 1)

abbrev a5Group : Type := alternatingGroup (Fin 5)

abbrev cyclicGroup (n : ℕ) : Type := Multiplicative (ZMod n)

abbrev primeSetGroup (Q : Finset ℕ) : Type := ∀ q : Q, cyclicGroup (q : ℕ)

abbrev certGroup (Q : Finset ℕ) : Type :=
  a5Group × cyclicGroup 2 × primeSetGroup Q

abbrev n0Group : Type :=
  cyclicGroup 2 × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}

abbrev g0Group : Type := certGroup {7, 11, 13, 17, 19, 29, 71, 83}

-- The value gamma(A5 x N) of Theorem 4.1, formula (4.3), as a function of
-- the Sylow exponents a, b, c and the new-prime exponents e q.
def compValue (a b c : ℕ) (Q : Finset ℕ) (e : ℕ → ℕ) : ℚ :=
  5 / ((2 : ℚ) ^ (a + 2) + 1) + 10 / ((3 : ℚ) ^ (b + 1) + 1)
    + 6 / ((5 : ℚ) ^ (c + 1) + 1)
    + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)

-- The old-prime defects D2, D3, D5 of (11.2).
def defect2 (d : ℕ) : ℚ := 1 - 5 / (4 * (d : ℚ) + 1)

def defect3 (d : ℕ) : ℚ := 5 / 2 - 10 / (3 * (d : ℚ) + 1)

def defect5 (d : ℕ) : ℚ := 1 - 6 / (5 * (d : ℚ) + 1)

-- Theorem 1.1: the main counterexample G0, and falsity of (1.2).
def claim_1 : Prop :=
  7 * 11 * 13 * 17 * 19 * 29 * 71 * 83 = 55254930731
    ∧ ¬ Group.IsSolvable g0Group
    ∧ ¬ Nonempty (g0Group ≃* a5Group)
    ∧ sylowGamma g0Group = 9 / 2
    ∧ ¬ ∀ (G : Type) [Group G] [Finite G],
        ¬ Group.IsSolvable G → sylowGamma G = 9 / 2 →
          Nonempty (G ≃* a5Group)

-- Definition 2.1: neutral conventions when p does not divide the order.
def claim_2 : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G] [Finite G], p.Prime →
    ¬ p ∣ Nat.card G → sylowNu p G = 1 ∧ sylowSigma p G = 1

-- Lemma 2.2: direct-product rule for Sylow subgroups, (2.2)-(2.4).
def claim_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] (p : ℕ), p.Prime →
    (∀ P : Sylow p (∀ i, G i), ∃ Q : ∀ i, Sylow p (G i),
      (P : Subgroup (∀ i, G i))
        = Subgroup.pi Set.univ (fun i => (Q i : Subgroup (G i))))
    ∧ (∀ Q : ∀ i, Sylow p (G i), ∃ P : Sylow p (∀ i, G i),
      (P : Subgroup (∀ i, G i))
        = Subgroup.pi Set.univ (fun i => (Q i : Subgroup (G i))))
    ∧ sylowNu p (∀ i, G i) = ∏ i, sylowNu p (G i)
    ∧ sylowSigma p (∀ i, G i) = ∏ i, sylowSigma p (G i)
    ∧ (Nat.card (∀ i, G i)).primeFactors
        = Finset.univ.biUnion (fun i => (Nat.card (G i)).primeFactors)
    ∧ sylowGamma (∀ i, G i)
        = ∑ q ∈ (∏ i, Nat.card (G i)).primeFactors,
            (∏ i, sylowNu q (G i) : ℚ)
              / ((∏ i, sylowSigma q (G i) : ℚ) + 1)

-- Corollary 2.3: nilpotent product formula (2.6), and the difference
-- formula (2.7) displayed after it.
def claim_4 : Prop :=
  ∀ (H N : Type) [Group H] [Finite H] [Group N] [Finite N],
    Group.IsNilpotent N →
    (∀ p : ℕ, p.Prime → sylowNu p N = 1)
    ∧ sylowGamma (H × N)
        = ∑ p ∈ (Nat.card H).primeFactors ∪ (Nat.card N).primeFactors,
            (sylowNu p H : ℚ)
              / ((sylowSigma p H : ℚ) * (sylowSigma p N : ℚ) + 1)
    ∧ sylowGamma (H × N) - sylowGamma H
        = (∑ p ∈ (Nat.card H).primeFactors ∩ (Nat.card N).primeFactors,
            ((sylowNu p H : ℚ)
                / ((sylowSigma p H : ℚ) * (sylowSigma p N : ℚ) + 1)
              - (sylowNu p H : ℚ) / ((sylowSigma p H : ℚ) + 1)))
          + ∑ q ∈ (Nat.card N).primeFactors \ (Nat.card H).primeFactors,
              1 / ((sylowSigma q N : ℚ) + 1)

-- Lemma 3.1: Sylow data for A5, (3.1), and gamma(A5) = 9/2, (3.2).
def claim_5 : Prop :=
  sylowNu 2 a5Group = 5 ∧ sylowSigma 2 a5Group = 4
    ∧ sylowNu 3 a5Group = 10 ∧ sylowSigma 3 a5Group = 3
    ∧ sylowNu 5 a5Group = 6 ∧ sylowSigma 5 a5Group = 5
    ∧ sylowGamma a5Group = 9 / 2

-- Theorem 3.2: compensation formula (3.3), (3.4) and criterion (3.6).
def claim_6 : Prop :=
  ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N →
    sylowGamma (a5Group × N)
      = 5 / (4 * (sylowSigma 2 N : ℚ) + 1)
        + 10 / (3 * (sylowSigma 3 N : ℚ) + 1)
        + 6 / (5 * (sylowSigma 5 N : ℚ) + 1)
        + ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
            1 / ((sylowSigma q N : ℚ) + 1)
    ∧ sylowGamma (a5Group × N) - 9 / 2
      = (5 / (4 * (sylowSigma 2 N : ℚ) + 1) - 1)
        + (10 / (3 * (sylowSigma 3 N : ℚ) + 1) - 5 / 2)
        + (6 / (5 * (sylowSigma 5 N : ℚ) + 1) - 1)
        + ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
            1 / ((sylowSigma q N : ℚ) + 1)
    ∧ (sylowGamma (a5Group × N) = 9 / 2 ↔
        (∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
            1 / ((sylowSigma q N : ℚ) + 1))
          = (1 - 5 / (4 * (sylowSigma 2 N : ℚ) + 1))
            + (5 / 2 - 10 / (3 * (sylowSigma 3 N : ℚ) + 1))
            + (1 - 6 / (5 * (sylowSigma 5 N : ℚ) + 1)))

-- Corollary 3.3: no one-sided perturbation, (3.8) and (3.9).
def claim_7 : Prop :=
  ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N →
    Nontrivial N →
    ((Nat.card N).primeFactors ⊆ {2, 3, 5} →
      sylowGamma (a5Group × N) < 9 / 2)
    ∧ (Disjoint (Nat.card N).primeFactors {2, 3, 5} →
      sylowGamma (a5Group × N) > 9 / 2)

-- Theorem 4.1: prime-power compensation criterion, (4.3) and (4.5).
-- The nilpotent factor is described by its Sylow orders, which are the
-- only data entering the formula; see (4.1) and (4.2) of the paper.
def claim_8 : Prop :=
  ∀ (a b c : ℕ) (Q : Finset ℕ) (e : ℕ → ℕ) (N : Type) [Group N]
    [Finite N], Group.IsNilpotent N →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
    sylowSigma 2 N = 2 ^ a → sylowSigma 3 N = 3 ^ b →
    sylowSigma 5 N = 5 ^ c →
    (Nat.card N).primeFactors \ {2, 3, 5} = Q →
    (∀ q ∈ Q, sylowSigma q N = q ^ (e q)) →
    sylowGamma (a5Group × N) = compValue a b c Q e
    ∧ (sylowGamma (a5Group × N) = 9 / 2 ↔
        (∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1))
          = 9 / 2 - 5 / ((2 : ℚ) ^ (a + 2) + 1)
            - 10 / ((3 : ℚ) ^ (b + 1) + 1)
            - 6 / ((5 : ℚ) ^ (c + 1) + 1))

-- Corollary 4.2: exact squarefree criterion, (4.11) and (4.12).
def claim_9 : Prop :=
  ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
    sylowGamma (certGroup Q)
      = 73 / 18 + ∑ q ∈ Q, 1 / ((q : ℚ) + 1)
    ∧ (sylowGamma (certGroup Q) = 9 / 2 ↔
        (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) = 4 / 9)

-- Lemma 5.1: the main Egyptian certificate (5.1), and (5.6).
def claim_10 : Prop :=
  (1 / 8 + 1 / 12 + 1 / 14 + 1 / 18 + 1 / 20 + 1 / 30 + 1 / 72
      + 1 / 84 : ℚ) = 4 / 9
    ∧ (∑ q ∈ ({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
        1 / ((q : ℚ) + 1)) = 4 / 9

-- Proposition 5.2: additional explicit certificates (5.7) and (5.8).
def claim_11 : Prop :=
  ∀ Q ∈ ({({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      {7, 11, 13, 17, 19, 23, 83, 179},
      {7, 11, 13, 17, 19, 29, 41, 503},
      {7, 11, 13, 17, 19, 23, 59, 1259}} : Finset (Finset ℕ)),
    (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) = 4 / 9
    ∧ ¬ Group.IsSolvable (certGroup Q)
    ∧ ¬ Nonempty (certGroup Q ≃* a5Group)
    ∧ sylowGamma (certGroup Q) = 9 / 2

-- Proposition 8.1: old-prime and new-prime necessity, (8.2) and (8.3).
def claim_12 : Prop :=
  ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N →
    Nontrivial N →
    (sylowGamma (a5Group × N) = 9 / 2 →
      ((Nat.card N).primeFactors ∩ {2, 3, 5}).Nonempty
      ∧ ((Nat.card N).primeFactors \ {2, 3, 5}).Nonempty)
    ∧ ((Nat.card N).primeFactors ∩ {2, 3, 5} = {2} →
      sylowSigma 2 N = 2 →
      (sylowGamma (a5Group × N) = 9 / 2 ↔
        (∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
            1 / ((sylowSigma q N : ℚ) + 1)) = 4 / 9))

-- Proposition 8.2: monotonicity in fixed prime support, formula (8.6).
-- The function F of the paper is compValue by (4.3).
def claim_13 : Prop :=
  ∀ (Q : Finset ℕ), (∀ q ∈ Q, 2 ≤ q) →
    (∀ a a' b c : ℕ, ∀ e : ℕ → ℕ, a < a' →
      compValue a' b c Q e < compValue a b c Q e)
    ∧ (∀ a b b' c : ℕ, ∀ e : ℕ → ℕ, b < b' →
      compValue a b' c Q e < compValue a b c Q e)
    ∧ (∀ a b c c' : ℕ, ∀ e : ℕ → ℕ, c < c' →
      compValue a b c' Q e < compValue a b c Q e)
    ∧ (∀ a b c : ℕ, ∀ e e' : ℕ → ℕ, ∀ q ∈ Q, e q < e' q →
      (∀ r ∈ Q, r ≠ q → e' r = e r) →
      compValue a b c Q e' < compValue a b c Q e)

-- Corollary 10.1: the implication (10.1) is false.
def claim_14 : Prop :=
  ¬ ∀ (G : Type) [Group G] [Finite G],
      ¬ Group.IsSolvable G → sylowGamma G = 9 / 2 →
        Nonempty (G ≃* a5Group)

-- Corollary 10.2: gamma is not determined by the quotient A5 obtained
-- by killing a solvable kernel; the values (7.3) and the group G0.
def claim_15 : Prop :=
  sylowGamma a5Group = 9 / 2
    ∧ sylowGamma (a5Group × cyclicGroup 2) = 73 / 18
    ∧ sylowGamma (a5Group × cyclicGroup 7) = 37 / 8
    ∧ sylowGamma g0Group = 9 / 2
    ∧ ¬ Nonempty (g0Group ≃* a5Group)
    ∧ (∃ f : g0Group →* a5Group, Function.Surjective f
        ∧ Group.IsSolvable (MonoidHom.ker f))
    ∧ (∃ f : (a5Group × cyclicGroup 2) →* a5Group,
        Function.Surjective f ∧ Group.IsSolvable (MonoidHom.ker f))
    ∧ (∃ f : (a5Group × cyclicGroup 7) →* a5Group,
        Function.Surjective f ∧ Group.IsSolvable (MonoidHom.ker f))

-- Corollary 10.3: at least four pairwise nonisomorphic examples.
def claim_16 : Prop :=
  (∀ Q ∈ ({({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      {7, 11, 13, 17, 19, 23, 83, 179},
      {7, 11, 13, 17, 19, 29, 41, 503},
      {7, 11, 13, 17, 19, 23, 59, 1259}} : Finset (Finset ℕ)),
    ¬ Group.IsSolvable (certGroup Q)
    ∧ ¬ Nonempty (certGroup Q ≃* a5Group)
    ∧ sylowGamma (certGroup Q) = 9 / 2)
  ∧ ∀ Q ∈ ({({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      {7, 11, 13, 17, 19, 23, 83, 179},
      {7, 11, 13, 17, 19, 29, 41, 503},
      {7, 11, 13, 17, 19, 23, 59, 1259}} : Finset (Finset ℕ)),
    ∀ R ∈ ({({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      {7, 11, 13, 17, 19, 23, 83, 179},
      {7, 11, 13, 17, 19, 29, 41, 503},
      {7, 11, 13, 17, 19, 23, 59, 1259}} : Finset (Finset ℕ)),
    Q ≠ R → ¬ Nonempty (certGroup Q ≃* certGroup R)

-- Proposition 11.1: single-defect threshold, (11.14) and (11.15).
def claim_17 : Prop :=
  ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
    sylowGamma (certGroup Q) - 9 / 2
      = (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) - 4 / 9
    ∧ ((∑ q ∈ Q, 1 / ((q : ℚ) + 1)) < 4 / 9 ↔
        sylowGamma (certGroup Q) < 9 / 2)
    ∧ ((∑ q ∈ Q, 1 / ((q : ℚ) + 1)) = 4 / 9 ↔
        sylowGamma (certGroup Q) = 9 / 2)
    ∧ (4 / 9 < (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) ↔
        9 / 2 < sylowGamma (certGroup Q))

-- Theorem 12.1: prime-set certificate theorem, (12.3), (12.5), (12.6).
def claim_18 : Prop :=
  ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
    Nat.card (certGroup Q) = 120 * ∏ q ∈ Q, q
    ∧ ((¬ Group.IsSolvable (certGroup Q)
        ∧ ¬ Nonempty (certGroup Q ≃* a5Group)
        ∧ sylowGamma (certGroup Q) = 9 / 2)
      ↔ (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) = 4 / 9)

-- Corollary 13.1: complete nilpotent direct-product criterion,
-- (13.3), (13.4), and the special cases (13.5).
def claim_19 : Prop :=
  ∀ (a b c : ℕ) (Q : Finset ℕ) (e : ℕ → ℕ) (N : Type) [Group N]
    [Finite N], Group.IsNilpotent N →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
    sylowSigma 2 N = 2 ^ a → sylowSigma 3 N = 3 ^ b →
    sylowSigma 5 N = 5 ^ c →
    (Nat.card N).primeFactors \ {2, 3, 5} = Q →
    (∀ q ∈ Q, sylowSigma q N = q ^ (e q)) →
    sylowGamma (a5Group × N) - 9 / 2
      = (∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1))
        - defect2 (2 ^ a) - defect3 (3 ^ b) - defect5 (5 ^ c)
    ∧ (sylowGamma (a5Group × N) = 9 / 2 ↔
        (∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1))
          = defect2 (2 ^ a) + defect3 (3 ^ b) + defect5 (5 ^ c))
    ∧ compValue 0 0 0 Q e
        = 9 / 2 + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)
    ∧ compValue 1 0 0 Q e
        = 9 / 2 - 4 / 9 + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)
    ∧ compValue 0 1 0 Q e
        = 9 / 2 - 3 / 2 + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)
    ∧ compValue 0 0 1 Q e
        = 9 / 2 - 10 / 13 + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)

-- Proposition 15.1: center restriction inside the family A5 x N,
-- formula (15.1) for the center and the equivalences (15.2) apart from
-- the solvable-radical formulation.
def claim_20 : Prop :=
  ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N →
    Subgroup.center (a5Group × N)
      = (⊥ : Subgroup a5Group).prod (Subgroup.center N)
    ∧ (Nontrivial N → Nontrivial (Subgroup.center N))
    ∧ (¬ Nontrivial N ↔ Subgroup.center (a5Group × N) = ⊥)
    ∧ (¬ Nontrivial N ↔ Nonempty ((a5Group × N) ≃* a5Group))

-- The three values displayed in (7.3).
def claim_21 : Prop :=
  sylowGamma (a5Group × cyclicGroup 2) - sylowGamma a5Group = -4 / 9
    ∧ sylowGamma (a5Group × cyclicGroup 7) - sylowGamma a5Group = 1 / 8
    ∧ sylowGamma g0Group - sylowGamma a5Group = 0

-- Normalizer formulation: (14.1), (14.2), (14.4), (14.5), the A5
-- normalizer orders (14.9), and the G0 normalizer indices (14.11).
def claim_22 : Prop :=
  (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∀ P : Sylow p G, sylowNu p G = (Subgroup.normalizer (P : Set G)).index)
  ∧ (∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H] (p : ℕ),
      p.Prime → ∀ (P : Sylow p G) (Q : Sylow p H),
      ∃ R : Sylow p (G × H),
        (R : Subgroup (G × H))
          = (P : Subgroup G).prod (Q : Subgroup H)
        ∧ Subgroup.normalizer (R : Set (G × H))
          = (Subgroup.normalizer (P : Set G)).prod
              (Subgroup.normalizer (Q : Set H))
        ∧ sylowNu p (G × H) = sylowNu p G * sylowNu p H
        ∧ sylowSigma p (G × H) = sylowSigma p G * sylowSigma p H)
  ∧ (∀ P : Sylow 2 a5Group,
      Nat.card (Subgroup.normalizer (P : Set a5Group)) = 12)
  ∧ (∀ P : Sylow 3 a5Group,
      Nat.card (Subgroup.normalizer (P : Set a5Group)) = 6)
  ∧ (∀ P : Sylow 5 a5Group,
      Nat.card (Subgroup.normalizer (P : Set a5Group)) = 10)
  ∧ (∀ P : Sylow 2 g0Group,
      (Subgroup.normalizer (P : Set g0Group)).index = 5)
  ∧ (∀ P : Sylow 3 g0Group,
      (Subgroup.normalizer (P : Set g0Group)).index = 10)
  ∧ (∀ P : Sylow 5 g0Group,
      (Subgroup.normalizer (P : Set g0Group)).index = 6)

-- Defect calculus of the eleventh part: closed forms (11.6), sign and
-- strict increase (11.7)-(11.9), least nonzero defects (11.10)-(11.13),
-- and the defect form (11.4), (11.5) of the compensation formula.
def claim_23 : Prop :=
  (∀ d : ℕ, defect2 d = 4 * ((d : ℚ) - 1) / (4 * (d : ℚ) + 1))
  ∧ (∀ d : ℕ, defect3 d = 15 * ((d : ℚ) - 1) / (2 * (3 * (d : ℚ) + 1)))
  ∧ (∀ d : ℕ, defect5 d = 5 * ((d : ℚ) - 1) / (5 * (d : ℚ) + 1))
  ∧ (∀ d : ℕ, 1 ≤ d → 0 ≤ defect2 d ∧ 0 ≤ defect3 d ∧ 0 ≤ defect5 d)
  ∧ (∀ d : ℕ, 1 ≤ d →
      (defect2 d = 0 ↔ d = 1) ∧ (defect3 d = 0 ↔ d = 1)
        ∧ (defect5 d = 0 ↔ d = 1))
  ∧ (∀ d d' : ℕ, 1 ≤ d → d < d' →
      defect2 d < defect2 d' ∧ defect3 d < defect3 d'
        ∧ defect5 d < defect5 d')
  ∧ defect2 2 = 4 / 9 ∧ defect3 3 = 3 / 2 ∧ defect5 5 = 10 / 13
  ∧ (4 / 9 : ℚ) < 10 / 13 ∧ (10 / 13 : ℚ) < 3 / 2
  ∧ (∀ a : ℕ, 1 ≤ a → (4 / 9 : ℚ) ≤ defect2 (2 ^ a))
  ∧ (∀ b : ℕ, 1 ≤ b → (3 / 2 : ℚ) ≤ defect3 (3 ^ b))
  ∧ (∀ c : ℕ, 1 ≤ c → (10 / 13 : ℚ) ≤ defect5 (5 ^ c))
  ∧ ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N →
      sylowGamma (a5Group × N)
        = 9 / 2 - defect2 (sylowSigma 2 N) - defect3 (sylowSigma 3 N)
          - defect5 (sylowSigma 5 N)
          + ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
              1 / ((sylowSigma q N : ℚ) + 1)
      ∧ (sylowGamma (a5Group × N) = 9 / 2 ↔
          (∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
              1 / ((sylowSigma q N : ℚ) + 1))
            = defect2 (sylowSigma 2 N) + defect3 (sylowSigma 3 N)
              + defect5 (sylowSigma 5 N))

-- Exact arithmetic of the displayed certificates, (16.3)-(16.6).
def claim_24 : Prop :=
  315 + 210 + 180 + 140 + 126 + 84 + 35 + 30 = 1120
    ∧ 315 + 210 + 180 + 140 + 126 + 105 + 30 + 14 = 1120
    ∧ 315 + 210 + 180 + 140 + 126 + 84 + 60 + 5 = 1120
    ∧ 315 + 210 + 180 + 140 + 126 + 105 + 42 + 2 = 1120

-- Structure of the main example from the sixth part: (6.2), (6.4),
-- and the center and commutator formulas of (6.6).
def claim_25 : Prop :=
  IsCyclic n0Group
    ∧ Nat.card n0Group = 110509861462
    ∧ Nat.card g0Group = 6630591687720
    ∧ Subgroup.center g0Group
        = (⊥ : Subgroup a5Group).prod
            (⊤ : Subgroup (cyclicGroup 2
              × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}))
    ∧ commutator g0Group
        = (⊤ : Subgroup a5Group).prod
            (⊥ : Subgroup (cyclicGroup 2
              × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}))

end Audit.A8657
