import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7603

open scoped Classical
open SimpleGraph

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
variable {V : Type} [Fintype V]

noncomputable def ecc (G : SimpleGraph V) (x : V) := Finset.univ.sup (G.dist x)
noncomputable def xi (G : SimpleGraph V) := ∑ x : V, G.degree x * ecc G x
noncomputable def rad (G : SimpleGraph V) :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h (ecc G) else 0
noncomputable def diamG (G : SimpleGraph V) := Finset.univ.sup (ecc G)
def centered (G : SimpleGraph V) : Prop := ∀ u v, ecc G u = ecc G v
noncomputable def edges (G : SimpleGraph V) := G.edgeFinset.card
noncomputable def degreeDist (G : SimpleGraph V) := ∑ u : V, G.degree u * ∑ v : V, G.dist u v
noncomputable def zagreb (G : SimpleGraph V) := ∑ u : V, G.degree u ^ 2

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : Graph n), G.Connected →
    2 * edges G * rad G ≤ xi G ∧ xi G ≤ 2 * edges G * diamG G ∧
    (2 * edges G * rad G = xi G ↔ centered G) ∧
    (xi G = 2 * edges G * diamG G ↔ centered G)

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 4 ≤ n → G.Connected → Gᶜ.Connected →
    2*n*(n-1) ≤ xi G + xi Gᶜ ∧
    (xi G + xi Gᶜ = 2*n*(n-1) ↔ centered G ∧ rad G = 2 ∧ centered Gᶜ ∧ rad Gᶜ = 2)

def universal (G : SimpleGraph V) (u : V) : Prop := ∀ v, v ≠ u → G.Adj u v
def starShape (G : SimpleGraph V) : Prop :=
  ∃ u, universal G u ∧ ∀ v, v ≠ u → G.degree v = 1

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 4 ≤ n → G.Connected →
    3*(n-1) ≤ xi G ∧ (xi G = 3*(n-1) ↔ starShape G)

noncomputable def joinNum (n m : ℕ) : ℕ :=
  ⌊(2*(n:ℝ)-1-Real.sqrt ((2*(n:ℝ)-1)^2-8*m))/2⌋₊

-- The join K_a ∨ H is specified by its clique of a universal vertices.
-- With m fixed the induced graph on the other vertices has m-choose(a,2)-a(n-a) edges.
def hasCliqueJoin (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∃ S : Finset V, S.card = a ∧ ∀ u ∈ S, universal G u

def claim_4 : Prop :=
  ∀ (n m : ℕ) (G : Graph n), G.Connected → edges G = m → n-1 ≤ m → m < n.choose 2 →
    let a := joinNum n m
    4*m ≤ xi G + a*(n-1) ∧ (xi G + a*(n-1) = 4*m ↔ hasCliqueJoin G a)

-- A universal vertex supplies the star. The edge count specifies the extra edges.
def claim_5 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 4 ≤ n → G.Connected → edges G = n →
    3*n+1 ≤ xi G ∧ (xi G = 3*n+1 ↔ ∃ u, universal G u)

def claim_6 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 5 ≤ n → G.Connected → edges G = n+1 →
    3*n+5 ≤ xi G ∧ (xi G = 3*n+5 ↔ ∃ u, universal G u)

def claim_7 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 2 ≤ n → G.Connected →
    degreeDist G ≤ (n-1)*xi G ∧ ((n-1)*xi G = degreeDist G ↔ G = ⊤)

def geo (G : SimpleGraph V) {d : ℕ} (p : Fin (d+1) → V) : Prop :=
  ∀ i j, G.dist (p i) (p j) = Nat.dist i.val j.val

-- The deleted edges of a complete graph are pairwise independent exactly
-- when its complement has maximum degree at most one.
def claim_8 : Prop :=
  ∀ (n : ℕ) (G : Graph n), 3 ≤ n → G.Connected →
    xi G + zagreb G ≤ 2*n*edges G ∧
    (xi G + zagreb G = 2*n*edges G ↔
      (∀ u, Gᶜ.degree u ≤ 1) ∨ (n = 4 ∧ ∃ p : Fin 4 → Fin n, geo G p))

abbrev Graft (q a : ℕ) := Fin q ⊕ Option (Fin a)

-- The extra vertex none is v, and the a vertices some i are the new leaves.
def graftRel {q a : ℕ} (Q : Graph q) (u : Fin q) (deep : Bool) :
    Graft q a → Graft q a → Prop
  | .inl x, .inl y => Q.Adj x y
  | .inl x, .inr t => x = u ∧ (t = none ∨ deep = false)
  | .inr t, .inl x => x = u ∧ (t = none ∨ deep = false)
  | .inr s, .inr t => deep = true ∧ ((s = none ∧ t ≠ none) ∨ (t = none ∧ s ≠ none))

def claim_9 : Prop :=
  ∀ (q a : ℕ) (Q : Graph q) (u : Fin q), 2 ≤ q → 1 ≤ a → Q.IsTree →
    ∀ G H : SimpleGraph (Graft q a), G.Adj = graftRel Q u true →
      H.Adj = graftRel Q u false → xi H < xi G

-- The path has d edges. In a tree the other vertices must be leaves
-- attached to the permitted path positions.
def spine (G : SimpleGraph V) (d : ℕ) (allow : ℕ → Prop) : Prop :=
  ∃ p : Fin (d+1) → V, geo G p ∧
    ∀ w, w ∉ Set.range p → G.degree w = 1 ∧ ∃ i, allow i.val ∧ G.Adj w (p i)

def midTree (G : SimpleGraph V) (d : ℕ) :=
  spine G d (fun i => i = d/2 ∨ i = (d+1)/2)

def pathIndex (d : ℕ) := (3*d^2+1)/2
def lowerTree (n d : ℕ) := pathIndex d + (n-d-1)*(1+2*((d+1)/2))

def claim_10 : Prop :=
  ∀ (n d : ℕ) (G : Graph n), 2 ≤ d → d ≤ n-2 → G.IsTree → diamG G = d →
    lowerTree n d ≤ xi G ∧ (xi G = lowerTree n d ↔ midTree G d)

def attained {n : ℕ} (v : ℕ) : Prop := ∃ G : Graph n, G.IsTree ∧ xi G = v

def claim_11 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let a := 3*(n-1)
    let b := 5*n-6
    let c := 5*n-1
    a < b ∧ b < c ∧ attained (n := n) a ∧ attained (n := n) b ∧ attained (n := n) c ∧
    ∀ G : Graph n, G.IsTree →
      (xi G = a ↔ starShape G) ∧ (xi G = b ↔ midTree G 3) ∧
      (xi G = c ↔ midTree G 4) ∧ (xi G = a ∨ xi G = b ∨ c ≤ xi G)

def links (u : V) (M : Finset V) (a b : V) : Prop :=
  (a = u ∧ b ∈ M) ∨ (b = u ∧ a ∈ M)

def branchAt (G : SimpleGraph V) (y : V) (M : Finset V) : Prop :=
  ∀ w ∈ M, ∀ v, G.Adj w v → v ∈ M ∨ v = y

def claim_12 : Prop :=
  ∀ (n d : ℕ) (G H : Graph n) (p : Fin (d+1) → Fin n) (L M N : Finset (Fin n)),
    let x := p 0
    let y := p (Fin.last d)
    1 ≤ d → G.IsTree → H.IsTree → geo G p →
    (∀ i, 0 < i.val → i.val < d → G.degree (p i) = 2) →
    Disjoint L M → Disjoint L N → Disjoint M N →
    (∀ u, u ∈ L ∪ M ∪ N ↔ u ∉ Set.range p) →
    2 ≤ G.degree x → L.Nonempty → (∀ u ∈ L, G.degree u = 1 ∧ G.Adj u x) →
    branchAt G y M → branchAt G y N → (∃ u ∈ M, G.Adj y u) →
    (∃! u, u ∈ N ∧ G.Adj y u) → 2 ≤ N.card →
    (∀ a b, H.Adj a b ↔ (G.Adj a b ∧ ¬links y M a b) ∨ links x M a b) →
    M.sup (G.dist y) ≤ N.sup (G.dist y) → xi G < xi H

noncomputable def leaves (G : SimpleGraph V) := (Finset.univ.filter (fun u => G.degree u = 1)).card
def upperTree (n p : ℕ) := pathIndex (n-p+1) + (p-2)*(2*n-2*p+1)

-- The displayed path already includes two leaves as its endpoints.
-- all further leaves are attached to position 1 or d-1.
def endTree (G : SimpleGraph V) (d : ℕ) := spine G d (fun i => i = 1 ∨ i = d-1)

def claim_13 : Prop :=
  ∀ (n p : ℕ) (G : Graph n), 2 ≤ p → p ≤ n-2 → G.IsTree → leaves G = p →
    xi G ≤ upperTree n p ∧ (xi G = upperTree n p ↔ endTree G (n-p+1))

def claim_14 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let a := pathIndex (n-1)
    let b := (3*(n-1)^2)/2 - n
    let c := (3*(n-1)^2)/2 - n - 2
    c < b ∧ b < a ∧ attained (n := n) a ∧ attained (n := n) b ∧ attained (n := n) c ∧
    ∀ G : Graph n, G.IsTree →
      (xi G = a ↔ spine G (n-1) (fun _ => False)) ∧
      (xi G = b ↔ spine G (n-2) (fun i => i = 1)) ∧
      (xi G = c ↔ spine G (n-2) (fun i => i = 2)) ∧
      (xi G = a ∨ xi G = b ∨ xi G ≤ c)

end Audit.A7603
