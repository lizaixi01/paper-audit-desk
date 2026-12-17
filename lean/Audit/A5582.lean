import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5582

/-!
Combinatorial model of Definition 4.1 for arXiv 1512.08942v3.
A co-oriented front projection on a surface is encoded by crossings with local
cyclic order (disk neighborhoods, so non-orientable surfaces are allowed), arcs,
complementary regions as face incidences, and a co-orientation bit on each arc.
Inward, outward, adjacency, abutting a crossing, forward strand continuation, and
travel-relative co-orientations of crossing strands are derived from that data.

Side labels on each arc are an unordered coding of the two local sides: flipping
both labels of one arc together with its coorient bit and the spokeOut bits on its
spokes yields an equal geometric diagram. Comparisons of co-orientations therefore
use coorientInto against locally determined sectors, never raw coorient bits.
-/

inductive RegionLabel where
  | black
  | white
  | null
deriving DecidableEq

/-- Raw incidence data of a transverse co-oriented front on a surface.
    A single arc may meet the same crossing twice (e.g. figure-eight lobes), so
    spokeArc need not be injective. -/
structure CoorientedFrontDiagram where
  Crossing : Type
  Arc : Type
  Region : Type
  /-- Region on each of the two local sides of an arc. -/
  sideRegion : Arc → Bool → Region
  /-- Co-orientation selects the preferred side of each arc. -/
  coorient : Arc → Bool
  /-- Closed arc pieces that meet no crossing. -/
  isClosed : Arc → Prop
  /-- Four arcs around a crossing in local cyclic order. -/
  spokeArc : Crossing → Fin 4 → Arc
  /-- Outward direction bit of that spoke along its arc. -/
  spokeOut : Crossing → Fin 4 → Bool
  /-- Region filling the sector between spoke i and spoke i+1. -/
  sectorRegion : Crossing → Fin 4 → Region
  /-- Closed arcs never appear as spokes. -/
  closed_not_spoke : ∀ a, isClosed a → ∀ c i, spokeArc c i ≠ a
  /-- Non-closed arcs appear as exactly two spokes (possibly at the same crossing). -/
  open_two_ends :
    ∀ a, ¬ isClosed a →
      ∃ c₁ : Crossing, ∃ i₁ : Fin 4, ∃ c₂ : Crossing, ∃ i₂ : Fin 4,
        (c₁ ≠ c₂ ∨ i₁ ≠ i₂) ∧
        spokeArc c₁ i₁ = a ∧ spokeArc c₂ i₂ = a ∧
        (∀ c i, spokeArc c i = a → (c = c₁ ∧ i = i₁) ∨ (c = c₂ ∧ i = i₂))
  /-- Sector between spoke i and i+1 equals the side of spoke i opposite the outward bit
      when the local cyclic order is counterclockwise: traveling out along spoke i, the
      counterclockwise sector is the side whose index is not spokeOut. -/
  sector_on_left_of_out :
    ∀ c i, sideRegion (spokeArc c i) (! (spokeOut c i)) = sectorRegion c i
  /-- The same sector equals the side of spoke i+1 indexed by its outward bit. -/
  sector_on_right_of_next :
    ∀ c i, sideRegion (spokeArc c (i + 1)) (spokeOut c (i + 1)) = sectorRegion c i
  /-- Every region appears as some side of some arc. -/
  region_surjective : ∀ r, ∃ a s, sideRegion a s = r
  /-- The two spokes of an open arc have opposite outward bits, so side labels are
      coherent with a single direction of travel along the arc. -/
  open_arc_out_opposite :
    ∀ a c₁ i₁ c₂ i₂,
      ¬ isClosed a →
        spokeArc c₁ i₁ = a →
          spokeArc c₂ i₂ = a →
            (c₁ ≠ c₂ ∨ i₁ ≠ i₂) →
              spokeOut c₁ i₁ ≠ spokeOut c₂ i₂
  /-- Co-orientation is continuous through a crossing along the immersed strand:
      preferred side stays on the traveler's left when arriving on spoke i and
      leaving on spoke i+2. -/
  strand_coorient_through :
    ∀ c i,
      sideRegion (spokeArc c i) (coorient (spokeArc c i)) = sectorRegion c (i + 3) ↔
        sideRegion (spokeArc c (i + 2)) (coorient (spokeArc c (i + 2))) =
          sectorRegion c (i + 2)

/-- Co-orientation of arc a points into region r. -/
def coorientInto (D : CoorientedFrontDiagram) (a : D.Arc) (r : D.Region) : Prop :=
  D.sideRegion a (D.coorient a) = r

/-- Boundary of r is co-oriented inward: every incident arc side is the preferred side. -/
def boundaryInward (D : CoorientedFrontDiagram) (r : D.Region) : Prop :=
  ∀ a s, D.sideRegion a s = r → D.coorient a = s

/-- Boundary of r is co-oriented outward. -/
def boundaryOutward (D : CoorientedFrontDiagram) (r : D.Region) : Prop :=
  ∀ a s, D.sideRegion a s = r → D.coorient a ≠ s

/-- Region r meets arc a along a one-dimensional border. -/
def incidentArc (D : CoorientedFrontDiagram) (r : D.Region) (a : D.Arc) : Prop :=
  ∃ s, D.sideRegion a s = r

/-- Two regions share a one-dimensional border. -/
def sharesBorder (D : CoorientedFrontDiagram) (r₁ r₂ : D.Region) : Prop :=
  ∃ a, ∃ s, D.sideRegion a s = r₁ ∧ D.sideRegion a (! s) = r₂

/-- Region r abuts crossing c: some sector at c equals r. -/
def abutsCrossing (D : CoorientedFrontDiagram) (r : D.Region) (c : D.Crossing) : Prop :=
  ∃ i, D.sectorRegion c i = r

/-- Along the boundary of r, co-orientations alternate inward and outward at each crossing. -/
def nullAlternates (D : CoorientedFrontDiagram) (r : D.Region) : Prop :=
  ∀ c, abutsCrossing D r c →
    ∀ i : Fin 4, D.sectorRegion c i = r →
      coorientInto D (D.spokeArc c i) r ≠
        coorientInto D (D.spokeArc c (i + 1)) r

/-- Labelling of complementary regions satisfying Definition 4.1. -/
def IsAlternatingColoring (D : CoorientedFrontDiagram) (lab : D.Region → RegionLabel) : Prop :=
  (∀ r, lab r = RegionLabel.black → boundaryInward D r) ∧
  (∀ r, lab r = RegionLabel.white → boundaryOutward D r) ∧
  (∀ r, lab r = RegionLabel.null → nullAlternates D r) ∧
  (∀ r₁ r₂, lab r₁ = RegionLabel.black → lab r₂ = RegionLabel.white → ¬ sharesBorder D r₁ r₂) ∧
  (∀ r₁ r₂, lab r₁ = RegionLabel.null → lab r₂ = RegionLabel.null → r₁ ≠ r₂ →
      ¬ sharesBorder D r₁ r₂)

/-- First three bullet conditions of Definition 4.1 only. -/
def IsAlternatingColoring123 (D : CoorientedFrontDiagram) (lab : D.Region → RegionLabel) : Prop :=
  (∀ r, lab r = RegionLabel.black → boundaryInward D r) ∧
  (∀ r, lab r = RegionLabel.white → boundaryOutward D r) ∧
  (∀ r, lab r = RegionLabel.null → nullAlternates D r)

/-- Fourth bullet of Definition 4.1. -/
def AlternatingColoringCond4 (D : CoorientedFrontDiagram) (lab : D.Region → RegionLabel) : Prop :=
  (∀ r₁ r₂, lab r₁ = RegionLabel.black → lab r₂ = RegionLabel.white → ¬ sharesBorder D r₁ r₂) ∧
  (∀ r₁ r₂, lab r₁ = RegionLabel.null → lab r₂ = RegionLabel.null → r₁ ≠ r₂ →
      ¬ sharesBorder D r₁ r₂)

/-- Opposite spokes continue the same immersed strand through a crossing. -/
def throughSpoke (D : CoorientedFrontDiagram) (c : D.Crossing) (i : Fin 4) : D.Arc :=
  D.spokeArc c (i + 2)

/-- The opposite spoke of the same arc as spoke (c, i). -/
def IsOppositeSpoke (D : CoorientedFrontDiagram) (c : D.Crossing) (i : Fin 4)
    (c' : D.Crossing) (j : Fin 4) : Prop :=
  D.spokeArc c' j = D.spokeArc c i ∧ (c' ≠ c ∨ j ≠ i)

/-- Forward continuation along a strand: through-index (c, i) means arrival on spoke i
    and departure on spoke i+2. The next through-index is the opposite spoke of the
    leaving arc, so the walk does not bounce on the departure spoke.
    Starting at (c, i+2) instead of (c, i) runs the same branch backward; under
    strand_coorient_through the travel-relative bit reverses, so alternation is
    direction-independent. -/
def ForwardStrandStep (D : CoorientedFrontDiagram)
    (c : D.Crossing) (i : Fin 4) (c' : D.Crossing) (j : Fin 4) : Prop :=
  IsOppositeSpoke D c (i + 2) c' j

/--
Successive crossings along a strand, traveling forward: a finite walk whose consecutive
through-indices are related by ForwardStrandStep. Each recorded index is an arrival spoke.
-/
def StrandCrossingWalk (D : CoorientedFrontDiagram) : Type :=
  Σ n : ℕ, Fin (n + 1) → D.Crossing × Fin 4

def strandWalkForward (D : CoorientedFrontDiagram) (w : StrandCrossingWalk D) : Prop :=
  ∀ k : Fin w.1,
    ForwardStrandStep D (w.2 k.castSucc).1 (w.2 k.castSucc).2
      (w.2 k.succ).1 (w.2 k.succ).2

/--
Travel-relative co-orientation of the crossing strand when arriving on spoke i:
whether the transverse spoke i+1 is co-oriented into the CCW sector from spoke i.
Invariant under flipping the two side labels of any arc (with matching coorient/spokeOut).
For the reverse through-index i+2 the bit is negated when the two sides of the transverse
spoke are distinct regions, by strand_coorient_through.
-/
def crossingStrandRel (D : CoorientedFrontDiagram) (c : D.Crossing) (i : Fin 4) : Prop :=
  coorientInto D (D.spokeArc c (i + 1)) (D.sectorRegion c i)

/-- Successive crossing strands have alternating travel-relative co-orientations. -/
def SuccessiveCrossingStrandsAlternate (D : CoorientedFrontDiagram) : Prop :=
  ∀ w : StrandCrossingWalk D, strandWalkForward D w →
    ∀ k : Fin w.1,
      crossingStrandRel D (w.2 k.castSucc).1 (w.2 k.castSucc).2 ↔
        ¬ crossingStrandRel D (w.2 k.succ).1 (w.2 k.succ).2

/-- Open arcs joined by continuing through the opposite spoke at a crossing. -/
def openArcStep (D : CoorientedFrontDiagram) (a₁ a₂ : D.Arc) : Prop :=
  ∃ c i, D.spokeArc c i = a₁ ∧ throughSpoke D c i = a₂

/-- Symmetric open-arc adjacency. -/
def openArcAdj (D : CoorientedFrontDiagram) (a₁ a₂ : D.Arc) : Prop :=
  openArcStep D a₁ a₂ ∨ openArcStep D a₂ a₁

/--
One-component link:
- crossing-free circle: exactly one closed arc and no open arcs; or
- component with crossings: no closed arcs, and every pair of arcs related by the
  equivalence generated by through-crossing steps.
-/
def IsOneComponent (D : CoorientedFrontDiagram) : Prop :=
  (∃ a, D.isClosed a ∧ (∀ b, D.isClosed b → b = a) ∧ (∀ b, ¬ D.isClosed b → False)) ∨
  ((∀ a, ¬ D.isClosed a) ∧ ∀ a₁ a₂ : D.Arc, Relation.EqvGen (openArcAdj D) a₁ a₂)

/-- Every complementary region abuts at least one crossing. -/
def EveryRegionAbutsCrossing (D : CoorientedFrontDiagram) : Prop :=
  ∀ r, ∃ c, abutsCrossing D r c

/-- Proposition 4.2. -/
def claim_1 : Prop :=
  ∀ D : CoorientedFrontDiagram,
    (∀ lab, IsAlternatingColoring D lab → SuccessiveCrossingStrandsAlternate D) ∧
    (IsOneComponent D → SuccessiveCrossingStrandsAlternate D →
      ∃ lab, IsAlternatingColoring D lab)

/-- Proposition 4.4: printed hypothesis only (every region abuts a crossing);
    both conclusions (uniqueness, and 123 ⇒ 4). -/
def claim_2 : Prop :=
  ∀ D : CoorientedFrontDiagram, EveryRegionAbutsCrossing D →
    (∀ lab₁ lab₂, IsAlternatingColoring D lab₁ → IsAlternatingColoring D lab₂ → lab₁ = lab₂) ∧
    (∀ lab, IsAlternatingColoring123 D lab → AlternatingColoringCond4 D lab)

end Audit.A5582
