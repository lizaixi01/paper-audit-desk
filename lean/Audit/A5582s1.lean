import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5582s1

/-!
Proposition 4.2 of the paper Cluster varieties from Legendrian knots
(Section 4, Alternating Legendrians, after Definition 4.1).

The statement concerns the front projection of a Legendrian link in the
cocircle bundle of a surface together with an alternating coloring of its
regions.  The front projection is encoded as a finite combinatorial map:
a set of half-edges with a four-fold rotation around each crossing and an
involution pairing the two ends of each arc.  Regions are the faces, and a
co-orientation is recorded on each arc by which of its two sides it points
to.
-/

/- Label of a region of the complement of the front projection. -/
inductive A5582Color : Type
  | black : A5582Color
  | white : A5582Color
  | null : A5582Color
  deriving DecidableEq

/- Combinatorial data of the front projection of a Legendrian link:
crossings, arcs between crossings and regions, together with co-orientations.
`rot` is the cyclic order of the half-edges around a crossing and `twin`
exchanges the two half-edges of an arc.  `regionOf h` is the region on the
left of `h` and `co h = true` means the co-orientation points into that left
region. -/
structure A5582Diagram where
  Region : Type
  Crossing : Type
  HE : Type
  regFintype : Fintype Region
  crossFintype : Fintype Crossing
  heFintype : Fintype HE
  heDec : DecidableEq HE
  vertex : HE → Crossing
  rot : HE → HE
  rot_vertex : ∀ h : HE, vertex (rot h) = vertex h
  rot_four : ∀ h : HE, rot (rot (rot (rot h))) = h
  rot_ne : ∀ h : HE, rot h ≠ h
  rot_two : ∀ h : HE, rot (rot h) ≠ h
  twin : HE → HE
  twin_twin : ∀ h : HE, twin (twin h) = h
  twin_ne : ∀ h : HE, twin h ≠ h
  regionOf : HE → Region
  regionOf_twin_ne : ∀ h : HE, regionOf h ≠ regionOf (twin h)
  regionOf_rot_twin : ∀ h : HE, regionOf (rot (twin h)) = regionOf h
  regionOf_surj : ∀ R : Region, ∃ h : HE, regionOf h = R
  co : HE → Bool
  co_twin : ∀ h : HE, co (twin h) = !(co h)
  co_rot_two : ∀ h : HE, co (rot (rot h)) = !(co h)

/- The arc of `h` has region `R` on one of its two sides. -/
def A5582Borders (D : A5582Diagram) (h : D.HE) (R : D.Region) : Prop :=
  D.regionOf h = R ∨ D.regionOf (D.twin h) = R

/- The co-orientation of the arc of `h` points into the region `R`. -/
def A5582PointsInto (D : A5582Diagram) (h : D.HE) (R : D.Region) : Prop :=
  (D.regionOf h = R ∧ D.co h = true) ∨ (D.regionOf (D.twin h) = R ∧ D.co h = false)

/- The boundary of `R` is co-oriented inward. -/
def A5582Black (D : A5582Diagram) (R : D.Region) : Prop :=
  ∀ h : D.HE, D.regionOf h = R → D.co h = true

/- The boundary of `R` is co-oriented outward. -/
def A5582White (D : A5582Diagram) (R : D.Region) : Prop :=
  ∀ h : D.HE, D.regionOf h = R → D.co h = false

/- The boundary of `R` has co-orientations alternating between inward and
outward at each crossing.  A passage of the boundary through a crossing is a
pair of consecutive half-edges `g`, `rot g` of the boundary walk, with `R` on
the right of `g` and on the left of `rot g`. -/
def A5582Null (D : A5582Diagram) (R : D.Region) : Prop :=
  ∀ g : D.HE, D.regionOf (D.twin g) = R → D.regionOf (D.rot g) = R →
    (A5582PointsInto D g R ↔ ¬ A5582PointsInto D (D.rot g) R)
/- No black region shares a one-dimensional border with a white region. -/

def A5582NoBlackWhite (D : A5582Diagram) : Prop :=
  ∀ h : D.HE, ¬(A5582Black D (D.regionOf h) ∧ A5582White D (D.regionOf (D.twin h)))

/- No null region shares a one-dimensional border with another null region. -/
def A5582NoNullNull (D : A5582Diagram) : Prop :=
  ∀ h : D.HE, ¬(A5582Null D (D.regionOf h) ∧ A5582Null D (D.regionOf (D.twin h)))

/- An alternating coloring: black regions are co-oriented inward, white ones
outward, null ones alternate, and the two forbidden borders do not occur. -/
def A5582AlternatingColoring (D : A5582Diagram) (col : D.Region → A5582Color) : Prop :=
  (∀ R : D.Region, col R = A5582Color.black → A5582Black D R) ∧
  (∀ R : D.Region, col R = A5582Color.white → A5582White D R) ∧
  (∀ R : D.Region, col R = A5582Color.null → A5582Null D R) ∧
  A5582NoBlackWhite D ∧ A5582NoNullNull D

/- Follow a strand through a crossing and along the next arc. -/
def A5582StrandStep (D : A5582Diagram) (h : D.HE) : D.HE :=
  D.twin (D.rot (D.rot h))

/- The link has a single component: the half-edges form one orbit under the
crossing pairing and the arc pairing. -/
def A5582ComponentStep (D : A5582Diagram) (x y : D.HE) : Prop :=
  y = D.rot (D.rot x) ∨ y = D.twin x

def A5582OneComponent (D : A5582Diagram) : Prop :=
  ∀ h h' : D.HE, Relation.ReflTransGen (A5582ComponentStep D) h h'
/- Following a strand, the successive crossing strands have alternating
co-orientations.  Entering a crossing along `h`, the crossing strand is the
one through `rot h` and `rot (rot (rot h))`, and its co-orientation agrees with
the direction of travel exactly when `co (rot h)` is true. -/

def A5582AlternatesAlongStrands (D : A5582Diagram) : Prop :=
  ∀ h : D.HE, D.co (D.rot h) ≠ D.co (D.rot (A5582StrandStep D h))

/- Proposition 4.2: a link with an alternating coloring has alternating
co-orientations along its strands, and for a one-component link this
condition is sufficient for the existence of an alternating coloring. -/
def claim_1 : Prop :=
  ∀ D : A5582Diagram,
    (∀ col : D.Region → A5582Color, A5582AlternatingColoring D col → A5582AlternatesAlongStrands D) ∧
    (A5582OneComponent D → A5582AlternatesAlongStrands D →
      ∃ col : D.Region → A5582Color, A5582AlternatingColoring D col)

end Audit.A5582s1
