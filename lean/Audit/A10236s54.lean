import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s54

structure Table4Row where
  p : ℕ
  n : ℕ
  rho : ℚ
  sisRate : ℚ
  lassoRate : ℚ
  isisRate : ℚ
  initialSISTarget : ℕ
  initialISISTarget : ℕ
  sisSelected : ℕ
  lassoSelected : ℕ
  isisSelected : ℕ
  dataSets : ℕ

def mkTable4Row (p n : ℕ) (rho sisRate lassoRate isisRate : ℚ) : Table4Row :=
  { p := p
    n := n
    rho := rho
    sisRate := sisRate
    lassoRate := lassoRate
    isisRate := isisRate
    initialSISTarget := n
    initialISISTarget := n
    sisSelected := n - 1
    lassoSelected := n - 1
    isisSelected := n - 1
    dataSets := 200 }

def table4Rows : List Table4Row :=
  [ mkTable4Row 100 20 (0 : ℚ) ((755 : ℚ) / 1000) ((970 : ℚ) / 1000) 1
  , mkTable4Row 100 20 ((1 : ℚ) / 10) ((855 : ℚ) / 1000) ((990 : ℚ) / 1000) 1
  , mkTable4Row 100 20 ((1 : ℚ) / 2) ((690 : ℚ) / 1000) ((985 : ℚ) / 1000) 1
  , mkTable4Row 100 20 ((9 : ℚ) / 10) ((670 : ℚ) / 1000) ((870 : ℚ) / 1000) 1
  , mkTable4Row 100 50 (0 : ℚ) 1 1 1
  , mkTable4Row 100 50 ((1 : ℚ) / 10) 1 1 1
  , mkTable4Row 100 50 ((1 : ℚ) / 2) 1 1 1
  , mkTable4Row 100 50 ((9 : ℚ) / 10) 1 1 1
  , mkTable4Row 1000 20 (0 : ℚ) ((205 : ℚ) / 1000) ((340 : ℚ) / 1000) 1
  , mkTable4Row 1000 20 ((1 : ℚ) / 10) ((255 : ℚ) / 1000) ((555 : ℚ) / 1000) 1
  , mkTable4Row 1000 20 ((1 : ℚ) / 2) ((145 : ℚ) / 1000) ((556 : ℚ) / 1000) 1
  , mkTable4Row 1000 20 ((9 : ℚ) / 10) ((85 : ℚ) / 1000) ((220 : ℚ) / 1000) 1
  , mkTable4Row 1000 50 (0 : ℚ) ((990 : ℚ) / 1000) 1 1
  , mkTable4Row 1000 50 ((1 : ℚ) / 10) ((960 : ℚ) / 1000) 1 1
  , mkTable4Row 1000 50 ((1 : ℚ) / 2) ((870 : ℚ) / 1000) 1 1
  , mkTable4Row 1000 50 ((9 : ℚ) / 10) ((860 : ℚ) / 1000) 1 1
  , mkTable4Row 1000 70 (0 : ℚ) 1 1 1
  , mkTable4Row 1000 70 ((1 : ℚ) / 10) ((995 : ℚ) / 1000) 1 1
  , mkTable4Row 1000 70 ((1 : ℚ) / 2) ((97 : ℚ) / 100) 1 1
  , mkTable4Row 1000 70 ((9 : ℚ) / 10) ((97 : ℚ) / 100) 1 1 ]

def admissiblePN (p n : ℕ) : Prop :=
  (p = 100 ∧ (n = 20 ∨ n = 50)) ∨
    (p = 1000 ∧ (n = 20 ∨ n = 50 ∨ n = 70))

def admissibleRho (rho : ℚ) : Prop :=
  rho = 0 ∨ rho = (1 : ℚ) / 10 ∨ rho = (1 : ℚ) / 2 ∨ rho = (9 : ℚ) / 10

def Mstar (p : ℕ) (beta : Fin p → ℚ) : Set (Fin p) :=
  {i | beta i ≠ 0}

def exampleISigma (p : ℕ) (rho : ℚ) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => if i = j then 1 else rho

def exampleIBeta (p : ℕ) : Fin p → ℚ :=
  fun i => if i.val < 3 then 5 else 0

def exampleITrueModel (p : ℕ) : Set (Fin p) :=
  Mstar p (exampleIBeta p)

def exampleINoiseMean : ℚ := 0

def exampleINoiseVariance : ℚ := 1

structure PaperConvention where
  centerEachInputVariable : Bool
  scaleEachPredictorSampleSdToOne : Bool

def paperConvention : PaperConvention :=
  { centerEachInputVariable := true
    scaleEachPredictorSampleSdToOne := true }

inductive ExampleIPredictorLaw where
  | centeredMultivariateNormal

inductive ExampleINoiseLaw where
  | independentStandardNormal

def exampleIPredictorLaw : ExampleIPredictorLaw :=
  ExampleIPredictorLaw.centeredMultivariateNormal

def exampleINoiseLaw : ExampleINoiseLaw :=
  ExampleINoiseLaw.independentStandardNormal

inductive ISISStepRule where
  | sisScadFloorNOverLogNAndLargestIfNeeded

def exampleISISStepRule : ISISStepRule :=
  ISISStepRule.sisScadFloorNOverLogNAndLargestIfNeeded

def claim_1 : Prop :=
  table4Rows.length = 20 ∧
  (∀ r ∈ table4Rows,
    admissiblePN r.p r.n ∧
    admissibleRho r.rho ∧
    r.dataSets = 200 ∧
    r.initialSISTarget = r.n ∧
    r.initialISISTarget = r.n ∧
    r.sisSelected = r.n - 1 ∧
    r.lassoSelected = r.n - 1 ∧
    r.isisSelected = r.n - 1) ∧
  (∀ r ∈ table4Rows,
    (∀ i : Fin r.p, exampleISigma r.p r.rho i i = 1) ∧
    (∀ i j : Fin r.p, i ≠ j → exampleISigma r.p r.rho i j = r.rho) ∧
    (∀ i : Fin r.p, i.val < 3 → exampleIBeta r.p i = 5) ∧
    (∀ i : Fin r.p, 3 ≤ i.val → exampleIBeta r.p i = 0) ∧
    (∀ i : Fin r.p, i ∈ exampleITrueModel r.p ↔ i.val < 3)) ∧
  paperConvention.centerEachInputVariable = true ∧
  paperConvention.scaleEachPredictorSampleSdToOne = true ∧
  exampleINoiseMean = 0 ∧
  exampleINoiseVariance = 1 ∧
  exampleIPredictorLaw = ExampleIPredictorLaw.centeredMultivariateNormal ∧
  exampleINoiseLaw = ExampleINoiseLaw.independentStandardNormal ∧
  exampleISISStepRule = ISISStepRule.sisScadFloorNOverLogNAndLargestIfNeeded

end Audit.A10236s54
