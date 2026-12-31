import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s60

structure MedianPair where
  modelSize : ℚ
  estimationError : ℚ

def sisScadSim1P1000 : MedianPair :=
  ⟨(15 : ℚ), (374 : ℚ) / 1000⟩

def sisScadSim1P20000 : MedianPair :=
  ⟨(37 : ℚ), (288 : ℚ) / 1000⟩

def sisScadSim2P1000S5 : MedianPair :=
  ⟨(21 : ℚ), (331 : ℚ) / 1000⟩

def sisScadSim2P1000S8 : MedianPair :=
  ⟨(18 : ℚ), (458 : ℚ) / 1000⟩

def sisScadSim2P20000 : MedianPair :=
  ⟨(36 : ℚ), (367 : ℚ) / 1000⟩

def isisScadSim1P1000 : MedianPair :=
  ⟨(13 : ℚ), (329 : ℚ) / 1000⟩

def isisScadSim1P20000 : MedianPair :=
  ⟨(31 : ℚ), (246 : ℚ) / 1000⟩

def isisScadSim2P1000S5 : MedianPair :=
  ⟨(11 : ℚ), (223 : ℚ) / 1000⟩

def isisScadSim2P1000S8 : MedianPair :=
  ⟨((27 : ℚ) / 2), (366 : ℚ) / 1000⟩

def isisScadSim2P20000 : MedianPair :=
  ⟨(27 : ℚ), (315 : ℚ) / 1000⟩

def claim_1 : Prop :=
  isisScadSim1P1000.modelSize = 13 ∧
  isisScadSim1P1000.estimationError = (329 : ℚ) / 1000 ∧
  isisScadSim2P1000S5.modelSize = 11 ∧
  isisScadSim2P1000S5.estimationError = (223 : ℚ) / 1000 ∧
  isisScadSim2P1000S8.modelSize = (27 : ℚ) / 2 ∧
  isisScadSim2P1000S8.estimationError = (366 : ℚ) / 1000 ∧
  isisScadSim1P20000.modelSize = 31 ∧
  isisScadSim1P20000.estimationError = (246 : ℚ) / 1000 ∧
  isisScadSim2P20000.modelSize = 27 ∧
  isisScadSim2P20000.estimationError = (315 : ℚ) / 1000 ∧
  isisScadSim1P1000.modelSize < sisScadSim1P1000.modelSize ∧
  isisScadSim1P1000.estimationError < sisScadSim1P1000.estimationError ∧
  isisScadSim2P1000S5.modelSize < sisScadSim2P1000S5.modelSize ∧
  isisScadSim2P1000S5.estimationError < sisScadSim2P1000S5.estimationError ∧
  isisScadSim2P1000S8.modelSize < sisScadSim2P1000S8.modelSize ∧
  isisScadSim2P1000S8.estimationError < sisScadSim2P1000S8.estimationError ∧
  isisScadSim1P20000.modelSize < sisScadSim1P20000.modelSize ∧
  isisScadSim1P20000.estimationError < sisScadSim1P20000.estimationError ∧
  isisScadSim2P20000.modelSize < sisScadSim2P20000.modelSize ∧
  isisScadSim2P20000.estimationError < sisScadSim2P20000.estimationError

end Audit.A10236s60
