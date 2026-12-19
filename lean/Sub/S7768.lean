import Mathlib
import Audit.A1772

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7768

open Audit.A1772

-- Entry E stores one assignment of lines in base seven. The digit at a
-- point not chosen in E is immaterial.
def encodedLines : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364, 0, 
   588, 1274, 609, 0, 0, 0, 2429, 0, 2695, 9898, 2723, 0, 0, 
   9968, 9968, 14994, 14994, 10192, 10213, 0, 0, 0, 33635, 0, 33908, 50715, 
   33929, 0, 34644, 0, 33978, 102116, 34202, 102116, 34223, 0, 48021, 110467, 36036, 
   0, 36309, 60319, 36330, 65170, 49050, 110810, 43582, 65415, 48608, 60613, 43827, 0, 
   0, 0, 235326, 0, 235543, 470841, 235571, 0, 237014, 472332, 235662, 0, 235886, 
   471870, 235907, 0, 244903, 0, 237727, 485247, 237944, 485247, 237972, 598192, 246618, 598213, 
   245266, 485590, 245490, 485590, 245511, 0, 0, 504231, 504231, 336385, 336385, 504455, 504476, 
   622888, 622889, 505946, 504574, 337414, 286307, 505484, 504819, 345744, 345745, 345765, 506632, 345989, 
   506856, 295568, 506877, 631806, 632493, 631827, 631827, 295911, 295911, 295911, 346353]

def assignedLine (E : Fin 128) (a : Fin 7) : Fin 7 :=
  ⟨(encodedLines[E.val]?.getD 0 / 7^a.val) % 7, Nat.mod_lt _ (by decide)⟩

theorem allAssignments :
    ∀ E : Fin 128, fanoSpanning E → validFanoMatching E (assignedLine E) := by
  unfold fanoSpanning validFanoMatching generatedLine chosenPoint
  decide +kernel

theorem prove_claim_1 : Audit.A1772.claim_1 := by
  intro E h
  exact ⟨assignedLine E, allAssignments E h⟩

end Sub.S7768
