import Mathlib
import Audit.A3500
import Audit.A3500s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s13

open Audit.A3500s13 Finset
abbrev Corner := CubeVertex 2
abbrev Leg := CubeVertex 1 → Corner
abbrev RootChoice := Fin 1 → Corner
def baseAt (a : Corner) : RootChoice := fun _ => a
def legTo (a b : Corner) : Leg := fun x => if x 0 then b else a

theorem roots : ThetaH = {baseAt va,baseAt vb,baseAt vc,baseAt vd} := by decide

theorem allOne (P : CubeVertex 1 → Prop) : (∀ u, P u) ↔ ∀ x : Bool, P (cv1 x) := by
  refine ⟨fun h x => h _, fun h u => ?_⟩
  have he : cv1 (u 0) = u := by funext i; fin_cases i; rfl
  rw [← he]; exact h _

theorem allLeg (P : Leg → Prop) : (∀ f, P f) ↔
    ∀ x y z w : Bool, P (legTo (cv2 x y) (cv2 z w)) := by
  refine ⟨fun h _ _ _ _ => h _,fun h f => ?_⟩
  have hc (u : Corner) : cv2 (u 0) (u 1) = u := by funext i; fin_cases i <;> rfl
  have he : legTo (f (cv1 false)) (f (cv1 true)) = f := by
    funext i
    revert i
    rw [allOne]
    intro b; cases b <;> rfl
  specialize h (f (cv1 false) 0) (f (cv1 false) 1) (f (cv1 true) 0) (f (cv1 true) 1)
  rwa [hc,hc,he] at h

theorem sidesA : FeasibleMaps (baseAt va) = {legTo va vb,legTo va vd} := by
  apply Finset.ext
  have h : ∀ f : Leg, ((∀ u v, Audit.A3500s13.hammingDist (f u) (f v) = Audit.A3500s13.hammingDist u v) ∧
      ∀ k, f (thetaFlag k) = baseAt va k) ↔ (f = legTo va vb ∨ f = legTo va vd) := by
    rw [allLeg]
    simp only [allOne]
    decide
  classical
  intro a
  simpa [FeasibleMaps,PreservesHamming] using h a

theorem pairA : PairCandidates (baseAt va) =
    {(legTo va vb,legTo va vd),(legTo va vd,legTo va vb)} := by
  unfold PairCandidates
  rw [sidesA]
  decide

theorem sidesB : FeasibleMaps (baseAt vb) = {legTo vb va,legTo vb vc} := by
  apply Finset.ext
  have h : ∀ f : Leg, ((∀ u v, Audit.A3500s13.hammingDist (f u) (f v) = Audit.A3500s13.hammingDist u v) ∧
      ∀ k, f (thetaFlag k) = baseAt vb k) ↔ (f = legTo vb va ∨ f = legTo vb vc) := by
    rw [allLeg]
    simp only [allOne]
    decide
  classical
  intro a
  simpa [FeasibleMaps,PreservesHamming] using h a

theorem pairB : PairCandidates (baseAt vb) =
    {(legTo vb va,legTo vb vc),(legTo vb vc,legTo vb va)} := by
  unfold PairCandidates
  rw [sidesB]
  decide

theorem sidesC : FeasibleMaps (baseAt vc) = {legTo vc vb,legTo vc vd} := by
  apply Finset.ext
  have h : ∀ f : Leg, ((∀ u v, Audit.A3500s13.hammingDist (f u) (f v) = Audit.A3500s13.hammingDist u v) ∧
      ∀ k, f (thetaFlag k) = baseAt vc k) ↔ (f = legTo vc vb ∨ f = legTo vc vd) := by
    rw [allLeg]
    simp only [allOne]
    decide
  classical
  intro a
  simpa [FeasibleMaps,PreservesHamming] using h a

theorem pairC : PairCandidates (baseAt vc) =
    {(legTo vc vb,legTo vc vd),(legTo vc vd,legTo vc vb)} := by
  unfold PairCandidates
  rw [sidesC]
  decide

theorem sidesD : FeasibleMaps (baseAt vd) = {legTo vd va,legTo vd vc} := by
  apply Finset.ext
  have h : ∀ f : Leg, ((∀ u v, Audit.A3500s13.hammingDist (f u) (f v) = Audit.A3500s13.hammingDist u v) ∧
      ∀ k, f (thetaFlag k) = baseAt vd k) ↔ (f = legTo vd va ∨ f = legTo vd vc) := by
    rw [allLeg]
    simp only [allOne]
    decide
  classical
  intro a
  simpa [FeasibleMaps,PreservesHamming] using h a

theorem pairD : PairCandidates (baseAt vd) =
    {(legTo vd va,legTo vd vc),(legTo vd vc,legTo vd va)} := by
  unfold PairCandidates
  rw [sidesD]
  decide

theorem edgesCount (H : Corner → Corner → Prop) [DecidableRel H] :
    OrientedEdgeCount H =
      ((univ : Finset (Corner × Corner)).filter (fun p => p.1 ≠ p.2 ∧ H p.1 p.2)).card := by
  unfold OrientedEdgeCount
  congr 2
  all_goals exact Subsingleton.elim _ _

local instance decH0 : DecidableRel H0Edge := by
  intro i j; unfold H0Edge; infer_instance
local instance decH1 : DecidableRel H1Edge := by
  intro i j; unfold H1Edge UnorderedPair; infer_instance
local instance decH2 : DecidableRel H2Edge := by
  intro i j; unfold H2Edge UnorderedPair; infer_instance
local instance decH3 : DecidableRel H3Edge := by
  intro i j; unfold H3Edge UnorderedPair; infer_instance
local instance decH4 : DecidableRel H4Edge := by
  intro i j; unfold H4Edge UnorderedPair; infer_instance
local instance decF0 : DecidableRel F0Edge := by
  intro i j; unfold F0Edge; infer_instance
local instance decF1 : DecidableRel F1Edge := by
  intro i j; unfold F1Edge UnorderedPair; infer_instance

local instance decCube : DecidableRel CubeAdj2 := by
  intro i j; unfold CubeAdj2 CubeAdj; infer_instance

theorem qcount : OrientedEdgeCount CubeAdj2 = 8 := by rw [edgesCount]; decide

def score (H : Corner → Corner → Prop) [DecidableRel H]
    (F G : CubeVertex 1 → CubeVertex 1 → Prop) [DecidableRel F] [DecidableRel G]
    (s : Finset (Leg × Leg)) : ℕ :=
  (s.filter (fun p =>
    (∀ i j : Bool, H (p.1 (cv1 i)) (p.1 (cv1 j)) ↔ F (cv1 i) (cv1 j)) ∧
    (∀ i j : Bool, H (p.2 (cv1 i)) (p.2 (cv1 j)) ↔ G (cv1 i) (cv1 j)))).card

theorem scoring (H : Corner → Corner → Prop) [DecidableRel H]
    (F G : CubeVertex 1 → CubeVertex 1 → Prop) [DecidableRel F] [DecidableRel G]
    (t : RootChoice) :
    (PairSuccess H F G t).card = score H F G (PairCandidates t) := by
  unfold PairSuccess score
  congr 1
  ext p
  simp only [mem_filter,InducedMatches,allOne]

def total (H : Corner → Corner → Prop) [DecidableRel H]
    (F G : CubeVertex 1 → CubeVertex 1 → Prop) [DecidableRel F] [DecidableRel G] : ℕ :=
  score H F G {(legTo va vb,legTo va vd),(legTo va vd,legTo va vb)} +
  score H F G {(legTo vb va,legTo vb vc),(legTo vb vc,legTo vb va)} +
  score H F G {(legTo vc vb,legTo vc vd),(legTo vc vd,legTo vc vb)} +
  score H F G {(legTo vd va,legTo vd vc),(legTo vd vc,legTo vd va)}

theorem average (H : Corner → Corner → Prop) [DecidableRel H]
    (F G : CubeVertex 1 → CubeVertex 1 → Prop) [DecidableRel F] [DecidableRel G] :
    AvgPairProb H F G = (total H F G : ℝ) / 8 := by
  have ra : baseAt va ∉ ({baseAt vb,baseAt vc,baseAt vd} : Finset RootChoice) := by decide
  have rb : baseAt vb ∉ ({baseAt vc,baseAt vd} : Finset RootChoice) := by decide
  have rc : baseAt vc ∉ ({baseAt vd} : Finset RootChoice) := by decide
  unfold AvgPairProb
  rw [roots,sum_insert ra,sum_insert rb,sum_insert rc,sum_singleton,card_insert_of_notMem ra,
    card_insert_of_notMem rb,card_insert_of_notMem rc,card_singleton]
  have pa : (PairCandidates (baseAt va)).card = 2 := by rw [pairA]; decide
  have pb : (PairCandidates (baseAt vb)).card = 2 := by rw [pairB]; decide
  have pc : (PairCandidates (baseAt vc)).card = 2 := by rw [pairC]; decide
  have pd : (PairCandidates (baseAt vd)).card = 2 := by rw [pairD]; decide
  simp only [PairProb, scoring,pa,pb,pc,pd]
  simp only [pairA,pairB,pairC,pairD,total,Nat.cast_add]
  norm_num
  ring

theorem row0 :
    OrientedEdgeCount H0Edge = 0 ∧
    total H0Edge F0Edge F0Edge = 8 ∧ total H0Edge F0Edge F1Edge = 0 ∧
    total H0Edge F1Edge F0Edge = 0 ∧ total H0Edge F1Edge F1Edge = 0 := by
  rw [edgesCount]; decide

theorem row1 :
    OrientedEdgeCount H1Edge = 2 ∧
    total H1Edge F0Edge F0Edge = 4 ∧ total H1Edge F0Edge F1Edge = 2 ∧
    total H1Edge F1Edge F0Edge = 2 ∧ total H1Edge F1Edge F1Edge = 0 := by
  rw [edgesCount]; decide

theorem row2 :
    OrientedEdgeCount H2Edge = 4 ∧
    total H2Edge F0Edge F0Edge = 0 ∧ total H2Edge F0Edge F1Edge = 4 ∧
    total H2Edge F1Edge F0Edge = 4 ∧ total H2Edge F1Edge F1Edge = 0 := by
  rw [edgesCount]; decide

theorem row3 :
    OrientedEdgeCount H3Edge = 4 ∧
    total H3Edge F0Edge F0Edge = 2 ∧ total H3Edge F0Edge F1Edge = 2 ∧
    total H3Edge F1Edge F0Edge = 2 ∧ total H3Edge F1Edge F1Edge = 2 := by
  rw [edgesCount]; decide

theorem row4 :
    OrientedEdgeCount H4Edge = 6 ∧
    total H4Edge F0Edge F0Edge = 0 ∧ total H4Edge F0Edge F1Edge = 2 ∧
    total H4Edge F1Edge F0Edge = 2 ∧ total H4Edge F1Edge F1Edge = 4 := by
  rw [edgesCount]; decide

theorem formulas (x y z : ℝ) :
    Value H0Edge x y z = 0 + x ∧
    Value H1Edge x y z = 1/4 + x/2 + y/2 ∧
    Value H2Edge x y z = 1/2 + y ∧
    Value H3Edge x y z = 1/2 + x/4 + y/2 + z/4 ∧
    Value H4Edge x y z = 3/4 + y/2 + z/2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨he,ha,hb,hc,hd⟩ := row0
    simp only [Value,Density,EdgeCount,Q2EdgeCount,cH,average,he,qcount,ha,hb,hc,hd]
    push_cast
    ring
  · obtain ⟨he,ha,hb,hc,hd⟩ := row1
    simp only [Value,Density,EdgeCount,Q2EdgeCount,cH,average,he,qcount,ha,hb,hc,hd]
    push_cast
    ring
  · obtain ⟨he,ha,hb,hc,hd⟩ := row2
    simp only [Value,Density,EdgeCount,Q2EdgeCount,cH,average,he,qcount,ha,hb,hc,hd]
    push_cast
    ring
  · obtain ⟨he,ha,hb,hc,hd⟩ := row3
    simp only [Value,Density,EdgeCount,Q2EdgeCount,cH,average,he,qcount,ha,hb,hc,hd]
    push_cast
    ring
  · obtain ⟨he,ha,hb,hc,hd⟩ := row4
    simp only [Value,Density,EdgeCount,Q2EdgeCount,cH,average,he,qcount,ha,hb,hc,hd]
    push_cast
    ring

theorem solution : Audit.A3500.claim_13 ↔ Audit.A3500s13.claim_1 := by
  constructor
  · intro h
    refine ⟨formulas,by norm_num [PSD2],?_⟩
    obtain ⟨ha,hb,hc,hd,he⟩ := formulas (2/3) (-1/3) (1/6)
    rw [MaxValue,MaxFive,ha,hb,hc,hd,he]
    apply le_antisymm
    · simpa only [Audit.A3500.claim_13,max_le_iff,and_assoc,neg_div] using h
    · have ha' : (2:ℝ)/3 ≤ 0+2/3 := by simp
      exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left ha')))
  · rintro ⟨ht,_,hm⟩
    obtain ⟨ha,hb,hc,hd,he⟩ := ht (2/3) (-1/3) (1/6)
    rw [MaxValue,MaxFive,ha,hb,hc,hd,he] at hm
    simpa only [Audit.A3500.claim_13,max_le_iff,and_assoc,neg_div] using hm.le

end Sub.S3500s13
