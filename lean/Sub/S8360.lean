import Mathlib
import Audit.A3024

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8360

open Audit.A3024

-- Section 4.2 leaves the 97-point example undrawn. This witness was
-- found by taking 24 translates of U and its half-turn. Equivalently,
-- start in a pair of triangular lattices whose directions are separated
-- by twice arcsin(1/sqrt(12)). Their four basis vectors in the integer
-- coordinates below are (-3,1,1,3), (-3,-1,-1,3), (3,1,-1,3), (3,-1,1,3).
-- In each frame the two diamonds share their first vertex. The integer
-- certificates check all eleven unit distances. Strict increase of the
-- sums of squared vertex numbers distinguishes the unordered sets.

open Finset
open scoped Classical

private abbrev Coord := ℤ × ℤ × ℤ × ℤ
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Coordinates are (a+b√33, c√3+d√11)/12. Writing the second
-- numerator as (3c+d√33)/√3 keeps all comparisons in Q(√33).
private noncomputable def realize (p : Coord) : Plane :=
  pt2 ((p.1 + (p.2.1:ℝ)*Real.sqrt 33)/12)
    ((3*(p.2.2.1:ℝ) + p.2.2.2*Real.sqrt 33)/(12*Real.sqrt 3))

private lemma separate33 {a b c d : ℤ}
    (h : (a:ℝ) + b*Real.sqrt 33 = c + d*Real.sqrt 33) : a = c ∧ b = d := by
  have irr : Irrational (Real.sqrt 33) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨m,hm⟩
      by_cases h : m ≤ 5 <;> nlinarith : ¬IsSquare (33:ℕ)))
  have hbd : b = d := by
    by_contra hn
    apply irr.ne_rational (c-a) (b-d)
    have hne : ((b-d:ℤ):ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn
    rw [eq_div_iff hne]
    push_cast
    linarith
  subst d
  exact ⟨by exact_mod_cast add_right_cancel h,rfl⟩

private lemma realize_inj : Function.Injective realize := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  unfold realize at h
  obtain ⟨hx,hy⟩ := pt2_ext_iff.mp h
  have hx' := (div_left_inj₀ (by norm_num : (12:ℝ) ≠ 0)).mp hx
  have hy' := (div_left_inj₀ (by positivity : (12:ℝ)*Real.sqrt 3 ≠ 0)).mp hy
  obtain ⟨ha,hb⟩ := separate33 (a := a) (c := a') (b := b) (d := b') hx'
  obtain ⟨hc,hd⟩ := separate33 (a := 3*c) (c := 3*c') (b := d) (d := d')
    (by push_cast; exact hy')
  have hcc : c = c' := by omega
  rw [ha,hb,hcc,hd]

private def unitPair (p q : Coord) : Bool :=
  let a := p.1-q.1
  let b := p.2.1-q.2.1
  let c := p.2.2.1-q.2.2.1
  let d := p.2.2.2-q.2.2.2
  (a*a+33*b*b+3*c*c+11*d*d == 144) && (a*b+c*d == 0)

private lemma unit_sound (p q : Coord) (h : unitPair p q = true) :
    dist (realize p) (realize q) = 1 := by
  simp only [unitPair,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hn,hi⟩ := h
  have ha := congrArg (Int.cast : ℤ → ℝ) hn
  have hb := congrArg (Int.cast : ℤ → ℝ) hi
  push_cast at ha hb
  unfold realize
  rw [dist_pt2_eq_one_iff,← sub_div,← sub_div,div_pow,div_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  linear_combination 1/144 * ha + Real.sqrt 33/72 * hb +
    (((p.2.1:ℝ)-q.2.1)^2/144 + ((p.2.2.2:ℝ)-q.2.2.2)^2/432) * hh

-- The 97 integer coordinate records are in lexicographic order.
private def points97 : Array Coord := #[
    (-12,0,0,0),(-9,-1,-3,3),(-9,-1,-1,-3),(-9,-1,1,3),
    (-9,-1,3,-3),(-9,1,-3,-3),(-9,1,-1,3),(-9,1,1,-3),
    (-6,-2,-4,0),(-6,-2,0,0),(-6,-2,4,0),(-6,0,-6,0),
    (-6,0,-2,0),(-6,0,0,-6),(-6,0,2,0),(-6,0,6,0),
    (-6,2,-4,0),(-6,2,0,0),(-6,2,4,0),(-3,-3,-3,3),
    (-3,-3,-1,-3),(-3,-3,1,3),(-3,-3,3,-3),(-3,-1,-5,3),
    (-3,-1,-3,-3),(-3,-1,-1,3),(-3,-1,1,-3),(-3,-1,3,3),
    (-3,-1,5,-3),(-3,1,-5,-3),(-3,1,-3,3),(-3,1,-1,-3),
    (-3,1,1,3),(-3,1,3,-3),(-3,1,5,3),(-3,3,-3,-3),
    (-3,3,-1,3),(-3,3,1,-3),(0,-4,0,0),(0,-2,-6,0),
    (0,-2,-2,0),(0,-2,0,-6),(0,-2,2,0),(0,-2,6,0),
    (0,0,-4,0),(0,0,-2,-6),(0,0,-2,6),(0,0,0,0),
    (0,0,2,-6),(0,0,2,6),(0,0,4,0),(0,2,-6,0),
    (0,2,-2,0),(0,2,0,-6),(0,2,2,0),(0,4,0,0),
    (3,-3,-3,-3),(3,-3,-1,3),(3,-3,1,-3),(3,-3,3,3),
    (3,-1,-5,-3),(3,-1,-3,3),(3,-1,-1,-3),(3,-1,1,3),
    (3,-1,3,-3),(3,-1,5,3),(3,1,-5,3),(3,1,-3,-3),
    (3,1,-1,3),(3,1,1,-3),(3,1,3,3),(3,1,5,-3),
    (3,3,-3,3),(3,3,-1,-3),(3,3,1,3),(3,3,3,-3),
    (6,-2,-4,0),(6,-2,0,0),(6,-2,4,0),(6,0,-6,0),
    (6,0,-2,0),(6,0,0,-6),(6,0,0,6),(6,0,2,0),
    (6,0,6,0),(6,2,-4,0),(6,2,0,0),(6,2,4,0),
    (9,-1,-3,-3),(9,-1,-1,3),(9,-1,1,-3),(9,-1,3,3),
    (9,1,-3,3),(9,1,-1,-3),(9,1,1,3),(9,1,3,-3),
    (12,0,0,0)]

private def place97 (i : Fin 97) : Coord := points97.getD i.val (0,0,0,0)

-- Each row gives x, a, b, y, c, d, z in that order.
private def frames78 : Array (Fin 7 → Fin 97) := #[
    ![9,26,14,33,2,12,5],![17,12,31,24,14,7,4],![17,6,12,1,32,14,27],![13,7,2,0,31,26,47],
    ![20,26,9,14,24,40,44],![19,40,25,47,8,23,11],![30,23,44,39,25,12,9],![22,28,10,15,26,42,47],
    ![21,42,27,50,9,25,12],![31,12,24,8,47,26,42],![32,25,47,40,27,14,10],![33,14,26,9,50,28,43],
    ![24,31,12,17,29,44,51],![24,12,8,1,44,40,61],![25,47,32,54,12,30,16],![26,33,14,18,31,47,52],
    ![35,16,29,11,52,31,47],![36,30,52,44,32,17,14],![25,40,47,62,9,12,2],![26,14,9,3,47,42,63],
    ![37,17,31,12,54,33,50],![27,42,50,64,10,14,4],![30,44,52,67,12,16,5],![31,17,12,6,52,47,68],
    ![32,47,54,69,14,17,7],![38,42,21,27,40,57,61],![38,58,42,64,20,40,24],![47,40,62,56,42,26,22],
    ![47,25,40,19,63,42,59],![40,47,25,32,44,61,66],![40,62,47,69,24,44,29],![41,26,20,9,62,58,77],
    ![41,48,26,33,45,62,67],![52,44,67,60,47,31,26],![52,30,44,23,68,47,63],![42,50,27,34,47,63,68],
    ![42,64,50,71,26,47,31],![53,31,45,24,69,48,64],![54,47,69,62,50,33,28],![54,32,47,25,70,50,65],
    ![45,31,24,12,67,62,80],![46,61,68,80,25,30,12],![47,62,69,81,26,31,13],![48,33,26,14,69,64,83],
    ![49,63,70,83,27,32,14],![47,69,54,75,31,52,35],![55,52,73,67,54,37,33],![55,36,52,30,74,54,70],
    ![53,37,31,17,73,69,86],![56,62,40,47,60,76,79],![57,77,63,83,40,61,44],![67,44,60,39,80,62,77],
    ![61,76,80,88,40,44,24],![58,64,42,50,62,77,80],![68,61,80,76,63,47,42],![62,47,40,25,80,77,89],
    ![59,78,65,84,42,63,47],![69,47,62,40,83,64,78],![63,77,83,90,42,47,26],![70,63,83,77,65,50,43],
    ![64,50,42,27,83,78,91],![61,80,68,86,44,66,51],![62,69,47,54,67,80,85],![67,52,44,30,85,80,92],
    ![72,66,85,79,68,52,47],![63,83,70,87,47,68,52],![68,80,86,93,47,52,31],![73,52,67,44,86,69,83],
    ![69,54,47,32,86,83,94],![74,68,86,80,70,54,50],![70,83,87,95,50,54,33],![75,54,69,47,87,71,84],
    ![81,69,62,47,93,90,96],![82,89,94,96,63,68,47],![77,83,63,70,80,89,92],![77,90,83,95,62,80,67],
    ![86,80,93,88,83,69,64],![86,68,80,61,94,83,91]]

private def frame (i : Fin 78) : Fin 7 → Fin 97 := frames78.getD i.val (fun _ => 0)

private def indexSet (i : Fin 78) : Finset (Fin 97) := univ.image (frame i)

private def pointScore (p : Coord) : ℤ := 1000000*p.1 + 10000*p.2.1 + 100*p.2.2.1 + p.2.2.2

private def frameScore (i : Fin 78) : ℕ := ∑ j ∈ indexSet i, j.val^2

private lemma ordered_points : StrictMono (fun i : Fin 97 => pointScore (place97 i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private lemma ordered_frames : StrictMono frameScore := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private lemma size_frames : ∀ i : Fin 78, (indexSet i).card = 7 := by
  decide +kernel

private def check_frame (i : Fin 78) : Bool :=
  let g := fun j k => unitPair (place97 (frame i j)) (place97 (frame i k))
  g 0 1 && g 0 2 && g 1 2 && g 1 3 && g 2 3 &&
  g 0 4 && g 0 5 && g 4 5 && g 4 6 && g 5 6 && g 3 6

private lemma all_frames : ∀ i : Fin 78, check_frame i = true := by
  decide +kernel

private noncomputable def node97 (i : Fin 97) := realize (place97 i)
private noncomputable def tile78 (i : Fin 78) := (indexSet i).image node97

private lemma node_inj : Function.Injective node97 := by
  intro i j he
  exact ordered_points.injective (congrArg pointScore (realize_inj he))

private lemma tile_inj : Function.Injective tile78 := by
  intro i j he
  have hi : indexSet i = indexSet j := image_injective node_inj he
  exact ordered_frames.injective (congrArg (fun X : Finset (Fin 97) => ∑ k ∈ X, k.val^2) hi)

private lemma tile_ok (i : Fin 78) : IsMoserSpindleSet (tile78 i) := by
  have hf : Function.Injective (frame i) := by
    have hh : Set.InjOn (frame i) ((univ : Finset (Fin 7)) : Set (Fin 7)) := by
      apply card_image_iff.mp
      rw [card_univ,Fintype.card_fin]
      exact size_frames i
    exact fun x y h => hh (mem_univ x) (mem_univ y) h
  let w := node97 ∘ frame i
  have hw : Function.Injective w := node_inj.comp hf
  refine ⟨?_,w 0,w 1,w 2,w 3,w 4,w 5,w 6,?_,?_⟩
  · unfold tile78
    rw [card_image_of_injective _ node_inj,size_frames]
  · have h := all_frames i
    simp only [check_frame,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h12⟩,h13⟩,h23⟩,h04⟩,h05⟩,h45⟩,h46⟩,h56⟩,h36⟩ := h
    exact ⟨unit_sound _ _ h01,
      unit_sound _ _ h02,
      unit_sound _ _ h12,
      unit_sound _ _ h13,
      unit_sound _ _ h23,
      unit_sound _ _ h04,
      unit_sound _ _ h05,
      unit_sound _ _ h45,
      unit_sound _ _ h46,
      unit_sound _ _ h56,
      unit_sound _ _ h36,
      hw.ne (by decide : (1:Fin 7) ≠ 2),
      hw.ne (by decide : (4:Fin 7) ≠ 5),
      hw.ne (by decide : (0:Fin 7) ≠ 3),
      hw.ne (by decide : (0:Fin 7) ≠ 6),
      hw.ne (by decide : (3:Fin 7) ≠ 6),
      hw.ne (by decide : (1:Fin 7) ≠ 4),
      hw.ne (by decide : (1:Fin 7) ≠ 5),
      hw.ne (by decide : (2:Fin 7) ≠ 4),
      hw.ne (by decide : (2:Fin 7) ≠ 5)⟩
  · have h7 : (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
    unfold tile78 indexSet
    rw [image_image,h7]
    simp only [image_insert,image_singleton,w]

theorem prove_claim_11 : Audit.A3024.claim_11 := by
  refine ⟨univ.image node97,univ.image tile78,?_,?_,?_⟩
  · rw [card_image_of_injective _ node_inj,card_univ,Fintype.card_fin]
  · rw [card_image_of_injective _ tile_inj,card_univ,Fintype.card_fin]
  intro S hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  exact ⟨image_subset_image (subset_univ _),tile_ok i⟩

end Sub.S8360
