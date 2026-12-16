import Audit.A4456
import Audit.A4456s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5471

open Audit.A4456 Audit.A4456s8 Finset
open scoped Classical

variable {Y : Type} [MetricSpace Y]

theorem in_cover [Nonempty Y] (s : ℝ) : s ∈ CoverExponents Y ↔ CoveringAtMost Y s := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C / (2:ℝ) ^ (-s),by positivity,fun r hr => ?_⟩
    obtain ⟨n,U,hb,hU,hd⟩ := h (r/2) (by positivity)
    let c : Fin n → Y := fun i => Classical.epsilon (fun y => y ∈ U i)
    refine ⟨univ.image c, fun y => ?_, ?_⟩
    · obtain ⟨i,hi⟩ := hU y
      have hc : c i ∈ U i := Classical.epsilon_spec (p := fun z => z ∈ U i) ⟨y,hi⟩
      exact ⟨c i,mem_image.mpr ⟨i,mem_univ i,rfl⟩,(hd i y hi _ hc).trans_lt (by linarith)⟩
    · have h1 : (univ.image c).card ≤ n := by simpa using (card_image_le (f:=c) (s:=univ))
      apply (Nat.cast_le.mpr h1).trans
      rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2)] at hb
      exact hb.trans_eq (by ring)
  · rintro ⟨C,hC,h⟩
    refine ⟨C / (2:ℝ) ^ (-s),by positivity,fun r hr => ?_⟩
    obtain ⟨S,hS,hb⟩ := h (r/2) (by positivity)
    let c : Fin S.card → Y := fun i => (S.equivFin.symm i).val
    refine ⟨S.card,fun i => Metric.ball (c i) (r/2), ?_, ?_, ?_⟩
    · rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2)] at hb
      exact hb.trans_eq (by ring)
    · intro y
      obtain ⟨x,hx,he⟩ := hS y
      refine ⟨S.equivFin ⟨x,hx⟩, ?_⟩
      simpa [c,Metric.mem_ball] using he
    · intro i x hx y hy
      have hx' := Metric.mem_ball.mp hx
      have hy' := Metric.mem_ball.mp hy
      exact (dist_triangle_right x y (c i)).trans (by linarith)

theorem nonempty_of_glb {d : ℝ} (h : IsGLB (CoverExponents Y) d) : Nonempty Y := by
  by_contra hn
  have hmem : d-1 ∈ CoverExponents Y := by
    refine ⟨1,one_pos,fun r hr => ⟨0,fun _ => ∅, ?_,fun x => (hn ⟨x⟩).elim,
      fun i => Fin.elim0 i⟩⟩
    positivity
  linarith [h.1 hmem]

theorem bdd_cover [Nonempty Y] : BddBelow (CoverExponents Y) := by
  refine ⟨0,fun s hs => ?_⟩
  by_contra! hn
  obtain ⟨C,hC,t⟩ := (in_cover s).mp hs
  let r : ℝ := (1 / (2*C)) ^ ((-s)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have hpow : r ^ (-s) = 1 / (2*C) := by
    unfold r
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : -s ≠ 0),Real.rpow_one]
  obtain ⟨S,hS,hb⟩ := t r hr
  obtain ⟨y,hy,_⟩ := hS (Classical.arbitrary Y)
  have hpos : 1 ≤ (S.card : ℝ) := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ⟨y,hy⟩)
  rw [hpow] at hb
  have h0 : C * (1 / (2*C)) = 1 / 2 := by field_simp
  linarith

theorem covers_eq [Nonempty Y] :
    CoveringDimension Y = sInf (CoverExponents Y) := by
  unfold CoveringDimension
  have q : {s : ℝ | CoveringAtMost Y s} = CoverExponents Y := Set.ext fun s => (in_cover s).symm
  rw [q]

theorem dim_of_glb [Nonempty Y] {d : ℝ} (h : IsGLB (CoverExponents Y) d) :
    CoveringDimension Y = d := by
  have hn : (CoverExponents Y).Nonempty := by
    by_contra h0
    have hh : d+1 ≤ d := h.2 (by rw [Set.not_nonempty_iff_eq_empty.mp h0]; simp)
    linarith
  rw [covers_eq]
  exact (isGLB_csInf hn bdd_cover).unique h

theorem solution : Audit.A4456.claim_8 ↔ Audit.A4456s8.claim_1 := by
  constructor
  · intro h Y _ d hd b r₀ hb hr₀
    have : Nonempty Y := nonempty_of_glb hd
    obtain ⟨r,hr,lt,n,hbnd,c,hc⟩ := h Y d b r₀ (dim_of_glb hd) hb hr₀
    have hi : Function.Injective c := by
      intro i j hij
      by_contra hn
      have hd' := hc i j hn
      rw [hij,dist_self] at hd'
      linarith
    refine ⟨r,⟨hr,lt⟩,univ.image c,by rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin], ?_⟩
    apply Set.pairwiseDisjoint_iff.mpr
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rintro ⟨z,hz,hz'⟩
    have h1 := Metric.mem_ball.mp hz
    have h2 := Metric.mem_ball.mp hz'
    by_contra he
    have h3 := hc i j (fun e => he (congrArg c e))
    linarith [dist_triangle_left (c i) (c j) z]
  · intro h Y _ _ d b r₀ hd hb hr₀
    by_cases hn : (CoverExponents Y).Nonempty
    · have hg : IsGLB (CoverExponents Y) d := by
        rw [← hd,covers_eq]
        exact isGLB_csInf hn bdd_cover
      obtain ⟨a,hba,had⟩ := exists_between hb
      have ha : 0 < a-b := by linarith
      let δ : ℝ := ((2:ℝ) ^ (-b)) ^ ((a-b)⁻¹)
      have hδ : 0 < δ := by unfold δ; positivity
      obtain ⟨r,⟨hr,hrs⟩,S,hS,ht⟩ := h Y d hg a (min r₀ δ) had (lt_min hr₀ hδ)
      have hsc : r ^ (a-b) ≤ (2:ℝ) ^ (-b) := by
        apply (Real.rpow_le_rpow hr.le (lt_min_iff.mp hrs).2.le ha.le).trans_eq
        unfold δ
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ ha.ne', Real.rpow_one]
      have hc : (r/2) ^ (-b) ≤ r ^ (-a) := by
        rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by positivity)]
        calc
          _ = r ^ (-a) * r ^ (a-b) := by rw [← Real.rpow_add hr]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left hsc (by positivity)
      let e := S.equivFin.symm
      have hr0 := (lt_min_iff.mp hrs).1
      refine ⟨r/2,by positivity,by linarith,S.card,hc.trans hS,fun i => (e i).val, ?_⟩
      intro i j hij
      rw [show 2 * (r/2) = r by ring]
      by_contra! bad
      have hq : (Metric.ball (e i).val r ∩ Metric.ball (e j).val r).Nonempty :=
        ⟨(e i).val,Metric.mem_ball_self hr,Metric.mem_ball.mpr bad⟩
      exact hij (e.injective (Subtype.ext ((Set.pairwiseDisjoint_iff.mp ht)
        (e i).property (e j).property hq)))
    · rw [covers_eq, Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty] at hd
      let r := min (1:ℝ) (r₀/2)
      have hr : 0 < r := lt_min one_pos (by positivity)
      refine ⟨r,hr,(min_le_right _ _).trans_lt (by linarith),1, ?_, fun _ => Classical.arbitrary Y,
        fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
      rw [Nat.cast_one]
      exact Real.rpow_le_one hr.le (min_le_left _ _) (by linarith)

end Sub.S5471
