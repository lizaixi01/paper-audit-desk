import Mathlib
import Audit.A9478

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10902

open Audit.A9478 Finset

theorem powerD1 {n : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) : (lpNorm1910 p x)^p = ∑ i, (x i)^p := by
  change ((∑ i, |x i|^p)^(1/p))^p = _
  rw [one_div,Real.rpow_inv_rpow (by positivity) hp.ne']
  exact sum_congr rfl (fun i _ => by rw [abs_of_nonneg (hx i)])

theorem positiveD1 {n : ℕ} (p : ℝ) {x : Fin n → ℝ} (_hx : ∀ i, 0 ≤ x i)
    (nz : ¬ ∀ i, x i = 0) : 0 < lpNorm1910 p x := by
  obtain ⟨i,hi⟩ := not_forall.mp nz
  apply Real.rpow_pos_of_pos
  exact sum_pos' (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
    ⟨i,mem_univ _,Real.rpow_pos_of_pos (abs_pos.mpr hi) _⟩

theorem scaledD1 {n : ℕ} {x y : Fin n → ℝ} {p a : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hp : 0 < p)
    (pa : 0 < a) (eq : ∀ i, x i = a*y i) :
    lpNorm1910 p x = a*lpNorm1910 p y := by
  have e : ∑ i, (x i)^p = a^p * ∑ i, (y i)^p := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [eq i,Real.mul_rpow pa.le (hy i)]
  have nn (v : Fin n → ℝ) : 0 ≤ lpNorm1910 p v :=
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  apply (Real.rpow_left_inj (nn _) (mul_nonneg pa.le (nn _)) hp.ne').mp
  rw [Real.mul_rpow pa.le (nn _),powerD1 hx hp,powerD1 hy hp,e]

theorem normalizedD1 {n : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) (pos : 0 < lpNorm1910 p x) :
    ∑ i, (x i / lpNorm1910 p x)^p = 1 := by
  calc
    _ = ∑ i, (x i)^p / (lpNorm1910 p x)^p :=
      sum_congr rfl fun i _ => Real.div_rpow (hx i) pos.le _
    _ = 1 := by
      rw [←sum_div,←powerD1 hx hp,div_self (Real.rpow_pos_of_pos pos _).ne']

-- [REPAIR] SAFE_GENERALIZATION L294-301: dimension zero is included with
-- the empty sum. In that case both vectors vanish, so the nonzero clause
-- has no instances. No further assumptions on the dimension are needed.
theorem prove_claim_1 : Audit.A9478.claim_1 := by
  intro n p x y hx hy hp
  have pp : 0 < p := by linarith
  by_cases nx : ∀ i, x i = 0
  · have zero : lpNorm1910 p x = 0 := by
      simp [lpNorm1910,nx,Real.zero_rpow pp.ne',Real.zero_rpow (inv_ne_zero pp.ne')]
    simp [nx,zero]
  by_cases ny : ∀ i, y i = 0
  · have zero : lpNorm1910 p y = 0 := by
      simp [lpNorm1910,ny,Real.zero_rpow pp.ne',Real.zero_rpow (inv_ne_zero pp.ne')]
    simp [ny,zero]
  let X := lpNorm1910 p x
  let Y := lpNorm1910 p y
  let z := fun i => x i + y i
  have hz (i) : 0 ≤ z i := add_nonneg (hx i) (hy i)
  have xp : 0 < X := positiveD1 _ hx nx
  have yp : 0 < Y := positiveD1 _ hy ny
  have t : 0 < X+Y := by positivity
  let a := X/(X+Y)
  let b := Y/(X+Y)
  have ap : 0 < a := div_pos xp t
  have bp : 0 < b := div_pos yp t
  have ab : a+b=1 := by unfold a b; rw [←add_div,div_self t.ne']
  let f := fun i => (z i/(X+Y))^p
  let g := fun i => a*(x i/X)^p + b*(y i/Y)^p
  have e (i) : z i/(X+Y) = a*(x i/X)+b*(y i/Y) := by
    unfold a b z
    field_simp
  have le (i) (_ : i ∈ (univ : Finset (Fin n))) : f i ≤ g i := by
    unfold f g
    rw [e]
    exact (strictConvexOn_rpow hp).convexOn.2
      (show x i/X ∈ Set.Ici (0:ℝ) from div_nonneg (hx i) xp.le)
      (show y i/Y ∈ Set.Ici (0:ℝ) from div_nonneg (hy i) yp.le)
      ap.le bp.le ab
  have sumG : ∑ i, g i = 1 := by
    unfold g
    rw [sum_add_distrib,←mul_sum,←mul_sum,normalizedD1 hx pp xp,normalizedD1 hy pp yp]
    simpa using ab
  have sumF : ∑ i, f i = (lpNorm1910 p z)^p / (X+Y)^p := by
    rw [powerD1 hz pp,sum_div]
    exact sum_congr rfl fun i _ => Real.div_rpow (hz i) t.le _
  have tp := Real.rpow_pos_of_pos t p
  have zn : 0 ≤ lpNorm1910 p z :=
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  constructor
  · apply (Real.rpow_le_rpow_iff zn t.le pp).mp
    apply (div_le_one tp).mp
    rw [←sumF,←sumG]
    exact sum_le_sum le
  intro _ _
  constructor
  · intro eq
    change lpNorm1910 p z = X+Y at eq
    have sums : ∑ i, f i = ∑ i, g i := by rw [sumF,sumG,eq,div_self tp.ne']
    refine ⟨X/Y,div_pos xp yp,fun i => ?_⟩
    have row := (sum_eq_sum_iff_of_le le).mp sums i (mem_univ _)
    have equal : x i/X = y i/Y := by
      by_contra ne
      unfold f g at row
      rw [e] at row
      have strict := (strictConvexOn_rpow hp).2
        (show x i/X ∈ Set.Ici (0:ℝ) from div_nonneg (hx i) xp.le)
        (show y i/Y ∈ Set.Ici (0:ℝ) from div_nonneg (hy i) yp.le)
        ne ap bp ab
      exact strict.ne row
    field_simp at equal ⊢
    linarith
  · rintro ⟨c,cp,rel⟩
    have all (i) : z i = (c+1)*y i := by unfold z; rw [rel i]; ring
    change lpNorm1910 p z = lpNorm1910 p x + lpNorm1910 p y
    rw [scaledD1 hz hy pp (by positivity) all,scaledD1 hx hy pp cp rel]
    ring

end Sub.S10902
