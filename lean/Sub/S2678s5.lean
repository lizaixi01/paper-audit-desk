import Mathlib
import Audit.A2678
import Audit.A2678s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s5

open Matrix Finset Audit.A2678s5

private lemma unit_test {n : ℕ} (x : Fin n → ℂ) :
    eucNorm x = 1 ↔ ∑ i, Complex.normSq (x i) = 1 := by
  unfold eucNorm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  simp only [Complex.sq_norm, mul_one]

private lemma bound_range {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ x : Fin n → ℂ, eucNorm x = 1 ∧ r = eucNorm (T.mulVec x) } := by
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖T i j‖) ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : ∑ i, ‖x i‖ ^ 2 = 1 := by
    simpa only [Complex.sq_norm] using (unit_test x).mp hx
  have small (j : Fin n) : ‖x j‖ ≤ 1 := by
    have hj : ‖x j‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
      single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [h] at hj
    nlinarith
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖(T.mulVec x) i‖ = ‖∑ j, T i j * x j‖ := rfl
    _ ≤ ∑ j, ‖T i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖T i j‖ := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (small j)

private lemma op_nonneg {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matOpNorm T := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact Real.sqrt_nonneg _

private lemma bridge_norm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) {b : ℝ}
    (hb : 0 ≤ b) : Audit.A2678.opBound T b ↔ matOpNorm T ≤ b := by
  constructor
  · intro h
    refine Real.sSup_le ?_ hb
    rintro _ ⟨x, hx, rfl⟩
    simpa only [eucNorm, Complex.sq_norm] using h x ((unit_test x).mp hx)
  · intro h x hx
    have hr : eucNorm (T.mulVec x) ≤ matOpNorm T :=
      le_csSup (bound_range T) ⟨x, (unit_test x).mpr hx, rfl⟩
    simpa only [eucNorm, Complex.sq_norm] using hr.trans h

private def serial {m : ℕ} : Fin m ↪ ℕ :=
  ⟨fun i => i.val + 1, by intro i j h; apply Fin.ext; exact Nat.add_right_cancel h⟩

private lemma indices (m : ℕ) :
    (univ : Finset (Fin m)).map serial = Icc (1 : ℕ) m := by
  ext k
  simp only [mem_map, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.succ_pos _, i.isLt⟩
  · rintro ⟨lo,hi⟩
    refine ⟨⟨k-1, by omega⟩, ?_⟩
    change k - 1 + 1 = k
    omega

private def group {m r : ℕ} (c : Fin m → Fin r) (j : Fin r) : Finset ℕ :=
  (univ.filter fun i => c i = j).map serial

private lemma at_index {m r : ℕ} (c : Fin m → Fin r) (j : Fin r) (i : Fin m) :
    serial i ∈ group c j ↔ c i = j := by
  simp [group]

private lemma covered {m : ℕ} (i : Fin m) : serial i ∈ bracket m := by
  rw [bracket, ← indices]
  exact mem_map.mpr ⟨i,mem_univ i,rfl⟩

private lemma covers {m k : ℕ} (hk : k ∈ bracket m) : ∃ i : Fin m, serial i = k := by
  rw [bracket,← indices] at hk
  simpa only [mem_map,mem_univ,true_and] using hk

private lemma parts {m r : ℕ} (S : ℕ → Finset ℕ) :
    isSetPartition r (bracket m) S ↔
      ∃ c : Fin m → Fin r, ∀ j : Fin r, S (serial j) = group c j := by
  constructor
  · rintro ⟨sub, dis, full⟩
    have exists_c (i : Fin m) : ∃ j : Fin r, serial i ∈ S (serial j) := by
      obtain ⟨k,hk,hi⟩ := mem_biUnion.mp (full.symm ▸ covered i :
        serial i ∈ (bracket r).biUnion S)
      obtain ⟨j,rfl⟩ := covers hk
      exact ⟨j,hi⟩
    choose c hc using exists_c
    refine ⟨c,?_⟩
    intro j
    ext k
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := covers (sub _ (covered j) h)
      apply (at_index _ _ _).mpr
      by_contra ne
      exact disjoint_left.mp (dis _ (covered (c i)) _ (covered j)
        (serial.injective.ne ne)) (hc i) h
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      rw [← (mem_filter.mp hi).2]
      exact hc i
  · rintro ⟨c,hc⟩
    have sub : ∀ j ∈ bracket r, S j ⊆ bracket m := by
      intro j hj
      obtain ⟨a,rfl⟩ := covers hj
      rw [hc]
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_map.mp hi
      exact covered k
    refine ⟨sub,?_,?_⟩
    · intro j hj k hk ne
      obtain ⟨a,rfl⟩ := covers hj
      obtain ⟨b,rfl⟩ := covers hk
      rw [hc,hc,disjoint_left]
      intro i hi hi'
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact ne (congrArg serial ((mem_filter.mp hx).2.symm.trans ((at_index c b x).mp hi')))
    · ext i
      rw [mem_biUnion]
      constructor
      · rintro ⟨a,ha,hi⟩
        exact sub a ha hi
      · intro hi
        obtain ⟨x,rfl⟩ := covers hi
        refine ⟨_, covered (c x), ?_⟩
        rw [hc,at_index]

private lemma shifted {m : ℕ} {α : Type} [Inhabited α] (v : Fin m → α) :
    ∃ w : ℕ → α, ∀ i : Fin m, w (serial i) = v i := by
  refine ⟨fun k => if e : k-1 < m then v ⟨k-1,e⟩ else default,?_⟩
  intro i
  change (if e : i.val+1-1 < m then v ⟨i.val+1-1,e⟩ else default) = _
  simp [i.isLt]

private lemma total {d m : ℕ} (v : Fin m → Fin d → ℂ) (w : ℕ → Fin d → ℂ)
    (hw : ∀ i, w (serial i) = v i) (s : Finset (Fin m)) :
    (∑ i ∈ s.map serial, outerProd (w i)) = ∑ i ∈ s, Audit.A2678.outerM (v i) := by
  rw [sum_map]
  refine sum_congr rfl ?_
  intro i _
  rw [hw]
  rfl

private lemma length_squared {d : ℕ} (x : Fin d → ℂ) :
    eucNorm x ^ 2 = ∑ i, Complex.normSq (x i) := by
  rw [eucNorm, Real.sq_sqrt (by positivity)]
  simp only [Complex.sq_norm]

private lemma colors {d m r : ℕ} (v : Fin m → Fin d → ℂ) (w : ℕ → Fin d → ℂ)
    (hw : ∀ i, w (serial i) = v i) {b : ℝ} (hb : 0 ≤ b) :
    (∃ c : Fin m → Fin r, ∀ j,
      Audit.A2678.opBound (∑ i with c i = j, Audit.A2678.outerM (v i)) b) ↔
    (∃ S : ℕ → Finset ℕ, isSetPartition r (bracket m) S ∧
      ∀ j ∈ bracket r, matOpNorm (∑ i ∈ S j, outerProd (w i)) ≤ b) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨S,hS⟩ := shifted (group c)
    refine ⟨S, (parts S).mpr ⟨c,hS⟩, ?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := covers hj
    rw [hS,group,total v w hw]
    exact (bridge_norm _ hb).mp (hc k)
  · rintro ⟨S,hp,hb'⟩
    obtain ⟨c,hc⟩ := (parts S).mp hp
    refine ⟨c,?_⟩
    intro j
    have h := hb' _ (covered j)
    rw [hc,group,total v w hw] at h
    exact (bridge_norm _ hb).mpr h

theorem solution : Audit.A2678.claim_5 ↔ Audit.A2678s5.claim_1 := by
  constructor
  · intro h r d m δ hr w hi hn
    let v : Fin m → Fin d → ℂ := fun i => w (serial i)
    have hw : ∀ i, w (serial i) = v i := fun _ => rfl
    apply (colors v w hw (by positivity)).mp
    by_cases hd : d = 0
    · subst d
      refine ⟨fun _ => ⟨0,hr⟩, ?_⟩
      intro _ x hx
      simp at hx
    rw [bracket,← indices,total v w hw] at hi
    have hm : 0 < m := by
      by_contra! e
      haveI : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero e
      simp at hi
    refine h d m r δ v (Nat.pos_of_ne_zero hd) hm hr hi ?_
    intro i
    rw [← length_squared,← hw]
    exact hn _ (covered i)
  · intro h d m r δ v _ _ hr hi hn
    obtain ⟨w,hw⟩ := shifted v
    apply (colors v w hw (by positivity)).mpr
    refine h r d m δ hr w ?_ ?_
    · rw [bracket,← indices,total v w hw,hi]
    · intro i hmem
      obtain ⟨a,rfl⟩ := covers hmem
      rw [hw,length_squared]
      exact hn a

end Sub.S2678s5
