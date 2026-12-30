import Audit.A10776
import Audit.A10776s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11177

open Audit.A10776 Audit.A10776s1 Finset Filter Topology
open scoped Classical

variable {V W C : Type} [Fintype V] [Fintype W] [Fintype C]
variable {m : ℕ}

lemma transportPartition [DecidableEq W]
    (G : SimpleGraph V) (H : C → C → Prop) (c : V → Bool) (a b : C → ℝ)
    (A : W → W → Bool) (s : W → Bool) (B : Fin m → Fin m → Bool)
    (μ lam : Fin m → ℝ) (e : V ≃ W) (q : C ≃ Fin m)
    (he : ∀ i j, G.Adj i j ↔ A (e i) (e j) = true)
    (hq : ∀ i j, H i j ↔ B (q i) (q j) = true)
    (hc : ∀ i, c i = s (e i)) (ha : ∀ i, a i = lam (q i)) (hb : ∀ i, b i = μ (q i)) :
    gtZ G H c a b = biHomPartition A s B μ lam := by
  rw [gtZ_eq]
  unfold Z₂ Z biHomPartition
  refine Fintype.sum_equiv (Equiv.arrowCongr e q) _ _ ?_
  intro f
  have rel : IsHom G H f ↔ ∀ i j, A i j = true →
      B ((Equiv.arrowCongr e q f) i) ((Equiv.arrowCongr e q f) j) = true := by
    constructor
    · intro h i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      intro hij
      simpa using (hq _ _).mp (h i j ((he i j).mpr hij))
    · intro h i j hij
      apply (hq _ _).mpr
      simpa using h (e i) (e j) ((he i j).mp hij)
  refine if_congr rel ?_ rfl
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  cases hi : s (e i) <;> simp [hc, hi, ha, hb]

lemma transportComplete (d : ℕ) (H : C → C → Prop) (a b : C → ℝ)
    (B : Fin m → Fin m → Bool) (μ lam : Fin m → ℝ) (q : C ≃ Fin m)
    (hq : ∀ i j, H i j ↔ B (q i) (q j) = true)
    (ha : ∀ i, a i = lam (q i)) (hb : ∀ i, b i = μ (q i)) :
    gtZ (completeB d) H (lr _ _) a b =
      biHomPartition (V := Bool × Fin d) (fun u v => decide (u.1 ≠ v.1)) Prod.fst B μ lam := by
  let e : Fin d ⊕ Fin d ≃ Bool × Fin d :=
    { toFun := Sum.elim (fun i => (false, i)) (fun i => (true, i))
      invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
      left_inv := by intro i; cases i <;> rfl
      right_inv := by rintro ⟨_ | _, i⟩ <;> rfl }
  refine transportPartition _ _ _ _ _ _ _ _ _ _ e q ?_ hq ?_ ha hb
  · intro i j
    cases i <;> cases j <;> simp [completeB, crossG, e]
  · intro i; cases i <;> rfl

lemma transportDegree [DecidableEq W] (G : SimpleGraph V) (A : W → W → Bool)
    (e : V ≃ W) (he : ∀ i j, G.Adj i j ↔ A (e i) (e j) = true) (u : V) :
    deg G u = (univ.filter fun v => A (e u) v = true).card := by
  unfold deg
  have h := Fintype.sum_equiv e (fun v => if G.Adj u v then (1 : ℕ) else 0)
    (fun v => if A (e u) v = true then (1 : ℕ) else 0)
    (fun v => if_congr (he u v) rfl rfl)
  rw [h, ← Finset.sum_filter]
  simp

lemma fromPositive (h : Audit.A10776s1.claim_1)
    (G : SimpleGraph V) (c : V → Bool) (hc : Bip G c)
    (d : ℕ) (hd : 0 < d) (hr : Reg G d)
    (H : C → C → Prop) (hs : ∀ i j, H i j → H j i)
    (a b : C → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    gtZ G H c a b ≤ gtZ (completeB d) H (lr _ _) a b ^ ((Fintype.card V : ℝ) / (2*d)) := by
  let e := Fintype.equivFin V
  let q := Fintype.equivFin C
  let A := fun i j => decide (G.Adj (e.symm i) (e.symm j))
  let B := fun i j => decide (H (q.symm i) (q.symm j))
  let s := c ∘ e.symm
  let μ := b ∘ q.symm
  let lam := a ∘ q.symm
  have he : ∀ i j, G.Adj i j ↔ A (e i) (e j) = true := by simp [A]
  have hq : ∀ i j, H i j ↔ B (q i) (q j) = true := by simp [B]
  have hca : ∀ i, a i = lam (q i) := by simp [lam]
  have hcb : ∀ i, b i = μ (q i) := by simp [μ]
  rw [transportPartition G H c a b A s B μ lam e q he hq (by simp [s]) hca hcb,
      transportComplete d H a b B μ lam q hq hca hcb]
  apply h _ _ _ _ _ _ _ _ hd
  · intro i j
    exact decide_eq_decide.mpr ⟨fun x => x.symm, fun x => x.symm⟩
  · intro i j hij
    exact hc _ _ (of_decide_eq_true hij)
  · intro i
    obtain ⟨u, rfl⟩ := e.surjective i
    rw [← transportDegree G A e he, hr u]
  · intro i j
    exact decide_eq_decide.mpr ⟨hs _ _, hs _ _⟩
  · intro i
    exact ⟨hb _, ha _⟩

lemma contWeighted (G : SimpleGraph V) (H : C → C → Prop)
    (c : V → Bool) (a b : C → ℝ) :
    Continuous (fun t : ℝ => gtZ G H c (fun i => a i + t) (fun i => b i + t)) := by
  unfold gtZ gtWeight
  refine continuous_finsetSum _ ?_
  intro f _
  exact (continuous_finsetProd _ (fun i _ => continuous_const.add continuous_id)).mul
    (continuous_finsetProd _ (fun i _ => continuous_const.add continuous_id))

lemma fromNonnegative (h : Audit.A10776s1.claim_1)
    (G : SimpleGraph V) (c : V → Bool) (hc : Bip G c)
    (d : ℕ) (hr : Reg G d)
    (H : C → C → Prop) (hs : ∀ i j, H i j → H j i)
    (a b : C → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    gtZ G H c a b ^ (2*d) ≤ gtZ (completeB d) H (lr _ _) a b ^ Fintype.card V := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [gtZ_eq (completeB 0), Z₂, Z_empty_domain]
    simp
  have hx := ((contWeighted G H c a b).pow (2*d)).continuousWithinAt
    (s := Set.Ioi (0:ℝ)) (x := 0)
  have hy := ((contWeighted (completeB d) H (lr _ _) a b).pow (Fintype.card V)).continuousWithinAt
    (s := Set.Ioi (0:ℝ)) (x := 0)
  have hl := le_of_tendsto_of_tendsto hx hy (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ha' : ∀ i, 0 < a i + t := fun i => add_pos_of_nonneg_of_pos (ha i) ht
    have hb' : ∀ i, 0 < b i + t := fun i => add_pos_of_nonneg_of_pos (hb i) ht
    exact (power_iff_bound
      (gtZ_nonnegative G H c (a := fun i => a i + t) (b := fun i => b i + t)
        (fun i => (ha' i).le) (fun i => (hb' i).le))
      (gtZ_nonnegative (completeB d) H (lr _ _) (a := fun i => a i + t) (b := fun i => b i + t)
        (fun i => (ha' i).le) (fun i => (hb' i).le))
      (Fintype.card V) hd).mpr
      (fromPositive h G c hc d hd hr H hs _ _ ha' hb'))
  simpa only [Pi.pow_apply, add_zero] using hl

theorem solution : Audit.A10776.claim_1 ↔ Audit.A10776s1.claim_1 := by
  constructor
  · intro h N d m A s B μ lam hd hA hc hr hB hw
    let G : SimpleGraph (Fin N) :=
      { Adj := fun i j => A i j = true
        symm := ⟨fun i j hij => (hA i j).symm.trans hij⟩
        loopless := ⟨fun i hii => hc i i hii rfl⟩ }
    let H := fun i j => B i j = true
    have reg : Reg G d := by
      intro i
      rw [transportDegree G A (Equiv.refl _) (fun _ _ => Iff.rfl)]
      exact hr i
    have sym : ∀ i j, H i j → H j i := fun i j hij => (hB i j).symm.trans hij
    have hx := (h _ G s hc d reg).1 _ H sym lam μ
      (fun i => (hw i).2.le) (fun i => (hw i).1.le)
    have hbound := (hx.2.2.2.2.2 hd).2
    rw [transportPartition G H s lam μ A s B μ lam (Equiv.refl _) (Equiv.refl _)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      transportComplete d H lam μ B μ lam (Equiv.refl _)
      (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl), Fintype.card_fin] at hbound
    exact hbound
  · intro h V _ G c hc d hr
    constructor
    · intro C _ H hs a b ha hb X Y
      have hp := fromNonnegative h G c hc d hr H hs a b ha hb
      refine ⟨gtZ_reverse G H c a b, (gtZ_complete_reverse H a b d).symm,
        by rw [gtZ_eq, mono_activity], hp, ?_, ?_⟩
      · intro he
        exact gtZ_zero G H c a b (he ▸ hr)
      · intro hd
        have hi := power_iff_bound (gtZ_nonnegative G H c ha hb)
          (gtZ_nonnegative (completeB d) H (lr _ _) ha hb) (Fintype.card V) hd
        exact ⟨hi, hi.mp hp⟩
    · intro hd z μ hz hμ
      have hp := fromNonnegative h G c hc d hr hard hard_symm _ _ (active_nn hz) (active_nn hμ)
      have hi := power_iff_bound (gtZ_nonnegative G hard c (active_nn hz) (active_nn hμ))
        (gtZ_nonnegative (completeB d) hard (lr _ _) (active_nn hz) (active_nn hμ))
        (Fintype.card V) hd
      have hX := hard_specialization G c z μ
      have hY : gtZ (completeB d) hard (lr _ _) (active z) (active μ) =
          (1+μ)^d+(1+z)^d-1 := by
        rw [gtZ_eq, hard_Z, complete_eval, add_comm ((1+z)^d)]
      refine ⟨hX, hY, ?_⟩
      rw [← hX, ← hY]
      exact hi.mp hp

end Sub.S11177
