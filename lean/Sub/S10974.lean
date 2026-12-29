import Mathlib
import Audit.A8682

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10974

open Audit.A8682

variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [Fintype B.edgeSet]
variable {R : Type} [Fintype R]

noncomputable def trLift (u : (B.edgeSet × Bool) ⊕ R → ℕ) : B.edgeSet ⊕ R → ℤ
  | Sum.inl e => netFlow u e
  | Sum.inr a => (u (Sum.inr a) : ℤ)

def trBal (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : Prop :=
  ∀ v : V, (∑ x, if tHead aT aH x = v then u x else 0)
    = (∑ x, if tTail aT aH x = v then u x else 0)

def trLive (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ) (v : V) : Prop :=
  ∃ x, 0 < u x ∧ (tTail aT aH x = v ∨ tHead aT aH x = v)

def trAdj (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ) (p q : V) : Prop :=
  ∃ x, 0 < u x ∧ ((tTail aT aH x = p ∧ tHead aT aH x = q) ∨ (tTail aT aH x = q ∧ tHead aT aH x = p))

noncomputable def trDist (f : B.edgeSet ⊕ R → ℤ) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : ℕ :=
  ∑ e : B.edgeSet, (netFlow u e - f (Sum.inl e)).natAbs

def trPush (f : B.edgeSet ⊕ R → ℤ) (C : B.edgeSet → ℤ) : B.edgeSet ⊕ R → ℤ
  | Sum.inl e => f (Sum.inl e) + C e
  | Sum.inr a => f (Sum.inr a)

omit [Fintype V] in
theorem trMin (aT aH : R → V) (c : B.edgeSet ⊕ R → ℝ) (hc : ∀ x, 0 < c x)
    (hu : ∃ u : (B.edgeSet × Bool) ⊕ R → ℕ, IsTour aT aH u) (f : B.edgeSet ⊕ R → ℤ) :
    ∃ u, IsMinCostTour aT aH c u ∧
      ∀ v, IsMinCostTour aT aH c v → trDist f u ≤ trDist f v := by
  classical
  obtain ⟨w, hw⟩ := hu
  let cap : (B.edgeSet × Bool) ⊕ R → ℕ :=
    Sum.elim (fun e => ⌊tourCost c w / c (.inl e.1)⌋₊) (fun _ => 1)
  let S := (Fintype.piFinset (fun i => Finset.Iic (cap i))).filter (IsTour aT aH)
  have bounded (v : (B.edgeSet × Bool) ⊕ R → ℕ) (hv : IsTour aT aH v)
      (hle : tourCost c v ≤ tourCost c w) : v ∈ S := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hv⟩
    rintro (⟨e, b⟩ | a)
    · apply Finset.mem_Iic.mpr
      apply Nat.le_floor
      apply (le_div_iff₀ (hc (.inl e))).mpr
      let cost (i : B.edgeSet) : ℝ :=
        ((v (.inl (i, true)) : ℝ) + (v (.inl (i, false)) : ℝ)) * c (.inl i)
      calc
        _ ≤ cost e := by
          apply mul_le_mul_of_nonneg_right _ (hc _).le
          cases b
          · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        _ ≤ ∑ i, cost i := Finset.single_le_sum (fun i _ =>
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hc _).le)
            (Finset.mem_univ e)
        _ ≤ tourCost c v := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
          mul_nonneg (Nat.cast_nonneg _) (hc _).le)
        _ ≤ tourCost c w := hle
    · exact Finset.mem_Iic.mpr (hv.1 a).le
  have hwS := bounded w hw le_rfl
  obtain ⟨u, huS, hmin⟩ := S.exists_min_image (tourCost c) ⟨w, hwS⟩
  have hu : IsMinCostTour aT aH c u := by
    refine ⟨(Finset.mem_filter.mp huS).2, ?_⟩
    intro v hv
    rcases le_total (tourCost c v) (tourCost c w) with h | h
    · exact hmin v (bounded v hv h)
    · exact (hmin w hwS).trans h
  obtain ⟨u', hu', hd⟩ := (S.filter (IsMinCostTour aT aH c)).exists_min_image
    (trDist f) ⟨u, Finset.mem_filter.mpr ⟨huS, hu⟩⟩
  exact ⟨u', (Finset.mem_filter.mp hu').2, fun v hv =>
    hd v (Finset.mem_filter.mpr ⟨bounded v hv.1 (hv.2 w hw), hv⟩)⟩

theorem trDiffIte (p : Prop) [Decidable p] (x y : ℤ) :
    (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by
  split <;> simp

theorem trMix (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ) :
    trBal aT aH u ↔ IsCircMix aT aH (trLift u) := by
  unfold trBal IsCircMix
  apply forall_congr'
  intro v
  rw [← Int.ofNat_inj]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, trLift, netFlow,
    Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    trDiffIte, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith! only [h]

theorem trAdd (aT aH : R → V) (f : B.edgeSet ⊕ R → ℤ) (C : B.edgeSet → ℤ)
    (hf : IsCircMix aT aH f) (hc : IsCirculation C) :
    IsCircMix aT aH (trPush f C) := by
  have hs (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  intro v
  specialize hf v
  specialize hc v
  simp only [Fintype.sum_sum_type, trPush, hs, Finset.sum_add_distrib] at hf ⊢
  linarith! only [hf, hc]

theorem trSub (aT aH : R → V) (f g : B.edgeSet ⊕ R → ℤ)
    (hf : IsCircMix aT aH f) (hg : IsCircMix aT aH g)
    (he : ∀ a : R, f (Sum.inr a) = g (Sum.inr a)) :
    IsCirculation (G := B) (fun e => g (Sum.inl e) - f (Sum.inl e)) := by
  intro v
  specialize hf v
  specialize hg v
  simp only [Fintype.sum_sum_type, he, trDiffIte, Finset.sum_sub_distrib] at hf hg ⊢
  linarith! only [hf, hg]

omit [Fintype V] in
theorem trConn (aT aH : R → V) (u v : (B.edgeSet × Bool) ⊕ R → ℕ)
    (C : B.edgeSet → ℤ) (hu : IsTour aT aH u) (hC : IsUnitCycleFlow C)
    (hv : ∀ a : R, v (Sum.inr a) = 1) (hb : trBal aT aH v)
    (hkeep : ∀ x, 0 < u x → 0 < v x)
    (hnew : ∀ e : B.edgeSet, ∀ b : Bool,
      0 < v (Sum.inl (e,b)) → 0 < u (Sum.inl (e,b)) ∨ e ∈ supp C)
    (hact : ∀ e ∈ supp C, ∃ b : Bool, 0 < v (Sum.inl (e,b)))
    (hjoin : ∃ e ∈ supp C, ∃ b : Bool, 0 < u (Sum.inl (e,b))) : IsTour aT aH v := by
  have ends (e : B.edgeSet) (b : Bool) (p : V) :
      p ∈ (e : Sym2 V) ↔
        tTail aT aH (Sum.inl (e,b)) = p ∨ tHead aT aH (Sum.inl (e,b)) = p := by
    have h : p ∈ (e : Sym2 V) ↔ p = (e : Sym2 V).out.1 ∨ p = (e : Sym2 V).out.2 := by
      rw [← Sym2.mem_iff, Sym2.mk_fst_out_snd_out]
    cases b <;> simp only [h, tTail, tHead] <;> tauto
  let onC (p : V) := (incidentEdges (supp C) p).card ≠ 0
  have live (e : B.edgeSet) (he : e ∈ supp C) (b : Bool) (p : V)
      (h : tTail aT aH (Sum.inl (e,b)) = p ∨ tHead aT aH (Sum.inl (e,b)) = p) : onC p :=
    (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, (ends e b p).mpr h⟩⟩).ne'
  have splitLive (p : V) (hp : trLive aT aH v p) : trLive aT aH u p ∨ onC p := by
    obtain ⟨x, hx, hxp⟩ := hp
    rcases x with ⟨e,b⟩ | a
    · rcases hnew e b hx with h|h
      · exact Or.inl ⟨_, h, hxp⟩
      · exact Or.inr (live e h b p hxp)
    · exact Or.inl ⟨Sum.inr a, by rw [hu.1 a]; decide, hxp⟩
  have viaOld (p q : V) (hp : trLive aT aH u p) (hq : trLive aT aH u q) :
      Relation.ReflTransGen (trAdj aT aH v) p q := by
    refine Relation.ReflTransGen.mono ?_ p q (hu.2.2 p q hp hq)
    rintro x y ⟨e, he, hxy⟩
    exact ⟨e, hkeep e he, hxy⟩
  have viaC (p q : V) (hp : onC p) (hq : onC q) :
      Relation.ReflTransGen (trAdj aT aH v) p q := by
    refine Relation.reflTransGen_closed ?_ p q (hC.1.2.2.2 p hp q hq)
    rintro x y ⟨e, he, hx, hy⟩
    obtain ⟨b, hb'⟩ := hact e he
    by_cases h : x = y
    · subst y
      exact .refl
    refine .single ⟨_, hb', ?_⟩
    rcases (ends e b x).mp hx with h1|h1 <;> rcases (ends e b y).mp hy with h2|h2
    · exact False.elim (h (h1.symm.trans h2))
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h2,h1⟩
    · exact False.elim (h (h1.symm.trans h2))
  obtain ⟨e, he, b, hu'⟩ := hjoin
  let w := tTail aT aH (Sum.inl (e,b))
  have hw : trLive aT aH u w := ⟨_, hu', Or.inl rfl⟩
  have hw' : onC w := live e he b w (Or.inl rfl)
  refine ⟨hv, hb, ?_⟩
  intro p q hp hq
  have h1 : Relation.ReflTransGen (trAdj aT aH v) p w :=
    (splitLive p hp).elim (fun h => viaOld p w h hw) (fun h => viaC p w h hw')
  have h2 : Relation.ReflTransGen (trAdj aT aH v) w q :=
    (splitLive q hq).elim (viaOld w q hw) (viaC w q hw')
  exact h1.trans h2

theorem trScalar (p : Bool → ℕ) (f k : ℤ)
    (hk : k = 0 ∨ |k| = 1)
    (h : |2*k| ≤ |(p true : ℤ) - p false - f| ∧
      (0 ≤ 2*k ∧ 0 ≤ (p true:ℤ) - p false - f ∨
      2*k ≤ 0 ∧ (p true:ℤ) - p false - f ≤ 0)) :
    ∃ w : Bool → ℕ,
      (∀ b, 0 < p b → 0 < w b) ∧ (∀ b, 0 < w b → 0 < p b ∨ k ≠ 0) ∧
      (k ≠ 0 → ∃ b, 0 < w b) ∧
      (w true:ℤ) - w false = (p true:ℤ) - p false - k ∧
      (w true:ℤ) + w false + |f+k| = (p true:ℤ) + p false + |f| ∧
      ((w true:ℤ) - w false - f).natAbs + k.natAbs = ((p true:ℤ) - p false - f).natAbs := by
  simp only [abs_eq_max_neg] at hk h ⊢
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk' with rfl|rfl|rfl
  · exact ⟨p,by simp⟩
  · by_cases hpos : 0 ≤ f
    · refine ⟨fun b => if b then p true - 1 else p false, ?_⟩
      simp only [Bool.forall_bool,Bool.exists_bool,ite_true,Bool.false_eq_true,ite_false]
      omega
    · refine ⟨fun b => if b then p true else p false + 1, ?_⟩
      simp only [Bool.forall_bool,Bool.exists_bool,ite_true,Bool.false_eq_true,ite_false]
      omega
  · by_cases hn : f ≤ 0
    · refine ⟨fun b => if b then p true else p false - 1, ?_⟩
      simp only [Bool.forall_bool,Bool.exists_bool,ite_true,Bool.false_eq_true,ite_false]
      omega
    · refine ⟨fun b => if b then p true + 1 else p false, ?_⟩
      simp only [Bool.forall_bool,Bool.exists_bool,ite_true,Bool.false_eq_true,ite_false]
      omega

theorem trMove (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ)
    (c : B.edgeSet ⊕ R → ℝ) (f : B.edgeSet ⊕ R → ℤ) (C : B.edgeSet → ℤ)
    (hu : IsTour aT aH u) (hC : IsUnitCycleFlow C)
    (h : Contains (fun e => netFlow u e - f (Sum.inl e)) (fun e => 2*C e)) :
    ∃ v : (B.edgeSet × Bool) ⊕ R → ℕ, (∀ a, v (Sum.inr a) = 1) ∧
      trLift v = trPush (trLift u) (-C) ∧
      (∀ x, 0 < u x → 0 < v x) ∧
      (∀ e b, 0 < v (Sum.inl (e,b)) → 0 < u (Sum.inl (e,b)) ∨ e ∈ supp C) ∧
      (∀ e ∈ supp C, ∃ b, 0 < v (Sum.inl (e,b))) ∧
      (∀ e, e ∉ supp C → v (Sum.inl (e,true)) + v (Sum.inl (e,false)) =
        u (Sum.inl (e,true)) + u (Sum.inl (e,false))) ∧
      tourCost c v + circCost c (trPush f C) = tourCost c u + circCost c f ∧
      trDist f v < trDist f u := by
  classical
  have hc (e : B.edgeSet) : C e = 0 ∨ |C e| = 1 := by
    by_cases h0 : C e = 0
    · exact .inl h0
    · exact .inr (hC.2 e (by simp [supp,h0]))
  have aux (e : B.edgeSet) := trScalar (fun b => u (Sum.inl (e,b))) (f (Sum.inl e)) (C e) (hc e) (h e)
  choose w hw using aux
  let v : (B.edgeSet × Bool) ⊕ R → ℕ := Sum.elim (fun p => w p.1 p.2) (fun a => u (Sum.inr a))
  refine ⟨v,hu.1,?_,?_,?_,?_,?_,?_,?_⟩
  · funext i
    rcases i with e|a
    · change (w e true:ℤ) - w e false = netFlow u e + - C e
      exact (hw e).2.2.2.1
    · rfl
  · rintro (⟨e,b⟩|a)
    · exact (hw e).1 b
    · exact id
  · intro e b hp
    exact ((hw e).2.1 b hp).imp_right (fun hn => by simp [supp,hn])
  · intro e he
    exact (hw e).2.2.1 (Finset.mem_filter.mp he).2
  · intro e he
    have he0 : C e = 0 := by simpa [supp] using he
    have he' := (hw e).2.2.2.2.1
    rw [he0,add_zero] at he'
    change w e true + w e false = _
    omega
  · have hedge (e : B.edgeSet) :
        ((v (Sum.inl (e,true)):ℝ) + v (Sum.inl (e,false))) +
          |(trPush f C (Sum.inl e) : ℝ)| =
        ((u (Sum.inl (e,true)):ℝ) + u (Sum.inl (e,false))) + |(f (Sum.inl e) : ℝ)| := by
      have he := congrArg (fun a : ℤ => (a:ℝ)) (hw e).2.2.2.2.1
      simpa only [trPush,Int.cast_add,Int.cast_abs,Int.cast_natCast] using! he
    unfold tourCost circCost
    rw [add_add_add_comm,add_add_add_comm (∑ e : B.edgeSet, ((u (Sum.inl (e,true)):ℝ) +
        (u (Sum.inl (e,false)):ℝ)) * c (Sum.inl e))]
    congr 1
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← add_mul,← add_mul,hedge]
  · have heq : trDist f v + ∑ e, (C e).natAbs = trDist f u := by
      unfold trDist
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => (hw e).2.2.2.2.2
    obtain ⟨e,he⟩ := hC.1.2.1
    have hpos : 0 < ∑ e, (C e).natAbs := by
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨e,Finset.mem_univ _,Int.natAbs_pos.mpr (Finset.mem_filter.mp he).2⟩
    omega

theorem trJoin (c : B.edgeSet ⊕ R → ℝ) (hc : ∀ x, 0 < c x)
    (u v : (B.edgeSet × Bool) ⊕ R → ℕ) (C : B.edgeSet → ℤ)
    (hC : IsUnitCycleFlow C) (ha : ∀ a : R, v (Sum.inr a) = u (Sum.inr a))
    (hact : ∀ e ∈ supp C, ∃ b, 0 < v (Sum.inl (e,b)))
    (hout : ∀ e, e ∉ supp C → v (Sum.inl (e,true)) + v (Sum.inl (e,false)) =
      u (Sum.inl (e,true)) + u (Sum.inl (e,false)))
    (hle : tourCost c v ≤ tourCost c u) :
    ∃ e ∈ supp C, ∃ b, 0 < u (Sum.inl (e,b)) := by
  by_contra! hn
  have hed (e : B.edgeSet) (he : e ∈ supp C) :
      ((u (Sum.inl (e,true)):ℝ)+u (Sum.inl (e,false))) * c (Sum.inl e) <
      ((v (Sum.inl (e,true)):ℝ)+v (Sum.inl (e,false))) * c (Sum.inl e) := by
    apply mul_lt_mul_of_pos_right _ (hc _)
    obtain ⟨b,hb⟩ := hact e he
    have ht := hn e he true
    have hf := hn e he false
    norm_cast
    cases b <;> omega
  apply hle.not_gt
  unfold tourCost
  simp_rw [ha]
  apply add_lt_add_left
  apply Finset.sum_lt_sum
  · intro e _
    by_cases he : e ∈ supp C
    · exact (hed e he).le
    · have heq := congrArg (fun n : ℕ => (n:ℝ)) (hout e he)
      push_cast at heq
      rw [heq]
  · obtain ⟨e,he⟩ := hC.1.2.1
    exact ⟨e,Finset.mem_univ _,hed e he⟩

-- [REPAIR] L67-L72 and L143-L148: a feasible tour is implicit when minimizing over tours, costs are positive, and the requests are distinct. Use Eulerian multiplicities on their active vertices to represent each tour.
-- [REPAIR] L148-L182: choose a closest optimum and move one unit on a compatible cycle. We compare combined costs edge by edge to allow the net flow to have either sign.
theorem prove_claim_1 : claim_1 := by
  intro V _ _ B _ R _ aT aH c hc _ hfeas f hf
  obtain ⟨u,hu,hbest⟩ := trMin aT aH c hc hfeas f
  have hbal := (trMix aT aH u).mp hu.1.2.1
  have h1 (a : R) : trLift u (Sum.inr a) = 1 := by simp [trLift,hu.1.1]
  refine ⟨trLift u,hbal,h1,⟨u,hu,hu.1,fun _ => rfl,h1⟩,
    trSub aT aH f _ hf.1 hbal (fun a => (hf.2.1 a).trans (h1 a).symm),?_⟩
  rintro ⟨C,hC,hcon⟩
  obtain ⟨v,hv1,hlift,hkeep,hnew,hact,hoff,hcost,hdist⟩ :=
    trMove aT aH u c f C hu.1 hC hcon
  have hneg : IsCirculation (-C) := by
    intro i
    simp only [Pi.neg_apply]
    simp_rw [show ∀ (p : Prop) [Decidable p] (a : ℤ), (if p then -a else 0) =
                -(if p then a else 0) from fun p _ a => by split <;> simp, Finset.sum_neg_distrib]
    rw [hC.1.1 i]
  have hvbal : trBal aT aH v := by
    rw [trMix,hlift]
    exact trAdd aT aH _ _ hbal hneg
  have hfp := hf.2.2 (trPush f C) (trAdd aT aH f C hf.1 hC.1.1) hf.2.1
  have hvle : tourCost c v ≤ tourCost c u := by linarith only [hcost,hfp]
  have hjoin := trJoin c hc u v C hC
    (fun a => (hv1 a).trans (hu.1.1 a).symm) hact hoff hvle
  have hvt := trConn aT aH u v C hu.1 hC hv1 hvbal hkeep hnew hact hjoin
  exact hdist.not_ge (hbest v ⟨hvt,fun w hw => hvle.trans (hu.2 w hw)⟩)

end Sub.S10974
