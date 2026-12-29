import Mathlib
import Audit.A9224

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10994

open Audit.A9224
open Friedman0405020LateReadback Friedman0405020TangleReadback
open scoped Classical Matrix.Norms.Operator

noncomputable def fiMass {V E : Type} [Fintype E] (s : E → V) (x : E → ℝ) (u : V) : ℝ :=
  ∑ i, if s i = u then x i else 0

theorem fiArcMass {V E : Type} [Fintype E] (G : PairedGraph V E) (x : E → ℝ) (i : E) :
    (∑ j, (arcCount67 G i j : ℝ)*x j) + x (G.opposite i) = fiMass G.source x (G.target i) := by
  classical
  have hsingle : x (G.opposite i) =
      ∑ j, if G.opposite i = j then x j else 0 := (Fintype.sum_ite_eq _ x).symm
  rw [hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.opposite i = j
  · subst j
    simp [arcCount67, nonbacktrackingStep, PairedGraph.target]
  by_cases hs : G.target i = G.source j
  · simp [arcCount67, nonbacktrackingStep, h, hs]
  · simp [arcCount67, nonbacktrackingStep, h, hs, Ne.symm hs]

theorem fiMerge {V E W : Type} [Fintype E] (s : E → V) (q : V → W) (x : E → ℝ)
    (hx : ∀ i, 0 ≤ x i) (u v : V) (huv : u ≠ v) (hq : q u = q v) :
    fiMass s x u + fiMass s x v ≤ fiMass (q ∘ s) x (q u) := by
  unfold fiMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : s i = u
  · simp [h, huv]
  by_cases h' : s i = v
  · simp [h', huv.symm, hq]
  simp only [h, h', ite_false, add_zero]
  split <;> simp [hx i]

theorem fiMergeOne {V E W : Type} [Fintype E] (s : E → V) (q : V → W) (x : E → ℝ)
    (hx : ∀ i, 0 ≤ x i) (u : V) :
    fiMass s x u ≤ fiMass (q ∘ s) x (q u) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : s i = u
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp [hx i]

theorem fiPair {V E : Type} [Fintype E] (s : E → V) (x : E → ℝ) (hx : ∀ i, 0 ≤ x i)
    (w : V) (e f : E) (he : s e = w) (hf : s f = w) (h : e ≠ f) :
    x e + x f ≤ fiMass s x w := by
  have hpair : (∑ i ∈ ({e, f} : Finset E), if s i = w then x i else 0) = x e + x f := by
    simp [h, he, hf]
  rw [← hpair]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro i _ _
  split <;> simp [hx i]

theorem fiResidual (L W a b A B : ℝ) (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a + b ≤ W) (hA : L*A+a ≤ W) (hB : L*B+b ≤ W) :
    ∃ M : ℝ, 0 ≤ M ∧ L*M+(a+b) ≤ W ∧ A ≤ L*b+M ∧ B ≤ L*a+M := by
  have hpos : 0 < L := by linarith
  let M := (W - (a+b)) / L
  have hM : L*M = W - (a+b) := mul_div_cancel₀ _ hpos.ne'
  have hM0 : 0 ≤ M := div_nonneg (sub_nonneg.mpr hw) hpos.le
  refine ⟨M, hM0, by linarith, ?_, ?_⟩
  · have hb' : b ≤ L*(L*b) := (le_mul_of_one_le_left hb hL).trans
      (le_mul_of_one_le_left (mul_nonneg hpos.le hb) hL)
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_add]
    linarith only [hb', hM, hA]
  · have ha' : a ≤ L*(L*a) := (le_mul_of_one_le_left ha hL).trans
      (le_mul_of_one_le_left (mul_nonneg hpos.le ha) hL)
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_add]
    linarith only [ha', hM, hB]

noncomputable def fiNew {V E : Type} (G : PairedGraph V E) (e : E) (f : Retained67 G e)
    (x : E → ℝ) (M : ℝ) (i : Retained67 G e) : ℝ :=
  x i.val + (if i = f then x e else 0) +
    (if i = retainedOpp67 G e f then M - x (G.opposite f.val) else 0)

theorem fiMassAdjust {V E : Type} [Fintype E] [DecidableEq E] (s : E → V) (x : E → ℝ)
    (f : E) (c : ℝ) (u : V) :
    fiMass s (fun i => x i + if i = f then c else 0) u =
      fiMass s x u + if s f = u then c else 0 := by
  unfold fiMass
  have h : (if s f = u then c else 0) =
      ∑ i, if i = f then (if s i = u then c else 0) else 0 :=
    (Fintype.sum_ite_eq' f (fun i => if s i = u then c else 0)).symm
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = f
  · subst i
    by_cases hs : s f = u <;> simp [hs]
  · simp [hi]

theorem fiPush {V E W F : Type} [Fintype E] [Fintype F] (G : PairedGraph V E)
    (H : PairedGraph W F) (e : E) (f : Retained67 G e)
    (q : V → W) (a : Retained67 G e ≃ F) (hs : ∀ i, H.source (a i) = q (G.source i.val))
    (he : e ≠ G.opposite e) (hw : G.source e = G.source f.val)
    (hq : q (G.target e) = q (G.target f.val)) (x : E → ℝ) (M : ℝ) (t : W) :
    fiMass H.source (fun b => fiNew G e f x M (a.symm b)) t =
      fiMass (q ∘ G.source) x t +
      if q (G.target e) = t then M - x (G.opposite e) - x (G.opposite f.val) else 0 := by
  classical
  let s := fun i : Retained67 G e => q (G.source i.val)
  have hpush : fiMass H.source (fun b => fiNew G e f x M (a.symm b)) t =
      fiMass s (fiNew G e f x M) t := by
    symm
    apply Fintype.sum_equiv a
    intro i
    simp [hs,s]
  have hold : fiMass (q ∘ G.source) x t =
      fiMass s (fun i => x i.val) t +
      (if q (G.target e) = t then x (G.opposite e) else 0) +
      (if q (G.source e) = t then x e else 0) := by
    exact splitArcSum67 G e he (fun i => if q (G.source i) = t then x i else 0)
  rw [hpush, hold]
  unfold fiNew
  rw [fiMassAdjust s (fun i => x i.val + if i = f then x e else 0) (retainedOpp67 G e f),
    fiMassAdjust s (fun i => x i.val) f]
  have hf : s f = q (G.source e) := congrArg q hw.symm
  have hf' : s (retainedOpp67 G e f) = q (G.target e) := hq.symm
  rw [hf, hf']
  split_ifs <;> ring

theorem fiReverse {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F)
    (u v : V) (e : E) (h : G.foldDeletion H u v (G.opposite e)) :
    G.foldDeletion H u v e := by
  obtain ⟨q,a,hq,ht,hs,ho⟩ := h
  let b : Retained67 G e ≃ Retained67 G (G.opposite e) :=
    Equiv.subtypeEquivRight (fun i => by rw [G.opposite_involutive e, and_comm])
  exact ⟨q,b.trans a,hq,ht,fun i => hs (b i),fun i j => ho (b i) (b j)⟩

theorem fiSwap {V E W F : Type} (G : PairedGraph V E) (H : PairedGraph W F)
    (u v : V) (e : E) (h : G.foldDeletion H u v e) :
    G.foldDeletion H v u e := by
  obtain ⟨q,a,hq,ht,hs,ho⟩ := h
  exact ⟨q,a,hq,fun i j => (ht i j).trans (or_congr_right' (fun _ => or_comm)),hs,ho⟩

theorem fiMassBound {V E W F : Type} [Fintype E] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F)
    (u v w : V) (huv : u ≠ v) (e : E) (f : Retained67 G e)
    (he : G.source e = w) (hf : G.source f.val = w)
    (he' : G.target e = u) (hf' : G.target f.val = v)
    (q : V → W) (heq : ∀ i j, q i = q j ↔ i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (a : Retained67 G e ≃ F) (hs : ∀ i, H.source (a i) = q (G.source i.val))
    (hne : e ≠ G.opposite e) (x : E → ℝ) (hx : ∀ i, 0 ≤ x i)
    (L M : ℝ) (hsub : ∀ i, L*x i + x (G.opposite i) ≤ fiMass G.source x (G.target i))
    (hA : x (G.opposite e) ≤ L*x f.val + M)
    (hB : x (G.opposite f.val) ≤ L*x e + M) :
    let y := fun b => fiNew G e f x M (a.symm b)
    (∀ t, fiMass G.source x t ≤ fiMass H.source y (q t)) ∧
    L*(x e + x f.val) + M ≤ fiMass H.source y (q v) := by
  let y := fun b => fiNew G e f x M (a.symm b)
  have hq : q u = q v := (heq _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hnew (t : W) : fiMass H.source y t = fiMass (q ∘ G.source) x t +
      if q u = t then M - x (G.opposite e) - x (G.opposite f.val) else 0 := by
    simpa only [he'] using fiPush G H e f q a hs hne (he.trans hf.symm)
      (by rw [he', hf', hq]) x M t
  have hmerge := fiMerge G.source q x hx u v huv hq
  have hU := hsub e
  have hV := hsub f.val
  rw [he'] at hU
  rw [hf'] at hV
  change (∀ t, fiMass G.source x t ≤ fiMass H.source y (q t)) ∧
    L*(x e + x f.val) + M ≤ fiMass H.source y (q v)
  constructor
  · intro t
    rw [hnew]
    by_cases h : q u = q t
    · rw [ite_eq_left h, ← h]
      rcases (heq u t).mp h with heq' | ⟨_,heq'⟩ | ⟨h',_⟩
      · rw [← heq']
        linarith only [hmerge, hV, hA]
      · rw [heq']
        linarith only [hmerge, hU, hB]
      · exact (huv h').elim
    · rw [ite_eq_right h, add_zero]
      exact fiMergeOne G.source q x hx t
  · rw [← hq, hnew, ite_eq_left rfl, mul_add]
    linarith only [hU, hV, hmerge]

theorem fiTransport {V E W F : Type} [Fintype E] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (u v w : V) (e f : E)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : G.source e = w) (he' : G.target e = u) (hf : G.source f = w) (hf' : G.target f = v)
    (hfold : G.foldDeletion H u v e)
    (x : E → ℝ) (hx : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i)
    (L : ℝ) (hL : 1 ≤ L) (hsub : ∀ i, L*x i ≤ ∑ j, (arcCount67 G i j : ℝ)*x j) :
    ∃ y : F → ℝ, (∀ j, 0 ≤ y j) ∧ (∃ j, 0 < y j) ∧
      ∀ i, L*y i ≤ ∑ j, (arcCount67 H i j : ℝ)*y j := by
  classical
  obtain ⟨q,a,_,heq,hs,ho⟩ := hfold
  have hne : e ≠ G.opposite e := twoDiscarded67 G e (by rw [he, he']; exact huw.symm)
  have hef : e ≠ f := fun h => huv (he'.symm.trans ((congrArg G.target h).trans hf'))
  have hfo : f ≠ G.opposite e := fun h => huw (he'.symm.trans ((congrArg G.source h.symm).trans hf))
  let b : Retained67 G e := ⟨f,hef.symm,hfo⟩
  let d := retainedOpp67 G e b
  have hbd : b ≠ d := fun h => hvw
    (hf'.symm.trans ((congrArg G.source (congrArg Subtype.val h.symm)).trans hf))
  have hold (i : E) : L*x i + x (G.opposite i) ≤ fiMass G.source x (G.target i) :=
    (add_le_add_left (hsub i) _).trans_eq (fiArcMass G x i)
  have hop (i : E) (hi : G.source i = w) :
      L*x (G.opposite i) + x i ≤ fiMass G.source x w := by
    have h := hold (G.opposite i)
    rwa [PairedGraph.target, G.opposite_involutive i, hi] at h
  obtain ⟨M,hM,hw,hA,hB⟩ := fiResidual L (fiMass G.source x w) (x e) (x f)
    (x (G.opposite e)) (x (G.opposite f)) hL (hx e) (hx f)
    (fiPair G.source x hx w e f he hf hef) (hop e he) (hop f hf)
  let y := fun i => fiNew G e b x M (a.symm i)
  obtain ⟨hdom,hv⟩ := fiMassBound G H u v w huv e b he hf he' hf' q heq a hs hne
    x hx L M hold hA hB
  have hy (i : Retained67 G e) : y (a i) =
      x i.val + (if i = b then x e else 0) + if i = d then M - x (G.opposite f) else 0 := by
    simp only [y, a.symm_apply_apply, fiNew, d, b]
  have hyb : y (a b) = x e + x f := by
    rw [hy, ite_eq_left rfl, ite_eq_right hbd, add_zero, add_comm]
  have hyd : y (a d) = M := by
    rw [hy, ite_eq_right hbd.symm, ite_eq_left rfl, add_zero]
    change x (G.opposite f) + (M - x (G.opposite f)) = M
    ring
  have hyi (i : Retained67 G e) (hi : i ≠ b) (hi' : i ≠ d) : y (a i) = x i.val := by
    rw [hy, ite_eq_right hi, ite_eq_right hi', add_zero, add_zero]
  have hy0 (j : F) : 0 ≤ y j := by
    obtain ⟨i,rfl⟩ := a.surjective j
    by_cases hi : i = b
    · rw [hi, hyb]
      exact add_nonneg (hx _) (hx _)
    by_cases hi' : i = d
    · rw [hi', hyd]
      exact hM
    rw [hyi i hi hi']
    exact hx _
  refine ⟨y,hy0,?_,?_⟩
  · by_contra hn
    push Not at hn
    have hz : ∀ j, y j = 0 := fun j => le_antisymm (hn j) (hy0 j)
    obtain ⟨i,hi⟩ := hxpos
    have h : L*x i + x (G.opposite i) ≤ fiMass H.source y (q (G.target i)) :=
      (hold i).trans (hdom _)
    simp [fiMass, hz] at h
    exact (add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le hL) hi) (hx _)).not_ge h
  · intro j
    obtain ⟨i,rfl⟩ := a.surjective j
    apply le_of_add_le_add_right (a := y (H.opposite (a i)))
    rw [fiArcMass, PairedGraph.target]
    by_cases hi : i = b
    · subst i
      rw [ho b d rfl, hyb, hyd, hs]
      change L*(x e + x f) + M ≤ fiMass H.source y (q (G.target f))
      rw [hf']
      exact hv
    have hd : G.opposite d.val = b.val := G.opposite_involutive f
    by_cases hi' : i = d
    · subst i
      rw [ho d b hd.symm, hyd, hyb, hs]
      change L*M + (x e + x f) ≤ fiMass H.source y (q (G.source f))
      rw [hf]
      exact hw.trans (hdom _)
    let k := retainedOpp67 G e i
    have hk : k ≠ b := fun h => hi' (Subtype.ext
      ((G.opposite_involutive i.val).symm.trans (congrArg G.opposite (congrArg Subtype.val h))))
    have hk' : k ≠ d := fun h => hi (Subtype.ext
      (G.opposite_involutive.injective (congrArg Subtype.val h)))
    rw [ho i k rfl, hyi i hi hi', hyi k hk hk', hs]
    exact (hold i.val).trans (hdom _)

theorem fiPromote {E : Type} [Fintype E] (B : Matrix E E ℕ)
    (x : E → ℝ) (hx : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i)
    (L : ℝ) (hL : 0 < L) (hsub : ∀ i, L*x i ≤ ∑ j, (B i j : ℝ)*x j) :
    ∃ (T : ℝ) (z : E → ℝ), 1 ≤ T ∧ L ≤ T ∧ (∀ i, 0 ≤ z i) ∧ (∃ i, 0 < z i) ∧
      ∀ i, T*z i ≤ ∑ j, (B i j : ℝ)*z j := by
  by_cases hl : 1 ≤ L
  · exact ⟨L,x,hl,le_rfl,hx,hxpos,hsub⟩
  let z : E → ℝ := fun i => if 0 < x i then 1 else 0
  have hz (i : E) : 0 ≤ z i := by unfold z; split <;> norm_num
  obtain ⟨i,hi⟩ := hxpos
  refine ⟨1,z,le_rfl,(not_le.mp hl).le,hz,⟨i,by simp [z, hi]⟩,?_⟩
  intro k
  have hn (j : E) (_ : j ∈ Finset.univ) : 0 ≤ (B k j : ℝ) * z j :=
    mul_nonneg (by positivity) (hz j)
  by_cases hk : 0 < x k
  · have h := (mul_pos hL hk).trans_le (hsub k)
    obtain ⟨j,hj,hp⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (Nat.cast_nonneg (B k j)) (hx j))).mp h
    have hjx : 0 < x j := pos_of_mul_pos_right hp (by positivity)
    have hjb : 0 < (B k j : ℝ) := pos_of_mul_pos_left hp (hx j)
    refine le_trans ?_ (Finset.single_le_sum hn hj)
    simp only [z,ite_eq_left hk,ite_eq_left hjx,mul_one]
    exact_mod_cast (show 0 < B k j by exact_mod_cast hjb)
  · have hz' : z k = 0 := ite_eq_right hk
    rw [hz', mul_zero]
    exact Finset.sum_nonneg hn

theorem fiDrop {V E W F : Type} [Fintype E] [Fintype F]
    (G : PairedGraph V E) (H : PairedGraph W F) (u v w : V) (e f : E)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : G.source e = w) (he' : G.target e = u) (hf : G.source f = w) (hf' : G.target f = v)
    (hfold : G.foldDeletion H u v e) : G.irredRadius ≤ H.irredRadius := by
  classical
  have hzero : 0 ≤ H.irredRadius := by rw [irredRadius67]; positivity
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨z,x,hx,hE,rfl⟩
  · exact hzero
  by_cases hz : z = 0
  · simpa [hz] using hzero
  have hxpos : ∃ i, 0 < ‖x i‖ := by
    by_contra h
    push Not at h
    exact hx (funext fun i => norm_eq_zero.mp (le_antisymm (h i) (norm_nonneg _)))
  obtain ⟨T,t,hT,hzT,ht,htpos,htsub⟩ := fiPromote (arcCount67 G)
    (fun i => ‖x i‖) (fun i => norm_nonneg _) hxpos ‖z‖ (norm_pos_iff.mpr hz)
    (absEigenCount67 G z x hE)
  obtain ⟨y,hy,hypos,hysub⟩ :=
    fiTransport G H u v w e f huv huw hvw he he' hf hf' hfold t ht htpos T hT htsub
  have ht0 : 0 ≤ T := zero_le_one.trans hT
  rw [irredRadius67]
  refine hzT.trans (radiusLower67 H.nonbacktracking T ht0 (fun k _ => ?_))
  simpa only [arcCount_complex67 H] using
    subsolutionNorm67 (arcCount67 H) y hy hypos T ht0 hysub k

theorem prove_claim_51 : Audit.A9224.claim_51 := by
  intro V E W F _ _ _ _ G H u v w e f drop huv huw hvw _ he he' hf hf' hd hfold
  rcases hd with rfl | rfl | rfl | rfl
  · exact fiDrop G H u v w _ f huv huw hvw he he' hf hf' hfold
  · exact fiDrop G H u v w e f huv huw hvw he he' hf hf' (fiReverse G H u v e hfold)
  · exact fiDrop G H v u w _ e huv.symm hvw huw hf hf' he he' (fiSwap G H u v _ hfold)
  · exact fiDrop G H v u w f e huv.symm hvw huw hf hf' he he'
      (fiSwap G H u v f (fiReverse G H u v f hfold))

end Sub.S10994
