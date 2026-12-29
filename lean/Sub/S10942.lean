import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10942

open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal
noncomputable def core66 (S D K : Finset N) := S.filter (fun n => n ∉ D ∧ ∀ m ∈ K, n+m ∈ S)
theorem boundedInL25 {F : W N} {f : CF N} {M : ℝ}
    (m : 1 ≤ M) (bound : ∀ n, ‖f n‖ ≤ M) : inL F f := by
  unfold inL sn
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=M))
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun i => bot_le)) ?_
  refine Filter.Eventually.of_forall fun i => ENNReal.ofReal_mono ?_
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  unfold energy avgR
  by_cases h : (F i).card = 0
  · simp [h,sq_nonneg]
  have pos : (0:ℝ) < (F i).card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ pos]
  calc
    _ ≤ ∑ _n ∈ F i, M^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (bound n) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]


open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

-- Test the row Cauchy--Schwarz bound against the conjugated phase
-- cut down to the exceptional set of that row.
theorem smallSum66 {F D : W N} {f : CF N} (mem : inL F f)
    (sub : ∀ j, D j ⊆ F j) (_ne : ∀ j, (F j).Nonempty)
    (lim : Tendsto (fun j => ((D j).card:ℝ) / (F j).card) atTop (𝓝 0)) (θ : ℝ) :
    Tendsto (fun j => (∑ n ∈ D j, f n * chi θ n) / ((F j).card:ℂ)) atTop (𝓝 0) := by
  -- Division by zero is total, so the estimate even holds on empty rows.
  obtain ⟨C,hC,bound⟩ := rootBound mem
  have tend : Tendsto (fun j => C.toReal * Real.sqrt (((D j).card:ℝ) / (F j).card))
      atTop (𝓝 0) := by simpa only [Real.sqrt_zero,mul_zero] using lim.sqrt.const_mul C.toReal
  refine squeeze_zero_norm' ?_ tend
  filter_upwards [bound] with j hj
  let g : CF N := fun n => if n ∈ D j then star (chi θ n) else 0
  have left : avr F (fun n => f n * star (g n)) j =
      (∑ n ∈ D j, f n * chi θ n) / ((F j).card:ℂ) := by
    unfold avr
    rw [← sum_subset (sub j) (fun n _ u => by simp [g,u])]
    exact congrArg (fun x : ℂ => x / ((F j).card:ℂ))
      (sum_congr rfl fun n u => by simp [g,u])
  have right : energy F g j = ((D j).card:ℝ) / (F j).card := by
    unfold energy avgR
    rw [← sum_subset (sub j) (fun n _ u => by simp [g,u])]
    have unit (n : N) (u : n ∈ D j) : ‖g n‖^2 = 1 := by
      rw [show g n = star (chi θ n) from ite_eq_left u,norm_star,phaseUnit,one_pow]
    rw [sum_congr rfl unit,sum_const,nsmul_eq_mul,mul_one]
  have cs := (rowCS F f g j).trans (mul_le_mul_left hj.le _)
  rw [left,rootEnergy,right] at cs
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) cs
  rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at real
  exact real

theorem grow66 {F : W N} (hf : fol F) :
    Tendsto (fun j => ((F j).card : ℝ)) atTop atTop := by
  have hg : grows F := cardGrows F hf.1 (· + ·) (fun _ _ _ h => add_left_cancel h) hf.2
  exact tendsto_natCast_atTop_atTop.comp hg

theorem coreBound66 (S D K : Finset N) {m : N} (hm : m ∈ K) :
    (((S \ (core66 S D K).image (fun n => n+m)).card : ℝ) / S.card) ≤
      D.card / (S.card : ℝ) + ∑ k ∈ K, gapSet S (S.image (· + k)) := by
  let L (k : N) := S.filter (fun n => n + k ∉ S)
  have hs : (core66 S D K).image (fun n => n+m) ⊆ S := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hn).2.2 m hm
  have hd : S \ core66 S D K ⊆ D ∪ K.biUnion L := by
    intro n hn
    obtain ⟨hn, hnc⟩ := mem_sdiff.mp hn
    apply mem_union.mpr
    by_cases h : n ∈ D
    · exact Or.inl h
    right
    by_contra bad
    refine hnc (mem_filter.mpr ⟨hn, h, ?_⟩)
    intro k hk
    by_contra hnk
    exact bad (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hn, hnk⟩⟩)
  have bound : (S \ core66 S D K).card ≤ D.card + ∑ k ∈ K, (L k).card :=
    (card_le_card hd).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_sdiff_of_subset hs, card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    ← card_sdiff_of_subset (show core66 S D K ⊆ S from filter_subset _ _)]
  calc
    _ ≤ ((D.card : ℝ) + ∑ k ∈ K, ((L k).card : ℝ)) / S.card := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast bound
    _ ≤ _ := by
      rw [add_div, Finset.sum_div]
      refine add_le_add le_rfl (sum_le_sum ?_)
      intro k _
      unfold gapSet
      rw [show (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat from
        Subsingleton.elim _ _]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      rw [← card_image_of_injective (L k) (show Function.Injective (· + k) from
        fun _ _ h => add_right_cancel h)]
      apply card_le_card
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      obtain ⟨hn, hnk⟩ := mem_filter.mp hn
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_image.mpr ⟨n, hn, rfl⟩, hnk⟩))

theorem coreLimit66 {F : W N} (hf : fol F) (D K : Finset N) {m : N} (hm : m ∈ K) :
    Tendsto (fun j => (((F j) \ (core66 (F j) D K).image (fun n => n+m)).card : ℝ) /
      (F j).card) atTop (𝓝 0) := by
  have hD : Tendsto (fun j => (D.card : ℝ) / (F j).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grow66 hf)
  have hK : Tendsto (fun j => ∑ k ∈ K, gapSet (F j) ((F j).image (· + k))) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum
      (f := fun k j => gapSet (F j) ((F j).image (· + k))) (a := fun _ => (0 : ℝ)) K
      (fun k _ => by
        have ht := hf.2 k
        unfold stableShifts at ht
        rw [show (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat from
          Subsingleton.elim _ _] at ht
        exact ht)
  have ht := hD.add hK
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro j
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact fun j => coreBound66 (F j) D K hm

open Audit.A3307 Finset Filter Topology

-- At each step keep the bits fixed on all earlier windows, and approximate
-- the first k targets on one larger index. No nesting of the windows is needed.
theorem glue66 (F : W N) (g : (N → Bool) → N → ℕ → ℂ) (z : N → ℂ)
    (loc : ∀ u v : N → Bool, ∀ j, (∀ n ∈ F j, u n = v n) → ∀ m, g u m j = g v m j)
    (ext : ∀ (D K : Finset N) (u : N → Bool), ∃ v : ℕ → N → Bool,
      (∀ j, ∀ n ∈ D, v j n = u n) ∧
      ∀ m ∈ K, Tendsto (fun j => g (v j) m j) atTop (𝓝 (z m))) :
    ∃ (u : N → Bool) (r : ℕ → ℕ), StrictMono r ∧
      ∀ m, Tendsto (fun k => g u m (r k)) atTop (𝓝 (z m)) := by
  classical
  let S := ℕ × Finset N × (N → Bool)
  let err (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have advance (k : ℕ) (s : S) : ∃ t : S,
      s.1 < t.1 ∧ s.2.1 ⊆ t.2.1 ∧ F t.1 ⊆ t.2.1 ∧
      (∀ n ∈ s.2.1, t.2.2 n = s.2.2 n) ∧
      ∀ m ∈ seg k, dist (g t.2.2 m t.1) (z m) < err k := by
    obtain ⟨v,fixV,lim⟩ := ext s.2.1 (seg k) s.2.2
    have good : ∀ᶠ j in atTop, ∀ m ∈ seg k, dist (g (v j) m j) (z m) < err k :=
      (eventually_all_finset _).mpr (fun m hm =>
        Metric.tendsto_nhds.mp (lim m hm) (err k) (by unfold err; positivity))
    obtain ⟨j,lt,ok⟩ := ((eventually_gt_atTop s.1).and good).exists
    exact ⟨(j,s.2.1 ∪ F j,v j),lt,subset_union_left,subset_union_right,fixV j,ok⟩
  choose step hs using advance
  let path : ℕ → S := Nat.rec (motive := fun _ => S) (0,∅,fun _ => false) step
  have nextStep (k : ℕ) :
      (path k).1 < (path (k+1)).1 ∧ (path k).2.1 ⊆ (path (k+1)).2.1 ∧
      F (path (k+1)).1 ⊆ (path (k+1)).2.1 ∧
      (∀ n ∈ (path k).2.1, (path (k+1)).2.2 n = (path k).2.2 n) ∧
      ∀ m ∈ seg k, dist (g (path (k+1)).2.2 m (path (k+1)).1) (z m) < err k :=
    hs k (path k)
  have stable (n : N) {i j : ℕ} (hij : i ≤ j) (hi : n ∈ (path i).2.1) :
      n ∈ (path j).2.1 ∧ (path j).2.2 n = (path i).2.2 n := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨hi,rfl⟩
    | succ j _ ih =>
      exact ⟨(nextStep j).2.1 ih.1, ((nextStep j).2.2.2.1 n ih.1).trans ih.2⟩
  have fixed (n : N) : ∃ b : Bool, ∀ k, n ∈ (path k).2.1 → b = (path k).2.2 n := by
    by_cases h : ∃ i, n ∈ (path i).2.1
    · obtain ⟨i,hi⟩ := h
      refine ⟨(path i).2.2 n,?_⟩
      intro k hk
      rcases le_total i k with le|le
      · exact (stable n le hi).2.symm
      exact (stable n le hk).2
    exact ⟨false,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  choose u hu using fixed
  refine ⟨u,fun k => (path (k+1)).1,strictMono_nat_of_lt_succ (fun k => (nextStep (k+1)).1),?_⟩
  intro m
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have van : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m.val, (tendsto_order.mp van).2 ε pos] with k hk small
  have mem : m ∈ seg k := by
    have mp := m.pos
    refine mem_image.mpr ⟨m.val-1,mem_range.mpr (by omega),?_⟩
    exact Subtype.ext (show m.val-1+1 = m.val by omega)
  have eq := loc u (path (k+1)).2.2 (path (k+1)).1
    (fun n hn => hu n (k+1) ((nextStep k).2.2.1 hn)) m
  exact lt_trans (eq.symm ▸ (nextStep k).2.2.2.2 m mem) small


open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

noncomputable def selected66 (θ : ℝ) (u : N → Bool) (n : N) : ℂ :=
  if u n then star (chi θ n) else 0

noncomputable def row66 (F : W N) (f : CF N) (θ : ℝ) (u : N → Bool) (m : N) :=
  avr F (fun n => shift f m n * star (selected66 θ u n))

theorem finite66 {F : W N} (hg : Tendsto (fun j => ((F j).card:ℝ)) atTop atTop)
    (D : Finset N) (g : CF N) :
    Tendsto (fun j => (∑ n ∈ F j ∩ D, g n) / ((F j).card : ℂ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun j => ?_) (hg.const_div_atTop (∑ n ∈ D, ‖g n‖))
  rw [norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _

theorem piece66 (S D K : Finset N) (u : N → Bool) (f : CF N) (θ : ℝ) (m : N) :
    let R := core66 S D K
    let v := fun n => if n ∈ D then u n else decide (n ∈ R)
    (∑ n ∈ S, shift f m n * star (selected66 θ v n)) =
      (∑ n ∈ S ∩ D, shift f m n * star (selected66 θ u n)) +
      (∑ n ∈ R.image (fun i => i+m), f n * chi θ n) * star (chi θ m) := by
  intro R v
  have inj : Function.Injective (fun i : N => i+m) := fun _ _ e => add_right_cancel e
  have unit : chi θ m * star (chi θ m) = 1 := by
    rw [Complex.star_def,Complex.mul_conj',phaseUnit];norm_num
  rw [sum_image inj.injOn,sum_mul]
  have form : S ∩ D = S.filter (· ∈ D) := by ext; simp
  rw [form,sum_filter]
  unfold R core66
  rw [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases h : n ∈ D
  · simp [v,h,selected66]
  by_cases k : ∀ t ∈ K, n+t ∈ S
  · have e : v n = true := by
      rw [show v n = decide (n ∈ R) by simp [v,h],decide_eq_true_eq]
      exact mem_filter.mpr ⟨hn,h,k⟩
    rw [ite_eq_right h,ite_eq_left (And.intro h k),zero_add]
    simp only [selected66,e,↓reduceIte,star_star,shift,phaseMul]
    rw [mul_assoc,mul_assoc,unit,mul_one]
  have e : v n = false := by
    have no : n ∉ R := fun a => k (mem_filter.mp a).2.2
    simp [v,h,no]
  rw [ite_eq_right h,ite_eq_right (fun a => k a.2)]
  simp [selected66,e]

theorem extract66 {F : W N} (hf : fol F) {f : CF N} (mem : inL F f) (θ : ℝ) (z : ℂ)
    (lim : Tendsto (avr F fun n => f n * chi θ n) atTop (𝓝 z)) :
    ∃ (u : N → Bool) (r : ℕ → ℕ), StrictMono r ∧
      ∀ m, ip (F ∘ r) (shift f m) (selected66 θ u) (z * star (chi θ m)) := by
  change ∃ u r, StrictMono r ∧
    ∀ m, Tendsto (fun k => row66 F f θ u m (r k)) atTop (𝓝 (z * star (chi θ m)))
  apply glue66 F (row66 F f θ)
  · intro u v j eq m
    unfold row66 avr
    congr 1
    exact sum_congr rfl fun n hn => by simp only [selected66,eq n hn]
  intro D K u
  let R := fun j => core66 (F j) D K
  let v := fun j n => if n ∈ D then u n else decide (n ∈ R j)
  refine ⟨v,fun j n hn => by simp [v,hn],?_⟩
  intro m hm
  let J := fun j => (R j).image (fun n => n+m)
  have sub (j) : J j ⊆ F j := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hn).2.2 m hm
  have tiny := smallSum66 (D := fun j => F j \ J j) mem
    (fun _ => sdiff_subset) hf.1 (coreLimit66 hf D K hm) θ
  have old := finite66 (grow66 hf) D (fun n => shift f m n * star (selected66 θ u n))
  have comb := old.add ((lim.sub tiny).mul_const (star (chi θ m)))
  rw [sub_zero,zero_add] at comb
  apply comb.congr'
  apply Eventually.of_forall
  intro j
  dsimp only [row66,avr]
  rw [piece66 (F j) D K u f θ m,sum_sdiff_eq_sub (sub j)]
  dsimp only [J,R]
  ring

theorem noMode66 {A F : W N} (ha : fol A) (sub : subW A F) {f : CF N}
    (mix : wm A f) (θ : ℝ) (z : ℂ)
    (lim : Tendsto (avr F fun n => f n * chi θ n) atTop (𝓝 z)) : z = 0 := by
  have hf := folSub A F ha sub
  have mem : inL F f := by
    obtain ⟨r,hr,e⟩ := sub
    exact (prove_claim_58 A F ha hf ⟨r,hr,Eventually.of_forall fun j => by rw [e];rfl⟩ f).trans_lt mix.1
  obtain ⟨u,r,hr,ips⟩ := extract66 hf mem θ z lim
  have bound : bd (selected66 θ u) := by
    refine ⟨1,fun n => ?_⟩
    unfold selected66
    split <;> simp [phaseUnit]
  have link : subW A (F ∘ r) := by
    obtain ⟨s,hs,rfl⟩ := sub
    exact ⟨s ∘ r,hs.comp hr,rfl⟩
  by_contra nz
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr nz
  have bad := mix.2 _ bound _ link _ ips (‖z‖/2) (by positivity)
  have all : {n | ‖z‖/2 < ‖z * star (chi θ n)‖} = Set.univ := by
    ext n
    simp [norm_mul,phaseUnit,half_lt_self pos]
  rw [all] at bad
  have eq : upper (F ∘ r) Set.univ = 1 := by
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro j
    have p : ((F (r j)).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hf.1 _)).ne'
    simp [proportion,div_self p]
  exact one_ne_zero (eq.symm.trans bad)

-- The target here is the implication from weak mixing to orthogonality on the line following Lemma 3.19. It does not assert the separate compactness premise cited on that line.
-- [REPAIR] PROOF_COMPLETION: use bounded tests on finite interiors with an increasing list of shifts. This avoids assuming any uniform bound on f or its shifted boundary values, and does not use the general compact-versus-mixing assertion.
theorem prove_claim_66 : Audit.A3307.claim_66 := by
  intro F hf f mix
  suffices anti F f from ⟨fun g h => by simpa using ipFlip (prove_claim_62 F hf g h f this),this⟩
  refine ⟨mix.1,?_⟩
  intro θ _ _
  by_contra bad
  obtain ⟨s,hs,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨r,hr,no⟩ := extraction_of_frequently_atTop hfreq
  have sub : subW F (F ∘ r) := ⟨r,hr,rfl⟩
  have folr := folSub F _ hf sub
  have mem : inL (F ∘ r) f :=
    (prove_claim_58 F _ hf folr ⟨r,hr,Eventually.of_forall fun _ => rfl⟩ f).trans_lt mix.1
  have test : inL (F ∘ r) (fun n => star (chi θ n)) := by
    apply boundedInL25 (M:=1) le_rfl
    intro i
    simp [phaseUnit]
  obtain ⟨B,⟨t,ht,rfl⟩,z,hz⟩ := prove_claim_61 _ folr _ _ mem test
  simp only [ip,star_star] at hz
  have zz := noMode66 hf ⟨r ∘ t,hr.comp ht,rfl⟩ mix θ z hz
  subst z
  obtain ⟨k,hk⟩ := (hz.eventually_mem hs).exists
  exact no (t k) hk


open Audit.A3307 Filter Topology
open scoped Classical ENNReal

theorem clamp17 {P : W N → Set (CF N)} (p : family P) {F : W N} (hf : fol F)
    {v : CF N} (hv : v ∈ P F) (a b : ℝ) :
    (fun n => Complex.ofReal (min (max (v n).re a) b)) ∈ P F := by
  obtain ⟨sub,c,conj,_,sup,_,_⟩ := p F hf
  have neg (g : CF N) (h : g ∈ P F) : -g ∈ P F := by
    simpa using sub.2.2.2 (-1) g h
  have re : (fun n => Complex.ofReal (v n).re) ∈ P F := by
    have t := sub.2.2.2 (1/2) _ (sub.2.2.1 v hv _ (conj v hv))
    convert t using 1
    funext n
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  have up := sup _ re _ (c a) (fun _ => rfl) (fun _ => rfl)
  have dn := sup _ (neg _ up) _ (c (↑(-b))) (fun _ => by simp) (fun _ => rfl)
  have r := neg _ dn
  convert r using 1
  funext n
  simp only [Pi.neg_apply,Complex.ofReal_re,← Complex.ofReal_neg]
  congr 1
  grind

theorem inherit17 {P : W N → Set (CF N)} (p : family P) {F : W N} (hf : fol F)
    (f : CF N) {v : CF N} (hv : v ∈ P F) :
    ∃ u ∈ P F, inheritI f u ∧ sn F (f-u) ≤ sn F (f-v) := by
  by_cases ok : ∃ c d, c ≤ d ∧ withinI f c d
  · obtain ⟨c,d,_,real,bounds⟩ := ok
    let S := Set.range (fun n => (f n).re)
    let a := sInf S
    let b := sSup S
    have below : BddBelow S := ⟨c,by rintro _ ⟨n,rfl⟩; exact (bounds n).1⟩
    have above : BddAbove S := ⟨d,by rintro _ ⟨n,rfl⟩; exact (bounds n).2⟩
    have mid (n : N) : a ≤ (f n).re ∧ (f n).re ≤ b :=
      ⟨csInf_le below ⟨n,rfl⟩,le_csSup above ⟨n,rfl⟩⟩
    have ab := (mid 1).1.trans (mid 1).2
    refine ⟨_,clamp17 p hf hv a b,?_,?_⟩
    · intro l r _ inp
      have la : l ≤ a := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact (inp.2 n).1)
      have br : b ≤ r := csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact (inp.2 n).2)
      exact ⟨fun n => rfl,fun n => ⟨la.trans (le_min (le_max_right _ _) ab), (min_le_right _ _).trans br⟩⟩
    refine limsup_le_limsup ?_
    refine Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro n _
    exact pow_le_pow_left₀ (norm_nonneg _) (clamped a b (f n) (v n) ⟨real n,mid n⟩).1 2
  exact ⟨v,hv,fun c d h w => (ok ⟨c,d,h,w⟩).elim,le_rfl⟩
open Audit.A3307 Filter Topology
open scoped Classical ENNReal

theorem aftSubG17 {A B D : W N} (h : aftW A B) (d : subW B D) : aftW A D := by
  obtain ⟨s,hs,eq⟩ := h
  obtain ⟨r,hr,rfl⟩ := d
  exact ⟨s ∘ r,hs.comp hr,hr.tendsto_atTop.eventually eq⟩

theorem familySubG17 {P : W N → Set (CF N)} (p : family P) {A B : W N}
    (ha : fol A) (hb : fol B) (e : aftW A B) : P A ⊆ P B :=
  (p A ha).2.2.2.2.2.2 B hb e

-- Minimize over all subsequences up to an initial finite segment.
-- Drop that segment in the selected window, preserving the estimate.
theorem selectG17 {P : W N → Set (CF N)} (p : family P) {A : W N}
    (ha : fol A) {f : CF N} (mem : inL A f) (ε : ℝ) (pos : 0 < ε) :
    ∃ B, subW A B ∧ ∃ v ∈ P B, ∀ D, fol D → aftW A D → ∀ w ∈ P D,
      sn B (f-v) ≤ sn D (f-w) + ENNReal.ofReal ε := by
  let S : Set ℝ≥0∞ := {x | ∃ D, fol D ∧ aftW A D ∧ ∃ w ∈ P D, sn D (f-w) = x}
  have test : sn A f ∈ S :=
    ⟨A,ha,⟨id,strictMono_id,Eventually.of_forall fun _ => rfl⟩,0,(p A ha).1.1,by simp⟩
  have fin : sInf S < ⊤ := lt_of_le_of_lt (sInf_le test) mem
  have gt := ENNReal.lt_add_right fin.ne (ENNReal.ofReal_pos.mpr pos).ne'
  obtain ⟨x,⟨C,hc,⟨r,hr,eq⟩,v,hv,rfl⟩,lt⟩ := sInf_lt_iff.mp gt
  obtain ⟨k,hk⟩ := eventually_atTop.mp eq
  let tail := fun j : ℕ => k+j
  have st : StrictMono tail := fun i j ij => Nat.add_lt_add_left ij k
  let B := C ∘ tail
  have hb := folSub C B hc ⟨tail,st,rfl⟩
  have aft : aftW C B := ⟨tail,st,Eventually.of_forall fun _ => rfl⟩
  have sub : subW A B := ⟨r ∘ tail,hr.comp st,funext fun j => hk (k+j) (by omega)⟩
  refine ⟨B,sub,v,familySubG17 p hc hb aft hv,?_⟩
  intro D hd ad w hw
  have low : sn D (f-w) ∈ S := ⟨D,hd,ad,w,hw,rfl⟩
  exact (prove_claim_58 C B hc hb aft _).trans
    (lt.le.trans (add_le_add_left (sInf_le low) _))

-- Compose the maps which embed later rows of the array in row k.
-- The identity extensions for j<k keep the diagonal map increasing everywhere.
theorem diagonalG17 (A : ℕ → W N) (h : ∀ i, subW (A i) (A (i+1))) :
    ∃ B, subW (A 0) B ∧ ∀ k, aftW (A k) B := by
  choose r hr eq using h
  let B : W N := fun j => A j j
  have liftRow (k : ℕ) : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ j ≥ k, B j = A k (t j) := by
    let R : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun i prev => if i < k then id else prev ∘ r i)
    have step (i : ℕ) : R (i+1) = if i < k then id else R i ∘ r i := rfl
    have sm (i : ℕ) : StrictMono (R i) := by
      induction i with
      | zero => exact strictMono_id
      | succ i ih =>
        rw [step]
        split
        · exact strictMono_id
        exact ih.comp (hr i)
    have front (i : ℕ) (hi : i ≤ k) : R i = id := by
      cases i with
      | zero => rfl
      | succ i => rw [step,ite_eq_left (show i < k by omega)]
    have lift (j : ℕ) (ge : k ≤ j) : A j = A k ∘ R j := by
      induction j, ge using Nat.le_induction with
      | base => rw [front k le_rfl];rfl
      | succ j ge ih =>
        rw [eq j,ih,step,ite_eq_right (not_lt.mpr ge)]
        rfl
    refine ⟨fun j => R j j,strictMono_nat_of_lt_succ ?_,?_⟩
    · intro j
      refine ((sm j) (Nat.lt_succ_self j)).trans_le ?_
      rw [step]
      split
      · next l => rw [front j l.le]
      exact (sm j).monotone ((hr j).id_le (j+1))
    intro j ge
    exact congrFun (lift j ge) j
  obtain ⟨t,st,all⟩ := liftRow 0
  refine ⟨B,⟨t,st,funext fun j => all j (Nat.zero_le j)⟩,?_⟩
  intro k
  obtain ⟨u,su,above⟩ := liftRow k
  exact ⟨u,su,eventually_atTop.mpr ⟨k,above⟩⟩

theorem diag17 {P : W N → Set (CF N)} (p : family P) {F : W N}
    (hf : fol F) {f : CF N} (mem : inL F f) :
    ∃ B, subW F B ∧ ∀ ε : ℝ, 0 < ε → ∃ v ∈ P B, ∀ D, subW B D → ∀ w ∈ P D,
      sn B (f-v) ≤ sn D (f-w) + ENNReal.ofReal ε := by
  let S := {A : W N // fol A ∧ inL A f}
  let err := fun k : ℕ => 1/((k:ℝ)+1)
  have advance (k : ℕ) (A : S) : ∃ B : S, subW A.val B.val ∧ ∃ v ∈ P B.val,
      ∀ D, fol D → aftW A.val D → ∀ w ∈ P D,
        sn B.val (f-v) ≤ sn D (f-w) + ENNReal.ofReal (err k) := by
    obtain ⟨B,sub,ok⟩ := selectG17 p A.property.1 A.property.2 (err k) (by unfold err; positivity)
    have hb := folSub _ _ A.property.1 sub
    have aft : aftW A.val B := by
      obtain ⟨r,hr,rfl⟩ := sub
      exact ⟨r,hr,Eventually.of_forall fun _ => rfl⟩
    have ib : inL B f := lt_of_le_of_lt (prove_claim_58 _ _ A.property.1 hb aft f) A.property.2
    exact ⟨⟨B,hb,ib⟩,sub,ok⟩
  choose step hs using advance
  let path : ℕ → S := Nat.rec (motive := fun _ => S) ⟨F,hf,mem⟩ step
  obtain ⟨B,sub,aft⟩ := diagonalG17 (fun j => (path j).val) (fun j => (hs j (path j)).1)
  have hb := folSub F B hf sub
  refine ⟨B,sub,?_⟩
  intro ε pos
  have van : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,lt⟩ := ((tendsto_order.mp van).2 ε pos).exists
  obtain ⟨v,hv,near⟩ := (hs k (path k)).2
  have hk := (path (k+1)).property.1
  refine ⟨v,familySubG17 p hk hb (aft (k+1)) hv,?_⟩
  intro D ds w hw
  have est := near D (folSub B D hb ds) (aftSubG17 (aft k) ds) w hw
  exact (prove_claim_58 _ B hk hb (aft (k+1)) _).trans
    (est.trans (add_le_add_right (ENNReal.ofReal_le_ofReal lt.le) _))

theorem diffMemR17 {F : W N} {S : Set (CF N)} (p : subC F S) {x y : CF N}
    (hx : x ∈ S) (hy : y ∈ S) : x-y ∈ S := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    p.2.2.1 x hx _ (p.2.2.2 (-1) y hy)

theorem inLDiffR17 {F : W N} {x y : CF N} (hx : inL F x) (hy : inL F y) :
    inL F (x-y) := by
  have hs : sn F (-y) = sn F y := by simpa using snScale F y (-1)
  unfold inL
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (snAdd F x (-y))
    (ENNReal.add_lt_top.mpr ⟨hx, by rw [hs]; exact hy⟩)

theorem midEnerR17 (F : W N) (f x y : CF N) (i : ℕ) :
    4 * energy F (f - (1 / 2 : ℂ) • (x + y)) i + energy F (x-y) i =
      2 * energy F (f-x) i + 2 * energy F (f-y) i := by
  have e₁ := enerPlus F (f-y) (f-x) i
  have e₂ := enerSub F (f-y) (f-x) i
  have he : f-y+(f-x) = (2 : ℂ) • (f - (1 / 2 : ℂ) • (x + y)) := by
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, enerScale, Complex.norm_ofNat] at e₁
  rw [show f-y-(f-x) = x-y by abel] at e₂
  linarith only [e₁, e₂]

theorem midBoundR17 {F : W N} {f x y : CF N}
    (hx : inL F (f-x)) (hy : inL F (f-y))
    (hm : inL F (f - (1 / 2 : ℂ) • (x + y))) (hd : inL F (x-y))
    (hip : hasIP F (x-y) (x-y)) :
    4 * (sn F (f - (1 / 2 : ℂ) • (x + y))).toReal ^ 2 + (sn F (x-y)).toReal ^ 2 ≤
      2 * (sn F (f-x)).toReal ^ 2 + 2 * (sn F (f-y)).toReal ^ 2 := by
  obtain ⟨r, hr, hm'⟩ := topEner hm
  obtain ⟨s, hs, hd'⟩ := topEner hd
  obtain ⟨z, hz⟩ := hip
  have eq := tendsto_nhds_unique ((tendSelf hz).comp hs) hd'
  have lim := ((tendsto_const_nhds (x := (4:ℝ))).mul hm').add ((tendSelf hz).comp hr)
  rw [eq] at lim
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto lim
  have ht : 0 < ε / 4 := by positivity
  filter_upwards [hr.eventually (enerUpper hx _ ht), hr.eventually (enerUpper hy _ ht)]
    with j hj hk
  simp only [Function.comp_apply]
  linarith only [midEnerR17 F f x y (r j), hj, hk]

theorem sqNearR17 {a b M δ ε : ℝ}
    (a0 : 0 ≤ a) (δ0 : 0 ≤ δ) (approx : a ≤ b+δ) (bound : a ≤ M)
    (small : 8 * M * δ ≤ ε^2) :
    2*a^2 ≤ 2*b^2 + ε^2/2 := by
  have h := mul_le_mul_of_nonneg_left approx a0
  have h' := mul_le_mul_of_nonneg_right bound δ0
  linarith only [h, h', small, sq_nonneg (a-b)]

theorem para17 {P : W N → Set (CF N)} (p : family P) {F : W N} (hf : fol F)
    {f : CF N} (mem : inL F f) (v : ℕ → CF N) (hv : ∀ j, v j ∈ P F)
    (near : ∀ j, ∀ w ∈ P F,
      sn F (f-v j) ≤ sn F (f-w) + ENNReal.ofReal (1 / ((j:ℝ)+1))) :
    seqC F v := by
  have s := (p F hf).1
  have hv' (j : ℕ) := s.2.1 (v j) (hv j)
  have dist (w : CF N) (hw : w ∈ P F) : sn F (f-w) < ⊤ :=
    inLDiffR17 mem (s.2.1 w hw)
  have approx (j : ℕ) (w : CF N) (hw : w ∈ P F) :
      (sn F (f-v j)).toReal ≤ (sn F (f-w)).toReal + 1 / ((j:ℝ)+1) := by
    have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨dist w hw, ENNReal.ofReal_lt_top⟩).ne (near j w hw)
    rwa [ENNReal.toReal_add (dist w hw).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h
  let M := (sn F f).toReal + 1
  have bound (j : ℕ) : (sn F (f-v j)).toReal ≤ M := by
    have h := approx j 0 s.1
    rw [sub_zero] at h
    apply h.trans
    exact add_le_add le_rfl (div_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨hv', ?_⟩
  intro ε hε
  have lim : Tendsto (fun j : ℕ => 8 * M * (1 / ((j:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 8*M)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨k, small⟩ := eventually_atTop.mp
    (lim.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity)))
  refine ⟨k, ?_⟩
  intro m hm n hn
  let w := (1 / 2 : ℂ) • (v m + v n)
  have hw : w ∈ P F := s.2.2.2 _ _ (s.2.2.1 _ (hv m) _ (hv n))
  have hd := diffMemR17 s (hv m) (hv n)
  have hd' : sn F (v m-v n) < ⊤ := s.2.1 _ hd
  have hi := (p F hf).2.2.2.1 _ hd _ hd
  have hpara := midBoundR17 (x := v m) (y := v n) (f := f)
    (dist _ (hv m)) (dist _ (hv n)) (dist w hw) hd' hi
  have hb (j : ℕ) (hj : k ≤ j) :=
    sqNearR17 ENNReal.toReal_nonneg (by positivity) (approx j w hw) (bound j) (small j hj).le
  rw [ENNReal.le_ofReal_iff_toReal_le hd'.ne hε.le, ← sq_le_sq₀ ENNReal.toReal_nonneg hε.le]
  linarith only [hpara, hb m hm, hb n hn]


open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

theorem aftM17 {F D : W N} (hs : subW F D) : aftW F D := by
  obtain ⟨r,hr,rfl⟩ := hs
  exact ⟨r,hr,Eventually.of_forall (fun _ => rfl)⟩

theorem diffM17 {F : W N} {f u : CF N} (hf : inL F f) (hu : inL F u) :
    inL F (f-u) := by
  have neg : inL F (-u) := by
    unfold inL
    rw [← neg_one_smul ℂ u,snScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu
  unfold inL
  rw [sub_eq_add_neg]
  exact (snAdd F f (-u)).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,neg⟩)

-- Test the scalar inequality with a real multiple of the conjugate.
theorem scalarM17 {z : ℂ} {b : ℝ}
    (ineq : ∀ c : ℂ, 2 * (c*z).re ≤ ‖c‖^2 * b) : z = 0 := by
  by_contra bad
  let t : ℝ := 1 / (|b|+1)
  have tp : 0 < t := by unfold t; positivity
  have tb : t*b < 1 := by
    unfold t
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),one_mul]
    exact lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_right _ zero_lt_one)
  have re : ((t:ℂ) * star z * z).re = t * ‖z‖^2 := by
    rw [mul_assoc,Complex.star_def,mul_comm _ z,Complex.mul_conj,
      ←Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have bound := ineq ((t:ℂ) * star z)
  rw [re,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp] at bound
  have less := mul_lt_mul_of_pos_left tb (mul_pos tp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr bad)))
  nlinarith only [less,bound,mul_pos tp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr bad))]

-- Along a subsequence attaining the limsup for a perturbed residual,
-- the polarization identity supplies a limit for the original energy.
theorem polarM17 {D : W N} {x v : CF N} {z q : ℂ} (hx : inL D x)
    (hvv : ip D v v q) (hvx : ip D v x z)
    (best : ∀ c : ℂ, inL D (x-c • v) ∧ sn D x ≤ sn D (x-c • v)) : z = 0 := by
  apply scalarM17 (b:=q.re)
  intro c
  obtain ⟨hy,le⟩ := best c
  obtain ⟨r,hr,top⟩ := topEner hy
  have a : Tendsto (fun j => ‖c‖^2 * energy D v (r j)) atTop (𝓝 (‖c‖^2*q.re)) :=
    ((tendSelf hvv).comp hr).const_mul _
  have pair : Tendsto (fun j => c * pairA D v x (r j)) atTop (𝓝 (c*z)) :=
    (Tendsto.comp hvx hr).const_mul _
  have b : Tendsto (fun j => 2 * (c * pairA D v x (r j)).re)
      atTop (𝓝 (2*(c*z).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp pair).const_mul _
  have eq (j : ℕ) : energy D (x-c • v) (r j) - ‖c‖^2 * energy D v (r j) +
      2 * (c * pairA D v x (r j)).re = energy D x (r j) := by
    rw [enerSub,enerScale,pScale]
    ring
  have lim : Tendsto (energy D x ∘ r) atTop
      (𝓝 ((sn D (x-c • v)).toReal^2 - ‖c‖^2*q.re + 2*(c*z).re)) :=
    ((top.sub a).add b).congr' (Eventually.of_forall eq)
  have up := boundEner hr lim hx
  have lo := pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (ne_of_lt hy) le) 2
  linarith only [up,lo]

theorem orth17 {P : W N → Set (CF N)} (p : family P)
    {F : W N} (hf : fol F) {f u : CF N} (mem : inL F f) (hu : u ∈ P F)
    (near : ∀ D, subW F D → ∀ w ∈ P D, sn F (f-u) ≤ sn D (f-w)) :
    orthC F (P F) (f-u) := by
  have hx := diffM17 mem ((p F hf).1.2.1 u hu)
  refine ⟨hx,?_⟩
  intro v hv
  change Tendsto (pairA F v (f-u)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε ep
  by_contra bad
  obtain ⟨s,hs,out⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  let B := F ∘ s
  have fb : subW F B := ⟨s,hs,rfl⟩
  have hb := folSub F B hf fb
  have lift (C : W N) (h : fol C) (sub : subW F C) : P F ⊆ P C :=
    (p F hf).2.2.2.2.2.2 C h (aftM17 sub)
  have xb : inL B (f-u) :=
    lt_of_le_of_lt (prove_claim_58 F B hf hb (aftM17 fb) _) hx
  obtain ⟨D,bd,z,ipz⟩ := prove_claim_61 B hb v (f-u)
    ((p B hb).1.2.1 v (lift B hb fb hv)) xb
  have hd := folSub B D hb bd
  obtain ⟨t,ht,dt⟩ := bd
  have fd : subW F D := ⟨s ∘ t,hs.comp ht,dt⟩
  have xd := prove_claim_58 F D hf hd (aftM17 fd) (f-u)
  have xd' : inL D (f-u) := lt_of_le_of_lt xd hx
  have vd := lift D hd fd hv
  have ud := lift D hd fd hu
  obtain ⟨q,ipq⟩ := (p D hd).2.2.2.1 v vd v vd
  have zero : z = 0 := by
    apply polarM17 xd' ipq ipz
    intro c
    have sub := (p D hd).1
    have cv := sub.2.2.2 c v vd
    refine ⟨diffM17 xd' (sub.2.1 _ cv),?_⟩
    rw [sub_sub]
    exact xd.trans (near D fd _ (sub.2.2.1 u ud _ cv))
  rw [zero] at ipz
  have ip0 : Tendsto (pairA D v (f-u)) atTop (𝓝 0) := ipz
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ip0 ε ep).exists
  rw [dt] at hj
  exact out (t j) hj


-- [REPAIR] PROOF_COMPLETION: choose a sequence of approximate minimizers on refined windows, controlling the distance even on further subsequences. The parallelogram law makes these approximations Cauchy, and any nonzero limiting correlation would improve the distance.
theorem prove_claim_17 : Audit.A3307.claim_17 := by
  intro P p F hf f mem
  obtain ⟨B,s,approx⟩ := diag17 p hf mem
  have hb := folSub F B hf s
  have mb : inL B f := by
    obtain ⟨r,hr,rfl⟩ := s
    exact (prove_claim_58 F _ hf hb ⟨r,hr,Eventually.of_forall fun _ => rfl⟩ f).trans_lt mem
  let δ := fun j : ℕ => 1/((j:ℝ)+1)
  have pos (j) : 0 < δ j := by dsimp [δ];positivity
  have approx' (j : ℕ) : ∃ v ∈ P B, inheritI f v ∧
      ∀ D, subW B D → ∀ w ∈ P D, sn B (f-v) ≤ sn D (f-w) + ENNReal.ofReal (δ j) := by
    obtain ⟨g,hg,h⟩ := approx _ (pos j)
    obtain ⟨v,hv,hv',le⟩ := inherit17 p hb f hg
    exact ⟨v,hv,hv',fun D t w hw => le.trans (h D t w hw)⟩
  choose v hv hh good using approx'
  have cauchy := para17 p hb mb v hv (fun j => good j B (subSelf B))
  obtain ⟨u,⟨mu,conv⟩,rng⟩ := together B hb v cauchy
  have hu : u ∈ P B := by
    apply (p B hb).2.2.2.2.2.1 u mu
    intro ε he
    obtain ⟨j,hj⟩ := (conv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
    exact ⟨v j,hv j,hj⟩
  have small : Tendsto (fun j => ENNReal.ofReal (δ j)) atTop (𝓝 0) := by
    have td : Tendsto δ atTop (𝓝 0) := by
      exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
    simpa using ENNReal.tendsto_ofReal td
  have near (D) (t : subW B D) (w) (hw : w ∈ P D) : sn B (f-u) ≤ sn D (f-w) := by
    have lim := ((tendsto_const_nhds (x := sn D (f-w))).add small).add conv
    rw [add_zero,add_zero] at lim
    refine ge_of_tendsto lim (Eventually.of_forall fun j => ?_)
    have aux : f-u = (f-v j)+(-1:ℂ) • (u-v j) := by rw [neg_one_smul];abel
    rw [aux]
    apply (snAdd B _ _).trans
    rw [snScale]
    simpa using add_le_add_left (good j D t w hw) (sn B (u-v j))
  refine ⟨B,u,s,orth17 p hb mb hu near,⟨hu,near B (subSelf B)⟩,?_⟩
  exact fun a b le h => rng a b le fun j => hh j a b le h

-- [REPAIR] PROOF_COMPLETION: the projection above was obtained independently of this lemma. Use it to obtain simultaneous existence for the whole family.
theorem prove_claim_18 : Audit.A3307.claim_18 := by
  intro P p F hf f mem
  obtain ⟨B,u,s,h⟩ := prove_claim_17 P p F hf f mem
  refine ⟨B,s,?_⟩
  intro v hv
  obtain ⟨z,hz⟩ := (p B (folSub F B hf s)).2.2.2.1 _ h.2.1.1 _ hv
  have a := ipFlip (h.1.2 v hv)
  refine ⟨star (0:ℂ) + z,?_⟩
  have hsum := (show Tendsto (pairA B (f-u) v) atTop _ from a).add
    (show Tendsto (pairA B u v) atTop _ from hz)
  apply hsum.congr'
  apply Eventually.of_forall
  intro j
  change pairA B (f-u) v j + pairA B u v j = pairA B f v j
  rw [pSub,sub_add_cancel]

open Audit.A3307 Finset

theorem const16 (c : ℂ) : trig (fun _ => c) := by
  refine ⟨1,fun _ => c,fun _ => 0,fun _ => ⟨le_rfl,zero_lt_one⟩,?_⟩
  intro n
  simp [chi]

theorem wave16 {θ : ℝ} (h : 0 ≤ θ ∧ θ < 1) : trig (chi θ) := by
  refine ⟨1,fun _ => 1,fun _ => θ,fun _ => h,?_⟩
  intro n
  simp

-- Products add the frequencies and conjugation replaces θ by 1-θ.
-- All resulting frequencies lie in [0,2), so one reduction suffices.
theorem trigListG16 {X : Type} [Fintype X] {u : CF N} (c : X → ℂ) (θ : X → ℝ)
    (h : ∀ i, 0 ≤ θ i ∧ θ i < 2) (e : ∀ n, u n = ∑ i, c i * chi (θ i) n) :
    trig u := by
  let w := fun i => if θ i < 1 then θ i else θ i - 1
  have bound (i) : 0 ≤ w i ∧ w i < 1 := by
    have := h i
    unfold w
    split <;> constructor <;> linarith
  have eq (i n) : chi (w i) n = chi (θ i) n := by
    have one : chi 1 n = 1 := by
      have zero : chi 0 n = 1 := by simp [chi]
      simpa [zero] using (phaseConj 0 n).symm
    unfold w
    split
    · rfl
    rw [← phaseDiff,one,star_one,mul_one]
  let p := (Fintype.equivFin X).symm
  refine ⟨Fintype.card X,c ∘ p,w ∘ p,fun i => bound (p i),?_⟩
  intro n
  simp only [Function.comp_apply,eq]
  exact (e n).trans (p.sum_comp (fun i => c i * chi (θ i) n)).symm

theorem add16 {u v : CF N} (a : trig u) (b : trig v) : trig (u+v) := by
  obtain ⟨p,c,θ,h,e⟩ := a
  obtain ⟨q,d,φ,k,r⟩ := b
  apply trigListG16 (Sum.elim c d) (Sum.elim θ φ)
  · rintro (i|i)
    · exact ⟨(h i).1,lt_trans (h i).2 one_lt_two⟩
    exact ⟨(k i).1,lt_trans (k i).2 one_lt_two⟩
  intro n
  rw [Pi.add_apply,e,r,Fintype.sum_sum_type]
  rfl

theorem mul16 {u v : CF N} (a : trig u) (b : trig v) : trig (u*v) := by
  obtain ⟨p,c,θ,h,e⟩ := a
  obtain ⟨q,d,φ,k,r⟩ := b
  apply trigListG16 (fun z : Fin p × Fin q => c z.1 * d z.2) (fun z => θ z.1 + φ z.2)
  · rintro ⟨i,j⟩
    exact ⟨add_nonneg (h i).1 (k j).1, by dsimp; linarith [(h i).2,(k j).2]⟩
  intro n
  rw [Pi.mul_apply,e,r,Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [chi,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem scale16 (c : ℂ) {u : CF N} (a : trig u) : trig (c • u) := by
  obtain ⟨p,d,θ,h,e⟩ := a
  refine ⟨p,fun i => c * d i,θ,h,?_⟩
  intro n
  rw [Pi.smul_apply,smul_eq_mul,e,mul_sum]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem conj16 {u : CF N} (a : trig u) : trig (fun n => star (u n)) := by
  obtain ⟨p,c,θ,h,e⟩ := a
  apply trigListG16 (fun i => star (c i)) (fun i => 1 - θ i)
  · intro i
    have := h i
    constructor <;> linarith
  intro n
  rw [e,star_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [star_mul,phaseConj,mul_comm]

theorem bd16 {u : CF N} (a : trig u) : bd u := by
  obtain ⟨p,c,θ,_,e⟩ := a
  refine ⟨∑ i, ‖c i‖,?_⟩
  intro n
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phaseUnit,mul_one,le_refl]


open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

theorem subNorm16 {F : W N} {u v : CF N} (h : ∀ n, ‖u n‖ ≤ ‖v n‖) :
    sn F u ≤ sn F v := by
  refine limsup_le_limsup ?_
  refine Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h n) _

theorem supNorm16 {F : W N} {u : CF N} {M : ℝ} (p : 0 ≤ M) (h : ∀ n, ‖u n‖ ≤ M) :
    sn F u ≤ ENNReal.ofReal M := by
  unfold sn
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => bot_le)) ?_
  refine Eventually.of_forall fun i => ENNReal.ofReal_mono (Real.sqrt_le_iff.mpr ⟨p,?_⟩)
  unfold energy avgR
  by_cases e : (F i).card = 0
  · simp [e,sq_nonneg]
  have pos : (0:ℝ) < (F i).card := by exact_mod_cast Nat.pos_of_ne_zero e
  rw [div_le_iff₀ pos]
  calc
    _ ≤ ∑ _n ∈ F i, M^2 := sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h n) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem inTrig16 {F : W N} (_hf : fol F) {u : CF N} (a : trig u) : inL F u := by
  obtain ⟨M,h⟩ := bd16 a
  exact (supNorm16 ((norm_nonneg _).trans (h 1)) h).trans_lt ENNReal.ofReal_lt_top

theorem inside16 {F : W N} (hf : fol F) {u : CF N} (a : u ∈ bes F) : inL F u := by
  obtain ⟨v,hv,e⟩ := a 1 zero_lt_one
  have h := snAdd F (u-v) v
  rw [sub_add_cancel] at h
  exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨e.trans ENNReal.ofReal_lt_top,inTrig16 hf hv⟩)

theorem exact16 {F : W N} {u : CF N} (a : trig u) : u ∈ bes F := by
  intro ε h
  exact ⟨u,a,by rw [sub_self,snZero];exact ENNReal.ofReal_pos.mpr h⟩

theorem half16 {F : W N} {x y : CF N} {ε : ℝ} (p : 0 < ε)
    (a : sn F x < ENNReal.ofReal (ε/2)) (b : sn F y < ENNReal.ofReal (ε/2)) :
    sn F (x+y) < ENNReal.ofReal ε := by
  have h := (snAdd F x y).trans_lt (ENNReal.add_lt_add a b)
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at h

theorem sum16 {F : W N} {x y : CF N} (a : x ∈ bes F) (b : y ∈ bes F) : x+y ∈ bes F := by
  intro ε h
  obtain ⟨u,hu,e⟩ := a (ε/2) (by positivity)
  obtain ⟨v,hv,d⟩ := b (ε/2) (by positivity)
  refine ⟨u+v,add16 hu hv,?_⟩
  rw [show x+y-(u+v) = (x-u)+(y-v) by abel]
  exact half16 h e d

theorem smul16 {F : W N} (c : ℂ) {x : CF N} (a : x ∈ bes F) : c • x ∈ bes F := by
  by_cases z : c = 0
  · rw [z,zero_smul]
    exact exact16 (const16 0)
  intro ε h
  have pos := norm_pos_iff.mpr z
  obtain ⟨u,hu,e⟩ := a (ε/‖c‖) (by positivity)
  refine ⟨c • u,scale16 c hu,?_⟩
  rw [← smul_sub,snScale]
  have b := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr pos).ne'
    ENNReal.ofReal_ne_top e
  rwa [← ENNReal.ofReal_mul pos.le,mul_div_cancel₀ _ pos.ne'] at b

theorem star16 {F : W N} {x : CF N} (a : x ∈ bes F) :
    (fun i => star (x i)) ∈ bes F := by
  intro ε he
  obtain ⟨u,hu,h⟩ := a ε he
  refine ⟨_,conj16 hu,lt_of_le_of_lt (subNorm16 ?_) h⟩
  intro n
  simp only [Pi.sub_apply,← star_sub,norm_star,le_refl]

theorem closed16 (F : W N) : closedC F (bes F) := by
  intro x _ a ε p
  obtain ⟨y,hy,h⟩ := a (ε/2) (by positivity)
  obtain ⟨v,hv,e⟩ := hy (ε/2) (by positivity)
  refine ⟨v,hv,?_⟩
  rw [show x-v = (x-y)+(y-v) by abel]
  exact half16 p h e
theorem evalR16 {w : N → ℝ} (a : trig (fun n => Complex.ofReal (w n)))
    (p : Polynomial ℝ) : trig (fun n => Complex.ofReal (p.eval (w n))) := by
  induction p using Polynomial.induction_on with
  | C c => simpa using const16 c
  | add p q hp hq =>
    simpa only [Pi.add_def, Polynomial.eval_add, Complex.ofReal_add] using add16 hp hq
  | monomial k c ih =>
    simpa only [Pi.mul_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, pow_succ, Complex.ofReal_mul, mul_assoc] using mul16 ih a

theorem absNearR16 {u : CF N} (a : trig u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : CF N, trig v ∧ ∀ n, ‖Complex.ofReal ‖u n‖ - v n‖ ≤ δ := by
  obtain ⟨M, bound⟩ := bd16 a
  have sq : trig (fun n => Complex.ofReal (‖u n‖^2)) := by
    simpa only [Pi.mul_def, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      using mul16 a (conj16 a)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (M^2)
    Real.sqrt Real.continuous_sqrt.continuousOn δ hδ
  refine ⟨_, evalR16 sq p, ?_⟩
  intro n
  have h := hp (‖u n‖^2) ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (bound n) 2⟩
  rw [Real.sqrt_sq (norm_nonneg _), abs_sub_comm] at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.le

theorem norm16 {F : W N} (_hf : fol F) {u : CF N} (a : u ∈ bes F) :
    (fun n => Complex.ofReal ‖u n‖) ∈ bes F := by
  intro ε hε
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨v, hv, near⟩ := a _ hp
  obtain ⟨w, hw, bound⟩ := absNearR16 hv hp
  let g : CF N → CF N := fun f n => Complex.ofReal ‖f n‖
  have left : sn F (g u - g v) < ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (subNorm16 ?_) near
    intro n
    simp only [g, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  have right : sn F (g v - w) ≤ ENNReal.ofReal (ε / 2) := supNorm16 hp.le bound
  refine ⟨w, hw, ?_⟩
  change sn F (g u - w) < _
  rw [← sub_add_sub_cancel (g u) (g v) w]
  apply lt_of_le_of_lt (snAdd F _ _)
  have ht := ENNReal.add_lt_add_of_lt_of_le (right.trans_lt ENNReal.ofReal_lt_top).ne left right
  rwa [← ENNReal.ofReal_add hp.le hp.le, add_halves] at ht

open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

theorem approxPairM16 {F : W N} (hf : fol F) {u v : CF N} (a : u ∈ bes F)
    (hu : inL F u) (hv : inL F v) (test : ∀ g, trig g → hasIP F g v) : hasIP F u v := by
  obtain ⟨C, hC, bound⟩ := rootBound hv
  have cauchy : CauchySeq (pairA F u v) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε pe
    let δ := ε / 3 / (C.toReal + 1)
    have pc : 0 ≤ C.toReal := ENNReal.toReal_nonneg
    have pd : 0 < δ := by unfold δ; positivity
    obtain ⟨g, hg, small⟩ := a δ pd
    have ap : ∀ᶠ i in atTop, rootEnergy F (u-g) i < ENNReal.ofReal δ :=
      eventually_lt_of_limsup_lt small
    have close : ∀ᶠ i in atTop, dist (pairA F u v i) (pairA F g v i) ≤ ε / 3 := by
      filter_upwards [bound, ap] with i bi ai
      rw [dist_eq_norm, ← pSub]
      have cs : ENNReal.ofReal ‖pairA F (u-g) v i‖ ≤ ENNReal.ofReal δ * C :=
        (rowCS F (u-g) v i).trans (mul_le_mul' ai.le bi.le)
      have est := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) cs
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal pd.le] at est
      have m : δ * (C.toReal + 1) = ε / 3 := div_mul_cancel₀ _ (by positivity)
      linarith only [m, pd, est]
    obtain ⟨z, hz⟩ := test g hg
    change Tendsto (pairA F g v) atTop (𝓝 z) at hz
    obtain ⟨j, hj⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) (by positivity)
    obtain ⟨k, hk⟩ := eventually_atTop.1 close
    refine ⟨max j k, fun m hm n hn => ?_⟩
    have mid := hj m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have left := hk m (le_of_max_le_right hm)
    have right := hk n (le_of_max_le_right hn)
    rw [dist_comm] at right
    refine lt_of_le_of_lt (dist_triangle4 _ (pairA F g v m) (pairA F g v n) _) ?_
    linarith only [mid, left, right]
  obtain ⟨D, ⟨r, hr, rfl⟩, z, ipz⟩ := prove_claim_61 F hf u v hu hv
  have iz : Tendsto (pairA F u v ∘ r) atTop (𝓝 z) := ipz
  exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq cauchy hr.tendsto_atTop iz⟩

theorem pair16 {F : W N} (hf : fol F) {u v : CF N} (a : u ∈ bes F) (b : v ∈ bes F)
    (hu : inL F u) (hv : inL F v) : hasIP F u v := by
  apply approxPairM16 hf a hu hv
  intro g tg
  have gt := inTrig16 hf tg
  obtain ⟨z, ipz⟩ := approxPairM16 hf b hv gt (fun h th => (prove_claim_15 F hf).2 h g th tg)
  exact ⟨star z, ipFlip ipz⟩


theorem max16 {F : W N} (hf : fol F) {u v : CF N} (a : u ∈ bes F) (b : v ∈ bes F)
    (ru : realF u) (rv : realF v) :
    (fun n => Complex.ofReal (max (u n).re (v n).re)) ∈ bes F := by
  have dif : u-v ∈ bes F := by
    simpa [sub_eq_add_neg] using sum16 a (smul16 (-1) b)
  have t := smul16 (1/2) (sum16 (sum16 a b) (norm16 hf dif))
  convert t using 1
  funext n
  have eu : u n = ↑(u n).re := by apply Complex.ext <;> simp [ru n]
  have ev : v n = ↑(v n).re := by apply Complex.ext <;> simp [rv n]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  generalize (u n).re = x at *
  generalize (v n).re = y at *
  rw [eu,ev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total x y with h|h
  · rw [max_eq_right h,abs_of_nonpos (by linarith),Complex.ofReal_neg,Complex.ofReal_sub]
    ring
  rw [max_eq_left h,abs_of_nonneg (by linarith),Complex.ofReal_sub]
  ring

-- [REPAIR] PROOF_COMPLETION: to approximate the absolute value of a complex trigonometric polynomial t, approximate sqrt on a compact real interval and substitute t times its complex conjugate. This uses real polynomial approximation and requires no holomorphic approximation of modulus.
theorem prove_claim_16 : Audit.A3307.claim_16 := by
  intro F hf
  refine ⟨⟨exact16 (const16 0),fun _ a => inside16 hf a,fun _ a _ b => sum16 a b,
    fun c _ a => smul16 c a⟩,fun c => exact16 (const16 c),fun _ a => star16 a,
    fun _ a _ b => pair16 hf a b (inside16 hf a) (inside16 hf b),
    fun _ a _ b => max16 hf a b,closed16 F,?_⟩
  intro B hb s f h ε e
  obtain ⟨g,hg,dist⟩ := h ε e
  exact ⟨g,hg,(prove_claim_58 F B hf hb s _).trans_lt dist⟩

theorem prove_claim_14 : Audit.A3307.claim_14 := by
  intro F hf f mem
  obtain ⟨B,u,hb,orth,minim,interval⟩ := prove_claim_17 bes prove_claim_16 F hf f mem
  refine ⟨B,u,f-u,hb,minim.1,⟨orth.1,?_⟩,by abel,minim,interval⟩
  intro θ z t
  have h := orth.2 _ (exact16 (conj16 (wave16 ⟨z,t⟩)))
  have h' := ipFlip h
  simpa only [ip,star_zero,star_star] using h'

end Sub.S10942
