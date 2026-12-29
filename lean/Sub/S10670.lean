import Audit.A10645
import Audit.A10645s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10670

def FullCode52 (n r d M α : ℕ) (K : Type) : Prop :=
    ∃ (J : Type) (inst : Fintype J), @Fintype.card J inst = n ∧
      ∃ enc : (Fin M → K) → J → Fin α → K,
        Function.Injective enc ∧
        (∀ u : J, ∃ D : Finset J, D.card = r ∧ u ∉ D ∧
          ∃ recover : (↥D → Fin α → K) → Fin α → K,
            ∀ x, recover (fun w => enc x w.val) = enc x u) ∧
        (∀ s : Finset J, n < s.card + d →
          Function.Injective (fun x => fun i : ↥s => enc x i.val)) ∧
        ∃ s : Finset J, s.card + d = n ∧
          ¬ Function.Injective (fun x => fun i : ↥s => enc x i.val)

theorem ceil52 {n r d M α : ℕ} (hr : 0 < r) (ha : 0 < α) (hm : 0 < M) :
    (d + ((M - 1) / α + 1) + ((M - 1) / (α * r) + 1) = n + 2) ↔
      ((d : ℤ) = (n : ℤ) - ⌈(M : ℚ) / (α : ℚ)⌉ - ⌈(M : ℚ) / ((r * α : ℕ) : ℚ)⌉ + 2) := by
  have ceilDiv (a : ℕ) (h : 0 < a) :
      ⌈(M : ℚ) / (a : ℚ)⌉ = (((M - 1) / a + 1 : ℕ) : ℤ) := by
    let k := (M - 1) / a
    have hlo : k * a < M := (Nat.div_mul_le_self _ _).trans_lt (by omega)
    have hhi : M ≤ (k + 1) * a := by
      have ht := Nat.lt_mul_of_div_lt (show (M - 1) / a < k + 1 from Nat.lt_succ_self k) h
      omega
    have hq : (0 : ℚ) < a := by exact_mod_cast h
    change ⌈(M : ℚ) / (a : ℚ)⌉ = ((k + 1 : ℕ) : ℤ)
    rw [Int.ceil_eq_iff, Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      lt_div_iff₀ hq, div_le_iff₀ hq]
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  rw [ceilDiv α ha, ceilDiv (r * α) (Nat.mul_pos hr ha), Nat.mul_comm r α]
  omega

theorem forward52 {n r d M α : ℕ} {K : Type} (hd : d ≤ n)
    (h : FullCode52 n r d M α K) :
    ∃ G : (Fin M → K) → Fin n → Fin α → K, Audit.A10645s1.IsLRC G r d := by
  obtain ⟨J, inst, hcard, enc, _, hrepair, hgood, s, hs, hbad⟩ := h
  let _ : Fintype J := inst
  let e : J ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G := fun (x : Fin M → K) (i : Fin n) => enc x (e.symm i)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨D, hD, hout, recover, hrec⟩ := hrepair (e.symm i)
    let R := D.map e.toEmbedding
    let send : ↥D → ↥R := fun w =>
      ⟨e w.val, Finset.mem_map.mpr ⟨w.val, w.property, rfl⟩⟩
    refine ⟨R, fun y => recover (fun w => y (send w)), ?_, ?_, ?_⟩
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
      change e j = i at hji
      apply hout
      rwa [← hji, e.symm_apply_apply]
    · change (D.map e.toEmbedding).card ≤ r
      rw [Finset.card_map]
      exact hD.le
    · intro x
      change enc x (e.symm i) = recover (fun w => enc x (e.symm (e w.val)))
      simp only [e.symm_apply_apply]
      exact (hrec x).symm
  · intro S hS x y hxy
    apply hgood (S.map e.symm.toEmbedding) (by rw [Finset.card_map]; omega)
    funext j
    obtain ⟨j, hj⟩ := j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact congrFun hxy ⟨i, hi⟩
  · refine ⟨s.map e.toEmbedding, by rw [Finset.card_map]; omega, ?_⟩
    intro hreconstruct
    apply hbad
    intro x y hxy
    apply hreconstruct
    funext i
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    change enc x (e.symm (e j)) = enc y (e.symm (e j))
    simp only [e.symm_apply_apply]
    exact congrFun hxy ⟨j, hj⟩

theorem reverse52 {n r d M α : ℕ} {K : Type} (hd : 0 < d) (hrd : r + d ≤ n)
    (h : ∃ G : (Fin M → K) → Fin n → Fin α → K, Audit.A10645s1.IsLRC G r d) :
    FullCode52 n r d M α K := by
  obtain ⟨G, hloc, hexact, s, hs, hfail⟩ := h
  have hlarge (S : Finset (Fin n)) (hS : n < S.card + d) :
      Function.Injective (fun x => fun i : ↥S => G x i.val) := by
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show n - d + 1 ≤ S.card by omega)
    intro x y hxy
    apply hexact T hT
    funext i
    exact congrFun hxy ⟨i.val, hTS i.property⟩
  refine ⟨Fin n, inferInstance, Fintype.card_fin n, G, ?_, ?_, hlarge, s, by omega, hfail⟩
  · intro x y hxy
    apply hlarge Finset.univ (by rw [Finset.card_fin]; omega)
    funext i
    exact congrFun hxy i.val
  · intro u
    obtain ⟨R, g, hu, hR, hg⟩ := hloc u
    have hsub : R ⊆ Finset.univ.erase u := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun he => hu (he ▸ hv), Finset.mem_univ _⟩
    have hsize : r ≤ (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      omega
    obtain ⟨D, hRD, hD, hcard⟩ := Finset.exists_subsuperset_card_eq hsub hR hsize
    -- Ignore the extra coordinates when applying the original repair function.
    refine ⟨D, hcard, fun hmem => Finset.notMem_erase u _ (hD hmem),
      fun y => g (fun w => y ⟨w.val, hRD w.property⟩), fun x => (hg x).symm⟩

theorem shorten52 {n r d M α t : ℕ} {F : Type}
    {G : (Fin M → F) → Fin n → Fin α → F}
    (h : Audit.A10645s1.IsLRC G r d) (hn : 0 < n) (hd : 0 < d)
    (ht : t * (r + 1) ≤ n - d) :
    ∃ S : Finset (Fin n), S.card + t = n - d + 1 ∧
      Audit.A10645s1.CanReconstruct G S := by
  -- U contains all repair groups accumulated so far. T records one omitted
  -- symbol per group, recoverable in the order in which the groups were added.
  have groups : ∀ k : ℕ, k * (r + 1) ≤ n →
      ∃ U T : Finset (Fin n), T ⊆ U ∧ T.card = k ∧ U.card ≤ k * (r + 1) ∧
        ∀ x y : Fin M → F, (∀ j ∈ U, j ∉ T → G x j = G y j) →
          ∀ j ∈ U, G x j = G y j := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, ∅, by simp⟩
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul] at hk
      obtain ⟨U, T, hTU, hT, hU, recover⟩ := ih (by omega)
      have hsmall : U.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      obtain ⟨R, g, hiR, hR, repair⟩ := h.1 i
      have hiU : i ∉ U ∪ R := by simp [hi, hiR]
      refine ⟨insert i (U ∪ R), insert i T, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_insert i (hTU.trans Finset.subset_union_left)
      · rw [Finset.card_insert_of_notMem (fun hit => hi (hTU hit)), hT]
      · rw [Finset.card_insert_of_notMem hiU, Nat.succ_mul]
        have := Finset.card_union_le U R
        omega
      · intro x y agree
        have kept : ∀ j ∈ U ∪ R, j ∉ T → G x j = G y j := by
          intro j hj hjT
          have hji : j ≠ i := by
            rintro rfl
            exact hiU hj
          exact agree j (Finset.mem_insert_of_mem hj) (by simp [hji, hjT])
        have old := recover x y (fun j hj => kept j (Finset.mem_union_left R hj))
        have all : ∀ j ∈ U ∪ R, G x j = G y j := by
          intro j hj
          by_cases hjT : j ∈ T
          · exact old j (hTU hjT)
          · exact kept j hj hjT
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [repair x, repair y]
          exact congrArg g (funext fun a => all a.1 (Finset.mem_union_right U a.2))
        · exact all j hj
  obtain ⟨U, T, hTU, hT, hU, recover⟩ := groups t (by omega)
  have hbound : n - d + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨W, hUW, _, hW⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ U) (by omega) hbound
  have hTW := hTU.trans hUW
  refine ⟨W \ T, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hTW]
    have := Finset.card_le_card hTW
    omega
  · intro x y hxy
    have agree : ∀ j ∈ W, j ∉ T → G x j = G y j :=
      fun j hj hjT => congrFun hxy ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjT⟩⟩
    have old := recover x y (fun j hj => agree j (hUW hj))
    apply h.2.1 W hW
    funext j
    by_cases hjT : j.val ∈ T
    · exact old j.val (hTU hjT)
    · exact agree j.val j.property hjT

theorem count52 {n M α : ℕ} {F : Type} [Field F] [Fintype F]
    {G : (Fin M → F) → Fin n → Fin α → F} {S : Finset (Fin n)}
    (h : Audit.A10645s1.CanReconstruct G S) : M ≤ S.card * α := by
  classical
  unfold Audit.A10645s1.CanReconstruct at h
  have hc := Fintype.card_le_of_injective _ h
  apply (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).mp
  rw [Nat.mul_comm S.card α, pow_mul]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hc

theorem largeField52 {n r d M α : ℕ}
    (h : ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
      ∃ G : (Fin M → F) → Fin n → Fin α → F, Audit.A10645s1.IsLRC G r d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (G : (Fin M → F) → Fin n → Fin α → F),
      Audit.A10645s1.IsLRC G r d := by
  obtain ⟨q₀, hq⟩ := h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes q₀
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨ZMod p, inferInstance, inferInstance, hq (ZMod p) (by rwa [ZMod.card])⟩

-- Transfer from one source field to a specified target field.
-- No upper bound on M is assumed here. Recover it from an actual
-- source code by shortening its repair sets and counting its messages.
-- The lower bound is used for exactness of the distance on the target.
theorem transfer52 {n r d M α k : ℕ} {F K : Type}
    [Field F] [Fintype F] [Field K] [Fintype K]
    (hn : 0 < n) (hr : 0 < r) (hd : 0 < d)
    (hdiv : (r + 1) ∣ n) (hsize : k + k / r + d = n)
    (hlo : k * α < M)
    {G : (Fin M → F) → Fin n → Fin α → F}
    (hG : Audit.A10645s1.IsLRC G r d)
    (hq : 2 ^ n < Fintype.card K) : FullCode52 n r d M α K := by
  have ht : k / r * (r + 1) ≤ n - d := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_mul_le_self k r
    omega
  obtain ⟨S, hs, hS⟩ := shorten52 hG hn hd ht
  have capacity := count52 hS
  have hcard : S.card = k + 1 := by
    apply Nat.add_right_cancel (m := k / r)
    rw [hs, ← hsize, Nat.add_sub_cancel, Nat.add_right_comm k 1 (k / r)]
  rw [hcard] at capacity
  obtain ⟨b, hb⟩ := hdiv
  have hlen : b * (r + 1) = n := (Nat.mul_comm _ _).trans hb.symm
  have hk : k + k / r < b * (r + 1) := by omega
  let J := Fin b × Fin (r + 1)
  have hJ : Fintype.card J = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hlen]
  obtain ⟨e, he⟩ := Audit.A10645.parityEncoder (b := b) (K := K) hr capacity (by rwa [hlen])
  let enc (x : Fin M → K) : J → Fin α → K := (e x).val
  refine ⟨J, inferInstance, hJ, enc, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply he Finset.univ (by rw [Finset.card_univ, hJ]; omega)
    funext i
    exact congrFun hxy i.val
  · intro u
    obtain ⟨D, hD, hu, f, hf⟩ := Audit.A10645.parityRepair (α := α) (K := K) u
    exact ⟨D, hD, hu, f, fun x => hf (e x)⟩
  · intro s hs'
    exact he s (by omega)
  · obtain ⟨s, hs', hbad⟩ := Audit.A10645.smallFailure hr hk hlo enc (fun x => (e x).property)
    exact ⟨s, by omega, hbad⟩


-- Feasibility over a prescribed family of fields versus eventual feasibility.
-- k is an independent parameter in this lemma. In particular we allow files
-- that are too large to fit. Neither side is assumed to be always true.
-- The specified cutoff is a quantitative strengthening of the wording in
-- Theorem 2. We do not infer any upper bound for an arbitrary witness q₀.
theorem fields52 {n r d M α k : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hd : 0 < d) (hrd : r + d ≤ n) (hdiv : (r + 1) ∣ n)
    (hs : k + k / r + d = n) (hl : k * α < M) :
    (∀ (K : Type) [Field K] [Fintype K], 2 ^ n < Fintype.card K →
      FullCode52 n r d M α K) ↔
    (∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
      ∃ G : (Fin M → F) → Fin n → Fin α → F, Audit.A10645s1.IsLRC G r d) := by
  constructor
  · intro h
    refine ⟨2 ^ n + 1, ?_⟩
    intro F _ _ hf
    exact forward52 (by omega) (h F hf)
  · rintro ⟨q₀, hw⟩ K _ _ hq
    by_cases enough : q₀ ≤ Fintype.card K
    · exact reverse52 hd hrd (hw K enough)
    · obtain ⟨F, instF, instFin, G, hG⟩ :=
        largeField52 (n := n) (r := r) (d := d) (M := M) (α := α) ⟨q₀, hw⟩
      exact transfer52 hn hr hd hdiv hs hl hG hq

-- Specialize only after proving the equivalence for variable file size.
-- At this specialization the file upper bound also follows by arithmetic.
-- As in Theorem 1, the denominator printed as ra is interpreted as rα.
theorem solution : Audit.A10645.claim_1 ↔ Audit.A10645s1.claim_1 := by
  have link {n r d M α : ℕ} (hn : 0 < n) (hr : 0 < r) (hm : 0 < M)
      (hd : 0 < d) (hrd : r + d ≤ n) (hdiv : (r + 1) ∣ n)
      (heq : d + ((M - 1) / α + 1) + ((M - 1) / (α * r) + 1) = n + 2) :
      (∀ (K : Type) [Field K] [Fintype K], 2 ^ n < Fintype.card K →
        FullCode52 n r d M α K) ↔
      (∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∃ G : (Fin M → F) → Fin n → Fin α → F, Audit.A10645s1.IsLRC G r d) := by
    let k := (M - 1) / α
    rw [← Nat.div_div_eq_div_mul] at heq
    change d + (k + 1) + (k / r + 1) = n + 2 at heq
    have hs : k + k / r + d = n := by omega
    have hl : k * α < M := (Nat.div_mul_le_self _ _).trans_lt (by omega)
    exact fields52 hn hr hd hrd hdiv hs hl
  constructor
  · intro h n r d M α hn hr hm ha hd hdn hdiv hrd heq
    have he := (ceil52 hr ha hm).mpr heq
    have hsum : r + d ≤ n := by omega
    exact (link hn hr hm hd hsum hdiv he).mp (h n r α M d hn hr ha hm hd hsum hdiv he)
  · intro h n r α M d hn hr ha hm hd hrd hdiv heq
    have he := (ceil52 hr ha hm).mp heq
    exact (link hn hr hm hd hrd hdiv heq).mpr
      (h n r d M α hn hr hm ha hd (by omega) hdiv (by omega) he)

end Sub.S10670
