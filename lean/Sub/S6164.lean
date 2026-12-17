import Audit.A5831

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6164

open Audit.A5831
open Equiv Equiv.Perm

theorem even_cycle_sign_aux (s : Multiset ℕ) :
    (s.map fun m => -(-1 : ℤˣ) ^ m).prod = (-1 : ℤˣ) ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases Nat.even_or_odd a with h | h
    · simp [h, h.neg_one_pow, ih, pow_succ, mul_comm]
    · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow, ih]

theorem even_cycle_sign {n : ℕ} (w : Perm (Fin n)) :
    sign w = (-1 : ℤˣ) ^ (w.cycleType.filter Even).card := by
  rw [sign_of_cycleType', even_cycle_sign_aux]

theorem prove_claim_2 : claim_2 := by
  intro n _ w hw
  obtain ⟨u, rfl⟩ := hw
  have hs : sign (u ^ 2) = 1 := by
    rw [map_pow, even_cycle_sign, ← pow_mul, mul_comm, pow_mul]
    simp
  rw [even_cycle_sign] at hs
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hs
  exact absurd hs (by decide)

theorem luo_flip {n : ℕ} (τ : Perm (Fin n)) (ht : sign τ = -1) (w : Perm (Fin n)) :
    luoEE (τ * w) ↔ ¬ luoEE w := by
  have h := map_mul sign τ w
  rw [ht, even_cycle_sign, even_cycle_sign] at h
  unfold luoEE
  rcases Nat.even_or_odd ((τ * w).cycleType.filter Even).card with a | a <;>
    rcases Nat.even_or_odd (w.cycleType.filter Even).card with b | b
  · rw [a.neg_one_pow, b.neg_one_pow, mul_one] at h
    exact absurd h (by decide)
  · exact iff_of_true a (Nat.not_even_iff_odd.mpr b)
  · exact iff_of_false (Nat.not_even_iff_odd.mpr a) (not_not.mpr b)
  · rw [a.neg_one_pow, b.neg_one_pow, neg_mul_neg, one_mul] at h
    exact absurd h (by decide)

theorem prove_claim_5 : claim_5 := by
  classical
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let τ := Equiv.swap a b
  have ht : sign τ = -1 := sign_swap hab
  have hi : ∀ w : Perm (Fin n), τ * (τ * w) = w := by
    intro w
    simp [← mul_assoc, τ]
  unfold luoE luoO
  apply Finset.card_bij' (fun w _ => τ * w) (fun w _ => τ * w)
  · intro w hw
    have hE : luoEE w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_even_iff_odd.mp
      (fun h => (luo_flip τ ht w).mp h hE)⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (luo_flip τ ht w).mpr
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hw).2)⟩
  · exact fun w _ => hi w
  · exact fun w _ => hi w

theorem luo_twice (n : ℕ) (hn : 1 < n) : 2 * luoE n = n.factorial := by
  classical
  rw [two_mul, show luoE n + luoE n = luoE n + luoO n from
    congrArg (luoE n + ·) (prove_claim_5 n hn)]
  unfold luoE luoO
  let S := (Finset.univ : Finset (Perm (Fin n)))
  have eq : (S.filter fun w => Odd (w.cycleType.filter Even).card) =
      (S.filter fun w => ¬ luoEE w) := by
    ext w
    simp [luoEE, Nat.not_even_iff_odd]
  change (S.filter luoEE).card + (S.filter fun w => Odd (w.cycleType.filter Even).card).card = _
  rw [eq, Finset.card_filter_add_card_filter_not]
  simp [S, Fintype.card_perm]

theorem prove_claim_6 : claim_6 := by
  intro n hn
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [luo_twice _ (by omega), mul_left_comm, luo_twice _ (by omega), Nat.factorial_succ]

open Equiv Equiv.Perm Function

theorem luo_per_conj {α β : Type} (e : α ≃ β) (p : Perm α) (q : Perm β)
    (h : ∀ a, e (p a) = q (e a)) (a : α) :
    minimalPeriod p a = minimalPeriod q (e a) := by
  have hpow : ∀ n a, e ((p ^ n) a) = (q ^ n) (e a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro a; simp [pow_succ', mul_apply, h, ih]
  have hper : ∀ n, IsPeriodicPt p n a ↔ IsPeriodicPt q n (e a) := by
    intro n
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← hpow]
    exact e.injective.eq_iff.symm
  exact Nat.dvd_antisymm ((hper _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hper _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

theorem luo_period_in_lengths {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) :
    minimalPeriod p x ∈ p.partition.parts := by
  classical
  rw [parts_partition]
  by_cases hx : p x = x
  · have hl := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt p x from hx)
    rw [hl]
    apply Multiset.mem_add.mpr ∘ Or.inr
    apply Multiset.mem_replicate.mpr
    have hlt : p.support.card < (Finset.univ : Finset α).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro h
      exact (notMem_support.mpr hx) (show x ∈ p.support by rw [h]; exact Finset.mem_univ x)
    exact ⟨by simpa using Nat.sub_ne_zero_of_lt (show p.support.card < Fintype.card α by simpa using hlt), rfl⟩
  · apply Multiset.mem_add.mpr ∘ Or.inl
    have hc := isCycle_cycleOf p hx
    have hpx (n : ℕ) : IsPeriodicPt p n x ↔ (p.cycleOf x)^n = 1 := by
      unfold IsPeriodicPt IsFixedPt
      rw [← Equiv.Perm.coe_pow, ← cycleOf_pow_apply_self,
        ← hc.pow_eq_one_iff' (by simpa using hx)]
    have he : minimalPeriod p x = orderOf (p.cycleOf x) := Nat.dvd_antisymm
      ((hpx _).mpr (pow_orderOf_eq_one _)).minimalPeriod_dvd
      (orderOf_dvd_of_pow_eq_one ((hpx _).mp (isPeriodicPt_minimalPeriod _ _)))
    rw [he, hc.orderOf, cycleType_def]
    exact Multiset.mem_map.mpr ⟨p.cycleOf x, by simpa using cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx), rfl⟩

theorem luo_isPeriodic_cycleOf {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) (hx : p x ≠ x) :
    minimalPeriod p x = (p.cycleOf x).support.card := by
  classical
  have hc := isCycle_cycleOf p hx
  have hpx (n : ℕ) : IsPeriodicPt p n x ↔ (p.cycleOf x)^n = 1 := by
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← cycleOf_pow_apply_self,
      ← hc.pow_eq_one_iff' (by simpa using hx)]
  rw [← hc.orderOf]
  exact Nat.dvd_antisymm ((hpx _).mpr (pow_orderOf_eq_one _)).minimalPeriod_dvd
    (orderOf_dvd_of_pow_eq_one ((hpx _).mp (isPeriodicPt_minimalPeriod _ _)))

theorem luo_lengths_period_iff {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (d : ℕ) :
    d ∈ p.partition.parts ↔ ∃ x, minimalPeriod p x = d := by
  classical
  constructor
  · intro hd
    rw [parts_partition] at hd
    rcases Multiset.mem_add.mp hd with h | h
    · rw [cycleType_def] at h
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      have hc' : c ∈ p.cycleFactorsFinset := by simpa using hc
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hh := (eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc' x).mpr hx
      have hp : p x ≠ x := by
        have : x ∈ p.support := cycleOf_mem_cycleFactorsFinset_iff.mp (hh ▸ hc')
        exact mem_support.mp this
      exact ⟨x, by rw [luo_isPeriodic_cycleOf p x hp, ← hh]; rfl⟩
    · obtain ⟨hn,rfl⟩ := Multiset.mem_replicate.mp h
      have hsp : p.support.card < Fintype.card α := by omega
      obtain ⟨x,hx⟩ : ∃ x, x ∉ p.support := by
        by_contra! hh
        have hE : p.support = Finset.univ := Finset.eq_univ_of_forall hh
        simp [hE] at hsp
      exact ⟨x, minimalPeriod_eq_one_iff_isFixedPt.mpr (notMem_support.mp hx)⟩
  · rintro ⟨x,rfl⟩
    exact luo_period_in_lengths p x


open Equiv Equiv.Perm Function

def luoJoin {α : Type} (p : α → Prop) [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) :
    {w : Perm α // ∀ x, p (w x) ↔ p x} :=
  ⟨ofSubtype u * ofSubtype v, fun x => by
    rw [mul_apply, ofSubtype_apply_mem_iff_mem u]
    exact not_iff_not.mp (ofSubtype_apply_mem_iff_mem v x)⟩

theorem luoJoin_mem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) (x : Subtype p) :
    (luoJoin p u v).1 x = (u x : α) := by
  change (ofSubtype u * ofSubtype v) x = _
  rw [mul_apply, ofSubtype_apply_of_not_mem v (not_not_intro x.2),
    ofSubtype_apply_coe]

theorem luoJoin_notMem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) (x : {x // ¬ p x}) :
    (luoJoin p u v).1 x = (v x : α) := by
  change (ofSubtype u * ofSubtype v) x = _
  rw [mul_apply, ofSubtype_apply_coe, ofSubtype_apply_of_not_mem u (v x).2]

def luoSplit {α : Type} (p : α → Prop) [DecidablePred p] :
    {w : Perm α // ∀ x, p (w x) ↔ p x} ≃
      (Perm (Subtype p) × Perm {x // ¬ p x}) where
  toFun w :=
    (w.1.subtypePerm w.2, w.1.subtypePerm fun x => not_congr (w.2 x))
  invFun uv := luoJoin p uv.1 uv.2
  left_inv w := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : p x
    · exact luoJoin_mem _ _ ⟨x, hx⟩
    · exact luoJoin_notMem _ _ ⟨x, hx⟩
  right_inv uv := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact luoJoin_mem uv.1 uv.2 x
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact luoJoin_notMem uv.1 uv.2 x

theorem luo_period_semiconj {α β : Type} (e : α → β)
    (hi : Function.Injective e) (p : Perm α) (q : Perm β)
    (h : ∀ a, e (p a) = q (e a)) (a : α) :
    minimalPeriod p a = minimalPeriod q (e a) := by
  have hpow : ∀ n a, e ((p ^ n) a) = (q ^ n) (e a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro a; simp [pow_succ', mul_apply, h, ih]
  have hper : ∀ n, IsPeriodicPt p n a ↔ IsPeriodicPt q n (e a) := by
    intro n
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← hpow]
    exact hi.eq_iff.symm
  exact Nat.dvd_antisymm ((hper _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hper _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

theorem luo_period_restrict {α : Type} {p : α → Prop} (w : Perm α)
    (hw : ∀ x, p (w x) ↔ p x) (x : Subtype p) :
    minimalPeriod (w.subtypePerm hw) x = minimalPeriod w x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun _ => rfl) x

theorem luo_period_join_mem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬p x}) (x : Subtype p) :
    minimalPeriod u x = minimalPeriod (luoJoin p u v).1 x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun a => (luoJoin_mem u v a).symm) x

theorem luo_period_join_notMem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬p x}) (x : {x // ¬p x}) :
    minimalPeriod v x = minimalPeriod (luoJoin p u v).1 x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun a => (luoJoin_notMem u v a).symm) x

-- Source-checked draft, not yet compiled after the cloud reset.
-- Append after LuoChecked.lean and LuoSevenHelpers.lean, dropping duplicate imports.
open Equiv Equiv.Perm Function

theorem luo_sign_one_iff_EE {n : ℕ} (w : Perm (Fin n)) :
    sign w = 1 ↔ luoEE w := by
  rw [even_cycle_sign]
  unfold luoEE
  rcases Nat.even_or_odd (w.cycleType.filter Even).card with h | h
  · exact ⟨fun _ => h, fun _ => h.neg_one_pow⟩
  · constructor
    · intro hh
      rw [h.neg_one_pow] at hh
      exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) hh)
    · intro hh
      exact False.elim ((Nat.not_even_iff_odd.mpr h) hh)

theorem luo_length_period_fin {n : ℕ} (w : Perm (Fin n)) (d : ℕ) :
    d ∈ luoLengths w ↔ ∃ x, minimalPeriod w x = d := by
  simpa [luoLengths, parts_partition] using (luo_lengths_period_iff w d)

theorem luo_type1_even_fin {n : ℕ} (hn : n % 2 = 0) (w : Perm (Fin n)) :
    luoType 1 w ↔ sign w = 1 ∧ ∀ x, Even (minimalPeriod w x) := by
  have hodd : (luoLengths w).filter Odd = 0 ↔ ∀ x, Even (minimalPeriod w x) := by
    rw [Multiset.filter_eq_nil]
    constructor
    · intro h x
      exact Nat.not_odd_iff_even.mp (h _ ((luo_length_period_fin w _).mpr ⟨x, rfl⟩))
    · intro h d hd
      obtain ⟨x, rfl⟩ := (luo_length_period_fin w d).mp hd
      exact Nat.not_odd_iff_even.mpr (h x)
  simp [luoType, hn, ← luo_sign_one_iff_EE, hodd]

theorem luo_sign_of_all_odd_generic {α : Type} [Fintype α] [DecidableEq α]
    (w : Perm α) (hw : ∀ x, Odd (minimalPeriod w x)) : sign w = 1 := by
  rw [sign_of_cycleType', even_cycle_sign_aux]
  have he : w.cycleType.filter Even = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro d hd
    have hd' : d ∈ w.partition.parts := by
      rw [parts_partition]
      exact Multiset.mem_add.mpr (Or.inl hd)
    obtain ⟨x, rfl⟩ := (luo_lengths_period_iff w d).mp hd'
    exact Nat.not_even_iff_odd.mpr (hw x)
  simp [he]

theorem luo_type2_fin {n : ℕ} (w : Perm (Fin n)) :
    luoType 2 w ↔ ∀ x, Odd (minimalPeriod w x) := by
  have hodd : (∀ d ∈ luoLengths w, Odd d) ↔ ∀ x, Odd (minimalPeriod w x) := by
    constructor
    · intro h x
      exact h _ ((luo_length_period_fin w _).mpr ⟨x, rfl⟩)
    · intro h d hd
      obtain ⟨x, rfl⟩ := (luo_length_period_fin w d).mp hd
      exact h x
  have hh : (luoEE w ∧ ∀ d ∈ luoLengths w, Odd d) ↔ ∀ x, Odd (minimalPeriod w x) := by
    rw [hodd, ← luo_sign_one_iff_EE]
    exact ⟨And.right, fun h => ⟨luo_sign_of_all_odd_generic w h, h⟩⟩
  simpa [luoType] using hh

theorem luo_type3_of_oddSet {n c : ℕ} (hc : 0 < c) (hcn : c < n)
    (A : Finset (Fin (2*n+1))) (hA : A.card = 2*c+1) (w : Perm (Fin (2*n+1)))
    (hw : ∀ x, x ∈ A ↔ Odd (minimalPeriod w x)) (hs : sign w = 1) :
    luoType 3 w := by
  classical
  have hpct : (2*n+1) % 2 = 1 := by omega
  have h1 : ¬ (luoLengths w).filter Odd = Multiset.replicate ((2*n+1) % 2) 1 := by
    intro h
    have ha_sub : A ⊆ w.supportᶜ := by
      intro x hx
      have hper := (hw x).mp hx
      have hm : minimalPeriod w x ∈ (luoLengths w).filter Odd :=
        Multiset.mem_filter_of_mem ((luo_length_period_fin w _).mpr ⟨x, rfl⟩) hper
      rw [h, hpct] at hm
      have hper1 := (Multiset.mem_replicate.mp hm).2
      exact Finset.mem_compl.mpr (notMem_support.mpr (minimalPeriod_eq_one_iff_isFixedPt.mp hper1))
    have hsupp : A.card ≤ (2*n+1) - w.support.card := by
      simpa [Finset.card_compl] using Finset.card_le_card ha_sub
    let E := Multiset.replicate ((2*n+1) - w.support.card) 1
    have hE : E.filter Odd = E := by
      apply Multiset.filter_eq_self.mpr
      intro d hd
      have he : d = 1 := (Multiset.mem_replicate.mp hd).2
      rw [he]
      decide
    change (w.cycleType + E).filter Odd = _ at h
    rw [Multiset.filter_add, hE, hpct] at h
    have hcard := congrArg Multiset.card h
    simp [E] at hcard
    omega
  have h2 : ¬ ∀ d ∈ luoLengths w, Odd d := by
    intro ho
    have hall : ∀ x, x ∈ A := fun x => (hw x).mpr (ho _
      ((luo_length_period_fin w _).mpr ⟨x, rfl⟩))
    have hAu : A = Finset.univ := Finset.eq_univ_of_forall hall
    rw [hAu, Finset.card_univ, Fintype.card_fin] at hA
    omega
  exact ⟨(luo_sign_one_iff_EE w).mp hs, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩

theorem luo_join_sign {α : Type} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) :
    sign (luoJoin p u v).1 = sign u * sign v := by
  change sign (ofSubtype u * ofSubtype v) = _
  rw [map_mul, sign_ofSubtype, sign_ofSubtype]

theorem luo_congr_period {α β : Type} (e : α ≃ β) (w : Perm α) (x : α) :
    minimalPeriod w x = minimalPeriod (e.permCongr w) (e x) := by
  apply luo_per_conj
  intro a
  simp

theorem prove_claim_7 : claim_7 := by
  classical
  intro n c hc hcn A hA
  let p : Fin (2*n+1) → Prop := (· ∈ A)
  let U := {x : Fin (2*n+1) // ¬ p x}
  let V := Subtype p
  have hV : Fintype.card V = 2*c+1 := by
    change Fintype.card ↥A = _
    simpa using hA
  have hU : Fintype.card U = 2*n-2*c := by
    let e : U ≃ ↥(Aᶜ) :=
      { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e]
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
    omega
  let eU : U ≃ Fin (2*n-2*c) := Fintype.equivFinOfCardEq hU
  let eV : V ≃ Fin (2*c+1) := Fintype.equivFinOfCardEq hV
  have heven : (2*n-2*c) % 2 = 0 := by omega
  let W := {w : Perm (Fin (2*n+1)) // ∀ x, p (w x) ↔ p x}
  let D : W ≃ Perm (Fin (2*n-2*c)) × Perm (Fin (2*c+1)) :=
    (luoSplit p).trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr eU.permCongr eV.permCongr))
  let S := {w : Perm (Fin (2*n+1)) // luoType 3 w ∧ ∀ x, x ∈ A ↔ Odd (minimalPeriod w x)}
  let T := {u : Perm (Fin (2*n-2*c)) // luoType 1 u} ×
    {v : Perm (Fin (2*c+1)) // luoType 2 v}
  let pack (w : S) : W := ⟨w.1, fun x => by
    have hper := luo_period_semiconj w.1 w.1.injective w.1 w.1 (fun _ => rfl) x
    change w.1 x ∈ A ↔ x ∈ A
    rw [w.2.2 (w.1 x), w.2.2 x, ← hper]⟩
  have hspec (u : Perm (Fin (2*n-2*c))) (v : Perm (Fin (2*c+1))) :
      let j := luoJoin p (eV.symm.permCongr v) (eU.symm.permCongr u)
      (luoType 3 j.1 ∧ ∀ x, x ∈ A ↔ Odd (minimalPeriod j.1 x)) ↔
        luoType 1 u ∧ luoType 2 v := by
    dsimp only
    let uv := eV.symm.permCongr v
    let uu := eU.symm.permCongr u
    let j := luoJoin p uv uu
    change (luoType 3 j.1 ∧ ∀ x, x ∈ A ↔ Odd (minimalPeriod j.1 x)) ↔ _
    have hu (x : U) : minimalPeriod u (eU x) = minimalPeriod j.1 x.1 := by
      have h := luo_congr_period eU.symm u (eU x)
      rw [eU.symm_apply_apply] at h
      simpa [j, uu, uv] using h.trans (luo_period_join_notMem uv uu x)
    have hv (x : V) : minimalPeriod v (eV x) = minimalPeriod j.1 x.1 := by
      have h := luo_congr_period eV.symm v (eV x)
      rw [eV.symm_apply_apply] at h
      simpa [j, uu, uv] using h.trans (luo_period_join_mem uv uu x)
    have hs : sign j.1 = sign v * sign u := by simpa [j, uv, uu] using luo_join_sign p uv uu
    rw [luo_type1_even_fin heven, luo_type2_fin]
    constructor
    · rintro ⟨ht, ho⟩
      have hov (x : Fin (2*c+1)) : Odd (minimalPeriod v x) := by
        rw [← eV.apply_symm_apply x, hv]
        exact (ho _).mp (eV.symm x).2
      have hvsg := luo_sign_of_all_odd_generic v hov
      rw [hvsg, one_mul] at hs
      have hjsg := (luo_sign_one_iff_EE j.1).mpr ht.1
      refine ⟨⟨hs.symm.trans hjsg, ?_⟩, hov⟩
      intro x
      rw [← eU.apply_symm_apply x, hu]
      exact Nat.not_odd_iff_even.mp (fun h => (eU.symm x).2 ((ho _).mpr h))
    · rintro ⟨⟨hus, hue⟩, hov⟩
      have ho (x : Fin (2*n+1)) : x ∈ A ↔ Odd (minimalPeriod j.1 x) := by
        by_cases hx : x ∈ A
        · exact ⟨fun _ => (hv ⟨x,hx⟩) ▸ hov (eV ⟨x,hx⟩), fun _ => hx⟩
        · exact ⟨fun h => (hx h).elim, fun h =>
            (Nat.not_odd_iff_even.mpr ((hu ⟨x,hx⟩) ▸ hue (eU ⟨x,hx⟩)) h).elim⟩
      have hvsg := luo_sign_of_all_odd_generic v hov
      rw [hus, hvsg, mul_one] at hs
      exact ⟨luo_type3_of_oddSet hc hcn A hA j.1 ho hs, ho⟩
  have hspecD (uv : Perm (Fin (2*n-2*c)) × Perm (Fin (2*c+1))) :
      let w := D.symm uv
      (luoType 3 w.1 ∧ ∀ x, x ∈ A ↔ Odd (minimalPeriod w.1 x)) ↔
        luoType 1 uv.1 ∧ luoType 2 uv.2 := by
    rcases uv with ⟨u,v⟩
    exact hspec u v
  let rejoin (uv : T) : S :=
    ⟨(D.symm (uv.1.1, uv.2.1)).1, (hspecD _).mpr ⟨uv.1.2, uv.2.2⟩⟩
  refine ⟨{ toFun := fun w => ?_, invFun := rejoin, left_inv := ?_, right_inv := ?_ }⟩
  · let uv := D (pack w)
    have hmem := (hspecD uv).mp (by simpa [uv, pack] using w.2)
    exact (⟨uv.1, hmem.1⟩, ⟨uv.2, hmem.2⟩)
  · intro w
    apply Subtype.ext
    change (D.symm (D (pack w))).1 = w.1
    rw [D.symm_apply_apply]
  · intro uv
    have hp : pack (rejoin uv) = D.symm (uv.1.1,uv.2.1) := Subtype.ext rfl
    have h := D.apply_symm_apply (uv.1.1,uv.2.1)
    apply Prod.ext <;> apply Subtype.ext
    · simp [hp]
    · simp [hp]

end Sub.S6164
