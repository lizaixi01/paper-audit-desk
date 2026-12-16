import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4318

open Subgroup
open scoped Pointwise

variable {L : Type*} [Lattice L] [BoundedOrder L]

def Pseudo (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ a : L, ∃ b : L, a ⊓ b = ⊥ ∧ ∀ x : L, a ⊓ x = ⊥ → x ≤ b

def InductiveLat (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ a b x : L, x ∈ Set.Icc a b → ∀ S : Set L, S.Nonempty → S ⊆ Set.Icc a b →
    IsChain (· ≤ ·) S → (∀ y ∈ S, x ⊓ y = a) →
    ∃ u ∈ Set.Icc a b, IsLUB S u ∧ x ⊓ u = a

def HasM3 (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∃ a b c u : L, ⊥ < a ∧ ⊥ < b ∧ ⊥ < c ∧ a < u ∧ b < u ∧ c < u ∧
    a ⊓ b = ⊥ ∧ c ⊓ a = ⊥ ∧ c ⊓ b = ⊥ ∧
    a ⊔ b = u ∧ c ⊔ a = u ∧ c ⊔ b = u

def HasM23 (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∃ a b c d f u : L, ⊥ < d ∧ ⊥ < c ∧ d < a ∧ d < b ∧ d < f ∧ c < f ∧
    a < u ∧ b < u ∧ f < u ∧
    a ⊓ b = d ∧ c ⊓ a = ⊥ ∧ c ⊓ b = ⊥ ∧ c ⊓ d = ⊥ ∧ f ⊓ a = d ∧ f ⊓ b = d ∧
    a ⊔ b = u ∧ c ⊔ a = u ∧ c ⊔ b = u ∧ c ⊔ d = f ∧ f ⊔ a = u ∧ f ⊔ b = u

def Avoids (L : Type*) [Lattice L] [BoundedOrder L] : Prop := ¬HasM3 L ∧ ¬HasM23 L

def NoTriple (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ¬ ∃ a b c : L, a ≠ ⊥ ∧ b ≠ ⊥ ∧ c ≠ ⊥ ∧ c ⊓ a = ⊥ ∧ c ⊓ b = ⊥ ∧
      c ⊔ a = a ⊔ b ∧ c ⊔ b = a ⊔ b

def Dist (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

def LocCyc (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsCyclic H

def normals (G : Type*) [Group G] : Sublattice (Subgroup G) where
  carrier := {H | H.Normal}
  supClosed' := by
    intro A hA B hB
    exact @Subgroup.sup_normal G _ A B hA hB
  infClosed' := by
    intro A hA B hB
    exact @Subgroup.normal_inf_normal G _ A B hA hB

instance normalsBound (G : Type*) [Group G] : BoundedOrder (normals G) where
  bot := ⟨⊥, Subgroup.normal_bot⟩
  top := ⟨⊤, Subgroup.normal_top⟩
  bot_le x := show (⊥ : Subgroup G) ≤ x.val from bot_le
  le_top x := show x.val ≤ (⊤ : Subgroup G) from le_top

def claim_1 : Prop := ∀ (G : Type*) [Group G],
  IsCompactlyGenerated (Subgroup G) ∧ IsModularLattice (normals G) ∧
  ∀ A B : Subgroup G, A.Normal → B.Normal →
    (↑(A ⊔ B) : Set G) = (A : Set G) * (B : Set G) ∧
    (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)

def claim_2 : Prop := ∀ (G : Type*) [CommGroup G],
  (Dist (Subgroup G) ↔ Pseudo (Subgroup G)) ∧ (Pseudo (Subgroup G) ↔ LocCyc G)

def claim_3 : Prop := ∀ (G : Type*) [CommGroup G] [Finite G],
  (Dist (Subgroup G) ↔ Pseudo (Subgroup G)) ∧ (Pseudo (Subgroup G) ↔ LocCyc G) ∧
    (LocCyc G ↔ Avoids (Subgroup G))

def claim_4 : Prop := ∀ (M : Type*) [Lattice M] [BoundedOrder M] [IsModularLattice M]
    (a b : M), Maximal (fun t => a ⊓ t = ⊥) b → ∀ x : M, x ≠ ⊥ → (a ⊔ b) ⊓ x ≠ ⊥

def claim_5 : Prop := ∀ (M : Type*) [Lattice M] [BoundedOrder M], InductiveLat M →
    ∀ a : M, ∃ b : M, Maximal (fun t => a ⊓ t = ⊥) b

def claim_6 : Prop := ∀ (M : Type*) [Lattice M] [BoundedOrder M] [IsModularLattice M],
    InductiveLat M → (Pseudo M ↔ Avoids M) ∧ (Avoids M ↔ NoTriple M)

def claim_7 : Prop := ∀ (G : Type*) [Group G], InductiveLat (normals G) →
    (Pseudo (normals G) ↔ Avoids (normals G)) ∧ (Avoids (normals G) ↔ NoTriple (normals G))

def claim_8 : Prop := ∀ (G : Type*) [CommGroup G],
    (Dist (Subgroup G) ↔ LocCyc G) ∧ (LocCyc G ↔ Pseudo (Subgroup G)) ∧
    (Pseudo (Subgroup G) ↔ Avoids (Subgroup G)) ∧ (Avoids (Subgroup G) ↔ NoTriple (Subgroup G))

theorem normalMod (G : Type*) [Group G] : IsModularLattice (normals G) := by
  constructor
  intro A B C h
  have hA : A.val.Normal := A.property
  change A.val ≤ C.val at h
  change (A.val ⊔ B.val) ⊓ C.val ≤ A.val ⊔ (B.val ⊓ C.val)
  intro z hz
  obtain ⟨h1, h2⟩ := mem_inf.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_left.mp h1
  exact mem_sup_of_normal_left.mpr
    ⟨x, hx, y, mem_inf.mpr ⟨hy, (C.val.mul_mem_cancel_left (h hx)).mp h2⟩, rfl⟩

theorem prove_claim_1 : claim_1 := by
  intro G _
  refine ⟨⟨?_⟩, normalMod G, ?_⟩
  · intro H
    refine ⟨{K | ∃ x ∈ H, K = zpowers x}, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      rw [isCompactElement_iff_le_of_directed_sSup_le]
      intro T ht hd h
      obtain ⟨K, hk, h'⟩ := (mem_sSup_of_directedOn ht hd).mp (zpowers_le.mp h)
      exact ⟨K, hk, zpowers_le.mpr h'⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact zpowers_le.mpr hx
    · intro K hk x hx
      exact (show zpowers x ≤ K from hk ⟨x,hx,rfl⟩) (mem_zpowers x)
  · intro A B hA hB
    have mul_eq (H K : Subgroup G) [H.Normal] :
        (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) := by
      ext x
      exact mem_sup_of_normal_left.trans Set.mem_mul.symm
    exact ⟨mul_eq A B, by rw [← mul_eq A B, ← mul_eq B A, sup_comm]⟩

theorem prove_claim_4 : claim_4 := by
  intro M _ _ _ a b hb x hx h
  have e : (b ⊔ x) ⊓ (a ⊔ b) = b := by
    rw [sup_inf_assoc_of_le x le_sup_right, inf_comm x, h, sup_bot_eq]
  have t : a ⊓ (b ⊔ x) = ⊥ := by
    apply le_bot_iff.mp
    rw [← hb.1]
    exact le_inf inf_le_left (le_trans (le_inf inf_le_right (inf_le_left.trans le_sup_left)) e.le)
  have hxb : x ≤ b := le_sup_right.trans (hb.2 t le_sup_left)
  exact hx ((inf_eq_right.mpr (hxb.trans le_sup_right)).symm.trans h)

theorem prove_claim_5 : claim_5 := by
  intro M _ _ hi a
  obtain ⟨b, _, hb⟩ := zorn_le_nonempty₀ {t : M | a ⊓ t = ⊥} (by
    intro S sub hc y hy
    obtain ⟨v, _, hl, he⟩ := hi ⊥ ⊤ a ⟨bot_le, le_top⟩ S ⟨y,hy⟩
        (fun _ _ => ⟨bot_le, le_top⟩) hc (fun _ ht => sub ht)
    exact ⟨v, he, fun z hz => hl.1 hz⟩) ⊥ (inf_bot_eq a)
  exact ⟨b,hb⟩

theorem noTriple_of_pseudo (h : Pseudo L) : NoTriple L := by
  rintro ⟨a,b,c,_,_,hc,ha,hb,he,_⟩
  obtain ⟨m,hm,hs⟩ := h c
  have cm : c ≤ m := (le_sup_left.trans he.le).trans (sup_le (hs a ha) (hs b hb))
  exact hc ((inf_eq_left.mpr cm).symm.trans hm)

theorem avoids_of_noTriple (h : NoTriple L) : Avoids L := by
  constructor
  · rintro ⟨a,b,c,u,ha,hb,hc,_,_,_,_,ca,cb,ab,ac,bc⟩
    exact h ⟨a,b,c,ha.ne',hb.ne',hc.ne',ca,cb,ac.trans ab.symm,bc.trans ab.symm⟩
  · rintro ⟨a,b,c,d,f,u,hd,hc,ha,hb,_,_,_,_,_,_,ca,cb,_,_,_,ab,ac,bc,_,_,_⟩
    exact h ⟨a,b,c,(hd.trans ha).ne',(hd.trans hb).ne',hc.ne',
      ca,cb,ac.trans ab.symm,bc.trans ab.symm⟩

theorem noTriple_of_avoids [IsModularLattice L] (h : Avoids L) : NoTriple L := by
  rintro ⟨a,b,c,ha,hb,hc,ca,cb,ac,bc⟩
  have cla : ¬ c ≤ a := fun e => hc ((inf_eq_left.mpr e).symm.trans ca)
  have clb : ¬ c ≤ b := fun e => hc ((inf_eq_left.mpr e).symm.trans cb)
  have ctop : c ≤ a ⊔ b := le_sup_left.trans ac.le
  have au : a < a ⊔ b := lt_of_le_not_ge le_sup_left (fun e => cla (ctop.trans e))
  have bu : b < a ⊔ b := lt_of_le_not_ge le_sup_right (fun e => clb (ctop.trans e))
  have cu : c < a ⊔ b := lt_of_le_not_ge ctop (by
    intro e
    exact ha ((inf_eq_right.mpr (le_sup_left.trans e)).symm.trans ca))
  by_cases hd : a ⊓ b = ⊥
  · exact h.1 ⟨a,b,c,a ⊔ b,bot_lt_iff_ne_bot.mpr ha,bot_lt_iff_ne_bot.mpr hb,
      bot_lt_iff_ne_bot.mpr hc,au,bu,cu,hd,ca,cb,rfl,ac,bc⟩
  let d := a ⊓ b
  let f := c ⊔ d
  have da : d < a := lt_of_le_not_ge inf_le_left
    (fun e => bu.not_ge (sup_le (e.trans inf_le_right) le_rfl))
  have db : d < b := lt_of_le_not_ge inf_le_right
    (fun e => au.not_ge (sup_le le_rfl (e.trans inf_le_left)))
  have cd : c ⊓ d = ⊥ := by
    change c ⊓ (a ⊓ b) = ⊥
    rw [← inf_assoc, ca, bot_inf_eq]
  have df : d < f := lt_of_le_not_ge le_sup_right
    (fun e => cla (le_sup_left.trans (e.trans da.le)))
  have cf : c < f := lt_of_le_not_ge le_sup_left
    (fun e => hd ((inf_eq_right.mpr (le_sup_right.trans e)).symm.trans cd))
  have fa : f ⊓ a = d := by
    change (c ⊔ d) ⊓ a = d
    rw [sup_comm, sup_inf_assoc_of_le _ da.le, ca, sup_bot_eq]
  have fb : f ⊓ b = d := by
    change (c ⊔ d) ⊓ b = d
    rw [sup_comm, sup_inf_assoc_of_le _ db.le, cb, sup_bot_eq]
  have fu : f < a ⊔ b := lt_of_le_not_ge (sup_le ctop (da.le.trans le_sup_left))
    (fun e => da.ne ((inf_eq_right.mpr (le_sup_left.trans e)).symm.trans fa).symm)
  exact h.2 ⟨a,b,c,d,f,a ⊔ b,bot_lt_iff_ne_bot.mpr hd,bot_lt_iff_ne_bot.mpr hc,
    da,db,df,cf,au,bu,fu,rfl,ca,cb,cd,fa,fb,rfl,ac,bc,rfl,
    by change (c ⊔ d) ⊔ a = _; rw [sup_assoc, sup_eq_right.mpr da.le, ac],
    by change (c ⊔ d) ⊔ b = _; rw [sup_assoc, sup_eq_right.mpr db.le, bc]⟩

theorem cut_sup {L : Type*} [Lattice L] [IsModularLattice L] (a b c : L) :
    (a ⊓ (b ⊔ c)) ⊔ (b ⊓ (a ⊔ c)) = ((a ⊔ b) ⊓ (b ⊔ c)) ⊓ (a ⊔ c) := by
  rw [← sup_inf_assoc_of_le b (show a ⊓ (b ⊔ c) ≤ a ⊔ c from inf_le_left.trans le_sup_left),
      sup_comm (a ⊓ (b ⊔ c)), ← sup_inf_assoc_of_le a (show b ≤ b ⊔ c from le_sup_left),
      sup_comm b a]

theorem zero_closed [IsModularLattice L] (h : NoTriple L) {c a b : L}
    (ha : c ⊓ a = ⊥) (hb : c ⊓ b = ⊥) : c ⊓ (a ⊔ b) = ⊥ := by
  by_contra hn
  let x := a ⊓ (b ⊔ c)
  let y := b ⊓ (a ⊔ c)
  let z := c ⊓ (a ⊔ b)
  have zx : z ⊓ x = ⊥ := disjoint_iff.mp
    (Disjoint.mono inf_le_left inf_le_left (disjoint_iff.mpr ha))
  have zy : z ⊓ y = ⊥ := disjoint_iff.mp
    (Disjoint.mono inf_le_left inf_le_left (disjoint_iff.mpr hb))
  have e₁ : z ⊔ x = x ⊔ y := by
    unfold z x y
    rw [sup_comm b c, cut_sup c a b, sup_comm c b, cut_sup a b c]
    ac_rfl
  have e₂ : z ⊔ y = x ⊔ y := by
    unfold z x y
    rw [sup_comm a b, sup_comm a c, cut_sup c b a, sup_comm c a, cut_sup a b c]
    ac_rfl
  have hx : x ≠ ⊥ := by
    intro t
    rw [t, sup_bot_eq, bot_sup_eq] at e₁
    exact hn ((inf_eq_left.mpr e₁.le).symm.trans zy)
  have hy : y ≠ ⊥ := by
    intro t
    rw [t, sup_bot_eq, sup_bot_eq] at e₂
    exact hn ((inf_eq_left.mpr e₂.le).symm.trans zx)
  exact h ⟨x,y,z,hx,hy,hn,zx,zy,e₁,e₂⟩

theorem pseudo_of_noTriple [IsModularLattice L] (hi : InductiveLat L)
    (h : NoTriple L) : Pseudo L := by
  intro c
  obtain ⟨a, ha⟩ := prove_claim_5 L hi c
  exact ⟨a,ha.1,fun b hb => le_sup_right.trans (ha.2 (zero_closed h ha.1 hb) le_sup_left)⟩

theorem prove_claim_6 : claim_6 := by
  intro M _ _ _ hi
  exact ⟨⟨fun h => avoids_of_noTriple (noTriple_of_pseudo h),
    fun h => pseudo_of_noTriple hi (noTriple_of_avoids h)⟩,
    ⟨noTriple_of_avoids, avoids_of_noTriple⟩⟩

theorem prove_claim_7 : claim_7 := by
  intro G _ hi
  let : IsModularLattice (normals G) := normalMod G
  exact prove_claim_6 (normals G) hi

theorem subInductive (G : Type*) [Group G] : InductiveLat (Subgroup G) := by
  intro a b x hx S hn hs hc h
  obtain ⟨t, ht⟩ := hn
  have ha : a ≤ sSup S := (hs ht).1.trans (le_sSup ht)
  refine ⟨sSup S, ⟨ha,sSup_le (fun _ hy => (hs hy).2)⟩, isLUB_sSup S, le_antisymm ?_ (le_inf hx.1 ha)⟩
  intro y hy
  obtain ⟨hyx,hys⟩ := mem_inf.mp hy
  obtain ⟨K,hk,hyK⟩ := (mem_sSup_of_directedOn ⟨t,ht⟩ hc.directedOn).mp hys
  exact (h K hk).le (mem_inf.mpr ⟨hyx,hyK⟩)

variable {G : Type*} [CommGroup G]

theorem disjoint_torsion (h : Pseudo (Subgroup G)) {x y : G}
    (d : orderOf x ∣ orderOf y) (hd : Disjoint (zpowers x) (zpowers y)) : x = 1 := by
  have hd' : Disjoint (zpowers x) (zpowers (x*y)) := by
    rw [Subgroup.disjoint_def]
    intro z hz hzy
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hzy
    rw [mul_zpow] at hz ⊢
    have hyn : y ^ n = 1 :=
      (Subgroup.disjoint_def.mp hd) (((zpowers x).mul_mem_cancel_left
        ((zpowers x).zpow_mem (mem_zpowers x) n)).mp hz)
        ((zpowers y).zpow_mem (mem_zpowers y) n)
    have hxn : x ^ n = 1 := orderOf_dvd_iff_zpow_eq_one.mp
      ((Int.natCast_dvd_natCast.mpr d).trans (orderOf_dvd_iff_zpow_eq_one.mpr hyn))
    rw [hyn,hxn,mul_one]
  obtain ⟨u,hu,hm⟩ := h (zpowers x)
  have hy : y ∈ u := (hm _ (disjoint_iff.mp hd)) (mem_zpowers y)
  have hxy : x*y ∈ u := (hm _ (disjoint_iff.mp hd')) (mem_zpowers (x*y))
  exact Subgroup.disjoint_def.mp (disjoint_iff.mpr hu) (mem_zpowers x)
    ((u.mul_mem_cancel_right hy).mp hxy)

theorem prime_in (h : Pseudo (Subgroup G)) {x y : G} {p : ℕ} (hp : Nat.Prime p)
    (hx : x^p = 1) (d : p ∣ orderOf y) : x ∈ zpowers y := by
  by_contra ha
  have hd : Disjoint (zpowers x) (zpowers y) := by
    rw [Subgroup.disjoint_def]
    intro z hz hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    by_cases t : (p:ℤ) ∣ k
    · exact orderOf_dvd_iff_zpow_eq_one.mp
        ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)).trans t)
    obtain ⟨a,b,hb⟩ : IsCoprime (p:ℤ) k := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
      exact mt Int.natCast_dvd.mpr t
    apply False.elim
    apply ha
    rw [show x = x ^ (a*(p:ℤ)+b*k) by rw [hb,zpow_one], zpow_add, mul_comm a,
        mul_comm b, zpow_mul, zpow_mul, zpow_natCast, hx, one_zpow,one_mul]
    exact (zpowers y).zpow_mem hy b
  exact ha ((disjoint_torsion h ((orderOf_dvd_of_pow_eq_one hx).trans d) hd).symm ▸
    (zpowers y).one_mem)

theorem finite_in (h : Pseudo (Subgroup G)) {y : G} (hy : 0 < orderOf y)
    (x : G) (hd : orderOf x ∣ orderOf y) : x ∈ zpowers y := by
  induction hn : orderOf x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hx : 0 < n := hn ▸ Nat.pos_of_dvd_of_pos hd hy
    by_cases e : n = 1
    · rw [orderOf_eq_one_iff.mp (hn.trans e)]
      exact (zpowers y).one_mem
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd e
    have dvd : p ∣ orderOf y := hpn.trans (hn ▸ hd)
    have hlt : orderOf (x ^ p) < n := by
      rw [orderOf_pow' x hp.ne_zero, hn, Nat.gcd_eq_right hpn]
      exact Nat.div_lt_self hx hp.one_lt
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp
      (ih _ hlt (x ^ p) ((orderOf_pow_dvd p).trans hd) rfl)
    obtain ⟨q,hq⟩ := dvd
    have qpos : 0 < q := Nat.pos_of_dvd_of_pos (by rw [hq]; exact dvd_mul_left _ _) hy
    have kp : (p:ℤ) ∣ k := by
      apply (mul_dvd_mul_iff_right (show (q:ℤ) ≠ 0 by positivity)).mp
      rw [← Nat.cast_mul, ← hq, orderOf_dvd_iff_zpow_eq_one, zpow_mul, hk,
          zpow_natCast, ← pow_mul, ← hq]
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    obtain ⟨t,ht⟩ := kp
    have eq : (x / y ^ t)^p = 1 := by
      rw [div_pow, ← zpow_natCast (y^t), ← zpow_mul', ← ht, hk, div_self']
    have hq' := prime_in h hp eq (by rw [hq]; exact dvd_mul_right _ _)
    simpa only [div_mul_cancel] using (zpowers y).mul_mem hq' ((zpowers y).zpow_mem (mem_zpowers y) t)

theorem cancel_power (h : Pseudo (Subgroup G)) {x : G} (hi : orderOf x = 0)
    {w : G} {n : ℤ} (hn : n ≠ 0) (hw : w ^ n = 1) : w = 1 := by
  apply disjoint_torsion h (y := x) (by rw [hi]; exact dvd_zero _)
  rw [Subgroup.disjoint_def]
  intro z hz hk
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hk
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hz
  have hm : x ^ (m*n) = 1 := by
    rw [zpow_mul, ← hj, ← zpow_mul, zpow_mul', hw, one_zpow]
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hm
  rw [hi, Nat.cast_zero, zero_dvd_iff] at hd
  rw [(mul_eq_zero.mp hd).resolve_right hn, zpow_zero]

theorem commensurable_pair (h : Pseudo (Subgroup G)) {x : G} (hi : orderOf x = 0)
    (y : G) : ∃ z : G, x ∈ zpowers z ∧ y ∈ zpowers z := by
  by_cases hd : Disjoint (zpowers y) (zpowers x)
  · have hy := disjoint_torsion h (by rw [hi]; exact dvd_zero _) hd
    exact ⟨x, mem_zpowers x, by rw [hy]; exact (zpowers x).one_mem⟩
  rw [Subgroup.disjoint_def] at hd
  push Not at hd
  obtain ⟨w,hw,hx,hw1⟩ := hd
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp hx
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp hw
  have hmp : m ≠ 0 := by rintro rfl; exact hw1 (hm.symm.trans (zpow_zero x))
  have hg := Int.gcd_pos_of_ne_zero_left n hmp
  let g : ℤ := ↑(m.gcd n)
  let u := m/g
  let v := n/g
  have huv : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
  have he : x ^ u = y ^ v := by
    apply div_eq_one.mp
    apply cancel_power h hi (n := g) (by unfold g; positivity)
    rw [div_zpow, ← zpow_mul, ← zpow_mul, show u*g = m from Int.ediv_mul_cancel
        (Int.gcd_dvd_left m n), show v*g = n from Int.ediv_mul_cancel (Int.gcd_dvd_right m n),
        hm, hn, div_self']
  obtain ⟨a,b,hab⟩ := huv
  refine ⟨y^a * x^b,mem_zpowers_iff.mpr ⟨v,?_⟩,mem_zpowers_iff.mpr ⟨u,?_⟩⟩
  · rw [mul_zpow, ← zpow_mul, zpow_mul', ← he, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm u, hab, zpow_one]
  · rw [mul_zpow, ← zpow_mul x, zpow_mul' x, he, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm v, hab, zpow_one]

theorem cyclic_pair (h : Pseudo (Subgroup G)) (x y : G) :
    ∃ z : G, x ∈ zpowers z ∧ y ∈ zpowers z := by
  by_cases hx : orderOf x = 0
  · exact commensurable_pair h hx y
  by_cases hy : orderOf y = 0
  · obtain ⟨z,h1,h2⟩ := commensurable_pair h hy x
    exact ⟨z,h2,h1⟩
  obtain ⟨z,_,hz⟩ := Commute.exists_orderOf_eq_lcm G (Commute.all x y)
  have hp : 0 < orderOf z := hz.symm ▸ Nat.lcm_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
  exact ⟨z,finite_in h hp x (by rw [hz]; exact Nat.dvd_lcm_left _ _),
    finite_in h hp y (by rw [hz]; exact Nat.dvd_lcm_right _ _)⟩

theorem cyclic_cover (h : Pseudo (Subgroup G)) (S : Set G) (hs : S.Finite) :
    ∃ z : G, S ⊆ zpowers z := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hx,hz⟩ := cyclic_pair h x y
    exact ⟨z,Set.insert_subset hx (fun _ ht => (zpowers_le.mpr hz) (hy ht))⟩

theorem local_of_pseudo (h : Pseudo (Subgroup G)) : LocCyc G := by
  intro H hfg
  obtain ⟨S,rfl,hs⟩ := (Subgroup.fg_iff H).mp hfg
  obtain ⟨z,hz⟩ := cyclic_cover h S hs
  exact Subgroup.isCyclic_of_le ((Subgroup.closure_le _).mpr hz)

theorem pair_of_local (h : LocCyc G) (x y : G) :
    ∃ z : G, x ∈ zpowers z ∧ y ∈ zpowers z := by
  let H := Subgroup.closure ({x,y} : Set G)
  have hfg : H.FG := (Subgroup.fg_iff H).mpr ⟨{x,y},rfl,by simp⟩
  obtain ⟨z,hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp (h H hfg)
  exact ⟨z,by rw [hz]; exact Subgroup.subset_closure (by simp),
    by rw [hz]; exact Subgroup.subset_closure (by simp)⟩

theorem power_split (A B C : Subgroup G) (z : G) (m n : ℤ)
    (hb : z ^ m ∈ B) (hc : z ^ n ∈ C) (ha : z ^ m * z ^ n ∈ A) :
    z ^ m * z ^ n ∈ (A ⊓ B) ⊔ (A ⊓ C) := by
  by_cases hm : m = 0
  · rw [hm,zpow_zero,one_mul] at ha ⊢
    exact (show A ⊓ C ≤ (A ⊓ B) ⊔ (A ⊓ C) from le_sup_right) (mem_inf.mpr ⟨ha,hc⟩)
  let g : ℤ := ↑(m.gcd n)
  let u := m/g
  let v := n/g
  have eu : u*g = m := Int.ediv_mul_cancel (Int.gcd_dvd_left m n)
  have ev : v*g = n := Int.ediv_mul_cancel (Int.gcd_dvd_right m n)
  have huv : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr
    (Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left n hm))
  obtain ⟨a,b,hab⟩ := huv
  let t := z^m*z^n
  have t₁ : t^(a*u) = (z^m)^(a*(u+v)) := by
    unfold t
    rw [← zpow_add, ← zpow_mul, ← zpow_mul]
    congr 1
    linear_combination a * v * eu - a * u * ev
  have t₂ : t^(b*v) = (z^n)^(b*(u+v)) := by
    unfold t
    rw [← zpow_add, ← zpow_mul, ← zpow_mul]
    congr 1
    linear_combination b * u * ev - b * v * eu
  exact mem_sup.mpr ⟨t^(a*u),mem_inf.mpr ⟨A.zpow_mem ha _,by rw [t₁]; exact B.zpow_mem hb _⟩,
    t^(b*v),mem_inf.mpr ⟨A.zpow_mem ha _,by rw [t₂]; exact C.zpow_mem hc _⟩,
    by rw [← zpow_add,hab,zpow_one]⟩

theorem dist_of_local (h : LocCyc G) : Dist (Subgroup G) := by
  intro A B C
  apply le_antisymm _ (sup_le (inf_le_inf_left A le_sup_left) (inf_le_inf_left A le_sup_right))
  intro w hw
  obtain ⟨hwA,hBC⟩ := mem_inf.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hBC
  obtain ⟨z,hxz,hyz⟩ := pair_of_local h x y
  obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hxz
  obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hyz
  exact power_split A B C z m n hx hy hwA

theorem pseudo_of_dist (h : Dist (Subgroup G)) : Pseudo (Subgroup G) := by
  apply pseudo_of_noTriple (subInductive G)
  rintro ⟨a,b,c,_,_,hc,ha,hb,he,_⟩
  have t := h c a b
  rw [ha,hb,bot_sup_eq,← he,inf_sup_self] at t
  exact hc t

theorem prove_claim_2 : claim_2 := by
  intro G _
  exact ⟨⟨pseudo_of_dist,fun h => dist_of_local (local_of_pseudo h)⟩,
    ⟨local_of_pseudo,fun h => pseudo_of_dist (dist_of_local h)⟩⟩

theorem prove_claim_3 : claim_3 := by
  intro G _ _
  obtain ⟨a,b⟩ := prove_claim_2 G
  exact ⟨a,b,b.symm.trans (prove_claim_6 (Subgroup G) (subInductive G)).1⟩

theorem prove_claim_8 : claim_8 := by
  intro G _
  obtain ⟨a,b⟩ := prove_claim_2 G
  exact ⟨a.trans b,b.symm,prove_claim_6 (Subgroup G) (subInductive G)⟩

end Audit.A4318
