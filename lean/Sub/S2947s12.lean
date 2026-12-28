import Mathlib
import Audit.A2947
import Audit.A2947s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s12

open Finset Audit.A2947 Audit.A2947s12
variable {k n : ℕ}

private def pad (a : Fin k → Fin n) : Fin (k+2) → Fin (n+2) :=
  Fin.cons (α := fun _ => Fin (n+2)) 0
    (Fin.snoc (α := fun _ => Fin (n+2)) (fun i => (a i).castSucc.succ) (Fin.last (n+1)))

private theorem p0 (a : Fin k → Fin n) : pad a 0 = 0 := by simp [pad]
private theorem pl (a : Fin k → Fin n) : pad a (Fin.last (k+1)) = Fin.last (n+1) := by
  change pad a (Fin.last k).succ = _
  simp [pad]
private theorem pm (a : Fin k → Fin n) (i : Fin k) :
    (pad a i.castSucc.succ).val = (a i).val+1 := by simp [pad]

private theorem pe {a : Fin k → Fin n} {f : Fin (k+2) → Fin (n+2)}
    (hz : f 0 = 0) (hl : f (Fin.last (k+1)) = Fin.last (n+1))
    (h : ∀ i : Fin k, (f i.castSucc.succ).val = (a i).val + 1) : f = pad a := by
  ext i
  induction i using Fin.cases with
  | zero => rw [hz,p0]
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last,hl,pl]
    | cast j => rw [h j,pm]

private theorem pmono {a : Fin k → Fin n} (hm : StrictMono a) : StrictMono (pad a) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, p0]
    induction (0 : Fin (k+1)) using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
    | cast j => rw [Fin.lt_def,pm]; simp
  | succ i =>
    rw [Fin.castSucc_succ, Fin.lt_def,pm]
    generalize e : i.succ = r
    induction r using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp
    | cast j => rw [pm]; have hh := hm (show i < j by have he := congrArg Fin.val e; simp at he; omega); omega

private theorem rank {s : Finset (Fin n)} (hc : s.card = k) (i : Fin k) :
    (s.filter (· < s.orderEmbOfFin hc i)).card = i.val := by
  let e := s.orderEmbOfFin hc
  have he : univ.image e = s := s.image_orderEmbOfFin_univ hc
  change (s.filter (· < e i)).card = i.val
  calc
    _ = ((univ.image e).filter (· < e i)).card := by rw [he]
    _ = (univ.filter fun j : Fin k => j.val < i.val).card := by
      rw [filter_image, card_image_of_injective _ e.injective]
      simp only [OrderEmbedding.lt_iff_lt, Fin.lt_def]
    _ = _ := by rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le]

private theorem rank_lt {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n) (i : Fin k) :
    s.orderEmbOfFin hc i < x ↔ i.val < (boxCoord s hc x).val := by
  change _ ↔ i.val < (s.filter (· < x)).card
  rw [← rank hc i]
  constructor
  · intro hx
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨s.orderEmbOfFin hc i,
      mem_filter.mpr ⟨s.orderEmbOfFin_mem hc i,hx⟩, by simp⟩
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_trans (mem_filter.mp hy).2 hx⟩
  · intro h
    by_contra! he
    apply (not_lt.mpr (card_le_card ?_)) h
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_of_lt_of_le (mem_filter.mp hy).2 he⟩

private def gap (a : Fin k → Fin n) (i : Fin (k+1)) (x : Fin n) :=
  (pad a i.castSucc).val < x.val+1 ∧ x.val+1 < (pad a i.succ).val

private theorem true_gap {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n) (hx : x ∉ s) :
    gap (s.orderEmbOfFin hc) (boxCoord s hc x) x := by
  let a := s.orderEmbOfFin hc
  generalize h : boxCoord s hc x = i
  constructor
  · induction i using Fin.cases with
    | zero => rw [Fin.castSucc_zero,p0];simp
    | succ j =>
      have hj := (rank_lt hc x j).mpr (by rw [h];simp)
      rw [Fin.castSucc_succ,pm]
      omega
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp
    | cast j =>
      have hle : ¬ a j < x := by
        change ¬ s.orderEmbOfFin hc j < _
        rw [rank_lt hc x j,h]
        simp
      have hne : x ≠ a j := by
        intro he
        exact hx (he.symm ▸ s.orderEmbOfFin_mem hc j)
      rw [pm]
      change x.val+1 < (a j).val+1
      omega

private theorem gap_only {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n)
    (i : Fin (k+1)) (hi : gap (s.orderEmbOfFin hc) i x) :
    x ∉ s ∧ i = boxCoord s hc x := by
  let a := s.orderEmbOfFin hc
  have hm := pmono a.strictMono
  have hx : x ∉ s := by
    intro h
    rw [← s.image_orderEmbOfFin_univ hc] at h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := hi
    rw [← pm] at h₁ h₂
    have hy := hm.lt_iff_lt.mp (show pad a i.castSucc < pad a j.castSucc.succ from h₁)
    have hz := hm.lt_iff_lt.mp (show pad a j.castSucc.succ < pad a i.succ from h₂)
    simp [Fin.lt_def] at hy hz
    omega
  refine ⟨hx,?_⟩
  have hj := true_gap hc x hx
  have cmp (i j : Fin (k+1)) (h : gap a i x) (h' : gap a j x) : i.val ≤ j.val := by
    have hl : pad a i.castSucc < pad a j.succ := Nat.lt_trans h.1 h'.2
    have hu := hm.lt_iff_lt.mp hl
    simpa [Fin.lt_def] using hu
  exact Fin.ext (Nat.le_antisymm (cmp _ _ hi hj) (cmp _ _ hj hi))

private theorem shade {s : Finset (Fin n)} (hc : s.card = k) (q : Equiv.Perm (Fin n))
    (ht : (s.image q).card = k) (R : Finset (Fin (k+1) × Fin (k+1))) :
    (∀ (i j : Fin (k+1)), (i,j) ∈ R → ∀ x : Fin n,
      ¬ ((pad (s.orderEmbOfFin hc) i.castSucc).val < x.val+1 ∧
         x.val+1 < (pad (s.orderEmbOfFin hc) i.succ).val ∧
         (pad ((s.image q).orderEmbOfFin ht) j.castSucc).val < (q x).val+1 ∧
         (q x).val+1 < (pad ((s.image q).orderEmbOfFin ht) j.succ).val)) ↔
    (∀ x : Fin n, x ∉ s → (boxCoord s hc x, boxCoord (s.image q) ht (q x)) ∉ R) := by
  constructor
  · intro h x hx hm
    have hy : q x ∉ s.image q := by simpa [mem_image, q.injective.eq_iff] using hx
    obtain ⟨h₁,h₂⟩ := true_gap hc x hx
    exact h _ _ hm x ⟨h₁,h₂,true_gap ht (q x) hy⟩
  · rintro h i j hm x ⟨h₁,h₂,h₃⟩
    obtain ⟨hx,rfl⟩ := gap_only hc x i ⟨h₁,h₂⟩
    obtain ⟨_,rfl⟩ := gap_only ht (q x) j h₃
    exact h x hx hm

private def positions (f : Fin (k+2) → Fin (n+2)) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => ∃ i : Fin k, x.val + 1 = (f i.castSucc.succ).val)

private theorem pos_eq {f : Fin (k+2) → Fin (n+2)} {a : Fin k → Fin n}
    (h : ∀ i, (a i).val + 1 = (f i.castSucc.succ).val) :
    positions f = univ.image a := by
  ext x
  simp only [positions,mem_filter,mem_univ,true_and,mem_image,← h,Nat.add_right_cancel_iff]
  exact exists_congr fun _ => Fin.val_inj.trans eq_comm

private theorem order_image {s : Finset (Fin n)} (hc : s.card = k)
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (ht : (s.image q).card = k)
    (hr : ∀ i j, q (s.orderEmbOfFin hc i) < q (s.orderEmbOfFin hc j) ↔ p i < p j)
    (i : Fin k) :
    (s.image q).orderEmbOfFin ht (p i) = q (s.orderEmbOfFin hc i) := by
  have he := orderEmbOfFin_unique ht (f := fun j => q (s.orderEmbOfFin hc (p.symm j)))
    (fun j => mem_image_of_mem _ (s.orderEmbOfFin_mem _ _))
    (by intro i j hij; exact (hr _ _).mpr (by simpa))
  have hh := congrFun he (p i)
  simpa using hh.symm

private theorem split_occ {p : MeshPattern} {q : Equiv.Perm (Fin n)}
    {f g : Fin (p.k+2) → Fin (n+2)} (h : IsOccurrence p q f g) :
    let s := positions f
    ∃ (hc : s.card = p.k) (ht : (s.image q).card = p.k),
      f = pad (s.orderEmbOfFin hc) ∧ g = pad ((s.image q).orderEmbOfFin ht) ∧
      isMeshOcc p.pi p.R q s := by
  obtain ⟨f0,fl,g0,gl,fm,gm,hs,hr⟩ := h
  choose a ha hb using hs
  have am : StrictMono a := by
    intro i j hij
    have he := fm (show i.castSucc.succ < j.castSucc.succ by simpa using hij)
    rw [Fin.lt_def,← ha,← ha] at he
    omega
  let s := positions f
  have he : s = univ.image a := pos_eq ha
  have hc : s.card = p.k := by
    rw [he,card_image_of_injective _ am.injective,card_univ,Fintype.card_fin]
  have ht : (s.image q).card = p.k := by rw [card_image_of_injective _ q.injective,hc]
  have heq := orderEmbOfFin_unique hc (fun i => by rw [he]; exact mem_image_of_mem a (mem_univ i)) am
  have rel (i j : Fin p.k) : q (s.orderEmbOfFin hc i) < q (s.orderEmbOfFin hc j) ↔ p.pi i < p.pi j := by
    have h₁ := congrFun heq i
    have h₂ := congrFun heq j
    rw [← h₁, ← h₂]
    have he' := gm.lt_iff_lt (a := (p.pi i).castSucc.succ) (b := (p.pi j).castSucc.succ)
    rw [Fin.lt_def,← hb,← hb] at he'
    simpa only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right] using he'
  have hF : f = pad (s.orderEmbOfFin hc) := by
    apply pe f0 fl
    intro i
    simpa only [← heq] using (ha i).symm
  have hG : g = pad ((s.image q).orderEmbOfFin ht) := by
    apply pe g0 gl
    intro j
    obtain ⟨i,rfl⟩ := p.pi.surjective j
    rw [order_image hc p.pi q ht rel]
    simpa only [← heq] using (hb i).symm
  refine ⟨hc,ht,hF,hG,hc,rel, (shade hc q ht p.R).mp ?_⟩
  rw [← hF, ← hG]
  exact hr

private theorem same_count (p : MeshPattern) (q : Equiv.Perm (Fin n)) :
    patternCount p n q = meshCount p.k p.pi p.R n q := by
  classical
  rw [patternCount, Nat.card_eq_fintype_card, Fintype.card_subtype, meshCount]
  apply card_bij (fun ab _ => positions ab.1)
  · intro ab h
    obtain ⟨hc,ht,_,_,hh⟩ := split_occ (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hh⟩
  · intro a ha b hb he
    obtain ⟨ca,ta,af,ag,_⟩ := split_occ (mem_filter.mp ha).2
    obtain ⟨cb,tb,bf,bg,_⟩ := split_occ (mem_filter.mp hb).2
    apply Prod.ext
    · exact af.trans ((by simp only [he] : pad ((positions a.1).orderEmbOfFin ca) =
        pad ((positions b.1).orderEmbOfFin cb)).trans bf.symm)
    · exact ag.trans ((by simp only [he] : pad (((positions a.1).image q).orderEmbOfFin ta) =
        pad (((positions b.1).image q).orderEmbOfFin tb)).trans bg.symm)
  · intro s h
    obtain ⟨hc,rel,hs⟩ := (mem_filter.mp h).2
    have ht : (s.image q).card = p.k := by rw [card_image_of_injective _ q.injective,hc]
    let a := s.orderEmbOfFin hc
    let b := (s.image q).orderEmbOfFin ht
    refine ⟨(pad a, pad b),mem_filter.mpr ⟨mem_univ _, p0 a,pl a,p0 b,pl b,
      pmono a.strictMono, pmono b.strictMono, ?_, (shade hc q ht p.R).mpr hs⟩, ?_⟩
    · intro i
      refine ⟨a i,(pm a i).symm,?_⟩
      change _ = (pad b (p.pi i).castSucc.succ).val
      rw [pm]
      exact congrArg (fun t : Fin n => t.val+1) (order_image hc p.pi q ht rel i).symm
    · exact (pos_eq fun i => (pm a i).symm).trans (s.image_orderEmbOfFin_univ hc)



private noncomputable def occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact univ.filter fun a => StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j)

private theorem mem_occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (a : Fin k → Fin n) :
    a ∈ occ p q ↔ StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j) := by
  simp [occ]

private theorem occ_card {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    (occ p q).card = classicalCount k p n q := by
  classical
  unfold classicalCount meshCount meshOccs
  apply card_bij (fun a _ => univ.image a)
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,?_⟩
    · intro i j
      simpa only [← he] using (hrel i j).symm
    · intro x _
      exact notMem_empty _
  · intro a ha b hb h
    have ma := ((mem_occ p q a).mp ha).1
    have mb := ((mem_occ p q b).mp hb).1
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ ma.injective,card_univ,Fintype.card_fin]
    have ha' := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) ma
    have hb' := orderEmbOfFin_unique hc (f := b) (by intro i; rw [h]; exact mem_image_of_mem b (mem_univ i)) mb
    exact ha'.trans hb'.symm
  · intro S hS
    obtain ⟨hc,hrel,_⟩ := (mem_filter.mp hS).2
    refine ⟨S.orderEmbOfFin hc, (mem_occ _ _ _).mpr ⟨(S.orderEmbOfFin hc).strictMono,?_⟩, S.image_orderEmbOfFin_univ hc⟩
    intro i j
    exact (hrel i j).symm

private theorem transferCard {α β : Type} (e : α ≃ β) (s : Finset α) (t : Set β)
    (h : ∀ x, x ∈ s ↔ e x ∈ t) : s.card = Nat.card {y : β // y ∈ t} := by
  have z : ↥s ≃ {y : β // y ∈ t} := e.subtypeEquiv h
  rw [← Nat.card_congr z, Nat.card_eq_fintype_card, Fintype.card_coe]


private theorem count_inversions (q : Equiv.Perm (Fin n)) :
    Audit.A2947.invCount q = Audit.A2947s12.invCount q := by
  rw [Audit.A2947.invCount, ← occ_card]
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n := {
    toFun := fun a => (a 0,a 1)
    invFun := fun z => ![z.1,z.2]
    left_inv := by intro a; funext i; fin_cases i <;> rfl
    right_inv := by intro z; rfl }
  apply transferCard e _ {z | z.1 < z.2 ∧ q z.2 < q z.1}
  intro a
  rw [mem_occ]
  change _ ↔ a 0 < a 1 ∧ q (a 1) < q (a 0)
  have h0 : pat21 0 = 1 := by simp [pat21]
  have h1 : pat21 1 = 0 := by simp [pat21]
  constructor
  · exact fun ⟨h,r⟩ => ⟨h (by decide), (r 1 0).mp (by rw [h1,h0]; decide)⟩
  · rintro ⟨h,r⟩
    refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      exact h
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pat21, r, not_lt.mpr r.le]

private theorem count_mix (q : Equiv.Perm (Fin n)) :
    Audit.A2947s12.mixPrime n q = Audit.A2947.mixPrime q := by
  rw [Audit.A2947s12.mixPrime,same_count,same_count]
  rfl

private theorem count_fibres (f : Equiv.Perm (Fin n) → ℕ) (r : ℕ) :
    Nat.card {q // f q = r} = (univ.filter fun q => f q = r).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem solution : Audit.A2947.claim_12 ↔ Audit.A2947s12.claim_1 := by
  unfold Audit.A2947.claim_12 Audit.A2947s12.claim_1 Mahonian
  refine forall_congr' fun m => forall_congr' fun r => ?_
  have hm : Audit.A2947s12.mixPrime m = @Audit.A2947.mixPrime m := funext count_mix
  have hi : @Audit.A2947s12.invCount m = @Audit.A2947.invCount m := (funext count_inversions).symm
  rw [hm,hi,count_fibres,count_fibres]

end Sub.S2947s12
