import Mathlib
import Audit.A2947
import Audit.A2947s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s11

open Finset Audit.A2947 Audit.A2947s11
variable {n k : ℕ}

private theorem embed_field : Nonempty (PaperField →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs (Cardinal.mk_le_aleph0_iff.mpr inferInstance) hc
  have : Infinite s := Cardinal.aleph0_le_mk_iff.mp (by rw [← he]; exact hc.le)
  let f : Fin 4 → s := fun i => Infinite.natEmbedding s i.val
  have hx := hs.1.comp f ((Infinite.natEmbedding s).injective.comp Fin.val_injective)
  let g : PaperBaseRing →+* ℂ := (MvPolynomial.aeval (R := ℚ) (Subtype.val ∘ f)).toRingHom
  have hg : Function.Injective g := hx
  exact ⟨IsFractionRing.lift hg⟩

private theorem code3 {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n) :
    (boxCoord s hc x).val = k ↔ ∀ y ∈ s, y < x := by
  rw [← card_filter_eq_iff]
  change (s.filter (· < x)).card = k ↔ _
  rw [hc]

private def clearTop (a : Fin k → Fin n) (q : Equiv.Perm (Fin n)) :=
  ∀ x : Fin n, (∃ i, a i < x) → (∃ j, x < a j) → ¬ ∀ i, q (a i) < q x

private theorem noPoint (s : Finset (Fin n)) (hc : s.card = k) (q : Equiv.Perm (Fin n))
    (ht : (s.image q).card = k) (R : Finset (Fin (k+1) × Fin (k+1)))
    (hr : ∀ i j, (i,j) ∈ R ↔ 0 < i.val ∧ i.val < k ∧ j.val = k) :
    (∀ x, x ∉ s → (boxCoord s hc x,boxCoord (s.image q) ht (q x)) ∉ R) ↔
    clearTop (s.orderEmbOfFin hc) q := by
  let a := s.orderEmbOfFin hc
  have mem (y : Fin n) : y ∈ s ↔ ∃ i, a i = y := by
    have he : univ.image a = s := s.image_orderEmbOfFin_univ hc
    simpa only [mem_image,mem_univ,true_and] using
      (show y ∈ s ↔ y ∈ univ.image a by rw [he])
  constructor
  · intro h x h₁ h₂ h₃
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    have hn : x ∉ s := by
      intro hx
      obtain ⟨l,rfl⟩ := (mem x).mp hx
      exact (lt_irrefl _) (h₃ l)
    apply h x hn
    refine (hr _ _).mpr ⟨card_pos.mpr ⟨a i,mem_filter.mpr ⟨s.orderEmbOfFin_mem _ _,hi⟩⟩,?_,
      (code3 ht _).mpr ?_⟩
    · have he : (boxCoord s hc x).val ≠ k := fun he =>
        hj.not_gt ((code3 hc _).mp he _ (s.orderEmbOfFin_mem hc j))
      omega
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨l,rfl⟩ := (mem z).mp hz
      exact h₃ l
  · intro h x hn he
    obtain ⟨hl,hr',hv⟩ := (hr _ _).mp he
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s.filter (· < x)).card from hl)
    obtain ⟨hy,hlt⟩ := mem_filter.mp hy
    obtain ⟨i,rfl⟩ := (mem y).mp hy
    have h₂ : ∃ j, x < a j := by
      by_contra! hh
      apply hr'.ne
      apply (code3 hc _).mpr
      intro z hz
      obtain ⟨j,rfl⟩ := (mem z).mp hz
      exact lt_of_le_of_ne (hh j) (fun he => hn (he ▸ hz))
    exact h x ⟨i,hlt⟩ h₂ (fun l => (code3 ht _).mp hv _ (mem_image_of_mem _ (s.orderEmbOfFin_mem _ l)))

private theorem countTop {α : Type} [Fintype α] (e : α ≃ (Fin k → Fin n))
    (p : Equiv.Perm (Fin k)) (R : Finset (Fin (k+1) × Fin (k+1))) (q : Equiv.Perm (Fin n))
    (P : α → Prop) [DecidablePred P]
    (hr : ∀ i j, (i,j) ∈ R ↔ 0 < i.val ∧ i.val < k ∧ j.val = k)
    (h : ∀ x, P x ↔ StrictMono (e x) ∧
      (∀ i j, q (e x i) < q (e x j) ↔ p i < p j) ∧ clearTop (e x) q) :
    (univ.filter P).card = meshCount k p R n q := by
  classical
  unfold meshCount meshOccs
  apply card_bij (fun x _ => univ.image (e x))
  · intro x hx
    obtain ⟨hm,hrel,hc'⟩ := (h x).mp (mem_filter.mp hx).2
    have hc : (univ.image (e x)).card = k := by
      rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ i)) hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,
      (noPoint _ hc q _ R hr).mpr ?_⟩
    · simpa only [← he] using hrel
    · rw [← he]
      exact hc'
  · intro x hx y hy he
    have ha := ((h x).mp (mem_filter.mp hx).2).1
    have hb := ((h y).mp (mem_filter.mp hy).2).1
    have hc : (univ.image (e x)).card = k := by
      rw [card_image_of_injective _ ha.injective,card_univ,Fintype.card_fin]
    apply e.injective
    exact (orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ i)) ha).trans
      (orderEmbOfFin_unique hc (f := e y) (by intro i; rw [he]; exact mem_image_of_mem _ (mem_univ i)) hb).symm
  · intro s hs
    obtain ⟨hc,hr',hx⟩ := (mem_filter.mp hs).2
    obtain ⟨x,he⟩ := e.surjective (s.orderEmbOfFin hc)
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,(h x).mpr ?_⟩,?_⟩
    · rw [he]
      exact ⟨(s.orderEmbOfFin hc).strictMono,hr',(noPoint s hc q _ R hr).mp hx⟩
    · rw [he,s.image_orderEmbOfFin_univ]

private def e2 : (Fin n × Fin n) ≃ (Fin 2 → Fin n) where
  toFun z := ![z.1,z.2]
  invFun a := (a 0,a 1)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl
private def e3 : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) where
  toFun z := ![z.1,z.2.1,z.2.2]
  invFun a := (a 0,a 1,a 2)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl

private theorem middle2 (q : Equiv.Perm (Fin n)) (i j m : Fin n) (h : i < j)
    (h₁ : q i ≤ q m) (h₂ : q j ≤ q m) (h₃ : m = i ∨ m = j) :
    clearTop (e2 (i,j)) q ↔
      (univ.filter (fun x => i < x ∧ x < j ∧ q m < q x)).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro he x ⟨a,b,c⟩
    apply he x ⟨0,a⟩ ⟨1,b⟩
    intro t
    fin_cases t
    · exact lt_of_le_of_lt h₁ c
    · exact lt_of_le_of_lt h₂ c
  · rintro he x ⟨r,hr⟩ ⟨s,hs⟩ hm
    apply he x
    refine ⟨?_,?_,?_⟩
    · fin_cases r
      · exact hr
      · exact h.trans hr
    · fin_cases s
      · exact lt_trans hs h
      · exact hs
    · rcases h₃ with rfl | rfl
      · exact hm 0
      · exact hm 1

private theorem middle3 (q : Equiv.Perm (Fin n)) (i j l : Fin n) (a : i < j) (b : j < l)
    (c : q i < q j) (d : q l < q j) :
    clearTop (e3 (i,j,l)) q ↔
      (univ.filter (fun x => ((i < x ∧ x < j) ∨ (j < x ∧ x < l)) ∧ q j < q x)).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro he x ⟨h,hx⟩
    have h₁ : i < x := h.elim And.left (fun t => a.trans t.1)
    have h₂ : x < l := h.elim (fun t => t.2.trans b) And.right
    apply he x ⟨0,h₁⟩ ⟨2,h₂⟩
    intro t
    fin_cases t
    · exact c.trans hx
    · exact hx
    · exact d.trans hx
  · rintro he x ⟨r,hr⟩ ⟨s,hs⟩ hm
    have hj : q j < q x := hm 1
    have hi : i < x := by
      fin_cases r
      · exact hr
      · exact a.trans hr
      · exact (a.trans b).trans hr
    have hl : x < l := by
      fin_cases s
      · exact lt_trans hs (a.trans b)
      · exact lt_trans hs b
      · exact hs
    apply he x
    exact ⟨(lt_or_gt_of_ne (q.injective.ne_iff.mp hj.ne)).imp
      (fun hx => ⟨hx,hl⟩) (fun hx => ⟨hi,hx⟩) |>.symm,hj⟩

private theorem st2 : ∀ i j : Fin 3, (i,j) ∈ ({(1,2)} : Finset _) ↔
    0 < i.val ∧ i.val < 2 ∧ j.val = 2 := by decide
private theorem st3 : ∀ i j : Fin 4, (i,j) ∈ ({(1,3),(2,3)} : Finset _) ↔
    0 < i.val ∧ i.val < 3 ∧ j.val = 3 := by decide

private theorem stat1 (q : Equiv.Perm (Fin n)) : paperStatS1 n q = S1 q := by
  unfold paperStatS1 S1
  apply countTop e2 _ _ _ _ st2
  rintro ⟨i,j⟩
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,(middle2 q i j j a b.le le_rfl (Or.inr rfl)).mpr c⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro r
      fin_cases r
      exact a
    · have hm : StrictMono (fun r => q (e2 (i,j) r)) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro r
        fin_cases r
        exact b
      exact fun _ _ => hm.lt_iff_lt
  · rintro ⟨h,hq,he⟩
    have a : i < j := h (show (0 : Fin 2) < 1 by decide)
    have b : q i < q j := (hq 0 1).mpr (by decide)
    exact ⟨a,b,(middle2 q i j j a b.le le_rfl (Or.inr rfl)).mp he⟩

private theorem stat2 (q : Equiv.Perm (Fin n)) : paperStatS2 n q = S2 q := by
  unfold paperStatS2 S2
  apply countTop e2 _ _ _ _ st2
  rintro ⟨i,j⟩
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,(middle2 q i j i a le_rfl b.le (Or.inl rfl)).mpr c⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro r
      fin_cases r
      exact a
    · intro r s
      have h₀ : e2 (i,j) 0 = i := rfl
      have h₁ : e2 (i,j) 1 = j := rfl
      change q j < q i at b
      fin_cases r <;> fin_cases s <;> norm_num [pat21,h₀,h₁,b,b.le]
  · rintro ⟨h,hq,he⟩
    have a : i < j := h (show (0 : Fin 2) < 1 by decide)
    have b : q j < q i := (hq 1 0).mpr (by decide)
    exact ⟨a,b,(middle2 q i j i a le_rfl b.le (Or.inl rfl)).mp he⟩

private theorem statT1 (q : Equiv.Perm (Fin n)) : paperStatT1 n q = T1 q := by
  unfold paperStatT1 T1
  apply countTop e3 _ _ _ _ st3
  rintro ⟨i,j,l⟩
  constructor
  · rintro ⟨a,b,c,d,e⟩
    change q i < q l at c
    change q l < q j at d
    have dc := c.trans d
    refine ⟨?_,?_,(middle3 q i j l a b dc d).mpr e⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro r
      fin_cases r
      · exact a
      · exact b
    · intro r s
      have h₀ : e3 (i,j,l) 0 = i := rfl
      have h₁ : e3 (i,j,l) 1 = j := rfl
      have h₂ : e3 (i,j,l) 2 = l := rfl
      have g₀ : pat132 0 = 0 := by decide
      have g₁ : pat132 1 = 2 := by decide
      have g₂ : pat132 2 = 1 := by decide
      fin_cases r <;> fin_cases s <;>
        norm_num [h₀,h₁,h₂,g₀,g₁,g₂,c,c.le,d,d.le,dc,dc.le]
  · rintro ⟨h,hq,he⟩
    have a : i < j := h (show (0 : Fin 3) < 1 by decide)
    have b : j < l := h (show (1 : Fin 3) < 2 by decide)
    have c : q i < q l := (hq 0 2).mpr (by decide)
    have d : q l < q j := (hq 2 1).mpr (by decide)
    exact ⟨a,b,c,d,(middle3 q i j l a b (c.trans d) d).mp he⟩

private theorem statT2 (q : Equiv.Perm (Fin n)) : paperStatT2 n q = T2 q := by
  unfold paperStatT2 T2
  apply countTop e3 _ _ _ _ st3
  rintro ⟨i,j,l⟩
  constructor
  · rintro ⟨a,b,c,d,e⟩
    change q l < q i at c
    change q i < q j at d
    have dc := c.trans d
    refine ⟨?_,?_,(middle3 q i j l a b d dc).mpr e⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro r
      fin_cases r
      · exact a
      · exact b
    · intro r s
      have h₀ : e3 (i,j,l) 0 = i := rfl
      have h₁ : e3 (i,j,l) 1 = j := rfl
      have h₂ : e3 (i,j,l) 2 = l := rfl
      have g₀ : pat231 0 = 1 := by decide
      have g₁ : pat231 1 = 2 := by decide
      have g₂ : pat231 2 = 0 := by decide
      fin_cases r <;> fin_cases s <;>
        norm_num [h₀,h₁,h₂,g₀,g₁,g₂,c,c.le,d,d.le,dc,dc.le]
  · rintro ⟨h,hq,he⟩
    have a : i < j := h (show (0 : Fin 3) < 1 by decide)
    have b : j < l := h (show (1 : Fin 3) < 2 by decide)
    have c : q l < q i := (hq 2 0).mpr (by decide)
    have d : q i < q j := (hq 0 1).mpr (by decide)
    exact ⟨a,b,c,d,(middle3 q i j l a b d (c.trans d)).mp he⟩

private noncomputable abbrev ι := algebraMap PaperBaseRing PaperField
private def R (f : PaperBaseRing →+* ℂ) (x : PaperField) (y : ℂ) :=
  ∃ p d : PaperBaseRing, f d ≠ 0 ∧ x * ι d = ι p ∧ y * f d = f p

variable {f : PaperBaseRing →+* ℂ} {x u : PaperField} {y v : ℂ}

private theorem atom (f : PaperBaseRing →+* ℂ) (p : PaperBaseRing) :
    R f (ι p) (f p) := ⟨p,1,by simp,by simp,by simp⟩
private theorem zeroR (f : PaperBaseRing →+* ℂ) : R f 0 0 := by simpa using atom f 0
private theorem oneR (f : PaperBaseRing →+* ℂ) : R f 1 1 := by simpa using atom f 1

private theorem addR (hx : R f x y) (hu : R f u v) : R f (x+u) (y+v) := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := hx
  obtain ⟨c,d,hd,h₃,h₄⟩ := hu
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← h₁,← h₃]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,← h₂,← h₄]
    ring
private theorem negR (hx : R f x y) : R f (-x) (-y) := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := hx
  exact ⟨-a,b,hb,by rw [neg_mul,h₁,map_neg],by rw [neg_mul,h₂,map_neg]⟩
private theorem subR (hx : R f x y) (hu : R f u v) : R f (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact addR hx (negR hu)
private theorem mulR (hx : R f x y) (hu : R f u v) : R f (x*u) (y*v) := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := hx
  obtain ⟨c,d,hd,h₃,h₄⟩ := hu
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,← h₁,← h₃]
    ring
  · rw [map_mul,map_mul,← h₂,← h₄]
    ring
private theorem powR (hx : R f x y) (k : ℕ) : R f (x^k) (y^k) := by
  induction k with
  | zero => simpa using oneR f
  | succ k ih => rw [pow_succ,pow_succ]; exact mulR ih hx

private theorem nzR (hx : R f x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨a,b,hb,h₁,h₂⟩ := hx
  have ha : a = 0 := (IsFractionRing.injective PaperBaseRing PaperField)
    (by rw [map_zero];exact h₁.symm.trans (zero_mul _))
  exact mul_ne_zero hy hb (by rw [h₂,ha,map_zero])

private theorem divR (hx : R f x y) (hu : R f u v) (hv : v ≠ 0) : R f (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply mulR hx
  have hn := nzR hu hv
  obtain ⟨a,b,hb,h₁,h₂⟩ := hu
  exact ⟨b,a,by rw [← h₂];exact mul_ne_zero hv hb,
    by rw [← h₁,inv_mul_cancel_left₀ hn],by rw [← h₂,inv_mul_cancel_left₀ hv]⟩

private theorem uniqR (h : R f x y) (h' : R f x v) : y = v := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := h
  obtain ⟨c,d,hd,h₃,h₄⟩ := h'
  have he : a*d = c*b := by
    apply IsFractionRing.injective PaperBaseRing PaperField
    change ι _ = ι _
    rw [map_mul,map_mul,← h₁,← h₃]
    ring
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  have eq := congrArg f he
  rw [map_mul,map_mul,← h₂,← h₄] at eq
  linear_combination eq

private theorem embR (g : PaperField →+* ℂ) (h : R (g.comp ι) x y) : g x = y := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := h
  apply mul_right_cancel₀ hb
  rw [h₂,RingHom.comp_apply,RingHom.comp_apply,← map_mul,h₁]

private theorem sumR {α : Type} (s : Finset α) (l : α → PaperField) (r : α → ℂ)
    (h : ∀ i, R f (l i) (r i)) : R f (∑ i ∈ s, l i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroR f
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha];exact addR (h a) ih
private theorem prodR {α : Type} (s : Finset α) (l : α → PaperField) (r : α → ℂ)
    (h : ∀ i, R f (l i) (r i)) : R f (∏ i ∈ s, l i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oneR f
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha];exact mulR (h a) ih

variable {w : Fin 4 → ℂ}
private def coords (f : PaperBaseRing →+* ℂ) (w : Fin 4 → ℂ) :=
  ∀ i, R f (paperCoord i) (w i)
private theorem evalCoords (z : Fin 4 → ℂ) :
    coords (MvPolynomial.aeval (R := ℚ) z).toRingHom z := by
  intro i
  have he := atom (MvPolynomial.aeval (R := ℚ) z).toRingHom (MvPolynomial.X i)
  change R _ (paperCoord i) (MvPolynomial.aeval (R := ℚ) z (MvPolynomial.X i)) at he
  rwa [MvPolynomial.aeval_X] at he

private theorem qiR (hw : coords f w) (m : ℕ) : R f (paperQInt m) (qNum (w 2) (w 3) m) := by
  unfold paperQInt qNum
  apply sumR
  exact fun i => mulR (powR (hw 2) _) (powR (hw 3) _)

private theorem qfR (hw : coords f w) (m : ℕ) : R f (paperQFact m) (qFac (w 2) (w 3) m) := by
  unfold paperQFact qFac
  apply prodR
  exact fun i => qiR hw _

private theorem fnR (hw : coords f w) (m : ℕ) :
    R f (paperF m) (Fn (w 0) (w 1) (w 2) (w 3) m) := by
  unfold paperF Fn
  apply sumR
  intro q
  rw [stat1,stat2,statT1,statT2]
  exact mulR (mulR (mulR (powR (hw 0) _) (powR (hw 1) _)) (powR (hw 2) _)) (powR (hw 3) _)

private def good (w : Fin 4 → ℂ) := ∀ m, 1 ≤ m → qNum (w 2) (w 3) m ≠ 0

private theorem nonzeroF (h : good w) (m : ℕ) : qFac (w 2) (w 3) m ≠ 0 := by
  unfold qFac
  exact prod_ne_zero_iff.mpr fun i _ => h _ (by omega)

private theorem generic_ok (g : PaperField →+* ℂ) :
    let z := fun i => g (paperCoord i)
    z 2 ≠ z 3 ∧ good z := by
  let z := fun i => g (paperCoord i)
  have hz : coords (g.comp ι) z := fun i => atom _ (MvPolynomial.X i)
  constructor
  · have hn := nzR (subR (evalCoords ![0,0,1,0] 2) (evalCoords ![0,0,1,0] 3))
      (by norm_num)
    exact g.injective.ne (sub_ne_zero.mp hn)
  · intro m hm
    have hq : paperQInt m ≠ 0 := by
      apply nzR (qiR (evalCoords (fun _ => 1)) m)
      simp [qNum, show m ≠ 0 by omega]
    rw [← embR g (qiR hz m)]
    exact (map_ne_zero g).mpr hq

private noncomputable def clhs (w : Fin 4 → ℂ) (n : ℕ) :=
  Fn (w 0) (w 1) (w 2) (w 3) (n+1)
private noncomputable def crhs (w : Fin 4 → ℂ) (n : ℕ) :=
  ∑ k ∈ range (n+1), qBinom (w 2) (w 3) n k * w 0 ^ k * w 1 ^ (n-k) *
    Fn (w 0) (w 1) (w 2) (w 3) k * Fn (w 0) (w 1) (w 2) (w 3) (n-k)
private noncomputable def prhs (n : ℕ) :=
  ∑ k : Fin (n+1), paperQBinom n k * paperP1 ^ k.val * paperP2 ^ (n - k.val) *
    paperF k.val * paperF (n-k.val)

private theorem recR (hw : coords f w) (h : good w) (m : ℕ) :
    R f (prhs m) (crhs w m) := by
  unfold prhs crhs
  rw [← Fin.sum_univ_eq_sum_range]
  apply sumR
  intro i
  refine mulR (mulR (mulR (mulR ?_ (powR (hw 0) _)) (powR (hw 1) _)) (fnR hw _)) (fnR hw _)
  exact divR (qfR hw _) (mulR (qfR hw _) (qfR hw _)) (mul_ne_zero (nonzeroF h _) (nonzeroF h _))

private noncomputable def seriesC (w : Fin 4 → ℂ) := egfF (w 0) (w 1) (w 2) (w 3)

private theorem gfR (hw : coords f w) (h : good w) (m : ℕ) :
    R f (paperGF m) (PowerSeries.coeff m (seriesC w)) := by
  rw [seriesC,egfF,PowerSeries.coeff_mk]
  exact divR (fnR hw _) (qfR hw _) (nonzeroF h _)

private theorem derivR (hw : coords f w) (h : good w) (hn : w 2 ≠ w 3) (m : ℕ) :
    R f (paperQDerivSeries paperGF m)
      (PowerSeries.coeff m (qDeriv (w 2) (w 3) (seriesC w))) := by
  simp only [qDeriv, PowerSeries.coeff_mk, map_sub, scalePS, ← sub_mul]
  rw [mul_comm _ (PowerSeries.coeff (m+1) (seriesC w))]
  exact divR (mulR (gfR hw h _) (subR (powR (hw 2) _) (powR (hw 3) _)))
    (subR (hw 2) (hw 3)) (sub_ne_zero.mpr hn)

private theorem prodSeriesR (hw : coords f w) (h : good w) (m : ℕ) :
    R f (paperMulSeries (paperScaleSeries paperP1 paperGF) (paperScaleSeries paperP2 paperGF) m)
      (PowerSeries.coeff m (scalePS (w 0) (seriesC w) * scalePS (w 1) (seriesC w))) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (scalePS (w 0) (seriesC w)) *
                PowerSeries.coeff j (scalePS (w 1) (seriesC w))) m]
  unfold paperMulSeries
  apply sumR
  intro i
  simp only [scalePS,PowerSeries.coeff_mk,paperScaleSeries]
  exact mulR (mulR (powR (hw 0) _) (gfR hw h _)) (mulR (powR (hw 1) _) (gfR hw h _))

theorem solution : Audit.A2947.claim_11 ↔ Audit.A2947s11.claim_1 := by
  constructor
  · intro h
    obtain ⟨g⟩ := embed_field
    let z := fun i => g (paperCoord i)
    have hz : coords (g.comp ι) z := fun i => atom _ (MvPolynomial.X i)
    obtain ⟨hne,hgood⟩ := generic_ok g
    obtain ⟨recn,der⟩ := h (z 0) (z 1) (z 2) (z 3) hne hgood
    constructor
    · intro m
      apply g.injective
      exact (embR g (fnR hz (m+1))).trans ((recn m).trans (embR g (recR hz hgood m)).symm)
    · funext m
      apply g.injective
      exact (embR g (derivR hz hgood hne m)).trans
        ((congrArg (PowerSeries.coeff m) der).trans (embR g (prodSeriesR hz hgood m)).symm)
  · rintro ⟨recn,der⟩ a b c d hne hgood
    let z : Fin 4 → ℂ := ![a,b,c,d]
    have hz := evalCoords z
    have hg : good z := hgood
    have hn : z 2 ≠ z 3 := hne
    constructor
    · intro m
      have r := recR hz hg m
      rw [show prhs m = paperF (m+1) from (recn m).symm] at r
      exact uniqR (fnR hz (m+1)) r
    · apply PowerSeries.ext
      intro m
      have r := derivR hz hg hn m
      rw [der] at r
      exact uniqR r (prodSeriesR hz hg m)

end Sub.S2947s11
