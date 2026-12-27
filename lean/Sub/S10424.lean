import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10424

open SimpleGraph Finset Audit.A7734
open scoped Classical

abbrev Tri9 (n : ℕ) := Finset (Fin n)

def succ9 {i : ℕ} (x : Fin i) : Fin i := ⟨(x.val+1)%i,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def triples9 {i n : ℕ} (f z : Fin i → Fin n) (j : Fin i) : Tri9 n :=
  {f j, f (succ9 j), z j}

variable {m i n k : ℕ} {S : Finset (Tri9 n)}

def projection9 (S : Finset (Tri9 n)) : Gr n where
  Adj x y := x ≠ y ∧ ∃ t ∈ S, x ∈ t ∧ y ∈ t
  symm := by
    constructor
    rintro x y ⟨ne,t,ht,hx,hy⟩
    exact ⟨ne.symm,t,ht,hy,hx⟩
  loopless := by
    constructor
    exact fun _ h ↦ h.1 rfl

theorem count9 (sz : ∀ t ∈ S, t.card = 3) : S.card ≤ (projection9 S).copyCount (Complete 3) := by
  let order (t : S) := (equivFinOfCardEq (sz t.val t.property)).symm
  let vertex (t : S) (x : Fin 3) := (order t x).val
  have inj (t) : Function.Injective (vertex t) := Subtype.val_injective.comp (order t).injective
  let copy (t : S) : (Complete 3).Copy (projection9 S) :=
    ⟨⟨vertex t, fun {x y} a ↦ ⟨(inj t).ne a.ne,t.val,t.property,
      (order t x).property,(order t y).property⟩⟩,inj t⟩
  have im (t : S) : (copy t).toSubgraph.verts = (t.val : Set (Fin n)) := by
    have full : Set.range (vertex t) = (t.val : Set (Fin n)) := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact (order t j).property
      intro hx
      obtain ⟨j,hj⟩ := (order t).surjective ⟨x,hx⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    simp [Copy.toSubgraph,Subgraph.map_verts,copy]
    exact full
  have distinct : Function.Injective (fun t : S ↦ (copy t).toSubgraph) := by
    intro t u e
    have w := congrArg Subgraph.verts e
    rw [im, im] at w
    exact Subtype.ext (coe_injective w)
  rw [copyCount_eq_card_image_copyToSubgraph,← Fintype.card_coe,← card_univ]
  apply card_le_card_of_injOn _ _ distinct.injOn
  intro t _
  exact mem_image.mpr ⟨copy t,mem_univ _,rfl⟩

theorem valSucc9 (x : Fin i) :
    (succ9 x).val = if x.val+1 < i then x.val+1 else 0 := by
  change (x.val+1)%i = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show x.val+1 = i by omega,Nat.mod_self]

theorem adjSucc9 (hi : 2 ≤ i) (x : Fin i) : (cycleGraph i).Adj x (succ9 x) := by
  match i with
  | 0 | 1 => omega
  | j+2 =>
    have sx : succ9 x = x + 1 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one]
      rfl
    rw [sx,cycleGraph_adj]
    exact Or.inr (by abel)

theorem third9 (t : Tri9 n) (sz : t.card = 3) (x y : Fin n) (ne : x ≠ y)
    (hx : x ∈ t) (hy : y ∈ t) : ∃ z, ({x,y,z} : Tri9 n) = t := by
  have small : ({x,y} : Tri9 n).card < t.card := by simp [sz,ne]
  obtain ⟨z,hz,notmem⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at notmem
  refine ⟨z,eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  · exact le_of_eq (sz.trans (card_eq_three.mpr
      ⟨x,y,z,ne,Ne.symm notmem.1,Ne.symm notmem.2,rfl⟩).symm)

def noColors9 (S : Finset (Tri9 n)) (k : ℕ) :=
  ∀ i, 2 ≤ i → i ≤ k → ∀ f z : Fin i → Fin n, Function.Injective f →
    Function.Injective (triples9 f z) → ¬ (∀ j, triples9 f z j ∈ S)

def traced9 (S : Finset (Tri9 n)) (f : Fin i → Fin n) (c : Fin i → Tri9 n) :=
  ∀ j, c j ∈ S ∧ f j ∈ c j ∧ f (succ9 j) ∈ c j

theorem repeat9 (sz : ∀ t ∈ S, t.card = 3) (no : noColors9 S k)
    (hi : 2 ≤ i) (ik : i ≤ k) (f : Fin i → Fin n) (c : Fin i → Tri9 n)
    (inj : Function.Injective f) (tr : traced9 S f c) :
    ∃ a b : Fin i, a < b ∧ c a = c b := by
  have make (j) : ∃ z, ({f j,f (succ9 j),z} : Tri9 n) = c j :=
    third9 _ (sz _ (tr j).1) _ _ (inj.ne (adjSucc9 hi j).ne) (tr j).2.1 (tr j).2.2
  choose z hz using make
  have eq : triples9 f z = c := funext hz
  have dup : ¬ Function.Injective c := by
    intro ci
    exact no i hi ik f z inj (eq.symm ▸ ci) (by rw [eq]; exact fun j ↦ (tr j).1)
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨a,b,e,ne⟩ := dup
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,b,l,e⟩
  · exact ⟨b,a,l,e.symm⟩

def segment9 (a b : Fin i) (j : Fin (b.val-a.val)) : Fin i :=
  ⟨j.val + a.val + 1,by omega⟩

def outside9 (a b : Fin i) (j : Fin (i-(b.val-a.val))) : Fin i :=
  ⟨if j.val ≤ a.val then j.val else j.val + b.val - a.val, by split <;> omega⟩

theorem segmentInj9 (a b : Fin i) : Function.Injective (segment9 a b) := by
  intro j l e
  have w := congrArg Fin.val e
  simp only [segment9] at w
  omega

theorem outsideInj9 (a b : Fin i) (ab : a < b) : Function.Injective (outside9 a b) := by
  intro j l e
  have w := congrArg Fin.val e
  simp only [outside9] at w
  split_ifs at w <;> omega

theorem transfer9 {f : Fin i → Fin n} {c : Fin i → Tri9 n}
    (tr : traced9 S f c) (u : Fin m → Fin i)
    (jump : ∀ j, ∃ l, c l = c (u j) ∧ u (succ9 j) = succ9 l) :
    traced9 S (f ∘ u) (c ∘ u) := by
  intro j
  obtain ⟨l,cl,el⟩ := jump j
  refine ⟨(tr (u j)).1,(tr (u j)).2.1,?_⟩
  simp only [Function.comp_apply,← cl,el]
  exact (tr l).2.2

theorem segmentTrace9 {f : Fin i → Fin n} {c : Fin i → Tri9 n}
    (tr : traced9 S f c) {a b : Fin i} (ab : a < b) (eq : c a = c b) :
    traced9 S (f ∘ segment9 a b) (c ∘ segment9 a b) := by
  apply transfer9 tr
  intro j
  by_cases h : segment9 a b j = b
  · refine ⟨a,eq.trans (congrArg c h.symm),?_⟩
    have h' := congrArg Fin.val h
    apply Fin.ext
    simp only [segment9,valSucc9] at h' ⊢
    split_ifs <;> omega
  · refine ⟨segment9 a b j,rfl,?_⟩
    apply Fin.ext
    simp only [Fin.ext_iff,segment9,valSucc9] at h ⊢
    split_ifs <;> omega

theorem outsideTrace9 {f : Fin i → Fin n} {c : Fin i → Tri9 n}
    (tr : traced9 S f c) {a b : Fin i} (ab : a < b) (eq : c a = c b) :
    traced9 S (f ∘ outside9 a b) (c ∘ outside9 a b) := by
  apply transfer9 tr
  intro j
  by_cases h : outside9 a b j = a
  · refine ⟨b,eq.symm.trans (congrArg c h.symm),?_⟩
    have h' := congrArg Fin.val h
    apply Fin.ext
    simp only [outside9,valSucc9] at h' ⊢
    split_ifs at h' ⊢ <;> omega
  · refine ⟨outside9 a b j,rfl,?_⟩
    apply Fin.ext
    simp only [Fin.ext_iff,outside9,valSucc9] at h ⊢
    split_ifs at h ⊢ <;> omega

theorem monochrome9 (sz : ∀ t ∈ S, t.card = 3) (no : noColors9 S k)
    (ik : i ≤ k) (f : Fin i → Fin n) (c : Fin i → Tri9 n)
    (inj : Function.Injective f) (tr : traced9 S f c) : ∀ x y, c x = c y := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
  by_cases hi : 2 ≤ i
  · obtain ⟨a,b,ab,eq⟩ := repeat9 sz no hi ik f c inj tr
    have mid := ih (b.val-a.val) (by omega) (by omega) _ _ (inj.comp (segmentInj9 a b))
      (segmentTrace9 tr ab eq)
    have rest := ih (i-(b.val-a.val)) (by omega) (by omega) _ _ (inj.comp (outsideInj9 a b ab))
      (outsideTrace9 tr ab eq)
    have all (x : Fin i) : c x = c a := by
      by_cases hx : a.val < x.val ∧ x.val ≤ b.val
      · let j : Fin (b.val-a.val) := ⟨x.val-a.val-1,by omega⟩
        let l : Fin (b.val-a.val) := ⟨b.val-a.val-1,by omega⟩
        have jx : segment9 a b j = x := by apply Fin.ext; simp only [segment9,j]; omega
        have lb : segment9 a b l = b := by apply Fin.ext; simp only [segment9,l]; omega
        have same := mid j l
        rw [Function.comp_apply,Function.comp_apply,jx,lb] at same
        exact same.trans eq.symm
      · let j : Fin (i-(b.val-a.val)) :=
          ⟨if x.val ≤ a.val then x.val else x.val - b.val + a.val, by split <;> omega⟩
        let l : Fin (i-(b.val-a.val)) := ⟨a.val,by omega⟩
        have jx : outside9 a b j = x := by
          apply Fin.ext
          simp only [outside9,j]
          split_ifs <;> omega
        have la : outside9 a b l = a := by simp [outside9,l]
        have same := rest j l
        rwa [Function.comp_apply,Function.comp_apply,jx,la] at same
    exact fun x y ↦ (all x).trans (all y).symm
  · intro x y
    exact congrArg c (by omega)

theorem cycles9 {n k : ℕ} (S : Finset (Tri9 n)) (sz : ∀ t ∈ S, t.card = 3)
    (no : ∀ i, 2 ≤ i → i ≤ k → ∀ f z : Fin i → Fin n, Function.Injective f →
      Function.Injective (triples9 f z) → ¬ (∀ j, triples9 f z j ∈ S)) :
    ∃ G : Gr n, S.card ≤ G.copyCount (Complete 3) ∧
      ∀ i : ℕ, 4 ≤ i → i ≤ k → (cycleGraph i).Free G := by
  refine ⟨projection9 S,count9 sz,?_⟩
  rintro i hi ik ⟨f⟩
  have per (j : Fin i) : ∃ t ∈ S, f j ∈ t ∧ f (succ9 j) ∈ t :=
    (f.toHom.map_adj (adjSucc9 (by omega) j)).2
  choose c tr using per
  have mono := monochrome9 sz no ik f c f.injective tr
  let z : Fin i := ⟨0,by omega⟩
  have mem (j) : f j ∈ c z := by rw [← mono j z]; exact (tr j).2.1
  let g : Fin i → ↥(c z) := fun j ↦ ⟨f j,mem j⟩
  have inj : Function.Injective g :=
    fun _ _ eq ↦ f.injective (congrArg Subtype.val eq)
  have small := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe,sz _ (tr z).1] at small
  omega

open Finset Filter

theorem triplesLower9 {n : ℕ} (hn : 4 ≤ n) :
    (n:ℝ)^3 / 24 ≤ (n.choose 3 : ℝ) := by
  have z := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_one,
      show Nat.factorial 3 = 6 by decide] at z
  have p : (4:ℝ) ≤ n := by exact_mod_cast hn
  have c : ((n:ℝ)-2) * (((n:ℝ)-1) * n) = 6 * (n.choose 3:ℝ) := by
    have c₀ : (↑(n-2:ℕ):ℝ) * ((↑(n-1:ℕ):ℝ) * n) = 6 * (n.choose 3:ℝ) := by exact_mod_cast z
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at c₀
    exact c₀
  have a : (n:ℝ)/2 * ((n/2:ℝ)*n) ≤ ((n:ℝ)-2) * (((n:ℝ)-1)*n) := by
    gcongr <;> linarith
  linarith

theorem totalLoss9 {k : ℕ} {c x p y : ℝ} (hc : 0 < c) (h : c ≤ 1)
    (u : 1 ≤ x) (eq : y*y*p = c*x) :
    ∑ i ∈ Icc 2 k, y^i * y^i * p^i ≤ k * (c^2 * x^k) := by
  have xp : 0 < x := zero_lt_one.trans_le u
  have b (i) (hi : i ∈ Icc 2 k) : y^i * y^i * p^i ≤ c^2 * x^k := by
    obtain ⟨v,w⟩ := mem_Icc.mp hi
    rw [←mul_pow,←mul_pow,eq,mul_pow]
    exact mul_le_mul (pow_le_pow_of_le_one hc.le h v)
      (pow_le_pow_right₀ u w) (by positivity) (by positivity)
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

-- [REPAIR] Proof only, L408-437. Use the smaller factor 1/(100k) in the sampling probability to cover the loss bound without symmetry divisors. The exponent and existence of a positive constant are unchanged.
theorem numeric9 (k : ℕ) (hk : 3 < k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      a * (n:ℝ) ^ (1 + 1 / ((k:ℝ)-1)) ≤ (n.choose 3 : ℝ)*p -
        ∑ i ∈ Finset.Icc 2 k, (n:ℝ)^i * (n:ℝ)^i * p^i := by
  let c : ℝ := 1 / (100 * (k:ℝ))
  let d : ℝ := 1 / ((k:ℝ)-1)
  have h : (3:ℝ) < k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have dp : 0 < (k:ℝ)-1 := by linarith
  have hc : 0 < c := by unfold c;positivity
  have cp : c ≤ 1 := by unfold c;rw [div_le_iff₀ (by positivity)];linarith
  have dc : 0 ≤ d := by unfold d;positivity
  have dh : d ≤ 1 := by unfold d;rw [div_le_iff₀ dp];linarith
  have e : (k:ℝ)*c^2 = c/100 := by unfold c;field_simp
  refine ⟨c/40,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have t : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have no : (1:ℝ) ≤ n := by linarith
  let x := (n:ℝ)^d
  have xo : 1 ≤ x := Real.one_le_rpow no dc
  have xn : x ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le no dh
  have xp : 0 < x := zero_lt_one.trans_le xo
  have xk : x^k = (n:ℝ)*x := by
    unfold x
    rw [←Real.rpow_mul_natCast np.le,show d * k = 1+d by unfold d;field_simp;ring,
      Real.rpow_add np,Real.rpow_one]
  let p := c*x / (n:ℝ)^2
  have pp : 0 ≤ p := by unfold p;positivity
  have po : p ≤ 1 := by
    rw [show p = c*x / (n:ℝ)^2 from rfl,div_le_iff₀ (by positivity),one_mul]
    exact ((mul_le_of_le_one_left xp.le cp).trans xn).trans (by nlinarith)
  refine ⟨p,pp,po,?_⟩
  have yp : (n:ℝ)*n*p = c*x := by unfold p;field_simp
  have z := totalLoss9 (k:=k) hc cp xo yp
  rw [xk,←mul_assoc,e] at z
  have lo := mul_le_mul_of_nonneg_right (triplesLower9 hn) pp
  have f : (n:ℝ)^3/24 * p = c/24 * ((n:ℝ)*x) := by unfold p;field_simp
  rw [f] at lo
  change c/40 * (n:ℝ)^(1+d) ≤ _
  rw [Real.rpow_add np,Real.rpow_one]
  change c/40 * ((n:ℝ)*x) ≤ _
  linarith [show 0 < c * ((n:ℝ)*x) by positivity]




open Finset SimpleGraph Filter Audit.A7734
open scoped Classical

variable {α β : Type} [DecidableEq α]

noncomputable def mass9 (p : ℝ) (U S : Finset α) := p ^ S.card * (1-p) ^ (U \ S).card

theorem chance9 (p : ℝ) {D U : Finset α} (inc : D ⊆ U) :
    (∑ S ∈ U.powerset, if D ⊆ S then mass9 p U S else 0) = p^D.card := by
  let g := fun x => if x ∈ D then 0 else 1-p
  have e : (∏ x ∈ U, (p + g x)) = p^D.card := by
    rw [← prod_sdiff inc]
    have a : (∏ x ∈ U \ D, (p + g x)) = 1 := by
      apply prod_eq_one
      intro i h
      simp [g,(mem_sdiff.mp h).2]
    rw [a,one_mul]
    exact (prod_congr rfl (fun i hi => by simp [g,hi] : ∀ i ∈ D, p + g i = p)).trans (prod_const _)
  rw [prod_add (fun _ => p) g] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro S _
  rw [prod_const]
  by_cases h : D ⊆ S
  · rw [ite_eq_left h,mass9]
    congr 1
    symm
    refine Eq.trans (prod_congr rfl ?_) (prod_const (1-p))
    intro i hi
    exact ite_eq_right (fun w => (mem_sdiff.mp hi).2 (h w))
  rw [ite_eq_right h]
  obtain ⟨x,m,n⟩ := not_subset.mp h
  have z := prod_eq_zero (s:=U \ S) (f:=g) (mem_sdiff.mpr ⟨inc m,n⟩) (by simp [g,m])
  rw [z,mul_zero]

theorem full9 (p : ℝ) (U : Finset α) :
    (∑ S ∈ U.powerset, mass9 p U S) = 1 := by simpa using chance9 p (empty_subset U)

theorem expect9 (p : ℝ) (U : Finset α) (A : Finset β) (f : β → Finset α)
    (inc : ∀ b ∈ A, f b ⊆ U) (i : ℕ) (sz : ∀ b ∈ A, (f b).card = i) :
    (∑ S ∈ U.powerset, mass9 p U S * ((A.filter (fun b => f b ⊆ S)).card:ℝ)) =
      A.card * p^i := by
  simp_rw [← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact (sum_congr rfl (fun b h => by rw [chance9 p (inc b h),sz b h] :
    ∀ b ∈ A, (∑ S ∈ U.powerset, if f b ⊆ S then mass9 p U S else 0) = p^i)).trans
    (by rw [sum_const,nsmul_eq_mul])


theorem meanSize9 (p : ℝ) (U : Finset α) :
    (∑ S ∈ U.powerset, mass9 p U S * (S.card:ℝ)) = U.card * p := by
  have h := expect9 p U U (fun x => {x}) (fun x hx => singleton_subset_iff.mpr hx)
    1 (fun _ _ => card_singleton _)
  rw [pow_one] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro S hs
  have e : U.filter (fun b => ({b} : Finset α) ⊆ S) = S := by
    ext i
    simp only [mem_filter,singleton_subset_iff]
    exact and_iff_right_of_imp (fun hi => mem_powerset.mp hs hi)
  rw [e]

variable {n i k : ℕ}


abbrev Code9 (n i : ℕ) := (Fin i → Fin n) × (Fin i → Fin n)
def cells9 (a : Code9 n i) := univ.image (triples9 a.1 a.2)
def space9 (n : ℕ) := powersetCard 3 (univ : Finset (Fin n))
noncomputable def valid9 (n i : ℕ) :=
  univ.filter (fun a : Code9 n i => (cells9 a).card = i ∧ cells9 a ⊆ space9 n)
noncomputable def act9 (i : ℕ) (S : Finset (Tri9 n)) :=
  (valid9 n i).filter (fun a => cells9 a ⊆ S)

def dropOne9 {i : ℕ} (a : Code9 n i) : Tri9 n :=
  if w : 0 < i then triples9 a.1 a.2 ⟨0,w⟩ else ∅

noncomputable def cuts9 (k : ℕ) (S : Finset (Tri9 n)) :=
  (Icc 2 k).biUnion fun i => (act9 i S).image dropOne9

noncomputable def score9 (k : ℕ) (S : Finset (Tri9 n)) : ℝ :=
  (S.card:ℝ) - ∑ i ∈ Icc 2 k, ((act9 i S).card:ℝ)

theorem cutBound9 (k : ℕ) (S : Finset (Tri9 n)) :
    score9 k S ≤ ((S \ cuts9 k S).card:ℝ) := by
  have b : (cuts9 k S).card ≤ ∑ i ∈ Icc 2 k, (act9 i S).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have c : S.card ≤ (S \ cuts9 k S).card + ∑ i ∈ Icc 2 k, (act9 i S).card := by
    have x := card_le_card (show S ⊆ (S \ cuts9 k S) ∪ cuts9 k S by
      intro a ha
      by_cases q : a ∈ cuts9 k S
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,q⟩))
    exact (x.trans (card_union_le _ _)).trans (Nat.add_le_add_left b _)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast c

theorem noneLeft9 (k : ℕ) (S : Finset (Tri9 n)) (sub : S ⊆ space9 n)
    (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ k) (f z : Fin i → Fin n)
    (_ : Function.Injective f) (inj : Function.Injective (triples9 f z)) :
    ¬ (∀ j, triples9 f z j ∈ S \ cuts9 k S) := by
  intro con
  let a : Code9 n i := (f,z)
  have act : a ∈ act9 i S := by
    have e : cells9 a ⊆ S := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact (mem_sdiff.mp (con j)).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,e.trans sub⟩,e⟩
    exact (card_image_of_injective _ inj).trans (by rw [card_univ,Fintype.card_fin])
  have del : dropOne9 a ∈ cuts9 k S :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨lo,hi⟩,mem_image_of_mem _ act⟩
  have ip : 0 < i := by omega
  rw [dropOne9,dite_eq_left ip] at del
  exact (mem_sdiff.mp (con ⟨0,ip⟩)).2 del


theorem loss9 (n : ℕ) (p : ℝ) (pp : 0 ≤ p) (i : ℕ) :
    (∑ S ∈ (space9 n).powerset, mass9 p (space9 n) S * ((act9 i S).card:ℝ)) ≤
      (n:ℝ)^i * (n:ℝ)^i * p^i := by
  have e := expect9 p (space9 n) (valid9 n i) cells9 (fun a h => (mem_filter.mp h).2.2)
    i (fun a h => (mem_filter.mp h).2.1)
  refine e.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have b : (valid9 n i).card ≤ n^i * n^i := by
    simpa only [Code9,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
      card_le_univ (valid9 n i)
  exact_mod_cast b

theorem sample9 (n k : ℕ) (p : ℝ) (pp : 0 ≤ p) (pl : p ≤ 1) :
    ∃ S : Finset (Tri9 n), S ⊆ space9 n ∧
      (n.choose 3 : ℝ)*p - (∑ i ∈ Icc 2 k, (n:ℝ)^i * (n:ℝ)^i * p^i) ≤ score9 k S := by
  let U := space9 n
  have sz : U.card = n.choose 3 := by simp [U,space9]
  obtain ⟨S,hs,m⟩ := exists_max_image U.powerset (score9 k)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨S,mem_powerset.mp hs,?_⟩
  have up : (∑ A ∈ U.powerset, mass9 p U A * score9 k A) ≤ score9 k S := by
    calc
      _ ≤ ∑ A ∈ U.powerset, mass9 p U A * score9 k S := by
        refine sum_le_sum fun A h => mul_le_mul_of_nonneg_left (m A h) ?_
        exact mul_nonneg (pow_nonneg pp _) (pow_nonneg (sub_nonneg.mpr pl) _)
      _ = _ := by rw [← sum_mul,full9,one_mul]
  apply le_trans _ up
  simp only [score9,mul_sub,mul_sum,sum_sub_distrib]
  rw [meanSize9,sz,sum_comm]
  exact sub_le_sub_left (sum_le_sum fun i _ => loss9 n p pp i) _


theorem prove_claim_9 : Audit.A7734.claim_9 := by
  intro k hk
  obtain ⟨a,ap,b⟩ := numeric9 k hk
  refine ⟨a,ap,?_⟩
  filter_upwards [b] with n r
  obtain ⟨p,pp,pl,ub⟩ := r
  obtain ⟨S,sub,win⟩ := sample9 n k p pp pl
  have sz : ∀ t ∈ S \ cuts9 k S, t.card = 3 :=
    fun t ht => (mem_powersetCard.mp (sub (mem_sdiff.mp ht).1)).2
  obtain ⟨G,g,free⟩ := cycles9 (S \ cuts9 k S) sz (noneLeft9 k S sub)
  exact ⟨G,((ub.trans win).trans (cutBound9 k S)).trans (Nat.cast_le.mpr g),free⟩

end Sub.S10424
