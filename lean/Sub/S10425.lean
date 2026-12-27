import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10425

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


theorem randomGraph1 : Audit.A7734.claim_9 := by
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




open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem denseHost1 {n h : ℕ} {H : Gr h} {c : ℝ} (G : Gr n)
    (bound : extremal (Complete 3) H n ≤ c * n)
    (many : c * n < (G.copyCount (Complete 3):ℝ)) : H.IsContained G := by
  by_contra no
  let S := {m : ℕ | ∃ A : Gr n, H.Free A ∧ A.copyCount (Complete 3) = m}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun A : Gr n ↦ A.copyCount (Complete 3)) := by
      rintro m ⟨A,_,rfl⟩
      exact ⟨A,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have w := le_csSup ub (show G.copyCount (Complete 3) ∈ S from ⟨G,no,rfl⟩)
  exact many.not_ge ((Nat.cast_le.mpr w).trans bound)

theorem hubHost1 (N : ℕ) :
    ∃ (G : Gr (2*N+1)) (o : Fin (2*N+1)), N*N ≤ G.copyCount (Complete 3) ∧
      ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → u=o ∨ v=o ∨ w=o := by
  let o : Fin (2*N+1) := ⟨0,by omega⟩
  let L := fun i : Fin N ↦ (⟨i.val+1,by omega⟩ : Fin (2*N+1))
  let R := fun i : Fin N ↦ (⟨N+i.val+1,by omega⟩ : Fin (2*N+1))
  let tri : Fin N × Fin N → Tri9 (2*N+1) := fun p ↦ {o,L p.1,R p.2}
  let S := univ.image tri
  have inj : Function.Injective tri := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    have a : L x ∈ tri (u,v) := by rw [← eq]; simp [tri]
    have b : R y ∈ tri (u,v) := by rw [← eq]; simp [tri]
    simp only [tri,mem_insert,mem_singleton,Fin.ext_iff,o,L,R] at a b
    exact Prod.ext (show x = u by omega) (show y = v by omega)
  have sz : ∀ t ∈ S, t.card = 3 := by
    intro t ht
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp ht
    refine card_eq_three.mpr ⟨o,L x,R y,?_,?_,?_,rfl⟩ <;>
      simp only [Ne, Fin.ext_iff,o,L,R] <;> omega
  have side (x y) (a : (projection9 S).Adj x y) (xo : x ≠ o) (yo : y ≠ o) :
      (x.val ≤ N ∧ N < y.val) ∨ (y.val ≤ N ∧ N < x.val) := by
    obtain ⟨ne,t,ht,hx,hy⟩ := a
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ht
    simp only [tri,mem_insert,mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      first | exact (xo hx).elim | exact (yo hy).elim |
        exact (ne (hx.trans hy.symm)).elim |
        (rw [hx,hy]; simp only [L,R]; omega)
  refine ⟨projection9 S,o,?_,?_⟩
  · have num : S.card = N*N := by
      rw [show S = univ.image tri from rfl,card_image_of_injective _ inj,
        card_univ,Fintype.card_prod,Fintype.card_fin]
    exact num.symm.trans_le (count9 sz)
  intro u v w uv vw wu
  by_contra! bad
  have a := side u v uv bad.1 bad.2.1
  have b := side v w vw bad.2.1 bad.2.2
  have d := side w u wu bad.2.2 bad.1
  omega

theorem nec1 (nine : Audit.A7734.claim_9) {h : ℕ} (H : Gr h) (hh : admissible H)
    (lin : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, extremal (Complete 3) H n ≤ c * n) :
    ∃ x : Fin h, (∀ u v w, H.Adj u v → H.Adj v w → H.Adj w u → u=x ∨ v=x ∨ w=x) ∧
      ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H := by
  obtain ⟨c,cp,bd⟩ := lin
  obtain ⟨N,big⟩ := exists_nat_gt (3*c+1)
  obtain ⟨G,o,num,hub⟩ := hubHost1 N
  have many : c * ((2*N+1:ℕ):ℝ) < (G.copyCount (Complete 3):ℝ) := by
    refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr num)
    push_cast
    nlinarith
  obtain ⟨f⟩ := denseHost1 G (bd _) many
  have center : ∃ x, ∀ u v w, H.Adj u v → H.Adj v w → H.Adj w u → u=x ∨ v=x ∨ w=x := by
    have atHub (u v w) (a : H.Adj u v) (b : H.Adj v w) (d : H.Adj w u) :
        f u = o ∨ f v = o ∨ f w = o :=
      hub _ _ _ (f.toHom.map_adj a) (f.toHom.map_adj b) (f.toHom.map_adj d)
    by_cases found : ∃ x, f x = o
    · obtain ⟨x,hx⟩ := found
      refine ⟨x,?_⟩
      intro u v w a b d
      have z := atHub u v w a b d
      rw [← hx] at z
      exact z.imp (fun e ↦ f.injective e)
        (Or.imp (fun e ↦ f.injective e) (fun e ↦ f.injective e))
    refine ⟨⟨0,hh.1⟩,?_⟩
    intro u v w a b d
    rcases atHub u v w a b d with e|e|e
    · exact (found ⟨u,e⟩).elim
    · exact (found ⟨v,e⟩).elim
    · exact (found ⟨w,e⟩).elim
  obtain ⟨x,ok⟩ := center
  refine ⟨x,ok,?_⟩
  rintro i hi ⟨cycle⟩
  obtain ⟨a,ap,graphs⟩ := nine i hi
  have ip : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/((i:ℝ)-1))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr ip))).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨K,numK,avoid⟩,hn,q⟩ :=
    (graphs.and ((eventually_gt_atTop 0).and (grow.eventually (eventually_gt_atTop (c/a))))).exists
  have manyK : c*n < (K.copyCount (Complete 3):ℝ) := by
    apply lt_of_lt_of_le _ numK
    rw [Real.rpow_add (by positivity),Real.rpow_one]
    have u := (div_lt_iff₀ ap).mp q
    exact (mul_lt_mul_of_pos_right u (show 0 < (n:ℝ) by positivity)).trans_eq (by ring)
  obtain ⟨copy⟩ := denseHost1 K (bd n) manyK
  exact avoid i hi le_rfl ⟨copy.comp cycle⟩


open SimpleGraph Filter Audit.A7734
open scoped Classical

-- After removing the common vertex of all triangles, there are no cycles at all.
def rimSet1 {h : ℕ} (S : Set (Fin h)) (x : Fin h) := {v | v ∈ S ∧ v ≠ x}

theorem forestCore1 {h : ℕ} (H : Gr h) (x : Fin h) (S : Set (Fin h))
    (tri : ∀ u v w, H.Adj u v → H.Adj v w → H.Adj w u → u=x ∨ v=x ∨ w=x)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H) :
    (H.induce (rimSet1 S x)).IsAcyclic := by
  apply isAcyclic_iff_free_cycleGraph.mpr
  intro i hi g
  by_cases l : 4 ≤ i
  · exact no i l (g.trans ⟨Copy.induce _ _⟩)
  have e : i = 3 := by omega
  subst i
  obtain ⟨f⟩ := g
  have z := tri (f 0).val (f 1).val (f 2).val
    (f.toHom.map_adj (show (cycleGraph 3).Adj 0 1 by decide))
    (f.toHom.map_adj (show (cycleGraph 3).Adj 1 2 by decide))
    (f.toHom.map_adj (show (cycleGraph 3).Adj 2 0 by decide))
  exact (f 2).property.2 ((z.resolve_left (f 0).property.2).resolve_left (f 1).property.2)

-- An endpoint of a longest path in this forest must also be adjacent to x.
theorem endCore1 {h : ℕ} {H : Gr h} {x : Fin h} {S : Set (Fin h)}
    (s : twoInside H S) (a : (H.induce (rimSet1 S x)).IsAcyclic)
    {u v : rimSet1 S x} (p : (H.induce (rimSet1 S x)).Walk u v) (hp : p.IsPath)
    (le : ∀ b c, ∀ q : (H.induce (rimSet1 S x)).Walk b c, q.IsPath → q.length ≤ p.length) :
    H.Adj x u.val := by
  have atMost (t : rimSet1 S x) (j : H.Adj u.val t.val) : t=p.snd := by
    apply a.eq_snd_of_adj_start hp j
    by_contra b
    have z := le _ _ (Walk.cons (show (H.induce (rimSet1 S x)).Adj t u from j.symm) p)
      (hp.cons b)
    simp at z
  obtain ⟨b,bS,c,cS,ne,j,k⟩ := s u.val u.property.1
  by_cases w : b=x
  · exact w ▸ j.symm
  by_cases d : c=x
  · exact d ▸ k.symm
  have eq := (atMost ⟨b,bS,w⟩ j).trans (atMost ⟨c,cS,d⟩ k).symm
  exact (ne (congrArg Subtype.val eq)).elim

theorem shortCore1 {h : ℕ} {H : Gr h} {x : Fin h} {S : Set (Fin h)}
    (s : twoInside H S) (a : (H.induce (rimSet1 S x)).IsAcyclic)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H)
    {b c : rimSet1 S x} (q : (H.induce (rimSet1 S x)).Walk b c) (hq : q.IsPath) :
    q.length ≤ 1 := by
  have : Nonempty (rimSet1 S x) := ⟨b⟩
  let J := H.induce (rimSet1 S x)
  obtain ⟨u,v,p,hp,le⟩ := Walk.exists_isPath_forall_isPath_length_le_length J
  apply (le _ _ q hq).trans
  by_contra! gt
  have hu := endCore1 s a p hp le
  have hv := endCore1 s a p.reverse hp.reverse (by simpa using le)
  let f := (Copy.induce H (rimSet1 S x)).toHom
  have inj : Function.Injective f := (Copy.induce H (rimSet1 S x)).injective
  have nx : x ∉ (p.map f).support := by
    rw [Walk.support_map]
    intro h
    obtain ⟨z,_,d⟩ := List.mem_map.mp h
    exact z.property.2 d
  have l : (p.map f).IsPath := Walk.IsPath.map inj hp
  have e₁ : H.Adj x (f u) := hu
  have e₂ : H.Adj (f v) x := hv.symm
  let r : H.Walk x x := Walk.cons e₁ ((p.map f).concat e₂)
  have len : r.length = p.length + 2 := by simp [r]
  have cyc : r.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by omega⟩
    simpa [r] using l.concat nx e₂
  exact no r.length (by omega) ((cycleGraph_isContained_iff (show 2 < r.length by omega)).mpr
    ⟨x,r,cyc,rfl⟩)

theorem rimUnique1 {h : ℕ} {H : Gr h} {x : Fin h} {S : Set (Fin h)}
    (s : twoInside H S) (a : (H.induce (rimSet1 S x)).IsAcyclic)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H)
    {b c d : rimSet1 S x} (j : H.Adj b.val c.val) (k : H.Adj b.val d.val) : c=d := by
  let J := H.induce (rimSet1 S x)
  have m : J.Adj c b := j.symm
  have n : J.Adj b d := k
  by_contra e
  have p : (Walk.cons m n.toWalk).IsPath := by
    apply Walk.IsPath.cons (Walk.IsPath.of_adj n)
    simp [Adj.toWalk,m.ne,e]
  have z := shortCore1 s a no _ p
  simp [Adj.toWalk] at z

theorem partnerCore1 {h : ℕ} {H : Gr h} {x : Fin h} {S : Set (Fin h)}
    (s : twoInside H S) (a : (H.induce (rimSet1 S x)).IsAcyclic)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H)
    (b : rimSet1 S x) :
    x ∈ S ∧ H.Adj x b.val ∧ ∃! c : rimSet1 S x, H.Adj b.val c.val := by
  obtain ⟨u,hu,v,hv,e,j,k⟩ := s _ b.property.1
  by_cases d : u=x
  · subst u
    exact ⟨hu,j.symm,⟨⟨v,hv,e.symm⟩,k,fun c g => rimUnique1 s a no g k⟩⟩
  by_cases f : v=x
  · subst v
    exact ⟨hv,k.symm,⟨⟨u,hu,d⟩,j,fun c g => rimUnique1 s a no g j⟩⟩
  have w := rimUnique1 s a no (b:=b) (c:=⟨u,hu,d⟩) (d:=⟨v,hv,f⟩) j k
  exact (e (congrArg Subtype.val w)).elim

-- Label each pair by its smaller vertex, using Bool for the two endpoints.
theorem pairLabels1 {V : Type} [LinearOrder V] [Finite V] [Nonempty V]
    (m : V → V) (inv : ∀ v, m (m v) = v) (ne : ∀ v, v ≠ m v) :
    ∃ k : ℕ, 0 < k ∧ ∃ e : Fin k × Bool ≃ V,
      ∀ i b, m (e (i,b)) = e (i,!b) := by
  let I := {v : V // v < m v}
  let _ := Fintype.ofFinite I
  have pos : Nonempty I := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rcases lt_or_gt_of_ne (ne v) with l|l
    · exact ⟨⟨v,l⟩⟩
    exact ⟨⟨m v,by rw [inv];exact l⟩⟩
  let k := Fintype.card I
  let a : Fin k ≃ I := (Fintype.equivFin I).symm
  let f := fun p : Fin k × Bool => if p.2 then m (a p.1).val else (a p.1).val
  have flip (i b) : m (f (i,b)) = f (i,!b) := by cases b <;> simp [f,inv]
  have lo (i b) : min (f (i,b)) (m (f (i,b))) = (a i).val := by
    have w := (a i).property.le
    cases b
    · exact min_eq_left w
    simp only [f,ite_true,inv]
    exact min_eq_right w
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,d⟩ eq
    have t : (a i).val = (a j).val := by rw [←lo i b,←lo j d,eq]
    have := a.injective (Subtype.ext t)
    subst j
    by_cases z : b=d
    · rw [z]
    have y : d = !b := by cases b <;> cases d <;> simp_all only [ne_eq,Bool.not_false,Bool.not_true]
    rw [y,←flip] at eq
    exact (ne _ eq).elim
  have sur : Function.Surjective f := by
    intro v
    rcases lt_or_gt_of_ne (ne v) with l|l
    · obtain ⟨i,p⟩ := a.surjective ⟨v,l⟩
      exact ⟨(i,false),by simp [f,p]⟩
    obtain ⟨i,p⟩ := a.surjective ⟨m v,by rw [inv];exact l⟩
    exact ⟨(i,true),by simp [f,p,inv]⟩
  exact ⟨k,Fintype.card_pos,Equiv.ofBijective f ⟨inj,sur⟩,flip⟩

theorem friendAdj1 {k : ℕ} (i j : Fin k) (b d : Bool) :
    (friends k).Adj (some (i,b)) (some (j,d)) ↔ i=j ∧ (!b)=d := by
  cases b <;> cases d <;> simp [friends,SimpleGraph.fromRel_adj] <;> grind

theorem coreIso1 {h : ℕ} {H : Gr h} {x : Fin h} {S : Set (Fin h)}
    (s : twoInside H S) (a : (H.induce (rimSet1 S x)).IsAcyclic)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H) (sn : S.Nonempty) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (SimpleGraph.Iso (H.induce S) (friends k)) := by
  have n : Nonempty (rimSet1 S x) := by
    obtain ⟨u,p⟩ := sn
    obtain ⟨v,j,w,g,e,_⟩ := s _ p
    by_cases b : v=x
    · exact ⟨⟨w,g,fun l => e (b.trans l.symm)⟩⟩
    exact ⟨⟨v,j,b⟩⟩
  have data := partnerCore1 s a no
  have hx := (data (Classical.choice n)).1
  have only (v : rimSet1 S x) := (data v).2.2
  choose m hm using fun v => (only v).exists
  have uniq (v w : rimSet1 S x) : H.Adj v.val w.val ↔ m v = w :=
    ⟨fun p => (only v).unique (hm v) p,fun p => p ▸ hm v⟩
  have inv (v) : m (m v) = v := (uniq _ _).mp (hm v).symm
  have ne (v) : v ≠ m v := fun t => (hm v).ne (congrArg Subtype.val t)
  obtain ⟨k,p,e,r⟩ := pairLabels1 m inv ne
  let f : Option (Fin k × Bool) → S := fun u =>
    u.elim ⟨x,hx⟩ (fun v => ⟨(e v).val,(e v).property.1⟩)
  have inj : Function.Injective f := by
    rintro (_|v) (_|w) t
    · rfl
    · exact ((e w).property.2 (congrArg Subtype.val t.symm)).elim
    · exact ((e v).property.2 (congrArg Subtype.val t)).elim
    exact congrArg some (e.injective (Subtype.ext (congrArg (fun z : S => z.val) t)))
  have sur : Function.Surjective f := by
    intro v
    by_cases z : v.val=x
    · exact ⟨none,Subtype.ext z.symm⟩
    obtain ⟨i,c⟩ := e.surjective ⟨v.val,v.property,z⟩
    exact ⟨some i,Subtype.ext (congrArg (fun z : rimSet1 S x => z.val) c)⟩
  have adj (u v) : (H.induce S).Adj (f u) (f v) ↔ (friends k).Adj u v := by
    rcases u with _|⟨i,b⟩ <;> rcases v with _|⟨j,d⟩
    · simp
    · exact iff_of_true (data (e (j,d))).2.1 (by simp [friends])
    · exact iff_of_true (data (e (i,b))).2.1.symm (by simp [friends])
    change H.Adj (e (i,b)).val (e (j,d)).val ↔ _
    rw [uniq,r,e.apply_eq_iff_eq,Prod.mk.injEq,friendAdj1]
  let g : SimpleGraph.Iso (friends k) (H.induce S) :=
    ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun {u v} => adj u v⟩
  exact ⟨k,p,⟨g.symm⟩⟩

theorem core1 {h : ℕ} (H : Gr h) (x : Fin h)
    (tri : ∀ u v w, H.Adj u v → H.Adj v w → H.Adj w u → u=x ∨ v=x ∨ w=x)
    (no : ∀ i : ℕ, 4 ≤ i → (cycleGraph i).Free H) : extended H := by
  let S := {u | ∃ U, twoInside H U ∧ u ∈ U}
  have sub (U) (t : twoInside H U) : U ⊆ S := fun _ p => ⟨U,t,p⟩
  have s : twoInside H S := by
    rintro u ⟨U,t,w⟩
    obtain ⟨v,j,b,c,f⟩ := t _ w
    exact ⟨v,sub U t j,b,sub U t c,f⟩
  refine ⟨S,s,sub,?_⟩
  rcases S.eq_empty_or_nonempty with z|g
  · exact Or.inl z
  exact Or.inr (coreIso1 s (forestCore1 H x S tri no) no g)





open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {n t h k : ℕ} {G : Gr n} {i j : Fin n}


theorem edge7 (U : G.Subgraph) (e : Complete t ≃g U.coe) (u v : Fin n) :
    U.Adj u v ↔ u ∈ U.verts ∧ v ∈ U.verts ∧ u≠v := by
  refine ⟨fun a => ⟨a.fst_mem,a.symm.fst_mem,a.ne⟩,?_⟩
  rintro ⟨hu,hv,ne⟩
  let x : U.verts := ⟨u,hu⟩
  let y : U.verts := ⟨v,hv⟩
  have hxy : x ≠ y := fun h => ne (congrArg Subtype.val h)
  have h : (Complete t).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hxy
  exact e.symm.map_adj_iff.mp h

theorem verts7 (U : G.Subgraph) (e : Complete t ≃g U.coe) :
    G.IsNClique t U.verts.toFinset := by
  constructor
  · rw [Set.coe_toFinset]
    exact fun u hu v hv ne => U.adj_sub ((edge7 U e u v).mpr ⟨hu,hv,ne⟩)
  rw [Set.toFinset_card,←Fintype.card_congr e.toEquiv,Fintype.card_fin]

theorem copy7 {S : Finset (Fin n)} (cl : G.IsNClique t S) :
    ∃ U : G.Subgraph, Nonempty (Complete t ≃g U.coe) ∧ U.verts.toFinset = S := by
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cl.2)).symm
  let f : (Complete t).Copy G := {
    toHom := ⟨fun i => (e i).val,fun {i j} ne =>
      cl.1 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))⟩
    injective' := fun _ _ h => e.injective (Subtype.ext h) }
  refine ⟨f.toSubgraph,⟨f.isoToSubgraph⟩,?_⟩
  ext u
  rw [Set.mem_toFinset,Copy.toSubgraph,Subgraph.map_verts]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro hu
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩


theorem inject7 (U V : G.Subgraph) (e : Complete t ≃g U.coe) (g : Complete t ≃g V.coe)
    (eq : U.verts.toFinset = V.verts.toFinset) : U=V := by
  have same := Set.toFinset_inj.mp eq
  apply Subgraph.ext same
  funext u v
  exact propext (by rw [edge7 U e,edge7 V g,same])

theorem countAux7 (G : Gr n) (t : ℕ) (D : Finset G.Subgraph)
    (ok : ∀ U, U ∈ D ↔ Nonempty (Complete t ≃g U.coe)) :
    D.card = (G.cliqueFinset t).card := by
  refine card_bij (fun U _ => U.verts.toFinset) ?_ ?_ ?_
  · intro U h
    obtain ⟨e⟩ := (ok U).mp h
    exact mem_cliqueFinset_iff.mpr (verts7 U e)
  · intro U h V q eq
    obtain ⟨e⟩ := (ok U).mp h
    obtain ⟨g⟩ := (ok V).mp q
    exact inject7 U V e g eq
  intro S h
  obtain ⟨U,e,eq⟩ := copy7 (mem_cliqueFinset_iff.mp h)
  exact ⟨U,(ok U).mpr e,eq⟩

theorem cliqueCount7 (G : Gr n) (t : ℕ) :
    G.copyCount (Complete t) = (G.cliqueFinset t).card := by
  unfold copyCount
  apply countAux7
  intro U
  simp only [mem_filter,mem_univ,true_and]



theorem upperEx6 (T : Gr t) (H : Gr h) (_ht : admissible T) (hh : admissible H)
    (C : ℝ) (bound : ∀ G : Gr n, H.Free G → (G.copyCount T : ℝ) ≤ C) :
    extremal T H n ≤ C := by
  let S := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m}
  have no : H.Free (⊥ : Gr n) := by
    rintro ⟨f⟩
    let i : Fin h := ⟨0,hh.1⟩
    obtain ⟨j,a⟩ := hh.2 i
    exact f.toHom.map_adj a
  have ne : S.Nonempty := ⟨_,⊥,no,rfl⟩
  have nn : 0 ≤ C := (Nat.cast_nonneg _).trans (bound _ no)
  have top : sSup S ≤ ⌊C⌋₊ := by
    apply csSup_le ne
    rintro m ⟨G,hG,rfl⟩
    exact Nat.le_floor (bound _ hG)
  exact (Nat.cast_le.mpr top).trans (Nat.floor_le nn)



variable {q : ℕ} {P : Gr q} {V : Finset (Fin n)} {A : Finset (Fin q)} {x : Fin n}


noncomputable def near1 (G : Gr n) (V : Finset (Fin n)) (x : Fin n) :=
  V.filter fun y => G.Adj x y

theorem nearMem1 {y : Fin n} : y ∈ near1 G V x ↔ y ∈ V ∧ G.Adj x y := mem_filter

def linkCover1 (G : Gr n) (V : Finset (Fin n)) (x : Fin n) (q : ℕ) : Prop :=
  ∃ D : Finset (Fin n), D.card ≤ 2*q ∧
    ∀ u ∈ near1 G V x, ∀ v ∈ near1 G V x, G.Adj u v → u ∈ D ∨ v ∈ D

theorem pairs1 (no : ¬linkCover1 G V x q) (le : k ≤ q) (T : Finset (Fin k)) :
    ∃ f : Fin k → Bool → Fin n,
      (∀ i ∈ T, ∀ b, f i b ∈ near1 G V x) ∧
      (∀ i ∈ T, ∀ b d, b ≠ d → G.Adj (f i b) (f i d)) ∧
      (∀ i ∈ T, ∀ j ∈ T, ∀ b d, f i b = f j d → i = j ∧ b = d) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => x,by simp⟩
  | @insert i T fresh ih =>
    obtain ⟨f,mem,edge,inj⟩ := ih
    let B := (T ×ˢ (univ : Finset Bool)).image fun p => f p.1 p.2
    have sz : B.card ≤ 2*q := by
      apply card_image_le.trans
      rw [card_product,card_univ,Fintype.card_bool,mul_comm]
      exact Nat.mul_le_mul_left _ ((card_le_univ T).trans (by simpa using le))
    have pick : ∃ u ∈ near1 G V x, ∃ v ∈ near1 G V x, G.Adj u v ∧ u ∉ B ∧ v ∉ B := by
      by_contra! h
      apply no
      exact ⟨B,sz,fun u mu v mv e => or_iff_not_imp_left.mpr (h u mu v mv e)⟩
    obtain ⟨u,mu,v,mv,uv,ou,ov⟩ := pick
    let p (b : Bool) := if b then u else v
    have ep (b d : Bool) (ne : b≠d) : G.Adj (p b) (p d) := by
      cases b <;> cases d <;> first | exact (ne rfl).elim | exact uv | exact uv.symm
    have diff (b j d) (mj : j ∈ T) : p b ≠ f j d := by
      intro e
      have bad : p b ∈ B := mem_image.mpr ⟨(j,d),mem_product.mpr ⟨mj,mem_univ _⟩,e.symm⟩
      cases b
      · exact ov bad
      exact ou bad
    let g (j) := if j=i then p else f j
    refine ⟨g,?_,?_,?_⟩
    · intro j m b
      by_cases e : j=i
      · rw [show g j=p by simp [g,e]]
        cases b
        · exact mv
        exact mu
      simpa [g,e] using mem j ((mem_insert.mp m).resolve_left e) b
    · intro j m b d ne
      by_cases e : j=i
      · simpa [g,e] using ep b d ne
      simpa [g,e] using edge j ((mem_insert.mp m).resolve_left e) b d ne
    intro j mj l ml b d eq
    by_cases h : j=i
    · by_cases a : l=i
      · simp only [g,h,a,ite_true] at eq
        exact ⟨h.trans a.symm,Classical.byContradiction fun ne => (ep b d ne).ne eq⟩
      simp only [g,ite_eq_left h,ite_eq_right a] at eq
      exact (diff b l d ((mem_insert.mp ml).resolve_left a) eq).elim
    by_cases a : l=i
    · simp only [g,ite_eq_right h,ite_eq_left a] at eq
      exact (diff d j b ((mem_insert.mp mj).resolve_left h) eq.symm).elim
    simp only [g,ite_eq_right h,ite_eq_right a] at eq
    exact inj j ((mem_insert.mp mj).resolve_left h) l ((mem_insert.mp ml).resolve_left a) b d eq


theorem fan1 (mx : x ∈ V) (no : ¬linkCover1 G V x q) (le : k ≤ q) :
    ∃ c : (friends k).Copy G, ∀ i, c i ∈ V := by
  obtain ⟨f,mem,edge,inj⟩ := pairs1 no le univ
  let g : Option (Fin k × Bool) → Fin n
    | none => x
    | some (i,b) => f i b
  have e (i b) : G.Adj x (f i b) := (nearMem1.mp (mem i (mem_univ _) b)).2
  have gi : Function.Injective g := by
    rintro (_|⟨i,b⟩) (_|⟨j,d⟩) h
    · rfl
    · exact ((e j d).ne h).elim
    · exact ((e i b).ne h.symm).elim
    obtain ⟨rfl,rfl⟩ := inj i (mem_univ _) j (mem_univ _) b d h
    rfl
  let R (u v : Option (Fin k × Bool)) :=
    u=none ∨ ∃ i b d, u=some (i,b) ∧ v=some (i,d)
  have go (u v) (ne : u≠v) (a : R u v) : G.Adj (g u) (g v) := by
    rcases a with rfl|⟨i,b,d,rfl,rfl⟩
    · rcases v with _|⟨j,b⟩
      · exact (ne rfl).elim
      exact e j b
    exact edge i (mem_univ _) b d (fun a => ne (by rw [a]))
  have ad (u v) (a : (friends k).Adj u v) : G.Adj (g u) (g v) := by
    obtain ⟨ne,h⟩ := (fromRel_adj _ _ _).mp a
    exact h.elim (go u v ne) (fun b => (go v u ne.symm b).symm)
  refine ⟨⟨⟨g,fun {u v} => ad u v⟩,gi⟩,?_⟩
  rintro (_|⟨i,b⟩)
  · exact mx
  exact (nearMem1.mp (mem i (mem_univ _) b)).1

def Fits1 (P : Gr q) (G : Gr n) (V : Finset (Fin n)) (A : Finset (Fin q)) : Prop :=
  ∃ f : Fin q → Fin n, (∀ i ∈ A, f i ∈ V) ∧
    (∀ i ∈ A, ∀ j ∈ A, f i=f j → i=j) ∧
    (∀ i ∈ A, ∀ j ∈ A, P.Adj i j → G.Adj (f i) (f j))

theorem coreFits1 (S : Set (Fin q)) (iso : Nonempty ((P.induce S) ≃g friends k))
    (mx : x ∈ V) (no : ¬linkCover1 G V x q) :
    Fits1 P G V S.toFinset := by
  obtain ⟨e⟩ := iso
  have le : k ≤ q := by
    have u := Fintype.card_congr e.toEquiv
    have b := Fintype.card_subtype_le (fun t => t ∈ S)
    simp at u b
    omega
  obtain ⟨c,mem⟩ := fan1 mx no le
  let f (i : Fin q) := if h : i ∈ S then c (e ⟨i,h⟩) else x
  refine ⟨f,?_,?_,?_⟩
  · intro i mi
    simp only [f,dite_eq_left (Set.mem_toFinset.mp mi)]
    exact mem _
  · intro i mi j mj eq
    simp only [f,dite_eq_left (Set.mem_toFinset.mp mi),dite_eq_left (Set.mem_toFinset.mp mj)] at eq
    exact congrArg Subtype.val (e.injective (c.injective' eq))
  intro i mi j mj a
  simp only [f,dite_eq_left (Set.mem_toFinset.mp mi),dite_eq_left (Set.mem_toFinset.mp mj)]
  exact c.toHom.map_adj (e.map_adj_iff.mpr a)


theorem addPoint1 (ne : V.Nonempty)
    (degree : ∀ x ∈ V, q ≤ (near1 G V x).card)
    {u : Fin q} (out : u ∉ A)
    (unique : ∀ i ∈ A, ∀ j ∈ A, P.Adj u i → P.Adj u j → i=j)
    (fit : Fits1 P G V A) : Fits1 P G V (insert u A) := by
  obtain ⟨f,mem,inj,ad⟩ := fit
  have base : ∃ x ∈ V, ∀ i ∈ A, P.Adj u i → f i=x := by
    by_cases existsE : ∃ i ∈ A, P.Adj u i
    · obtain ⟨i,mi,e⟩ := existsE
      exact ⟨f i,mem i mi,fun j mj a => congrArg f (unique j mj i mi a e)⟩
    obtain ⟨x,mx⟩ := ne
    exact ⟨x,mx,fun j mj a => (existsE ⟨j,mj,a⟩).elim⟩
  obtain ⟨x,mx,link⟩ := base
  have sz : (A.image f).card < (near1 G V x).card := by
    have b := card_lt_univ_of_notMem out
    rw [Fintype.card_fin] at b
    exact card_image_le.trans_lt (b.trans_le (degree x mx))
  obtain ⟨z,mz,new⟩ := exists_mem_notMem_of_card_lt_card sz
  obtain ⟨zv,az⟩ := nearMem1.mp mz
  have dif (i) (mi : i ∈ A) : f i≠z := fun e => new (mem_image.mpr ⟨i,mi,e⟩)
  let g (i) := if i=u then z else f i
  have old (i) (mi : i ∈ A) : g i=f i := ite_eq_right (fun e : i=u => out (e ▸ mi))
  have atU : g u=z := ite_eq_left rfl
  refine ⟨g,?_,?_,?_⟩
  · intro i mi
    rcases mem_insert.mp mi with rfl|m
    · rwa [atU]
    rw [old i m]; exact mem _ m
  · intro i mi j mj eq
    rcases mem_insert.mp mi with rfl|a <;> rcases mem_insert.mp mj with rfl|b
    · rfl
    · rw [atU,old j b] at eq
      exact (dif j b eq.symm).elim
    · rw [atU,old i a] at eq
      exact (dif i a eq).elim
    rw [old i a,old j b] at eq
    exact inj i a j b eq
  intro i mi j mj E
  rcases mem_insert.mp mi with rfl|a <;> rcases mem_insert.mp mj with rfl|b
  · exact (E.ne rfl).elim
  · rw [atU,old j b,link j b E]
    exact az.symm
  · rw [atU,old i a,link i a E.symm]
    exact az
  rw [old i a,old j b]
  exact ad i a j b E

theorem extendFits1 (ne : V.Nonempty)
    (degree : ∀ x ∈ V, q ≤ (near1 G V x).card)
    (S : Set (Fin q)) (core : twoInside P S)
    (largest : ∀ U, twoInside P U → U ⊆ S)
    (seed : Fits1 P G V S.toFinset) (A : Finset (Fin q))
    (sub : S.toFinset ⊆ A) : Fits1 P G V A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases done : twoInside P A
    · have eq : A = S.toFinset :=
        Finset.Subset.antisymm (fun _ m => Set.mem_toFinset.mpr (largest _ done m)) sub
      rwa [eq]
    unfold twoInside at done
    push Not at done
    obtain ⟨u,mu,low⟩ := done
    have out : u ∉ S := by
      intro h
      obtain ⟨i,mi,j,mj,ne,a,b⟩ := core u h
      exact low i (sub (Set.mem_toFinset.mpr mi)) j (sub (Set.mem_toFinset.mpr mj)) ne a b
    have sub' : S.toFinset ⊆ A.erase u := by
      intro i mi
      exact mem_erase.mpr ⟨fun e => out (e ▸ Set.mem_toFinset.mp mi),sub mi⟩
    have old := ih _ (erase_ssubset mu) sub'
    rw [←insert_erase mu]
    apply addPoint1 ne degree (notMem_erase _ _) _ old
    intro i mi j mj a b
    exact Classical.byContradiction fun h =>
      low i (mem_of_mem_erase mi) j (mem_of_mem_erase mj) h a b


theorem link1 (ext : extended P) (free : P.Free G)
    (degree : ∀ u ∈ V, q ≤ (near1 G V u).card)
    (mx : x ∈ V) : linkCover1 G V x q := by
  by_contra no
  obtain ⟨S,core,largest,shape⟩ := ext
  have seed : Fits1 P G V S.toFinset := by
    rcases shape with rfl|⟨k,_,iso⟩
    · exact ⟨fun _ => x,by simp⟩
    exact coreFits1 S iso mx no
  obtain ⟨f,_,inj,ad⟩ := extendFits1 ⟨x,mx⟩ degree S core largest seed univ (subset_univ _)
  exact free ⟨⟨⟨f,fun {i j} => ad i (mem_univ _) j (mem_univ _)⟩,
    fun {i j} => inj i (mem_univ _) j (mem_univ _)⟩⟩

noncomputable def triangles1 (G : Gr n) (V : Finset (Fin n)) :=
  (G.cliqueFinset 3).filter fun S => S ⊆ V

theorem inTriangle1 {S : Finset (Fin n)} : S ∈ triangles1 G V ↔
    G.IsNClique 3 S ∧ S ⊆ V := by simp only [triangles1,mem_filter,mem_cliqueFinset_iff]

theorem cutOff1 (G : Gr n) (V : Finset (Fin n)) (x : Fin n) :
    (triangles1 G V).card ≤
    (triangles1 G (V.erase x)).card + (near1 G V x).card^2 := by
  let W := near1 G V x
  let B := (W ×ˢ W).image fun p => ({x,p.1,p.2} : Finset (Fin n))
  have sub : triangles1 G V ⊆ triangles1 G (V.erase x) ∪ B := by
    intro S m
    obtain ⟨cl,s⟩ := inTriangle1.mp m
    by_cases hx : x ∈ S
    · have c : (S.erase x).card = 2 := by rw [card_erase_of_mem hx,cl.2]
      obtain ⟨u,v,_,e⟩ := card_eq_two.mp c
      have inW (a) (h : a ∈ S.erase x) : a ∈ W := by
        obtain ⟨ne,j⟩ := mem_erase.mp h
        exact nearMem1.mpr ⟨s j,cl.1 hx j ne.symm⟩
      have mu := inW u (by simp [e])
      have mv := inW v (by simp [e])
      apply mem_union_right
      exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mu,mv⟩,
        show ({x,u,v} : Finset (Fin n)) = S by rw [←e,insert_erase hx]⟩
    exact mem_union_left _ (inTriangle1.mpr ⟨cl,fun i hi =>
      mem_erase.mpr ⟨fun h => hx (h ▸ hi),s hi⟩⟩)
  apply (card_le_card sub).trans
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  rw [card_product,sq]


noncomputable def paths1 (D : Fin n → Finset (Fin n)) (V : Finset (Fin n)) :=
  V.biUnion fun u => (D u).biUnion fun v =>
    (D v).image fun z => ({u,v,z} : Finset (Fin n))

theorem pathMem1 {D : Fin n → Finset (Fin n)} {u v z : Fin n}
    (mu : u ∈ V) (mv : v ∈ D u) (mz : z ∈ D v) : ({u,v,z} : Finset _) ∈ paths1 D V :=
  mem_biUnion.mpr ⟨u,mu,mem_biUnion.mpr ⟨v,mv,mem_image.mpr ⟨z,mz,rfl⟩⟩⟩

theorem pathCard1 {D : Fin n → Finset (Fin n)} (size : ∀ u, (D u).card ≤ 2*q)
    (V : Finset (Fin n)) : (paths1 D V).card ≤ V.card*(2*q)^2 := by
  refine card_biUnion_le.trans ?_
  rw [←smul_eq_mul,←sum_const]
  refine sum_le_sum fun u _ => card_biUnion_le.trans ?_
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul_right _ (size u))
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fun v _ => card_image_le.trans (size v)

theorem trianglePath1 {D : Fin n → Finset (Fin n)}
    (cover : ∀ x ∈ V, ∀ u ∈ near1 G V x, ∀ v ∈ near1 G V x, G.Adj u v → u ∈ D x ∨ v ∈ D x) :
    triangles1 G V ⊆ paths1 D V := by
  intro S m
  obtain ⟨cl,sub⟩ := inTriangle1.mp m
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := card_eq_three.mp cl.2
  have ma : a ∈ S := by simp [h]
  have mb : b ∈ S := by simp [h]
  have mc : c ∈ S := by simp [h]
  have link (u v z) (mu : u ∈ S) (mv : v ∈ S) (mz : z ∈ S)
      (uv : u≠v) (uz : u≠z) (vz : v≠z) : v ∈ D u ∨ z ∈ D u :=
    cover u (sub mu) v (nearMem1.mpr ⟨sub mv,cl.1 mu mv uv⟩)
      z (nearMem1.mpr ⟨sub mz,cl.1 mu mz uz⟩) (cl.1 mv mz vz)
  have p := link a b c ma mb mc ab ac bc
  have q := link b c a mb mc ma bc ab.symm ac.symm
  have r := link c a b mc ma mb ac.symm bc.symm ab
  have order (x y z : Fin n) (mx : x ∈ S) (dy : y ∈ D x) (dz : z ∈ D y)
      (e : S={x,y,z}) : S ∈ paths1 D V := e.symm ▸ pathMem1 (sub mx) dy dz
  rcases p with p|p
  · rcases q with q|q
    · exact order a b c ma p q h
    rcases r with r|r
    · exact order c a b mc r p (by ext; simp [h]; tauto)
    exact order c b a mc r q (by ext; simp [h]; tauto)
  rcases r with r|r
  · rcases q with q|q
    · exact order b c a mb q r (by ext; simp [h]; tauto)
    exact order b a c mb q p (by ext; simp [h]; tauto)
  exact order a c b ma p r (by ext; simp [h]; tauto)


theorem triangleBound1 (ext : extended P) (free : P.Free G) (V : Finset (Fin n)) :
    (triangles1 G V).card ≤ V.card*(2*q)^2 := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases high : ∀ x ∈ V, q ≤ (near1 G V x).card
    · have any (x) : ∃ D : Finset (Fin n), D.card ≤ 2*q ∧
          (x ∈ V → ∀ u ∈ near1 G V x, ∀ v ∈ near1 G V x, G.Adj u v → u ∈ D ∨ v ∈ D) := by
        by_cases mx : x ∈ V
        · obtain ⟨D,sz,good⟩ := link1 ext free high mx
          exact ⟨D,sz,fun _ => good⟩
        exact ⟨∅,by simp,fun h => (mx h).elim⟩
      choose D sz good using any
      exact (card_le_card (trianglePath1 good)).trans (pathCard1 sz _)
    push Not at high
    obtain ⟨x,hx,low⟩ := high
    have b := ih (V.erase x) (erase_ssubset hx)
    apply (cutOff1 G V x).trans
    have step : V.card = (V.erase x).card + 1 := (card_erase_add_one hx).symm
    rw [step,add_mul,one_mul]
    exact Nat.add_le_add b (Nat.pow_le_pow_left (by omega) 2)

theorem lin1 {h : ℕ} {H : Gr h} (hh : admissible H)
    (ext : ∃ (q : ℕ) (P : Gr q), extended P ∧ H.IsContained P) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, extremal (Complete 3) H n ≤ c * n := by
  obtain ⟨q,P,e,inc⟩ := ext
  have pos : 0 < q := by
    obtain ⟨f⟩ := inc
    exact Nat.zero_lt_of_lt (f ⟨0,hh.1⟩).isLt
  refine ⟨(2*(q:ℝ))^2,by positivity,?_⟩
  intro n
  have adm : admissible (Complete 3) := by
    refine ⟨by decide,?_⟩
    intro i
    by_cases eq : i=0
    · exact ⟨1,by rw [eq]; decide⟩
    exact ⟨0,eq⟩
  apply upperEx6 _ _ adm hh
  intro G free
  have no : P.Free G := fun w => free (inc.trans w)
  have ub := triangleBound1 e no univ
  have all : triangles1 G univ = G.cliqueFinset 3 := by
    ext S
    simp [inTriangle1]
  rw [all,card_univ,Fintype.card_fin,mul_comm] at ub
  rw [cliqueCount7]
  exact_mod_cast ub


-- [REPAIR] IMPLICIT_GUARD L63-66,L85-87,L139-148: H has no isolated vertices and is nonempty, so H-free hosts exist for the maximum.
-- [REPAIR] PROOF_COMPLETION L353-383,L441-485: bound triangles via short directed paths from covers of the neighbourhoods and peel low degree vertices. For the converse use the absence of long cycles and the common apex of all triangles to identify the core.
theorem prove_claim_1 : Audit.A7734.claim_1 := by
  intro h H hh
  constructor
  · intro p
    obtain ⟨x,tri,no⟩ := nec1 randomGraph1 H hh p
    exact ⟨h,H,core1 H x tri no,⟨⟨⟨id,fun {_ _} z => z⟩,Function.injective_id⟩⟩⟩
  exact lin1 hh

end Sub.S10425
