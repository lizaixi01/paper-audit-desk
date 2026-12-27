import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10428

open SimpleGraph Finset Audit.A7734
open scoped Classical

abbrev Tri9 (n : ℕ) := Finset (Fin n)

def succ9 {i : ℕ} (x : Fin i) : Fin i := ⟨(x.val+1)%i,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def groups15 (m : ℕ) {i n : ℕ} (f : Fin i → Fin n) (z : Fin i → Fin (m-2) → Fin n)
    (j : Fin i) : Tri9 n := insert (f j) (insert (f (succ9 j)) (univ.image (z j)))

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

theorem count15 (sz : ∀ t ∈ S, t.card = m) : S.card ≤ (projection9 S).copyCount (Complete m) := by
  let order (t : S) := (equivFinOfCardEq (sz t.val t.property)).symm
  let vertex (t : S) (x : Fin m) := (order t x).val
  have inj (t) : Function.Injective (vertex t) := Subtype.val_injective.comp (order t).injective
  let copy (t : S) : (Complete m).Copy (projection9 S) :=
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

theorem fill15 (t : Tri9 n) (sz : t.card = m) (x y : Fin n) (ne : x ≠ y)
    (hx : x ∈ t) (hy : y ∈ t) :
    ∃ z : Fin (m-2) → Fin n, insert x (insert y (univ.image z)) = t := by
  have hy' : y ∈ t.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  let R := (t.erase x).erase y
  have cr : R.card = m-2 := by
    unfold R
    rw [card_erase_of_mem hy',card_erase_of_mem hx,sz]
    omega
  let e := (equivFinOfCardEq cr).symm
  let z := fun j ↦ (e j).val
  have im : univ.image z = R := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact (e j).property
    intro hu
    obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  exact ⟨z,by rw [im,show R = (t.erase x).erase y from rfl,insert_erase hy',insert_erase hx]⟩

def noColors15 (S : Finset (Tri9 n)) (m k : ℕ) :=
  ∀ i, 2 ≤ i → i ≤ k → ∀ (f : Fin i → Fin n) (z : Fin i → Fin (m-2) → Fin n),
    Function.Injective f → Function.Injective (groups15 m f z) → ¬ (∀ j, groups15 m f z j ∈ S)

def traced9 (S : Finset (Tri9 n)) (f : Fin i → Fin n) (c : Fin i → Tri9 n) :=
  ∀ j, c j ∈ S ∧ f j ∈ c j ∧ f (succ9 j) ∈ c j

theorem repeat15 (sz : ∀ t ∈ S, t.card = m) (no : noColors15 S m k)
    (hi : 2 ≤ i) (ik : i ≤ k) (f : Fin i → Fin n) (c : Fin i → Tri9 n)
    (inj : Function.Injective f) (tr : traced9 S f c) :
    ∃ a b : Fin i, a < b ∧ c a = c b := by
  have make (j) : ∃ z : Fin (m-2) → Fin n,
      insert (f j) (insert (f (succ9 j)) (univ.image z)) = c j :=
    fill15 _ (sz _ (tr j).1) _ _ (inj.ne (adjSucc9 hi j).ne) (tr j).2.1 (tr j).2.2
  choose z hz using make
  have eq : groups15 m f z = c := funext hz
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

theorem monochrome15 (sz : ∀ t ∈ S, t.card = m) (no : noColors15 S m k)
    (ik : i ≤ k) (f : Fin i → Fin n) (c : Fin i → Tri9 n)
    (inj : Function.Injective f) (tr : traced9 S f c) : ∀ x y, c x = c y := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
  by_cases hi : 2 ≤ i
  · obtain ⟨a,b,ab,eq⟩ := repeat15 sz no hi ik f c inj tr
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

theorem rectangle15 (sz : ∀ t ∈ S, t.card = m) (no : noColors15 S m 4)
    {u v x y : Fin n} (uv : u ≠ v) (xy : x ≠ y)
    (ux : (projection9 S).Adj u x) (vx : (projection9 S).Adj v x)
    (uy : (projection9 S).Adj u y) (vy : (projection9 S).Adj v y)
    {A : Tri9 n} (a : A ∈ S) (au : u ∈ A) (ax : x ∈ A) : v ∈ A ∧ y ∈ A := by
  obtain ⟨B,b,bv,bx⟩ := vx.2
  obtain ⟨C,c,cv,cy⟩ := vy.2
  obtain ⟨D,d,du,dy⟩ := uy.2
  let f : Fin 4 → Fin n := ![u,x,v,y]
  let colors : Fin 4 → Tri9 n := ![A,B,C,D]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,uv,uv.symm,xy,xy.symm,ux.ne,ux.ne',vx.ne,vx.ne',uy.ne,uy.ne',vy.ne,vy.ne']
  have tr : traced9 S f colors := by
    intro j
    fin_cases j
    · exact ⟨a,au,ax⟩
    · exact ⟨b,bx,bv⟩
    · exact ⟨c,cv,cy⟩
    · exact ⟨d,dy,du⟩
  have eq : C = A := monochrome15 sz no le_rfl f colors inj tr 2 0
  exact eq ▸ (show v ∈ C ∧ y ∈ C from ⟨cv,cy⟩)

theorem cycles15 {n m t : ℕ} (hm : 1 < m-2) (ht : m-2 < t)
    (S : Finset (Tri9 n)) (sz : ∀ t ∈ S, t.card = m)
    (no : ∀ i, 2 ≤ i → i ≤ 4 → ∀ (f : Fin i → Fin n) (z : Fin i → Fin (m-2) → Fin n),
      Function.Injective f → Function.Injective (groups15 m f z) →
      ¬ (∀ j, groups15 m f z j ∈ S)) :
    ∃ G : Gr n, S.card ≤ G.copyCount (Complete m) ∧ (Bip 2 t).Free G := by
  refine ⟨projection9 S,count15 sz,?_⟩
  intro bad
  obtain ⟨L,R,cl,cr,adj⟩ := completeBipartiteGraph_isContained_iff.mp bad
  rw [Fintype.card_fin] at cl cr
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp cl
  have left (w) (hw : w ∈ R) : (projection9 S).Adj u w := adj (by simp) hw
  have right (w) (hw : w ∈ R) : (projection9 S).Adj v w := adj (by simp) hw
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨A,a,au,ax⟩ := (left x hx).2
  have extend (w) (hw : w ∈ R) (ne : x ≠ w) : v ∈ A ∧ w ∈ A :=
    rectangle15 sz no uv ne (left x hx) (right x hx) (left w hw) (right w hw) a au ax
  have sub : insert u (insert v R) ⊆ A := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact au
    rcases mem_insert.mp hw with rfl|hw
    · exact (extend y hy xy).1
    by_cases ne : x = w
    · exact ne ▸ ax
    exact (extend w hw ne).2
  have un : u ∉ R := fun z ↦ (left u z).ne rfl
  have vn : v ∉ R := fun z ↦ (right v z).ne rfl
  have tooMany := card_le_card sub
  rw [card_insert_of_notMem (by simp [uv,un] : u ∉ insert v R),
    card_insert_of_notMem vn,cr,sz A a] at tooMany
  omega


open Finset Filter

theorem chooseLower15 {n m : ℕ} (mn : m ≤ n) :
    ((n:ℝ)/m)^m ≤ (n.choose m:ℝ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p : (0:ℝ) < m+1 := by positivity
      have b : (((n:ℝ)+1)/(m+1))^m ≤ (n.choose m:ℝ) := by
        by_cases mz : m = 0
        · simp [mz]
        have mp : (0:ℝ) < m := by positivity
        have z : (m:ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ mn
        apply le_trans _ (ih (Nat.le_of_succ_le_succ mn))
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_div_iff₀ p mp]
        linarith
      have e : ((n:ℝ)+1) * (n.choose m:ℝ) = ((n+1).choose (m+1):ℝ) * (m+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n m
      rw [Nat.cast_succ,Nat.cast_succ,pow_succ',div_mul_eq_mul_div,div_le_iff₀ p,← e]
      exact mul_le_mul_of_nonneg_left b (by positivity)

theorem loss15 {a b p y : ℝ} (hy : 1 ≤ y) (eq : a*b*p = y) :
    ∑ i ∈ Icc 2 4, a^(i:ℕ)*b^i*p^i ≤ 3*y^4 := by
  have u (i : ℕ) (hi : i ∈ Icc 2 4) : a^i*b^i*p^i ≤ y^4 := by
    rw [← mul_pow,← mul_pow,eq]
    exact pow_le_pow_right₀ hy (mem_Icc.mp hi).2
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  norm_num

theorem numeric15 (m : ℕ) (hm : 1 < m-2) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1/4:ℝ) * (m:ℝ) ^ (-4*(m:ℝ)/3) * (n:ℝ) ^ (4/3:ℝ) ≤
      (n.choose m : ℝ)*p - ∑ i ∈ Finset.Icc 2 4, (n:ℝ)^i * ((n:ℝ)^(m-2))^i * p^i := by
  let c := (1/2:ℝ) * (m:ℝ)^(-(m:ℝ)/3)
  have mo : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mp : (0:ℝ) < m := by linarith
  have cp : 0 < c := by unfold c; positivity
  have co : c ≤ 1 := by
    have b := Real.rpow_le_one_of_one_le_of_nonpos mo (by linarith : -(m:ℝ)/3 ≤ 0)
    unfold c
    linarith
  have c3 : c^3 = 1/(8*(m:ℝ)^m) := by
    unfold c
    rw [mul_pow,← Real.rpow_mul_natCast mp.le,
      show -(m:ℝ)/3*(3:ℕ) = -(m:ℝ) by push_cast;ring,
      Real.rpow_neg mp.le,Real.rpow_natCast]
    field_simp
    norm_num
  have c4 : c^4 = 1/16 * (m:ℝ)^(-4*(m:ℝ)/3) := by
    unfold c
    rw [mul_pow,← Real.rpow_mul_natCast mp.le,
      show -(m:ℝ)/3*(4:ℕ) = -4*(m:ℝ)/3 by push_cast;ring]
    ring
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop m, ev.eventually (eventually_ge_atTop (1/c))] with n mn u
  have no : (1:ℝ) ≤ n := mo.trans (Nat.cast_le.mpr mn)
  have np : (0:ℝ) < n := by linarith
  let x := (n:ℝ)^(1/3:ℝ)
  have xp : 0 < x := by unfold x; positivity
  have y : 1 ≤ c*x := (div_le_iff₀' cp).mp u
  have x3 : x^3 = n := by
    unfold x
    rw [← Real.rpow_mul_natCast np.le,show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
  have x4 : x^4 = (n:ℝ)^(4/3:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast np.le,show (1/3:ℝ)*(4:ℕ) = 4/3 by norm_num]
  let p := c*x^4/(n:ℝ)^m
  have pp : 0 ≤ p := by unfold p; positivity
  have po : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity),one_mul,x4,← Real.rpow_natCast]
    apply (mul_le_of_le_one_left (by positivity) co).trans
    exact Real.rpow_le_rpow_of_exponent_le no
      (by linarith [show (4:ℝ) ≤ m by exact_mod_cast (show 4 ≤ m by omega)])
  refine ⟨p,pp,po,?_⟩
  have eq : (n:ℝ)*((n:ℝ)^(m-2))*p = c*x := by
    have e : (n:ℝ)^m = (n:ℝ)^(m-2)*n^2 := by
      rw [←pow_add, Nat.sub_add_cancel (by omega)]
    unfold p
    rw [e,pow_succ x 3,x3]
    field_simp
  have hi := loss15 y eq
  have lo := mul_le_mul_of_nonneg_right (chooseLower15 mn) pp
  have main : ((n:ℝ)/m)^m * p = 8*(c*x)^4 := by
    unfold p
    rw [div_pow,mul_pow,pow_succ c 3,c3]
    field_simp
  rw [main] at lo
  have target : (1/4:ℝ) * (m:ℝ) ^ (-4*(m:ℝ)/3) * (n:ℝ) ^ (4/3:ℝ) = 4*(c*x)^4 := by
    rw [mul_pow,c4,x4]
    ring
  rw [target]
  linarith only [lo,hi,show 0 ≤ (c*x)^4 by positivity]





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



variable (m : ℕ)

abbrev Code9 (n i : ℕ) := (Fin i → Fin n) × (Fin i → Fin (m-2) → Fin n)
def cells9 (a : Code9 m n i) := univ.image (groups15 m a.1 a.2)
def space9 (n : ℕ) := powersetCard m (univ : Finset (Fin n))
noncomputable def valid9 (n i : ℕ) :=
  univ.filter (fun a : Code9 m n i => (cells9 m a).card = i ∧ cells9 m a ⊆ space9 m n)
noncomputable def act9 (i : ℕ) (S : Finset (Tri9 n)) :=
  (valid9 m n i).filter (fun a => cells9 m a ⊆ S)

def dropOne9 {i : ℕ} (a : Code9 m n i) : Tri9 n :=
  if w : 0 < i then groups15 m a.1 a.2 ⟨0,w⟩ else ∅

noncomputable def cuts9 (k : ℕ) (S : Finset (Tri9 n)) :=
  (Icc 2 k).biUnion fun i => (act9 m i S).image (dropOne9 m)

noncomputable def score9 (k : ℕ) (S : Finset (Tri9 n)) : ℝ :=
  (S.card:ℝ) - ∑ i ∈ Icc 2 k, ((act9 m i S).card:ℝ)

theorem cutBound9 (k : ℕ) (S : Finset (Tri9 n)) :
    score9 m k S ≤ ((S \ cuts9 m k S).card:ℝ) := by
  have b : (cuts9 m k S).card ≤ ∑ i ∈ Icc 2 k, (act9 m i S).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have c : S.card ≤ (S \ cuts9 m k S).card + ∑ i ∈ Icc 2 k, (act9 m i S).card := by
    have x := card_le_card (show S ⊆ (S \ cuts9 m k S) ∪ cuts9 m k S by
      intro a ha
      by_cases q : a ∈ cuts9 m k S
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,q⟩))
    exact (x.trans (card_union_le _ _)).trans (Nat.add_le_add_left b _)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast c

theorem noneLeft9 (k : ℕ) (S : Finset (Tri9 n)) (sub : S ⊆ space9 m n)
    (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ k) (f : Fin i → Fin n) (z : Fin i → Fin (m-2) → Fin n)
    (_ : Function.Injective f) (inj : Function.Injective (groups15 m f z)) :
    ¬ (∀ j, groups15 m f z j ∈ S \ cuts9 m k S) := by
  intro con
  let a : Code9 m n i := (f,z)
  have act : a ∈ act9 m i S := by
    have e : cells9 m a ⊆ S := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact (mem_sdiff.mp (con j)).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,e.trans sub⟩,e⟩
    exact (card_image_of_injective _ inj).trans (by rw [card_univ,Fintype.card_fin])
  have del : dropOne9 m a ∈ cuts9 m k S :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨lo,hi⟩,mem_image_of_mem _ act⟩
  have ip : 0 < i := by omega
  rw [dropOne9,dite_eq_left ip] at del
  exact (mem_sdiff.mp (con ⟨0,ip⟩)).2 del


theorem loss9 (n : ℕ) (p : ℝ) (pp : 0 ≤ p) (i : ℕ) :
    (∑ S ∈ (space9 m n).powerset, mass9 p (space9 m n) S * ((act9 m i S).card:ℝ)) ≤
      (n:ℝ)^i * ((n:ℝ)^(m-2))^i * p^i := by
  have e := expect9 p (space9 m n) (valid9 m n i) (cells9 m) (fun a h => (mem_filter.mp h).2.2)
    i (fun a h => (mem_filter.mp h).2.1)
  refine e.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have b : (valid9 m n i).card ≤ n^i * (n^(m-2))^i := by
    simpa only [Code9,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
      card_le_univ (valid9 m n i)
  exact_mod_cast b

theorem sample9 (n k : ℕ) (p : ℝ) (pp : 0 ≤ p) (pl : p ≤ 1) :
    ∃ S : Finset (Tri9 n), S ⊆ space9 m n ∧
      (n.choose m : ℝ)*p - (∑ i ∈ Icc 2 k, (n:ℝ)^i * ((n:ℝ)^(m-2))^i * p^i) ≤ score9 m k S := by
  let U := space9 m n
  have sz : U.card = n.choose m := by simp [U,space9]
  obtain ⟨S,hs,mx⟩ := exists_max_image U.powerset (score9 m k)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨S,mem_powerset.mp hs,?_⟩
  have up : (∑ A ∈ U.powerset, mass9 p U A * score9 m k A) ≤ score9 m k S := by
    calc
      _ ≤ ∑ A ∈ U.powerset, mass9 p U A * score9 m k S := by
        refine sum_le_sum fun A h => mul_le_mul_of_nonneg_left (mx A h) ?_
        exact mul_nonneg (pow_nonneg pp _) (pow_nonneg (sub_nonneg.mpr pl) _)
      _ = _ := by rw [← sum_mul,full9,one_mul]
  apply le_trans _ up
  simp only [score9,mul_sub,mul_sum,sum_sub_distrib]
  rw [meanSize9,sz,sum_comm]
  exact sub_le_sub_left (sum_le_sum fun i _ => loss9 m n p pp i) _


-- [REPAIR] DOMAIN_CLARIFICATION L345-348,L945-960: the lower bound is for sufficiently large n, as the construction needs at least m vertices and the displayed positive expression cannot hold for positive orders smaller than m.
-- [REPAIR] PROOF_COMPLETION L957-975: construct the uniform hypergraph directly by independent sampling followed by deletion using ordered short cycle codes, preserving the stated constant, and then project hyperedges to cliques.
theorem prove_claim_15 : Audit.A7734.claim_15 := by
  intro m t hm ht
  filter_upwards [numeric15 m hm] with n u
  obtain ⟨p,pp,pl,b⟩ := u
  obtain ⟨S,sub,win⟩ := sample9 m n 4 p pp pl
  have sz : ∀ t ∈ S \ cuts9 m 4 S, t.card = m :=
    fun t ht => (mem_powersetCard.mp (sub (mem_sdiff.mp ht).1)).2
  obtain ⟨G,g,free⟩ := cycles15 hm ht _ sz (noneLeft9 m 4 S sub)
  let A := {a : ℕ | ∃ X : Gr n, (Bip 2 t).Free X ∧ X.copyCount (Complete m) = a}
  have w : BddAbove A := by
    have inc : A ⊆ Set.range (fun X : Gr n => X.copyCount (Complete m)) := by
      rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    exact ((Set.finite_range _).subset inc).bddAbove
  have r := le_csSup w (show G.copyCount (Complete m) ∈ A from ⟨G,free,rfl⟩)
  exact ((b.trans win).trans (cutBound9 m 4 S)).trans (Nat.cast_le.mpr (g.trans r))

end Sub.S10428
