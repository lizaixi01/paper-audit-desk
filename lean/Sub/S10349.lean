import Mathlib
import Audit.A8132

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10349

open Audit.A8132 Finset Filter
open scoped Classical Topology


-- The two multisets are the even and odd blocks. Every entry exceeds 2*t.
structure Block (d o : Bool) (e j t : ℕ) where
  a : Multiset ℕ
  b : Multiset ℕ
  ca : a.card = e
  cb : b.card = j
  ae : ∀ x ∈ a, 2*t < x ∧ x%2 = 0
  bo : ∀ y ∈ b, 2*t < y ∧ y%2 = 1
  sep : ∀ x ∈ a, ∀ y ∈ b, x < y
  da : d = true → a.Nodup
  db : o = true → b.Nodup

variable {d o : Bool} {e j t : ℕ}

theorem Block.ext {x y : Block d o e j t} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

def mass (z : Block d o e j t) := z.a.sum + z.b.sum

def delta (d : Bool) (e : ℕ) : ℕ := if d = true ∨ e = 0 then 1 else 0
def epsO (o : Bool) : ℕ := if o then 1 else 0

lemma least {a : Multiset ℕ} (h : 0 < a.card) :
    ∃ m ∈ a, ∀ x ∈ a, m ≤ x := by
  have ha : a.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
    exact ⟨x,Multiset.mem_toFinset.mpr hx⟩
  exact ⟨_, Multiset.mem_toFinset.mp (min'_mem _ ha),
    fun x hx => min'_le _ x (Multiset.mem_toFinset.mpr hx)⟩

def prependEven (x : Σ r, Block d o e j (t+r+delta d e)) : Block d o (e+1) j t where
  a := (2*(t+x.1+1)) ::ₘ x.2.a
  b := x.2.b
  ca := by simp [x.2.ca]
  cb := x.2.cb
  ae := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl|h
    · omega
    have := x.2.ae y h
    omega
  bo := by
    intro y hy
    have := x.2.bo y hy
    omega
  sep := by
    intro u hu v hv
    rcases Multiset.mem_cons.mp hu with rfl|h
    · have := x.2.bo v hv
      by_cases h : e = 0
      · simp [delta,h] at this
        omega
      obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < x.2.a.card by
        rw [x.2.ca]; omega)
      have := x.2.ae _ hi
      have := x.2.sep _ hi v hv
      omega
    exact x.2.sep _ h _ hv
  da := by
    intro hd
    refine Multiset.nodup_cons.mpr ⟨fun h => ?_, x.2.da hd⟩
    have := x.2.ae _ h
    simp [delta,hd] at this
  db := x.2.db

theorem evenBij : Function.Bijective (prependEven (d:=d) (o:=o) (e:=e) (j:=j) (t:=t)) := by
  constructor
  · rintro ⟨r,x⟩ ⟨s,y⟩ h
    have ha := congrArg Block.a h
    have hb := congrArg Block.b h
    change (2*(t+r+1)) ::ₘ x.a = (2*(t+s+1)) ::ₘ y.a at ha
    have low {i : ℕ} (z : Block d o e j (t+i+delta d e)) (m : ℕ)
        (hm : m ∈ (2*(t+i+1)) ::ₘ z.a) : 2*(t+i+1) ≤ m := by
      rcases Multiset.mem_cons.mp hm with rfl|h
      · exact le_rfl
      have := z.ae m h
      omega
    have h1 := low x (2*(t+s+1)) (ha.symm ▸ Multiset.mem_cons_self _ y.a)
    have h2 := low y (2*(t+r+1)) (ha ▸ Multiset.mem_cons_self _ x.a)
    have : r = s := by omega
    subst s
    have : x = y := Block.ext ((Multiset.cons_inj_right _).mp ha) hb
    rw [this]
  · intro z
    obtain ⟨m,hm,hmin⟩ := least (a:=z.a) (by rw [z.ca]; omega)
    have me := z.ae _ hm
    let r := m/2-t-1
    have eq : m = 2*(t+r+1) := by dsimp [r]; omega
    have cp : m ::ₘ z.a.erase m = z.a := Multiset.cons_erase hm
    have nd := fun hd => Multiset.nodup_cons.mp (cp.symm ▸ z.da hd :
        (m ::ₘ z.a.erase m).Nodup)
    let x : Block d o e j (t+r+delta d e) := {
      a := z.a.erase m
      b := z.b
      ca := by rw [Multiset.card_erase_of_mem hm, z.ca]; rfl
      cb := z.cb
      ae := by
        intro u hu
        have hh := Multiset.mem_of_mem_erase hu
        have := z.ae u hh
        have hle := hmin u hh
        by_cases he : e = 0
        · have : (z.a.erase m).card = 0 := by rw [Multiset.card_erase_of_mem hm,z.ca,he]; rfl
          simp [Multiset.card_eq_zero.mp this] at hu
        by_cases hd : d = true
        · have ne : u ≠ m := fun h => (nd hd).1 (h ▸ hu)
          simp [delta,hd]; omega
        simp [delta,hd,he]; omega
      bo := by
        intro u hu
        have := z.bo u hu
        have := z.sep _ hm u hu
        unfold delta
        split <;> omega
      sep := fun _ hu => z.sep _ (Multiset.mem_of_mem_erase hu)
      da := fun hd => (nd hd).2
      db := z.db }
    refine ⟨⟨r,x⟩, Block.ext ?_ rfl⟩
    change (2*(t+r+1)) ::ₘ z.a.erase m = _
    rw [← eq,cp]

lemma noEven (x : Block d o 0 j t) : x.a = 0 := Multiset.card_eq_zero.mp x.ca

def prependOdd (x : Σ r, Block d o 0 j (t+r+epsO o)) : Block d o 0 (j+1) t where
  a := 0
  b := (2*(t+x.1)+1) ::ₘ x.2.b
  ca := rfl
  cb := by simp [x.2.cb]
  ae := by simp
  bo := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl|h
    · omega
    have := x.2.bo y h
    omega
  sep := by simp
  da := by simp
  db := by
    intro ho
    refine Multiset.nodup_cons.mpr ⟨fun h => ?_, x.2.db ho⟩
    have := x.2.bo _ h
    simp [epsO,ho] at this

theorem oddBij : Function.Bijective (prependOdd (d:=d) (o:=o) (j:=j) (t:=t)) := by
  constructor
  · rintro ⟨r,x⟩ ⟨s,y⟩ h
    have hb := congrArg Block.b h
    change (2*(t+r)+1) ::ₘ x.b = (2*(t+s)+1) ::ₘ y.b at hb
    have low {i : ℕ} (z : Block d o 0 j (t+i+epsO o)) (m : ℕ)
        (hm : m ∈ (2*(t+i)+1) ::ₘ z.b) : 2*(t+i)+1 ≤ m := by
      rcases Multiset.mem_cons.mp hm with rfl|h
      · exact le_rfl
      have := z.bo m h
      omega
    have h1 := low x (2*(t+s)+1) (hb.symm ▸ Multiset.mem_cons_self _ y.b)
    have h2 := low y (2*(t+r)+1) (hb ▸ Multiset.mem_cons_self _ x.b)
    have : r = s := by omega
    subst s
    have : x = y := Block.ext ((noEven x).trans (noEven y).symm)
      ((Multiset.cons_inj_right _).mp hb)
    rw [this]
  · intro z
    obtain ⟨m,hm,hmin⟩ := least (a:=z.b) (by rw [z.cb]; omega)
    have me := z.bo _ hm
    let r := m/2-t
    have eq : m = 2*(t+r)+1 := by dsimp [r]; omega
    have cp : m ::ₘ z.b.erase m = z.b := Multiset.cons_erase hm
    have nd := fun ho => Multiset.nodup_cons.mp (cp.symm ▸ z.db ho :
        (m ::ₘ z.b.erase m).Nodup)
    let x : Block d o 0 j (t+r+epsO o) := {
      a := 0
      b := z.b.erase m
      ca := rfl
      cb := by rw [Multiset.card_erase_of_mem hm,z.cb]; rfl
      ae := by simp
      bo := by
        intro u hu
        have hh := Multiset.mem_of_mem_erase hu
        have := z.bo u hh
        have hle := hmin u hh
        by_cases ho : o = true
        · have ne : u ≠ m := fun h => (nd ho).1 (h ▸ hu)
          simp [epsO,ho]; omega
        simp [epsO,ho]; omega
      sep := by simp
      da := by simp
      db := fun ho => (nd ho).2 }
    refine ⟨⟨r,x⟩, Block.ext (noEven z).symm ?_⟩
    change (2*(t+r)+1) ::ₘ z.b.erase m = _
    rw [← eq,cp]

-- Use the same sums at the radius for absolute convergence before regrouping.
def Series {α : Type} (w : α → ℕ) (F : ℂ → ℂ) :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun a => q^(w a)) (F q)

lemma seriesSigma {α : Type} {β : α → Type} (w : (Σ a, β a) → ℕ)
    (G : ℂ → α → ℂ) (F : ℂ → ℂ)
    (h : ∀ a, Series (fun b => w ⟨a,b⟩) (fun q => G q a))
    (H : ∀ q : ℂ, ‖q‖ < 1 → HasSum (G q) (F q)) :
    Series w F := by
  intro q hq
  apply (H q hq).sigma_of_hasSum (fun a => h a q hq)
  apply Summable.of_norm
  have hr : ‖(‖q‖:ℂ)‖ < 1 := by simpa
  refine (summable_sigma_of_nonneg (fun x => norm_nonneg _)).mpr ⟨fun a => ?_, ?_⟩
  · apply Complex.summable_ofReal.mp
    simpa only [norm_pow, Complex.ofReal_pow] using (h a ‖q‖ hr).summable
  apply Complex.summable_ofReal.mp
  refine (H ‖q‖ hr).summable.congr fun a => ?_
  refine (h a ‖q‖ hr).tsum_eq.symm.trans ?_
  rw [Complex.ofReal_tsum]
  simp only [norm_pow,Complex.ofReal_pow]

noncomputable def denom (q : ℂ) (m : ℕ) := ∏ i ∈ Icc 1 m, (1-q^(2*i))

@[simp] lemma denom_zero (q : ℂ) : denom q 0 = 1 := by simp [denom]

lemma denom_step (q : ℂ) (m : ℕ) :
    denom q (m+1) = denom q m * (1-q^(2*(m+1))) :=
  prod_Icc_succ_top (by omega) _

lemma smallPow {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : ‖q^m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hm

lemma denom_ne {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : denom q m ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h => ?_
  have := smallPow hq (m:=2*i) (by have := mem_Icc.mp hi; omega)
  simp [← h] at this

lemma seriesStep {α : Type} {β : ℕ → Type} (w : α → ℕ)
    (f : (Σ r, β r) → α) (hf : Function.Bijective f) (m b : ℕ)
    (h : ∀ r, Series (fun y => w (f ⟨r,y⟩))
      (fun q => q^(b+2*(m+1)*r) / denom q m)) :
    Series w (fun q => q^b/denom q (m+1)) := by
  intro q hq
  apply (Equiv.ofBijective f hf).hasSum_iff.mp
  apply seriesSigma _ _ _ h _ q hq
  intro z hz
  have a := (hasSum_geometric_of_norm_lt_one
    (smallPow hz (m:=2*(m+1)) (by omega))).mul_left (z^b / denom z m)
  simp only [pow_add, pow_mul z (2*(m+1))]
  simpa only [denom_step, div_eq_mul_inv, mul_inv,
    mul_assoc,mul_left_comm,mul_comm] using a

def oddBase (o : Bool) (j : ℕ) := if o then j^2 else j

def base (d o : Bool) : ℕ → ℕ → ℕ
  | 0, j => oddBase o j
  | e+1, j => base d o e j + 2 + 2*(e+j)*delta d e

lemma blockSum (d o : Bool) (e j t : ℕ) :
    Series (mass (d:=d) (o:=o) (e:=e) (j:=j) (t:=t))
      (fun q => q^(base d o e j + 2*(e+j)*t) / denom q (e+j)) := by
  induction e generalizing t with
  | zero =>
    induction j generalizing t with
    | zero =>
      let z : Block d o 0 0 t := ⟨0,0,rfl,rfl,by simp,by simp,by simp,by simp,by simp⟩
      let _ : Unique (Block d o 0 0 t) := ⟨⟨z⟩,fun x => Block.ext (noEven x)
        (Multiset.card_eq_zero.mp x.cb)⟩
      intro q _
      have h := hasSum_unique (fun x : Block d o 0 0 t => q^mass x)
      change HasSum _ (q^mass z) at h
      simpa [z,mass,base,oddBase] using h
    | succ j ih =>
      simp only [zero_add]
      apply seriesStep _ prependOdd oddBij j
      intro r q hq
      have h := (ih (t+r+epsO o) q hq).mul_left (q^(2*(t+r)+1))
      simp only [zero_add,← mul_div_assoc,← pow_add] at h
      have eq : 2*(t+r)+1+(base d o 0 j+2*j*(t+r+epsO o)) =
          base d o 0 (j+1)+2*(j+1)*t + 2*(j+1)*r := by
        cases o <;> simp [base,oddBase,epsO] <;> ring
      rw [eq] at h
      refine h.congr_fun fun x => ?_
      simp [prependOdd,mass,noEven,pow_add]
  | succ e ih =>
    rw [show e+1+j = e+j+1 by omega]
    apply seriesStep _ prependEven evenBij (e+j)
    intro r q hq
    have h := (ih (t+r+delta d e) q hq).mul_left (q^(2*(t+r+1)))
    simp only [← mul_div_assoc,← pow_add] at h
    have eq : 2*(t+r+1)+(base d o e j+2*(e+j)*(t+r+delta d e)) =
        base d o (e+1) j + 2*(e+j+1)*t + 2*(e+j+1)*r := by
      rw [base]; ring
    rw [eq] at h
    refine h.congr_fun fun x => ?_
    simp [prependEven,mass,add_assoc,pow_add]

lemma baseFalse (o : Bool) (e j : ℕ) :
    base false o (e+1) j = oddBase o j + 2*(e+1+j) := by
  induction e with
  | zero => simp [base,delta]; ring
  | succ e ih => rw [base,ih]; simp [delta]; ring

lemma baseTrue (o : Bool) (e j : ℕ) :
    base true o e j + j^2 + j = (e+j)^2+(e+j)+oddBase o j := by
  induction e with
  | zero => rw [base]; ring
  | succ e ih => rw [base]; simp [delta]; linarith

abbrev Total (d o : Bool) := Σ j : ℕ, Σ e : ℕ, Block d o e (j+1) 0
def weight (z : Total d o) := mass z.2.2

def sepP (d o : Bool) {n : ℕ} (p : Nat.Partition n) :=
  sepData d o p ∧ ∀ x ∈ selected p 0, ∀ y ∈ selected p 1, x < y
noncomputable abbrev PartSet (d o : Bool) (n : ℕ) := (univ : Finset (Nat.Partition (n+1))).filter (sepP d o)

lemma splitParts {n : ℕ} (p : Nat.Partition n) : selected p 0 + selected p 1 = p.parts := by
  unfold selected
  have eq : (fun x : ℕ => x%2 = 1) = (fun x : ℕ => ¬ x%2 = 0) := by
    funext x; apply propext; omega
  have h := Multiset.filter_add_not (fun x : ℕ => x%2 = 0) p.parts
  convert h using 2
  congr 1

def toBlock {n : ℕ} (p : Nat.Partition n) (h : sepP d o p) :
    Block d o (selected p 0).card (selected p 1).card 0 where
  a := selected p 0
  b := selected p 1
  ca := rfl
  cb := rfl
  ae := fun _ hx => ⟨p.parts_pos (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
  bo := fun _ hx => ⟨p.parts_pos (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
  sep := h.2
  da := h.1.2.1
  db := h.1.2.2

lemma blockEq {x y : Total d o} (h : x.2.2.a = y.2.2.a) (k : x.2.2.b = y.2.2.b) :
    x = y := by
  rcases x with ⟨j,e,u⟩
  rcases y with ⟨i,f,v⟩
  change u.a = v.a at h
  change u.b = v.b at k
  have a := u.ca.symm.trans ((congrArg Multiset.card h).trans v.ca)
  have b := Nat.succ.inj (u.cb.symm.trans ((congrArg Multiset.card k).trans v.cb))
  subst f; subst i
  rw [Block.ext h k]

lemma makeTotal {n : ℕ} (p : Nat.Partition n) (h : sepP d o p) :
    ∃ z : Total d o, z.2.2.a = selected p 0 ∧ z.2.2.b = selected p 1 := by
  have H : 0 < (selected p 1).card := Multiset.card_pos.mpr h.1.1
  have eq : (selected p 1).card = (selected p 1).card-1+1 := by omega
  let z := toBlock p h
  refine ⟨⟨_,_,⟨z.a,z.b,rfl,eq,z.ae,z.bo,z.sep,z.da,z.db⟩⟩,rfl,rfl⟩

noncomputable def regroup (x : Σ n, PartSet d o n) : Total d o :=
  (makeTotal x.2.val (mem_filter.mp x.2.property).2).choose

lemma regroup_parts (x : Σ n, PartSet d o n) :
    (regroup x).2.2.a = selected x.2.val 0 ∧ (regroup x).2.2.b = selected x.2.val 1 :=
  (makeTotal x.2.val (mem_filter.mp x.2.property).2).choose_spec

lemma regroup_weight (x : Σ n, PartSet d o n) : weight (regroup x) = x.1+1 := by
  unfold weight mass
  rw [(regroup_parts x).1,(regroup_parts x).2,← Multiset.sum_add,splitParts]
  exact x.2.val.parts_sum

lemma regroupBij : Function.Bijective (regroup (d:=d) (o:=o)) := by
  constructor
  · rintro ⟨n,x⟩ ⟨m,y⟩ h
    have eq := congrArg weight h
    rw [regroup_weight,regroup_weight] at eq
    have : n = m := Nat.succ.inj eq
    subst m
    have hh := regroup_parts (d:=d) (o:=o) ⟨n,x⟩
    rw [h,(regroup_parts _).1,(regroup_parts _).2] at hh
    congr 1
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [← splitParts, ← splitParts y.val,hh.1,hh.2]
  · rintro ⟨j,e,z⟩
    obtain ⟨m,hm⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < z.b.card by rw [z.cb];omega)
    have pos : 0 < (z.a + z.b).sum := by
      have := Multiset.le_sum_of_mem hm
      have := z.bo m hm
      rw [Multiset.sum_add]; omega
    let n := (z.a + z.b).sum-1
    let p : Nat.Partition (n+1) := ⟨z.a+z.b, by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · exact (z.ae x h).1
      · exact (z.bo x h).1, by dsimp [n]; omega⟩
    have a : selected p 0 = z.a := by
      change (z.a+z.b).filter _ = _
      rw [Multiset.filter_add,Multiset.filter_eq_self.mpr (fun x h => (z.ae x h).2),
        Multiset.filter_eq_nil.mpr (fun x h => by have := z.bo x h;omega),add_zero]
    have b : selected p 1 = z.b := by
      change (z.a+z.b).filter _ = _
      rw [Multiset.filter_add,Multiset.filter_eq_self.mpr (fun x h => (z.bo x h).2),
        Multiset.filter_eq_nil.mpr (fun x h => by have := z.ae x h;omega),zero_add]
    have hp : sepP d o p := by
      unfold sepP sepData
      rw [a,b]
      exact ⟨⟨Multiset.card_pos.mp (by rw [z.cb];omega),z.da,z.db⟩,z.sep⟩
    let x : Σ n, PartSet d o n := ⟨n,p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    exact ⟨x,blockEq ((regroup_parts x).1.trans a) ((regroup_parts x).2.trans b)⟩

lemma regroupSum {q a : ℂ} (h : HasSum (fun z : Total d o => q^weight z) a) :
    HasSum (gf d o q) a := by
  apply ((Equiv.ofBijective regroup regroupBij).hasSum_iff.mpr h).sigma
  intro n
  convert hasSum_fintype (fun _ : PartSet d o n => q^(n+1)) using 1
  · funext x; simp only [Function.comp_apply,Equiv.ofBijective_apply,regroup_weight]
  simp [gf,sepNum,pc,PartSet]
  left; rfl

noncomputable def dinf (q : ℂ) := ∏' i, pochTerm (q^2) (q^2) i

lemma pochSmall {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Summable (fun i : ℕ => ‖-(a*(q^2)^i)‖) := by
  simpa only [norm_neg] using
    ((summable_geometric_of_norm_lt_one (smallPow hq (m:=2) (by decide))).mul_left a).norm

lemma pochProd {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    HasProd (pochTerm a (q^2)) (∏' i, pochTerm a (q^2) i) := by
  exact (multipliable_one_add_of_summable (pochSmall hq a)).hasProd

lemma dinf_ne {q : ℂ} (hq : ‖q‖ < 1) : dinf q ≠ 0 := by
  simp only [dinf,pochTerm,sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f:=fun i : ℕ => -(q^2*(q^2)^i)) (fun i => ?_) (pochSmall hq (q^2))
  rw [← sub_eq_add_neg,← pow_succ',← pow_mul]
  apply sub_ne_zero.mpr
  intro h
  have := smallPow hq (m:=2*(i+1)) (by omega)
  simp [← h] at this

lemma denom_limit {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (denom q) atTop (𝓝 (dinf q)) := by
  refine (pochProd hq (q^2)).tendsto_prod_nat.congr' (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,ih,denom_step,pochTerm,pow_mul,pow_succ' _ m]

lemma recip_bound {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ c, 0 ≤ c ∧ ∀ m, ‖(denom q m)⁻¹‖ ≤ c := by
  obtain ⟨c,hc⟩ := ((denom_limit hq).inv₀ (dinf_ne hq)).norm.bddAbove_range
  have h (m : ℕ) : ‖(denom q m)⁻¹‖ ≤ c := hc (Set.mem_range_self m)
  exact ⟨c,(norm_nonneg _).trans (h 0),h⟩

lemma sumTerms {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ → ℕ) (h : ∀ n, n ≤ a n) :
    Summable (fun n => q^(a n) / denom q (b n)) := by
  obtain ⟨c,hc,hb⟩ := recip_bound hq
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right c)
    (fun i => ?_)
  rw [div_eq_mul_inv,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hq.le (h i)) (hb _) (norm_nonneg _)
    (by positivity)

lemma sumPowers {q : ℂ} (hq : ‖q‖ < 1) (a : ℕ → ℕ) (h : ∀ n, n ≤ a n) :
    Summable (fun n => q^(a n)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hq)
    (fun i => ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (h i)

-- With j odds and unrestricted evens, the contributions telescope in e.
lemma sumEven {q : ℂ} (hq : ‖q‖ < 1) (o : Bool) (j : ℕ) :
    HasSum (fun e => q^(base false o e j) / denom q (e+j)) (q^oddBase o j/dinf q) := by
  have hs := sumTerms hq (fun e => base false o e j) (fun e => e+j) (by
    rintro (_|e)
    · exact Nat.zero_le _
    rw [baseFalse]; omega)
  have partials (m : ℕ) :
      ∑ e ∈ range (m+1), q^(base false o e j) / denom q (e+j) =
      q^oddBase o j / denom q (m+j) := by
    induction m with
    | zero => simp [base]
    | succ m ih =>
      rw [sum_range_succ,ih,baseFalse,show m+1+j=m+j+1 by omega,pow_add]
      have ne := denom_ne hq (m+j+1)
      rw [denom_step] at ne ⊢
      have hn := (mul_ne_zero_iff.mp ne).2
      have hm := denom_ne hq (m+j)
      field_simp
      ring
  apply hs.hasSum_iff_tendsto_nat.mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [partials]
  exact tendsto_const_nhds.div ((denom_limit hq).comp (tendsto_add_atTop_nat j)) (dinf_ne hq)

lemma sumUnrestricted (o : Bool) :
    Series (weight (d:=false) (o:=o)) (fun q =>
        (∑' j : ℕ, q^(oddBase o (j+1))) / dinf q) := by
  apply seriesSigma _ (fun q j => q^oddBase o (j+1)/dinf q)
  · intro j
    apply seriesSigma _ (fun q e => q^base false o e (j+1) / denom q (e+(j+1)))
    · intro e q hq
      simpa only [weight,mul_zero,add_zero] using blockSum false o e (j+1) 0 q hq
    exact fun _ hq => sumEven hq o _
  intro q hq
  have h := sumPowers hq (fun j => oddBase o (j+1)) (by
    intro j; cases o <;> simp [oddBase]; nlinarith)
  exact h.hasSum.div_const _

def weaken (x : Total d o) : Total false false :=
  ⟨x.1,x.2.1,⟨x.2.2.a,x.2.2.b,x.2.2.ca,x.2.2.cb,x.2.2.ae,x.2.2.bo,
    x.2.2.sep,by simp,by simp⟩⟩

lemma totalSummable {q : ℂ} (hq : ‖q‖ < 1) (d o : Bool) :
    Summable (fun x : Total d o => q^weight x) := by
  have hinj : Function.Injective (weaken (d:=d) (o:=o)) := by
    intro x y h
    exact blockEq (congrArg (fun z => z.2.2.a) h) (congrArg (fun z => z.2.2.b) h)
  have h := (sumUnrestricted false q hq).summable.comp_injective hinj
  refine h.congr fun x => ?_
  simp only [Function.comp_apply,weight,mass,weaken]

abbrev Diag (o : Bool) := Σ m : ℕ, Σ i : Icc 1 (m+1), Block true o (m+1-i.val) i.val 0

def diagonal (x : Diag o) : Total true o :=
  ⟨x.2.1.val-1, x.1+1-x.2.1.val,⟨x.2.2.a, x.2.2.b, x.2.2.ca,
    by rw [x.2.2.cb]; have := mem_Icc.mp x.2.1.property; omega,
    x.2.2.ae,x.2.2.bo,x.2.2.sep,x.2.2.da,x.2.2.db⟩⟩

lemma diagBij : Function.Bijective (diagonal (o:=o)) := by
  constructor
  · rintro ⟨m,i,x⟩ ⟨n,j,y⟩ h
    have a := congrArg (fun z => z.2.2.a) h
    have b := congrArg (fun z => z.2.2.b) h
    change x.a = y.a at a
    change x.b = y.b at b
    have he := x.ca.symm.trans ((congrArg Multiset.card a).trans y.ca)
    have ho := x.cb.symm.trans ((congrArg Multiset.card b).trans y.cb)
    have : m = n := by have := mem_Icc.mp i.property; have := mem_Icc.mp j.property; omega
    subst n
    have : i = j := Subtype.ext ho
    subst j
    rw [Block.ext a b]
  · rintro ⟨j,e,x⟩
    let i : Icc 1 (e+j+1) := ⟨j+1,mem_Icc.mpr (by omega)⟩
    let y : Block true o (e+j+1-i.val) i.val 0 :=
      ⟨x.a,x.b,by rw [x.ca];dsimp [i];omega,x.cb,x.ae,x.bo,x.sep,x.da,x.db⟩
    exact ⟨⟨e+j,i,y⟩,blockEq rfl rfl⟩

noncomputable def diagTerm (o : Bool) (q : ℂ) (n : ℕ) :=
  (∑ i ∈ Icc 1 (n+1), q^base true o (n+1-i) i) / denom q (n+1)

lemma diagSum {q : ℂ} (hq : ‖q‖ < 1) (o : Bool) :
    ∃ a, HasSum (gf true o q) a ∧ HasSum (diagTerm o q) a := by
  obtain ⟨a,h⟩ := totalSummable hq true o
  refine ⟨a,regroupSum h,?_⟩
  have H := (Equiv.ofBijective diagonal diagBij).hasSum_iff.mpr h
  apply H.sigma
  intro n
  let F (i : ℕ) := q^base true o (n+1-i) i / denom q (n+1)
  have T : HasSum (fun i : Icc 1 (n+1) => F i.val) (diagTerm o q n) := by
    unfold diagTerm
    rw [Finset.sum_div,← Finset.sum_attach]
    exact hasSum_fintype _
  apply T.sigma_of_hasSum _ (H.summable.sigma_factor n)
  intro i
  have hs := blockSum true o (n+1-i.val) i.val 0 q hq
  have hi := mem_Icc.mp i.property
  simp only [mul_zero,add_zero,Nat.sub_add_cancel hi.2] at hs
  exact hs

noncomputable def eTerm (q : ℂ) (k m : ℕ) := q^(m^2+k*m) / denom q m
noncomputable def eSum (q : ℂ) (k : ℕ) := ∑' m, eTerm q k m

lemma eSeries {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : HasSum (eTerm q k) (eSum q k) :=
  (sumTerms hq (fun m => m^2+k*m) id (by intro m; nlinarith)).hasSum

lemma eStep {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    eSum q k = (1+q^(k+1))*eSum q (k+2) := by
  have h := (hasSum_nat_add_iff' 1).mpr ((eSeries hq k).sub (eSeries hq (k+2)))
  have h' : HasSum (fun m => q^(k+1)*eTerm q (k+2) m) (eSum q k-eSum q (k+2)) := by
    simp only [sum_range_one,show eTerm q k 0 = 1 by simp [eTerm],
      show eTerm q (k+2) 0 = 1 by simp [eTerm],sub_self,sub_zero] at h
    refine h.congr_fun fun m => ?_
    unfold eTerm
    rw [show (m+1)^2+(k+2)*(m+1) = (m+1)^2+k*(m+1)+2*(m+1) by ring,
      pow_add q ((m+1)^2+k*(m+1)),← sub_div,← mul_one_sub,denom_step]
    have ne := denom_ne hq (m+1)
    rw [denom_step] at ne
    rw [mul_div_mul_right _ _ (mul_ne_zero_iff.mp ne).2,← mul_div_assoc,← pow_add]
    ring_nf
  have eq := h'.unique ((eSeries hq (k+2)).mul_left (q^(k+1)))
  rw [add_mul,one_mul,← eq]
  ring

lemma eLimit {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun n => eSum q (k+2*n)) atTop (𝓝 1) := by
  let g (m : ℕ) : ℂ := if m = 0 then 1 else 0
  have hg : ∑' m, g m = 1 := (hasSum_ite_eq (0:ℕ) (1:ℂ)).tsum_eq
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun n m => eTerm q (k+2*n) m) (eSeries hq k).summable.norm ?_ ?_
  · intro m
    by_cases hm : m = 0
    · simp [hm,g,eTerm]
    simp only [g,ite_eq_right hm]
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (smallPow hq (m:=2*m) (by omega))).const_mul (eTerm q k m)
    rw [mul_zero] at h
    apply h.congr' (Eventually.of_forall fun n => ?_)
    unfold eTerm
    rw [div_mul_eq_mul_div,← pow_mul,← pow_add]
    ring_nf
  · exact Eventually.of_forall fun n m => by
      simp only [eTerm,div_eq_mul_inv,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hq.le
        (by nlinarith)) (norm_nonneg _)

lemma eProd {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasProd (pochTerm (-(q^(k+1))) (q^2)) (eSum q k) := by
  let f := pochTerm (-(q^(k+1))) (q^2)
  have h := pochProd hq (-(q^(k+1)))
  have eq (n : ℕ) : (∏ i ∈ range n, f i) * eSum q (k+2*n) = eSum q k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,mul_assoc,show k+2*(n+1)=k+2*n+2 by omega]
      have fac : f n = 1+q^(k+2*n+1) := by
        unfold f pochTerm
        rw [neg_mul,sub_neg_eq_add,← pow_mul,← pow_add]
        ring_nf
      rw [fac,← eStep hq,ih]
  have ht := h.tendsto_prod_nat.mul (eLimit hq k)
  rw [mul_one] at ht
  have a := tendsto_nhds_unique ht (show Tendsto
      (fun n => (∏ i ∈ range n, f i) * eSum q (k+2*n)) atTop (𝓝 (eSum q k)) by
        simp only [eq]; exact tendsto_const_nhds)
  exact a ▸ h

lemma diagDU (q : ℂ) (n : ℕ) : duTerm q n = diagTerm false q n := by
  unfold duTerm diagTerm denom
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := baseTrue false (n+1-i) i
  rw [Nat.sub_add_cancel (mem_Icc.mp hi).2] at h
  simp only [oddBase,Bool.false_eq_true,ite_false] at h
  congr 1
  omega

lemma diagDD {q : ℂ} (hn : ‖q‖ < 1) (n : ℕ) :
    diagTerm true q n = (eTerm q 0 (n+1)-eTerm q 1 (n+1))/(1-q) := by
  have hq : q ≠ 1 → (∑ i ∈ range (n+1), q^i) = (1-q^(n+1))/(1-q) := by
    intro h
    rw [geom_sum_eq h, ← neg_sub (1:ℂ) (q^(n+1)),← neg_sub (1:ℂ) q,neg_div_neg_eq]
  have hsum : (∑ i ∈ Icc 1 (n+1), q^base true true (n+1-i) i) =
      q^((n+1)^2) * ∑ i ∈ range (n+1), q^i := by
    rw [Finset.mul_sum]
    refine sum_bij' (fun i _ => n+1-i) (fun i _ => n+1-i) ?_ ?_ ?_ ?_ ?_
    · intro i h; rw [mem_range]; have := mem_Icc.mp h;omega
    · intro i h; rw [mem_Icc]; have := mem_range.mp h;omega
    · intro i h; have := mem_Icc.mp h;omega
    · intro i h; have := mem_range.mp h;omega
    intro i hi
    rw [← pow_add]
    have h := baseTrue true (n+1-i) i
    rw [Nat.sub_add_cancel (mem_Icc.mp hi).2] at h
    simp only [oddBase,ite_true] at h
    congr 1
    have := mem_Icc.mp hi
    omega
  unfold diagTerm eTerm
  rw [hsum,zero_mul,add_zero,one_mul,pow_add]
  have h : q ≠ 1 := by intro h; simp [h] at hn
  rw [hq h]
  ring

-- [REPAIR] SAFE_GENERALIZATION: Also prove D ≠ 0 for the denominators at L116 and L119.
-- [REPAIR] SAFE_GENERALIZATION: In (1.3) combine the exponents before
-- evaluating at zero. For 1 ≤ i ≤ m the exponent m²+m-i² is at least m.
theorem prove_claim_1 : Audit.A8132.claim_1 := by
  intro q hq
  have hA := sumPowers hq (fun i => (i+1)^2) (by intro i; nlinarith)
  obtain ⟨B,hB,hdu⟩ := diagSum hq false
  refine ⟨dinf q,eSum q 0,eSum q 1,_,B,pochProd hq _,dinf_ne hq,?_,?_,hA.hasSum,
    hdu.congr_fun (diagDU q),?_,regroupSum (sumUnrestricted true q hq),hB,?_⟩
  · simpa using eProd hq 0
  · exact eProd hq 1
  · have h := regroupSum (sumUnrestricted false q hq)
    have hs : HasSum (fun i : ℕ => q^oddBase false (i+1)) (q*(1-q)⁻¹) := by
      simpa only [oddBase,Bool.false_eq_true,ite_false,pow_succ' q] using
        (hasSum_geometric_of_norm_lt_one hq).mul_left q
    dsimp only at h
    rw [hs.tsum_eq,← div_eq_mul_inv,div_div] at h
    exact h
  obtain ⟨a,ha,hd⟩ := diagSum hq true
  have k := (hasSum_nat_add_iff' 1).mpr ((eSeries hq 0).sub (eSeries hq 1))
  simp only [sum_range_one,show eTerm q 0 0 = 1 by simp [eTerm],
    show eTerm q 1 0 = 1 by simp [eTerm],sub_self,sub_zero] at k
  have heq := hd.unique ((k.div_const (1-q)).congr_fun (diagDD hq))
  rw [← heq]
  exact ha

end Sub.S10349
