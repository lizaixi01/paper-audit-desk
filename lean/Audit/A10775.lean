import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10775

open Finset Module Submodule
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {k : ℕ}
variable (C : ι → Fin k → K)

noncomputable def space (S : Finset ι) : Submodule K (Fin k → K) :=
  Submodule.span K (C '' (S : Set ι))

noncomputable def nz {α : Type} [Fintype α] (x : α → K) := univ.filter fun i => x i ≠ 0

def enc (x : Fin k → K) (i : ι) : K := C i ⬝ᵥ x

def distAtLeast (d : ℕ) : Prop := ∀ x : Fin k → K, x ≠ 0 → d ≤ (nz (enc C x)).card

omit [Fintype ι] [DecidableEq ι] in
theorem mem_space {S : Finset ι} {i : ι} (hi : i ∈ S) : C i ∈ space C S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [DecidableEq ι] in
theorem mem_nz {x : ι → K} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_mem_space (S : Finset ι) (a : ι → K) :
    ∑ i ∈ S, a i • C i ∈ space C S :=
  (space C S).sum_mem fun _ hi => (space C S).smul_mem _ (mem_space C hi)

omit [Fintype ι] in
theorem mem_comb {S : Finset ι} {x : Fin k → K} :
    x ∈ space C S ↔ ∃ a : ι → K, (∑ i ∈ S, a i • C i) = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp h
    let b : ι → K := fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0
    refine ⟨b,?_⟩
    rw [← S.sum_attach (fun i => b i • C i)]
    change (∑ i : S, b i • C i) = x
    simpa [b] using ha
  · rintro ⟨a,rfl⟩
    exact sum_mem_space C S a

def recover (i : ι) (r : ℕ) : Prop := ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧ C i ∈ space C R

def atCost (i : ι) (r : ℕ) : Prop := recover C i r ∧ ∀ s : ℕ, recover C i s → r ≤ s

omit [DecidableEq ι] in
theorem nz_empty {a : ι → K} : nz a = ∅ ↔ a = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem,mem_nz,funext_iff]

theorem ceil_le {a b r : ℕ} (hr : 0 < r) : a ⌈/⌉ r ≤ b ↔ a ≤ b*r := by
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.div_le_iff_le_mul hr]
  omega

variable [Fintype K]

def systematic (B : Fin k ↪ ι) : Prop := ∀ j, C (B j) = Pi.single j 1

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem min_cost {i : ι} {m : ℕ} (h : recover C i m) :
    ∃ s, atCost C i s := by
  have hz : ∃ s, recover C i s := ⟨m,h⟩
  exact ⟨Nat.find hz,Nat.find_spec hz,fun _ hh => Nat.find_min' hz hh⟩

variable {t r g : ℕ}

def exactDist (d : ℕ) : Prop :=
  distAtLeast C d ∧ ∃ x, x ≠ 0 ∧ (nz (enc C x)).card = d

noncomputable def bitwt (x : K) : ℕ := if x = 0 then 0 else 1

omit [Fintype K] in
theorem b_zero : bitwt (0:K) = 0 := by simp [bitwt]

omit [Fintype K] in
theorem b_ne {x : K} (h : x ≠ 0) : bitwt x = 1 := by simp [bitwt,h]

omit [Fintype K] in
theorem b_le (x : K) : bitwt x ≤ 1 := by unfold bitwt;split <;> omega

omit [Fintype K] in
theorem dot_support (v x : Fin r → K) : v ⬝ᵥ x = ∑ i ∈ nz x, v i * x i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [not_ne_iff.mp (mt mem_nz.mpr hi),mul_zero]

omit [Fintype K] [DecidableEq ι] in
theorem weight_as_sum (x : ι → K) : (nz x).card = ∑ i, bitwt (x i) := by
  rw [nz,card_filter]
  simp [bitwt,ite_not]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem supported_space {B : Fin k ↪ ι} (hs : systematic C B)
    {v : Fin k → K} {S : Finset ι} (hv : ∀ i, v i ≠ 0 → B i ∈ S) :
    v ∈ space C S := by
  have he : v = ∑ i, v i • C (B i) := by
    funext j
    unfold systematic at hs
    simp [hs,Pi.single_apply,mul_ite]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hn : v i = 0
  · simp [hn]
  exact Submodule.smul_mem _ _ (mem_space C (hv i hn))

def sysGen : Fin k ⊕ ι → Fin k → K
  | .inl i => Pi.single i 1
  | .inr j => C j

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem degree_upper (j : ι) : recover (sysGen C) (.inr j) (nz (C j)).card := by
  refine ⟨(nz (C j)).map Function.Embedding.inl,by simp,by rw [card_map],?_⟩
  have h : systematic (sysGen C) Function.Embedding.inl := fun _ => rfl
  apply supported_space _ h
  exact fun i hi => mem_map.mpr ⟨i,mem_nz.mpr hi,rfl⟩

def chunk (β : Fin k → Fin t) (l : Fin t) : Finset (Fin k) :=
  univ.filter fun i => β i = l

def portion (p : Fin k → K) (β : Fin k → Fin t) (l : Fin t) (i : Fin k) : K :=
  if β i = l then p i else 0

def splitCheck (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin t) :
    Fin t ⊕ Fin g → Fin k → K := Sum.elim (portion p β) H

def baseCheck (p : Fin k → K) (H : Fin g → Fin k → K) :
    Option (Fin g) → Fin k → K := fun i => i.elim p H

omit [Fintype K] [DecidableEq ι] in
theorem sys_weight (x : Fin k → K) :
    (nz (enc (sysGen C) x)).card = (nz x).card + (nz (enc C x)).card := by
  simp only [weight_as_sum,Fintype.sum_sum_type,enc,sysGen,single_dotProduct,one_mul]

omit [Fintype K] in
theorem base_weight (p : Fin k → K) (H : Fin g → Fin k → K) (x : Fin k → K) :
    (nz (enc (sysGen (baseCheck p H)) x)).card =
      (nz x).card + (bitwt (p ⬝ᵥ x) + (nz (enc H x)).card) := by
  rw [sys_weight,weight_as_sum (enc _ _),Fintype.sum_option,weight_as_sum (enc H _)]
  rfl

omit [Fintype K] in
theorem split_weight (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin t)
    (x : Fin k → K) :
    (nz (enc (sysGen (splitCheck p H β)) x)).card =
      (nz x).card + ((∑ l, bitwt (portion p β l ⬝ᵥ x)) + (nz (enc H x)).card) := by
  rw [sys_weight,weight_as_sum (enc _ _),Fintype.sum_sum_type,weight_as_sum (enc H _)]
  rfl

omit [Fintype K] in
theorem split_dist {p : Fin k → K} {H : Fin g → Fin k → K} (β : Fin k → Fin t)
    (hd : distAtLeast (sysGen (baseCheck p H)) (g+2)) :
    distAtLeast (sysGen (splitCheck p H β)) (g+2) := by
  intro x hx
  have hw := hd x hx
  rw [base_weight] at hw
  rw [split_weight]
  have hle : bitwt (p ⬝ᵥ x) ≤ ∑ l, bitwt (portion p β l ⬝ᵥ x) := by
    by_cases h : p ⬝ᵥ x = 0
    · rw [h,b_zero];exact Nat.zero_le _
    have hs : ∑ l, portion p β l ⬝ᵥ x = p ⬝ᵥ x := by
      rw [← sum_dotProduct]
      congr 1
      ext i
      simp [portion]
    obtain ⟨l,hl⟩ : ∃ l, portion p β l ⬝ᵥ x ≠ 0 := by
      by_contra! hn
      exact h (by rw [← hs];simp [hn])
    exact le_trans ((b_le _).trans_eq (b_ne hl).symm)
      (single_le_sum (f := fun u => bitwt (portion p β u ⬝ᵥ x)) (fun _ _ => Nat.zero_le _) (mem_univ l))
  omega

theorem make_chunks (k r : ℕ) (hr : 0 < r) :
    ∃ β : Fin k → Fin (k ⌈/⌉ r), ∀ l, (chunk β l).card ≤ r := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Fin (k ⌈/⌉ r) × Fin r) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact (ceil_le hr).mp le_rfl)
  let β := fun i => (f i).1
  refine ⟨β,fun l => ?_⟩
  have he (i : chunk β l) : (f i).1 = l := (mem_filter.mp i.property).2
  have hi : Function.Injective (fun i : chunk β l => (f i).2) := by
    intro i j h
    exact Subtype.ext (f.injective (Prod.ext ((he i).trans (he j).symm) h))
  simpa using Fintype.card_le_of_injective _ hi

-- A unit message witnesses sharp distance of the split code. This includes g = 0.
omit [Fintype K] in
theorem split_exact {p : Fin k → K} {H : Fin g → Fin k → K} (β : Fin k → Fin t)
    (hd : exactDist (sysGen (baseCheck p H)) (g+2)) :
    exactDist (sysGen (splitCheck p H β)) (g+2) := by
  obtain ⟨h,y,hy,_⟩ := hd
  have hne : (nz y).Nonempty := nonempty_iff_ne_empty.mpr (mt nz_empty.mp hy)
  obtain ⟨i,_⟩ := hne
  let x : Fin k → K := Pi.single i 1
  have hs : nz x = {i} := by ext j;simp [mem_nz,x,Pi.single_apply]
  have hx : x ≠ 0 := fun h0 => by rw [h0,nz_empty.mpr rfl] at hs;simp at hs
  have hu : ∑ l, bitwt (portion p β l ⬝ᵥ x) = bitwt (p ⬝ᵥ x) := by
    rw [sum_eq_single (β i)]
    · simp [portion,x,dotProduct_single]
    · intro l _ hli
      simp [portion,x,dotProduct_single,Ne.symm hli,b_zero]
    · simp
  have hl := split_dist β h
  refine ⟨hl,x,hx,le_antisymm ?_ (hl x hx)⟩
  rw [split_weight,hs,card_singleton,hu]
  have ht := card_le_univ (nz (enc H x))
  rw [Fintype.card_fin] at ht
  have := b_le (p ⬝ᵥ x)
  omega

omit [Fintype K] in
theorem upper_tail (p : Fin k → K) (H : Fin g → Fin k → K)
    (β : Fin k → Fin t) (j : Fin g) :
    recover (sysGen (splitCheck p H β)) (.inr (.inr j)) k := by
  obtain ⟨T,ht,hc,h⟩ := degree_upper (splitCheck p H β) (.inr j)
  exact ⟨T,ht,hc.trans (by simpa using card_le_univ (nz (splitCheck p H β (.inr j)))),h⟩

-- Use two check rows, namely all ones and distinct nonzero field elements.
omit [Fintype K] in
theorem two_checks (hk : 0 < k) (v : Fin k → K) (hv : Function.Injective v)
    (hn : ∀ i, v i ≠ 0) :
    exactDist (sysGen (baseCheck (fun _ => 1) (fun _ : Fin 1 => v))) 3 := by
  let G := sysGen (baseCheck (fun _ => 1) (fun _ : Fin 1 => v))
  have hw (x : Fin k → K) :
      (nz (enc G x)).card = (nz x).card + (bitwt ((fun _ => 1) ⬝ᵥ x) + bitwt (v ⬝ᵥ x)) := by
    dsimp only [G]
    rw [base_weight,weight_as_sum (enc _ _),Fintype.sum_unique]
    rfl
  constructor
  · intro x hx
    rw [hw]
    have hp : 0 < (nz x).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt nz_empty.mp hx))
    by_cases h1 : (nz x).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h1
      have hxi : x i ≠ 0 := mem_nz.mp (by rw [hi];simp)
      rw [h1,dot_support,dot_support,hi,sum_singleton,sum_singleton,one_mul,b_ne hxi,
        b_ne (mul_ne_zero (hn i) hxi)]
    by_cases h2 : (nz x).card = 2
    · obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h2
      have hxi : x i ≠ 0 := mem_nz.mp (by rw [he];simp)
      rw [h2,dot_support,dot_support,he,sum_pair hij,sum_pair hij,one_mul,one_mul]
      by_cases hadd : x i + x j = 0
      · have hsum : v i * x i + v j * x j ≠ 0 := by
          intro hz
          apply mul_ne_zero (sub_ne_zero.mpr (hv.ne hij)) hxi
          linear_combination hz - v j * hadd
        rw [b_ne hsum]
        omega
      rw [b_ne hadd]
      omega
    omega
  let i : Fin k := ⟨0,hk⟩
  let x : Fin k → K := Pi.single i 1
  have hs : nz x = {i} := by ext j;simp [mem_nz,x,Pi.single_apply]
  have hx : x ≠ 0 := fun h => by rw [h,nz_empty.mpr rfl] at hs;simp at hs
  refine ⟨x,hx,?_⟩
  rw [hw,hs,card_singleton]
  simp [x,dotProduct_single,b_ne (hn i),b_ne one_ne_zero]

-- Each missing information position must be served by its local check.
-- Two missing positions in the same block would force two equal entries of v.
omit [Fintype K] in
theorem tail_cost (v : Fin k → K) (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (β : Fin k → Fin t) :
    atCost (sysGen (splitCheck (fun _ => 1) (fun _ : Fin 1 => v) β)) (.inr (.inr 0)) k := by
  refine ⟨upper_tail _ _ _ _,?_⟩
  let F := sysGen (splitCheck (fun _ => 1) (fun _ : Fin 1 => v) β)
  let idCol : Fin k → Fin k ⊕ (Fin t ⊕ Fin 1) := Sum.inl
  let blk : Fin k → Fin k ⊕ (Fin t ⊕ Fin 1) := fun i => .inr (.inl (β i))
  intro s hs
  obtain ⟨R,h0,hc,hspan⟩ := hs
  obtain ⟨a,ha⟩ := (mem_comb F).mp hspan
  have need (i : Fin k) (hi : idCol i ∉ R) : blk i ∈ R ∧ a (blk i) = v i := by
    have hi' : Sum.inl i ∉ R := hi
    have hsum := congrFun ha i
    change (∑ j ∈ R, a j • F j) i = v i at hsum
    rw [Finset.sum_apply] at hsum
    have vanish (j) (hj : j ∈ R) (hne : j ≠ blk i) : (a j • F j) i = 0 := by
      rcases j with l | l | l
      · have hli : i ≠ l := fun he => hi' (he.symm ▸ hj)
        simp [F,sysGen,hli]
      · have hli : β i ≠ l := fun he => hne (by simp [blk,he])
        simp [F,sysGen,splitCheck,portion,hli]
      · have hle : l = 0 := Subsingleton.elim _ _
        exact (h0 (hle ▸ hj)).elim
    have hmem : blk i ∈ R := by
      by_contra hnm
      apply hn i
      exact hsum.symm.trans (sum_eq_zero fun j hj => vanish j hj (by rintro rfl;exact hnm hj))
    rw [sum_eq_single_of_mem (blk i) hmem vanish] at hsum
    refine ⟨hmem,?_⟩
    simpa [F,sysGen,splitCheck,portion,blk] using hsum
  let f := fun i => if idCol i ∈ R then idCol i else blk i
  have hf (i) : f i ∈ R := by
    dsimp only [f]
    split
    · assumption
    · exact (need i ‹_›).1
  have hfi : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split at he <;> split at he
    · exact Sum.inl.inj he
    · contradiction
    · contradiction
    · exact hv (((need i ‹_›).2.symm.trans (congrArg a he)).trans (need j ‹_›).2)
  have hle := Fintype.card_le_of_injective (fun i => (⟨f i,hf i⟩ : R))
    (fun i j h => hfi (congrArg Subtype.val h))
  exact (show k ≤ R.card by simpa using hle).trans hc

-- [REPAIR] L294-299 and L187: R excludes the erased position. Its span is the
-- set of linear combinations. Minimizing an upper budget gives the same
-- cardinality minimum, since every witness also fits its own cardinality.
-- [REPAIR] L316-327: g = d - 2 ranges over all naturals, including zero.
-- May have locality as large as k means a pointwise bound and sharpness for
-- one actual last parity. The witness clause strengthens sharpness to every
-- positive k and block limit r, allowing the field and d to vary. It does
-- not require all last parities of a code to attain the bound together.
def claim_1 : Prop :=
  (∀ (k r g : ℕ) (K : Type) [Field K] [Fintype K]
     (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
     (∀ l, (chunk β l).card ≤ r) → exactDist (sysGen (baseCheck p H)) (g+2) →
     let F := sysGen (splitCheck p H β)
     exactDist F (g+2) ∧ ∀ j, ∃ c, atCost F (.inr (.inr j)) c ∧ c ≤ k) ∧
  (∀ k r : ℕ, 0 < k → 0 < r →
     ∃ (g : ℕ) (K : Type) (_ : Field K) (_ : Fintype K)
       (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)) (j : Fin g),
       (∀ l, (chunk β l).card ≤ r) ∧ exactDist (sysGen (baseCheck p H)) (g+2) ∧
       exactDist (sysGen (splitCheck p H β)) (g+2) ∧
       atCost (sysGen (splitCheck p H β)) (.inr (.inr j)) k)

theorem prove_claim_1 : claim_1 := by
  constructor
  · intro k r g K f fk p H β _ hd F
    refine ⟨split_exact β hd,fun j => ?_⟩
    have hu := upper_tail p H β j
    obtain ⟨c,hc⟩ := min_cost F hu
    exact ⟨c,hc,hc.2 _ hu⟩
  intro k r hk hr
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (k+1)
  let _ : Fact q.Prime := ⟨hprime⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (ZMod q)ˣ by
      rw [Fintype.card_fin,Fintype.card_units,ZMod.card];omega)
  let v : Fin k → ZMod q := fun i => (f i).val
  have hv : Function.Injective v := fun _ _ h => f.injective (Units.ext h)
  have hn (i) : v i ≠ 0 := (f i).ne_zero
  obtain ⟨β,hb⟩ := make_chunks k r hr
  have hd := two_checks hk v hv hn
  exact ⟨1,ZMod q,inferInstance,inferInstance,fun _ => 1,fun _ => v,β,0,hb,hd,
    split_exact β hd,tail_cost v hv hn β⟩

end Audit.A10775
