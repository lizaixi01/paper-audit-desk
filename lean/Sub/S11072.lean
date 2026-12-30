import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11072

open Audit.A2694 Finset
open scoped Classical

noncomputable def colFwd {s : ℕ} (i : Fin s) : ℝ := i.val / (s : ℝ)

noncomputable def codeFwd {d s : ℕ} (x : VecR d) (u : KNode d s) : KWord d :=
  fun i => ⟨((⌊x i - colFwd (u i).2⌋ - (u i).1.val) % 2).toNat, by omega⟩

def repFwd {d s : ℕ} (a : VecR d) (u : KNode d s) : Prop :=
  ∀ i, ∃ z : ℤ, z % 2 = (u i).1.val ∧ a i = colFwd (u i).2 + z

theorem bijectFwd {d s : ℕ} {K : Finset (KNode d s)}
    (hk : isK K) (hc : K.card = 2^d) (x : VecR d) :
    Function.Bijective (fun u : K => codeFwd x u.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [KWord, hc]⟩
  intro u v h
  apply Subtype.ext
  by_contra hne
  obtain ⟨i, hi, hcol⟩ := (hk u.val u.property v.val v.property hne).1
  have he := congrArg Fin.val (congrFun h i)
  simp only [codeFwd, hcol] at he
  omega

theorem tilesFwd {d s : ℕ} {K : Finset (KNode d s)}
    (hk : isK K) (hc : K.card = 2^d) :
    tiles {a | ∃ u : K, repFwd a u.val} := by
  intro x
  obtain ⟨u, hu⟩ := (bijectFwd hk hc x).surjective (0 : KWord d)
  let z : VecZ d := fun i => ⌊x i - colFwd (u.val i).2⌋
  let a : VecR d := fun i => colFwd (u.val i).2 + z i
  refine ⟨a, ⟨⟨u, ?_⟩, ?_⟩, ?_⟩
  · intro i
    refine ⟨z i, ?_, rfl⟩
    have he := congrArg Fin.val (congrFun hu i)
    change ((z i - (u.val i).1.val) % 2).toNat = 0 at he
    omega
  · intro i
    change colFwd (u.val i).2 + (z i : ℝ) ≤ x i ∧ x i < colFwd (u.val i).2 + z i + 1
    have h := Int.floor_eq_iff.mp (show ⌊x i - colFwd (u.val i).2⌋ = z i from rfl)
    constructor <;> linarith
  · rintro b ⟨⟨v, hv⟩, hxb⟩
    have he (i : Fin d) :
        ⌊x i - colFwd (v.val i).2⌋ % 2 = (v.val i).1.val ∧
        b i = colFwd (v.val i).2 + ⌊x i - colFwd (v.val i).2⌋ := by
      obtain ⟨w, hw, hb⟩ := hv i
      have hf : ⌊x i - colFwd (v.val i).2⌋ = w := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith [hxb i]
      rw [hf]
      exact ⟨hw, hb⟩
    have hvu : v = u := by
      apply (bijectFwd hk hc x).injective
      rw [hu]
      funext i
      apply Fin.ext
      change ((⌊x i - colFwd (v.val i).2⌋ - (v.val i).1.val) % 2).toNat = 0
      have hi := (he i).1
      omega
    subst v
    exact funext fun i => (he i).2

theorem floorFwd {s : ℕ} (hs : 1 ≤ s) (u : Fin s) (z : ℤ) : ⌊colFwd u + z⌋ = z := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s from hs)
  have hc : colFwd u < 1 := (div_lt_one hs').mpr (by exact_mod_cast u.isLt)
  have hn : 0 ≤ colFwd u := by unfold colFwd; positivity
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem freeFwd {d s : ℕ} {K : Finset (KNode d s)} (hs : 1 ≤ s) (hk : isK K) :
    freeT {a | ∃ u : K, repFwd a u.val} := by
  rintro a ⟨u, hu⟩ b ⟨v, hv⟩ ⟨i, hi, ho⟩
  have he (j : Fin d) (hj : j ≠ i) : u.val j = v.val j := by
    obtain ⟨z, hz, hza⟩ := hu j
    obtain ⟨w, hw, hwb⟩ := hv j
    have h := ho j hj
    rw [hza, hwb] at h
    have hzw : z = w := by
      rw [← floorFwd hs (u.val j).2 z, h, floorFwd]
      exact hs
    subst w
    refine Prod.ext (Fin.ext (by omega)) (Fin.ext ?_)
    have hc := add_right_cancel h
    have hs' : (s : ℝ) ≠ 0 := by positivity
    have hc' := (div_left_inj₀ hs').mp hc
    exact_mod_cast hc'
  by_cases huv : u.val = v.val
  · obtain ⟨z, hz, hza⟩ := hu i
    obtain ⟨w, hw, hwb⟩ := hv i
    rw [huv] at hz hza
    rw [hza, hwb, add_sub_add_left_eq_sub] at hi
    have hi' : |z - w| = 1 := by exact_mod_cast hi
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hi' with hh | hh <;> omega
  · obtain ⟨j, l, hjl, hj, hl⟩ := (hk u.val u.property v.val v.property huv).2
    by_cases hji : j = i
    · exact hl (he l (hji ▸ Ne.symm hjl))
    · exact hj (he j hji)

theorem packForward {d s : ℕ} (_hd : 1 ≤ d) (hs : 1 ≤ s) (h : kFull d s) :
    ∃ T : Set (VecR d), perFree T ∧ sDiscrete s T := by
  obtain ⟨K, hk, hc⟩ := h
  refine ⟨{a | ∃ u : K, repFwd a u.val}, ⟨tilesFwd hk hc, ?_, freeFwd hs hk⟩, ?_⟩
  · rintro a ⟨u, hu⟩ w
    refine ⟨u, ?_⟩
    intro i
    obtain ⟨z, hz, ha⟩ := hu i
    refine ⟨z + 2 * w i, by omega, ?_⟩
    unfold evenShift
    rw [ha]
    push_cast
    ring
  · intro j
    refine ⟨univ.image (colFwd (s := s)), card_image_le.trans (by simp), ?_⟩
    rintro a ⟨u, hu⟩
    obtain ⟨z, _, ha⟩ := hu j
    exact ⟨colFwd (u.val j).2, mem_image_of_mem _ (mem_univ _), z, ha⟩

def koNode (x : ℕ) : KNode 8 2 := fun j =>
  (if x.testBit (2*j.val+1) then 1 else 0, if x.testBit (2*j.val) then 1 else 0)

theorem koAMask {k : ℕ} (hk : Nat.testBit 21845 k = true) :
    ∃ i : Fin 8, k = 2 * i.val := by
  have hkr : k < 16 := by
    by_contra! h
    have hl : (21845 : ℕ) < 2 ^ k :=
      lt_of_lt_of_le (by decide : 21845 < (2 : ℕ) ^ 16)
        (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.testBit_eq_false_of_lt hl] at hk
    contradiction
  have hs : ∀ j : Fin 16, Nat.testBit 21845 j.val = true →
      ∃ i : Fin 8, j.val = 2 * i.val := by decide
  exact hs ⟨k, hkr⟩ hk

theorem koPair {x y : ℕ} (h : hasComplement (x ^^^ y) = true) :
    ∃ i, (koNode x i).1 ≠ (koNode y i).1 ∧ (koNode x i).2 = (koNode y i).2 := by
  unfold hasComplement at h
  obtain ⟨k, hk, _⟩ := Nat.exists_most_significant_bit (bne_iff_ne.mp h)
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨hk, hmask⟩ := hk
  obtain ⟨i, rfl⟩ := koAMask hmask
  refine ⟨i, ?_⟩
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
    hmask, Bool.and_eq_true] at hk
  simp only [koNode]
  constructor
  · have hh := hk.1
    rw [Nat.add_comm 1] at hh
    cases h₁ : x.testBit (2*i.val+1) <;> cases h₂ : y.testBit (2*i.val+1) <;>
      simp [h₁, h₂] at hh ⊢
  · have hl := hk.2
    cases h₁ : x.testBit (2*i.val) <;> cases h₂ : y.testBit (2*i.val) <;>
      simp [h₁, h₂] at hl ⊢

theorem koBTwo {u : ℕ} (h : (u &&& (u-1) != 0) = true) :
    ∃ i j, i ≠ j ∧ u.testBit i = true ∧ u.testBit j = true := by
  rw [bne_iff_ne] at h
  have hi : ∃ i, u.testBit i = true := by
    by_contra! hn
    have hz : u = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [hn i]
    exact h (by simp [hz])
  obtain ⟨i, hi⟩ := hi
  by_contra! hn
  have hp : u = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases he : i = j
    · subst j; simp [hi]
    · simp [he, hn i j he hi]
  apply h
  rw [hp, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem koBNode {x y k : ℕ} (h : (spreadDiff (x ^^^ y)).testBit k = true) :
    ∃ i : Fin 8, k = 2*i.val ∧ koNode x i ≠ koNode y i := by
  rw [spreadDiff, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨ho, hm⟩ := h
  obtain ⟨i, rfl⟩ := koAMask hm
  refine ⟨i, rfl, ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1,
    Nat.testBit_xor, Nat.testBit_xor] at ho
  cases h₁ : x.testBit (2*i.val) <;> cases h₂ : y.testBit (2*i.val) <;>
    cases h₃ : x.testBit (2*i.val+1) <;> cases h₄ : y.testBit (2*i.val+1) <;>
    simp [koNode, h₁, h₂, h₃, h₄] at ho ⊢

theorem koDiff {x y : ℕ} (h : (spreadDiff (x ^^^ y) &&& (spreadDiff (x ^^^ y)-1) != 0) = true) :
    ∃ i j, i ≠ j ∧ koNode x i ≠ koNode y i ∧ koNode x j ≠ koNode y j := by
  obtain ⟨k, t, hkt, hk, ht⟩ := koBTwo h
  obtain ⟨i, rfl, hi⟩ := koBNode hk
  obtain ⟨j, rfl, hj⟩ := koBNode ht
  exact ⟨i, j, fun he => hkt (by rw [he]), hi, hj⟩

theorem koFEdge {x y : ℕ} (h : linkedDice x y = true) : kEdge (koNode x) (koNode y) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨koPair ha, koDiff hb⟩

theorem koFList (L : List ℕ) (hp : L.Pairwise (fun x y => linkedDice x y = true)) :
    isK (L.map koNode).toFinset ∧ (L.map koNode).toFinset.card = L.length := by
  have : Std.Symm (fun x y : ℕ => linkedDice x y = true) := by
    constructor
    intro x y h
    unfold linkedDice at h ⊢
    rwa [Nat.xor_comm]
  constructor
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact koFEdge (hp.forall ha hb (fun h => hne (congrArg koNode h)))
  · have hn : (L.map koNode).Nodup := by
      apply List.pairwise_map.mpr
      refine hp.imp (fun {x y} h he => ?_)
      obtain ⟨i, hi, _⟩ := (koFEdge h).1
      exact hi (congrArg Prod.fst (congrFun he i))
    rw [List.toFinset_card_of_nodup hn, List.length_map]

theorem koFull : kFull 8 2 := by
  have h := koFList diceList prove_claim_57.2.2
  exact ⟨_, h.1, h.2.trans prove_claim_57.1⟩

-- L405-411 is Keller's historical conjecture for ALL positive dimensions. This confirms the known eight-dimensional counterexample at L201 and L996. It does not challenge the authors' seven-dimensional result.
-- This uses the same 256 vertices and forward construction as our proof of claim 55 in issue #11070. The universal conjecture fails by instantiation at d=8.
-- [REPAIR] L398-403 uses half-open unit cubes. Unique coverage is exactly disjointness and coverage. The periodic construction is an explicit witness, not a restriction on the universal statement.
theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  obtain ⟨T,⟨ht,_,hf⟩,_⟩ := packForward (by decide) (by decide) koFull
  exact h 8 (by decide) ⟨T,ht,hf⟩

def kpBit (i : Fin 128) (j : Fin 7) := (i.val / 2^j.val)%2

def kpBits (i : Fin 128) (j : Fin 7) : Fin 2 := ⟨kpBit i j, Nat.mod_lt _ (by decide)⟩

theorem kpBitsBij : Function.Bijective kpBits := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro i r h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 7
  · have he : i.val / 2^j % 2 = r.val / 2^j % 2 :=
      congrArg Fin.val (congrFun h (⟨j,hj⟩ : Fin 7))
    simp only [Nat.testBit_eq_decide_div_mod_eq, he]
  · have hd : 128 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ j by omega)
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le hd), Nat.testBit_eq_false_of_lt (r.isLt.trans_le hd)]

theorem kpTransport {s : ℕ} {v : Candidate} (hv : indexed s v)
    (σ : Equiv.Perm (Fin 7)) :
    ∃ w : Candidate, indexed s w ∧ ∀ i r, (∀ j, kpBit i j = kpBit r (σ j)) → w i = v r ∘ σ := by
  let e := Equiv.ofBijective kpBits kpBitsBij
  let a := (e.trans (Equiv.arrowCongr σ (Equiv.refl (Fin 2)))).trans e.symm
  have he (i j) : kpBit (a i) (σ j) = kpBit i j := by
    have hx : e (a i) = e i ∘ σ.symm := by
      simp [a, Equiv.arrowCongr]
    have hval : kpBits (a i) (σ j) = kpBits i j := by
      change e (a i) (σ j) = e i j
      rw [hx, Function.comp_apply, Equiv.symm_apply_apply]
    exact congrArg Fin.val hval
  refine ⟨fun i => v (a i) ∘ σ, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨k,hk,heq⟩ := hv.1 (a i) (σ j)
    change v (a i) (σ j) = s * kpBit (a i) (σ j) + k at heq
    rw [he] at heq
    exact ⟨k,hk,heq⟩
  · intro i r hir
    obtain ⟨⟨j,hj⟩, k,l,hkl,hk,hl⟩ := hv.2 _ _ (a.injective.ne hir)
    refine ⟨⟨σ.symm j, ?_⟩, σ.symm k, σ.symm l, σ.symm.injective.ne hkl, ?_, ?_⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hk
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl
  · intro i r hr
    have heq : a i = r := by
      apply kpBitsBij.1
      funext t
      obtain ⟨j,rfl⟩ := σ.surjective t
      exact Fin.ext ((he i j).trans (hr j))
    exact congrArg (fun k => v k ∘ σ) heq

def kpARotate : Equiv.Perm (Fin 7) := (Equiv.swap 4 5).trans (Equiv.swap 5 6)

theorem kpTurn {s : ℕ} {v : Candidate} (hv : indexed s v) (hh : hardest s v) :
    ∃ w, indexed s w ∧ hardest s w ∧ segment w = turn (segment v) := by
  obtain ⟨w, hw, ht⟩ := kpTransport hv kpARotate
  refine ⟨w, hw, ?_, ?_⟩
  · obtain ⟨h₀, h₁, h₃, h₁₉, h₃₅, h₆₇⟩ := hh
    unfold hardest
    rw [ht 0 0 (by decide), ht 1 1 (by decide), ht 3 3 (by decide),
      ht 19 67 (by decide), ht 35 19 (by decide), ht 67 35 (by decide),
      h₀, h₁, h₃, h₁₉, h₃₅, h₆₇]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl
  · unfold Audit.A2694.segment
    rw [ht 2 2 (by decide)]
    rfl

theorem kpSort {s : ℕ} {v : Candidate} (hv : indexed s v) (hh : hardest s v) :
    ∃ w, indexed s w ∧ hardest s w ∧ w 2 2 ≤ w 2 3 := by
  rcases le_total (v 2 2) (v 2 3) with h | h
  · exact ⟨v, hv, hh, h⟩
  obtain ⟨w, hw, ht⟩ := kpTransport hv (Equiv.swap 2 3)
  refine ⟨w, hw, ?_, ?_⟩
  · obtain ⟨h₀, h₁, h₃, h₁₉, h₃₅, h₆₇⟩ := hh
    unfold hardest
    rw [ht 0 0 (by decide), ht 1 1 (by decide), ht 3 3 (by decide),
      ht 19 19 (by decide), ht 35 35 (by decide), ht 67 67 (by decide),
      h₀, h₁, h₃, h₁₉, h₃₅, h₆₇]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl
  · rw [ht 2 2 (by decide)]
    exact h

def kpBLabel (j : Fin 7) := if j.val < 4 then 1 else 2

def kpBPerm (s : ℕ) (v : Candidate) (j : Fin 7) : Equiv.Perm ℕ :=
  let x := v 2 j % s
  if 2 ≤ j.val ∧ kpBLabel j ≤ x then Equiv.swap x (kpBLabel j) else Equiv.refl _

theorem kpBRange {s : ℕ} (hs : 3 ≤ s) (v : Candidate) (j : Fin 7) {k : ℕ} (hk : k < s) :
    kpBPerm s v j k < s := by
  have hx := Nat.mod_lt (v 2 j) (show 0 < s by omega)
  have ht : kpBLabel j < s := by unfold kpBLabel; split <;> omega
  unfold kpBPerm
  dsimp only
  split
  · rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  · exact hk

def kpBTr (s : ℕ) (p : Equiv.Perm ℕ) (x : ℕ) :=
  if x < s then p x else s + p (x-s)

theorem kpBTrAdd {s x : ℕ} (p : Equiv.Perm ℕ) (hx : x < s) :
    kpBTr s p x + s = kpBTr s p (x+s) := by
  simp [kpBTr, hx, Nat.add_comm]

theorem kpBNe {s : ℕ} {p : Equiv.Perm ℕ} (hp : ∀ k < s, p k < s)
    {x y : ℕ} (hne : x ≠ y) : kpBTr s p x ≠ kpBTr s p y := by
  unfold kpBTr
  split_ifs with hx hy hy
  · exact p.injective.ne hne
  · have := hp x hx
    omega
  · have := hp y hy
    omega
  · intro h
    have := p.injective (Nat.add_left_cancel h)
    omega

def kpBNew (s : ℕ) (v : Candidate) : Candidate :=
  fun i j => kpBTr s (kpBPerm s v j) (v i j)

theorem kpBIndex {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hv : indexed s v) :
    indexed s (kpBNew s v) := by
  have hlo (i : Fin 128) (j : Fin 7) : kpBit i j = 0 ∨ kpBit i j = 1 := by
    unfold kpBit
    omega
  have hb (i : Fin 128) (j : Fin 7) : v i j < s + s := by
    obtain ⟨k,hk,h⟩ := hv.1 i j
    change v i j = s * kpBit i j + k at h
    rcases hlo i j with he | he <;> simp [he] at h <;> omega
  constructor
  · intro i j
    obtain ⟨k,hk,h⟩ := hv.1 i j
    refine ⟨kpBPerm s v j k, kpBRange hs v j hk, ?_⟩
    change v i j = s * kpBit i j + k at h
    change kpBTr _ _ (v i j) = s * kpBit i j + _
    rw [h]
    rcases hlo i j with he | he
    · simp [he, kpBTr, hk]
    · simp [he, kpBTr, Nat.not_lt.mpr (Nat.le_add_right s k)]
  · intro i l hil
    obtain ⟨⟨a,ha⟩, b,c,hbc,hb',hc'⟩ := hv.2 i l hil
    refine ⟨⟨a, ?_⟩, b,c,hbc, kpBNe (fun _ => kpBRange hs v b) hb',
      kpBNe (fun _ => kpBRange hs v c) hc'⟩
    unfold kpBNew
    rcases ha with h | h
    · left
      rw [← h]
      exact kpBTrAdd _ (by have := hb l a; omega)
    · right
      rw [← h]
      exact kpBTrAdd _ (by have := hb i a; omega)

theorem kpBFix {s : ℕ} (hs : 3 ≤ s) (v : Candidate) (j : Fin 7) (x : ℕ)
    (h : j.val < 2 ∨ x = 0 ∨ x = s ∨ (4 ≤ j.val ∧ (x = 1 ∨ x = s+1))) :
    kpBTr s (kpBPerm s v j) x = x := by
  have hfix (k : ℕ) (hk : j.val < 2 ∨ k < kpBLabel j) : kpBPerm s v j k = k := by
    unfold kpBPerm
    dsimp only
    split
    · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    · rfl
  have h0 : 0 < kpBLabel j := by unfold kpBLabel; split <;> decide
  rcases h with hj | rfl | rfl | ⟨hj, h'⟩
  · unfold kpBTr
    split <;> rw [hfix _ (.inl hj)]
    omega
  · simp [kpBTr, show 0 < s by omega, hfix 0 (.inr h0)]
  · simp [kpBTr, hfix 0 (.inr h0)]
  · have h1 : 1 < kpBLabel j := by simp [kpBLabel, Nat.not_lt.mpr hj]
    rcases h' with rfl | rfl <;> simp [kpBTr, show 1 < s by omega, hfix 1 (.inr h1)]

theorem kpBHard {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hh : hardest s v) :
    hardest s (kpBNew s v) := by
  obtain ⟨h0,h1,h3,h19,h35,h67⟩ := hh
  unfold hardest
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext j <;>
    simp only [kpBNew, h0,h1,h3,h19,h35,h67] <;>
    apply kpBFix hs <;> fin_cases j <;> simp

theorem kpBSeg {s : ℕ} {v : Candidate} (hv : indexed s v) (j : Fin 7) (hj : 2 ≤ j.val) :
    kpBNew s v 2 j = min (v 2 j) (kpBLabel j) := by
  have hb : ∀ a : Fin 7, 2 ≤ a.val → kpBit 2 a = 0 := by decide
  obtain ⟨k, hk, he⟩ := hv.1 2 j
  change v 2 j = s * kpBit 2 j + k at he
  rw [hb j hj, mul_zero, zero_add] at he
  have hl : v 2 j < s := he ▸ hk
  simp only [kpBNew, kpBTr, ite_eq_left hl, kpBPerm, Nat.mod_eq_of_lt hl, hj, true_and]
  split
  · rw [Equiv.swap_apply_left, min_eq_right (by assumption)]
  · rw [Equiv.refl_apply, min_eq_left (by omega)]

theorem kpNormalize {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hv : indexed s v)
    (hh : hardest s v) (h : v 2 2 ≤ v 2 3) :
    ∃ w, indexed s w ∧ hardest s w ∧ choice2 (segment w) := by
  refine ⟨kpBNew s v, kpBIndex hs hv, kpBHard hs hh, ?_⟩
  simp [choice2, Audit.A2694.segment]
  rw [kpBSeg hv 2 (by decide), kpBSeg hv 3 (by decide), kpBSeg hv 4 (by decide),
    kpBSeg hv 5 (by decide), kpBSeg hv 6 (by decide)]
  norm_num [kpBLabel]
  omega

def kpCFirst : Finset (ℕ × ℕ) := {(0,0), (0,1), (1,1)}

def kpCLast : Finset (ℕ × ℕ × ℕ) :=
  (range 3 ×ˢ range 3 ×ˢ range 3).filter (fun t =>
    (t.1 ≤ t.2.1 ∧ t.1 < t.2.2) ∨ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))

def kpCNode (t : (ℕ × ℕ) × ℕ × ℕ × ℕ) : Node 5 :=
  ![t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2]

theorem kpCInject : Function.Injective kpCNode := by
  rintro ⟨⟨a, b⟩, c, d, e⟩ ⟨⟨f, g⟩, h, i, j⟩ he
  have ha := congrFun he 0
  have hb := congrFun he 1
  have hc := congrFun he 2
  have hd := congrFun he 3
  have hh := congrFun he 4
  simp [kpCNode] at ha hb hc hd hh
  simp [ha, hb, hc, hd, hh]

theorem kpCMem (u : Node 5) :
    u ∈ (kpCFirst ×ˢ kpCLast).image kpCNode ↔
      choice2 u ∧ ((u 2 ≤ u 3 ∧ u 2 < u 4) ∨ (u 2 = u 3 ∧ u 3 = u 4)) := by
  rw [mem_image]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c,d,e⟩, ht, rfl⟩
    simp [choice2, kpCNode, kpCFirst, kpCLast] at ht ⊢
    tauto
  · intro h
    refine ⟨((u 0, u 1),u 2,u 3,u 4), ?_, ?_⟩
    · simp [choice2, kpCFirst, kpCLast] at h ⊢
      tauto
    · ext k
      fin_cases k <;> rfl

theorem kpClasses : ∃ R : Finset (Node 5), R.card = 33 ∧ (∀ u ∈ R, choice2 u) ∧
    ∀ u, choice2 u → ∃! v, v ∈ R ∧ (v = u ∨ v = turn u ∨ v = turn (turn u)) := by
  refine ⟨(kpCFirst ×ˢ kpCLast).image kpCNode, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ kpCInject, card_product, show kpCFirst.card = 3 by decide,
      show kpCLast.card = 11 by decide]
  · intro u hu
    exact ((kpCMem u).mp hu).1
  intro u hu
  apply existsUnique_of_exists_of_unique
  · have h : u ∈ (kpCFirst ×ˢ kpCLast).image kpCNode ∨
        turn u ∈ (kpCFirst ×ˢ kpCLast).image kpCNode ∨
        turn (turn u) ∈ (kpCFirst ×ˢ kpCLast).image kpCNode := by
      rw [kpCMem, kpCMem, kpCMem]
      have ht (w : Node 5) (hw : choice2 w) : choice2 (turn w) := by
        simp [turn, choice2] at hw ⊢
        tauto
      simp only [hu, ht u hu, ht _ (ht u hu), true_and]
      simp [turn]
      omega
    rcases h with h|h|h
    · exact ⟨u,h,Or.inl rfl⟩
    · exact ⟨turn u,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨turn (turn u),h,Or.inr (Or.inr rfl)⟩
  · rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    have h₁ := ((kpCMem _).mp hv).2
    have h₂ := ((kpCMem _).mp hw).2
    clear hv hw hu
    by_cases h : u 2 = u 3 ∧ u 3 = u 4
    · have ht : turn u = u := by
        ext k
        fin_cases k <;> simp [turn, h.1, h.2]
      simp only [ht, or_self] at hv' hw'
      exact hv'.trans hw'.symm
    rcases hv' with rfl|rfl|rfl <;> rcases hw' with rfl|rfl|rfl <;> try rfl
    all_goals simp [turn] at h₁ h₂
    all_goals omega

-- [REPAIR] L868-870 concerns the specified row and column symmetries. The 33 representatives are for the stated normalization and cyclic shifts, not for any additional symmetries of individual completions.
-- [REPAIR] The counting argument is independent of a full clique. We separately verify that the symmetry maps preserve every indexed candidate, including the six fixed rows.
theorem prove_claim_51 : claim_51 := by
  refine ⟨?_, kpClasses, by decide⟩
  intro s hs
  refine ⟨?_, fun _ hv hh => kpTurn hv hh⟩
  rintro ⟨v,hv,hh⟩
  obtain ⟨w,hw,hh',hsort⟩ := kpSort hv hh
  exact kpNormalize hs hw hh' hsort

end Sub.S11072
