import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10948

open Audit.A2694 Finset
open scoped Classical

theorem sepK {d : ℕ} (hd : 1 ≤ d) {T : Set (VecR d)} (ht : tiles T) {x y : VecR d}
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) : ∃ i, x i ≠ y i ∧ residueEq (x i) (y i) := by
  by_contra fail
  push Not at fail
  have aux (s : Finset (Fin d)) (U : Set (VecR d)) (u : VecR d) (hu : tiles U)
      (hu₁ : u ∈ U) (hu₂ : y ∈ U) (hne : u ≠ y)
      (hn : ∀ j ∈ s, u j ≠ y j → ¬ residueEq (u j) (y j))
      (hc : ∀ j ∉ s, |u j - y j| < 1) : False := by
    induction s using Finset.induction_on generalizing U u with
    | empty =>
      have ds : Disjoint (boxAt u) (boxAt y) := by
        rw [Set.disjoint_left]
        exact fun z hz hz' => hne ((hu z).unique ⟨hu₁, hz⟩ ⟨hu₂, hz'⟩)
      obtain ⟨j, hj⟩ := (prove_claim_2 d hd u y).mp ds
      exact hj.not_gt (hc j (notMem_empty _))
    | @insert i s hi ih =>
      by_cases eq : u i = y i
      · refine ih U u hu hu₁ hu₂ hne (fun j hj => hn j (mem_insert_of_mem hj)) ?_
        intro j hj
        by_cases hji : j = i
        · simp [hji, eq]
        · exact hc j (by simp [hji, hj])
      let b := y i + 1/2 - u i
      let v := stepBy i b u
      have vi : v i = y i + 1/2 := by simp [v, stepBy, b]
      have vj (j) (hj : j ≠ i) : v j = u j := by simp [v, stepBy, hj]
      have notres : ¬ residueEq (y i) (u i) := by
        rintro ⟨z, hz⟩
        exact hn i (mem_insert_self _ _) eq ⟨-z, by push_cast; linarith⟩
      refine ih (replaceT U i (u i) b) v (prove_claim_4 d hd U hu (u i) b i).1
        (Or.inr ⟨u, ⟨hu₁, 0, by simp⟩, rfl⟩) (Or.inl ⟨hu₂, notres⟩) ?_ ?_ ?_
      · intro he
        rw [he] at vi
        linarith
      · intro j hj
        rw [vj j (by rintro rfl; exact hi hj)]
        exact hn j (mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · rw [hji, vi, abs_lt]
          constructor <;> linarith
        · rw [vj j hji]
          exact hc j (by simp [hji, hj])
  exact aux univ T x ht hx hy ne (fun j _ => fail j) (by simp)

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

theorem packBackLocal {d s : ℕ} (hd : 1 ≤ d) {T : Set (VecR d)} (ht : tiles T)
    (hf : freeT T) (disc : ∀ i : Fin d, ∃ U : Finset ℝ, U.card ≤ s ∧
      ∀ w : KWord d, ∃ b ∈ U, residueEq (corner ht (fun j => (w j).val) i) b) :
    kFull d s := by
  let point (w : KWord d) : VecR d := fun j => (w j).val
  let a (w : KWord d) := corner ht (point w)
  have mem (w : KWord d) : a w ∈ T := (atCorner ht (point w)).1
  have ceilA (w : KWord d) (i : Fin d) : ⌈a w i⌉ = ((w i).val : ℤ) := by
    have h : a w i ≤ ((w i).val : ℝ) ∧ ((w i).val : ℝ) < a w i + 1 :=
      (atCorner ht (point w)).2 i
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    exact ⟨by linarith [h.2], h.1⟩
  choose U size covers using disc
  let V (i : Fin d) := (U i).image Int.fract
  have bound (i : Fin d) : Fintype.card ↥(V i) ≤ s := by
    rw [Fintype.card_coe]
    exact Finset.card_image_le.trans (size i)
  let code (i : Fin d) : ↥(V i) ↪ Fin s :=
    (Fintype.equivFin ↥(V i)).toEmbedding.trans (Fin.castLEEmb (bound i))
  have inside (w : KWord d) (i : Fin d) : Int.fract (a w i) ∈ V i := by
    obtain ⟨b, hb, z, hz⟩ := covers i w
    change a w i = b + z at hz
    exact Finset.mem_image.mpr ⟨b, hb, by rw [hz, Int.fract_add_intCast]⟩
  let f (w : KWord d) : KNode d s :=
    fun i => (w i, code i ⟨Int.fract (a w i), inside w i⟩)
  have inj : Function.Injective f := by
    intro u v h
    exact funext fun i => congrArg Prod.fst (congrFun h i)
  have recov (u v : KWord d) (i : Fin d) (h : f u i = f v i) : a u i = a v i := by
    have bit : u i = v i := congrArg Prod.fst h
    have eq : Int.fract (a u i) = Int.fract (a v i) :=
      congrArg Subtype.val ((code i).injective (congrArg Prod.snd h))
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp eq
    have ce := ceilA u i
    rw [sub_eq_iff_eq_add'.mp hz, Int.ceil_add_intCast, ceilA, bit] at ce
    have hz0 : z = 0 := by omega
    simpa [hz0, sub_eq_zero] using hz
  refine ⟨univ.image f, ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    have diff : a u ≠ a v := by
      intro he
      apply ne
      apply congrArg f
      funext i
      have ce := ceilA u i
      rw [he, ceilA] at ce
      omega
    obtain ⟨i, hne, z, hz⟩ := sepK hd ht (mem u) (mem v) diff
    have ce := ceilA u i
    rw [hz, Int.ceil_add_intCast, ceilA] at ce
    have nz : z ≠ 0 := by
      intro h
      apply hne
      simpa [h] using hz
    have dist : |a u i - a v i| = 1 := by
      rcases (show z = -1 ∨ z = 1 by omega) with h | h <;> rw [hz, h] <;> norm_num
    constructor
    · refine ⟨i, ?_, ?_⟩
      · change u i ≠ v i
        omega
      · apply congrArg (code i)
        apply Subtype.ext
        change Int.fract (a u i) = Int.fract (a v i)
        rw [hz, Int.fract_add_intCast]
    · have rest : ∃ j, i ≠ j ∧ f u j ≠ f v j := by
        by_contra! hr
        apply hf _ (mem u) _ (mem v)
        exact ⟨i, dist, fun j hj => recov u v j (hr j hj.symm)⟩
      obtain ⟨j, hij, hj⟩ := rest
      exact ⟨i, j, hij, fun h => hne (recov u v i h), hj⟩
  · rw [card_image_of_injective _ inj, card_univ]
    simp [KWord]

theorem packBack {d s : ℕ} (hd : 1 ≤ d) {T : Set (VecR d)} (ht : tiles T)
    (hf : freeT T) (disc : sDiscrete s T) : kFull d s := by
  apply packBackLocal hd ht hf
  intro i
  obtain ⟨U, size, covers⟩ := disc i
  exact ⟨U, size, fun w => covers _ (atCorner ht (fun j => (w j).val)).1⟩

-- [REPAIR] Parameters d,s are positive integers for tilings and graph alphabets. A digit is encoded by (half,color), corresponding to s*half + color in L198. Opposite halves with equal color differ by exactly s.
-- [REPAIR] PROOF_COMPLETION: for L1531 we use a separation argument and fractional parts in one direction, and parity of the integer translates to prove coverage and uniqueness in the other. The face-free requirement in the statement is used in both directions.
theorem prove_claim_16 : claim_16 := by
  intro d s hd hs
  refine ⟨packForward hd hs, ?_⟩
  rintro ⟨T, ⟨ht, _, hf⟩, disc⟩
  exact packBack hd ht hf disc

-- [REPAIR] PROOF_COMPLETION: L453 uses periodic reduction. For arbitrary tilings we need only the finitely many residues at the binary points, and then use the forward construction to get a periodic tiling.
theorem prove_claim_7 : claim_7 := by
  have corr (d : ℕ) (hd : 1 ≤ d) :
      (∃ T : Set (VecR d), perFree T) ↔ kFull d (2^(d-1)) := by
    constructor
    · rintro ⟨T, ht, hp, hf⟩
      exact packBack hd ht hf (prove_claim_6 d hd T ht hp)
    · intro h
      obtain ⟨T,hT,_⟩ := packForward hd (Nat.one_le_pow _ _ (by decide)) h
      exact ⟨T,hT⟩
  refine ⟨corr, ?_⟩
  constructor
  · intro he h
    obtain ⟨T, ht, _, hf⟩ := (corr 7 (by decide)).mpr h
    exact he ⟨T,ht,hf⟩
  · rintro no ⟨T, ht, hf⟩
    have short : kFull 7 (2^7) := by
      apply packBackLocal (by decide) ht hf
      intro i
      let r := fun w : KWord 7 => corner ht (fun j => (w j).val) i
      refine ⟨univ.image r, card_image_le.trans ?_, ?_⟩
      · rw [card_univ]
        simp [KWord]
      · intro w
        exact ⟨r w,mem_image_of_mem r (mem_univ w),0,by simp [r]⟩
    obtain ⟨U,hU,_⟩ := packForward (by decide) (by decide) short
    exact no ((corr 7 (by decide)).mp ⟨U,hU⟩)

def upColorK {s : ℕ} (b : Fin 2) (k : Fin s) : Fin (2*s) :=
  finProdFinEquiv (b,k)

def upNodeK {n s : ℕ} (hs : 1 ≤ s) (b : Fin 2) (x : KNode n s) : KNode (n+1) (2*s) :=
  Fin.cons (b, (⟨0, by omega⟩ : Fin (2*s)))
    (fun i : Fin n => ((x i).1, upColorK b (x i).2))

theorem upSameK {n s : ℕ} (hs : 1 ≤ s) (b : Fin 2) {x y : KNode n s} (h : kEdge x y) :
    kEdge (upNodeK hs b x) (upNodeK hs b y) := by
  have lift (i : Fin n) (hi : x i ≠ y i) : upNodeK hs b x i.succ ≠ upNodeK hs b y i.succ := by
    simpa [upNodeK, upColorK, Prod.ext_iff] using hi
  obtain ⟨⟨i, bi, ci⟩, j, k, hne, hj, hk⟩ := h
  refine ⟨⟨i.succ, ?_⟩, j.succ, k.succ, Fin.succ_injective _ |>.ne hne, lift j hj, lift k hk⟩
  simp [upNodeK, ci, bi]

theorem upDiffK {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) {b c : Fin 2} (h : b ≠ c)
    (x y : KNode n s) : kEdge (upNodeK hs b x) (upNodeK hs c y) := by
  let j : Fin n := ⟨0,hn⟩
  refine ⟨⟨0,?_⟩, 0, j.succ, (Fin.succ_ne_zero j).symm, ?_, ?_⟩ <;>
    simp [upNodeK, upColorK, h]

theorem upFullK {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (h : kFull n s) :
    kFull (n+1) (2*s) := by
  obtain ⟨K, hk, sz⟩ := h
  let U : Finset (Fin 2 × KNode n s) := univ ×ˢ K
  let f := fun p : Fin 2 × KNode n s => upNodeK hs p.1 p.2
  have adj : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → kEdge (f p) (f q) := by
    rintro ⟨b,x⟩ hx ⟨c,y⟩ hy ne
    by_cases hbc : b = c
    · subst c
      exact upSameK hs b (hk x (mem_product.mp hx).2 y (mem_product.mp hy).2
        (fun e => ne (by rw [e])))
    · exact upDiffK hn hs hbc x y
  refine ⟨U.image f, ?_, ?_⟩
  · intro a ha b hb ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact adj p hp q hq (fun e => ne (congrArg _ e))
  · have inj : Set.InjOn f U := by
      intro p hp q hq eq
      by_contra ne
      obtain ⟨i, hi, _⟩ := (adj p hp q hq ne).1
      exact hi (by rw [eq])
    rw [card_image_iff.mpr inj]
    simp [U, sz, pow_succ, mul_comm]

-- [REPAIR] PROOF_COMPLETION: L201 states the propagation. The extra bit labels two layers, and is also recorded in every old color to keep at least two differing coordinates.
theorem prove_claim_22 : claim_22 := by
  intro n s hn hs h d hd
  have ex : ∃ t, 1 ≤ t ∧ kFull d t := by
    induction d, hd using Nat.le_induction with
    | base => exact ⟨s,hs,h⟩
    | succ m hm ih =>
      obtain ⟨t,ht,w⟩ := ih
      exact ⟨2*t,by omega,upFullK (hn.trans hm) ht w⟩
  obtain ⟨t,ht,w⟩ := ex
  obtain ⟨T, ⟨a, _, c⟩, _⟩ := packForward (hn.trans hd) ht w
  exact fun p => p ⟨T,a,c⟩

end Sub.S10948
