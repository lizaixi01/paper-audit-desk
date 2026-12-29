import Mathlib
import Audit.A3004
import Audit.A3004s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s24

open Audit.A3004 Audit.A3004s24
variable {n k : ℕ}

private def fillTable (c : MagogTrapCell n k → ℕ) (i j : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ i + j ≤ n+1 then c ⟨(i,j),h⟩ else 0

private def readTable (c : ℕ → ℕ → ℕ) (p : MagogTrapCell n k) : ℕ :=
  c p.1.1 p.1.2

private theorem fillEntry (c : MagogTrapCell n k → ℕ)
    (i j : ℕ) (h : 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ i + j ≤ n+1) :
    fillTable c i j = c ⟨(i,j),h⟩ := dif_pos h

private theorem fillOK (c : MagogTrapCell n k → ℕ)
    (h : IsMagogTrapezoid n k c) : IsMagog k n (fillTable c) := by
  constructor
  · intro i j hi hik hj hsum
    have v : 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ i + j ≤ n+1 := by omega
    rw [fillEntry c i j v]
    have hh := h.1 ⟨(i,j),v⟩
    refine ⟨hh.1,hh.2,?_,?_⟩
    · intro ht
      rw [fillEntry c i (j+1) (by omega)]
      exact h.2.2 i j hi hik hj (by omega)
    · intro hl ht
      rw [fillEntry c (i+1) j (by omega)]
      exact h.2.1 i j hi hl hj (by omega)
  · intro i j hh
    exact dif_neg (by omega)

private theorem readOK (c : ℕ → ℕ → ℕ)
    (h : IsMagog k n c) : IsMagogTrapezoid n k (readTable c) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨i,j⟩,hi,hik,hj,ht⟩
    change 1 ≤ i at hi
    change i ≤ k at hik
    change 1 ≤ j at hj
    change i + j ≤ n+1 at ht
    have r := h.1 i j hi hik hj (by omega)
    exact ⟨r.1,r.2.1⟩
  · intro i j hi hik hj ht
    exact (h.1 i j hi (by omega) hj (by omega)).2.2.2 hik (by omega)
  · intro i j hi hik hj ht
    exact (h.1 i j hi hik hj (by omega)).2.2.1 (by omega)

private def agrees (a : Fin k → ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ i, (a i : ℤ) = b (i.val+1)

private theorem unpackCount (hk : 1 ≤ k) (hn : k ≤ n)
    {a : Fin k → ℕ} {b : ℕ → ℤ} (e : agrees a b) :
    magogB k hk n a = (Bk k n b : ℤ) := by
  rw [magogB,dif_pos hn,Bk]
  apply congrArg (fun m : ℕ => (m : ℤ))
  unfold Set.ncard
  apply Nat.card_congr
  refine ⟨fun c => ⟨fillTable c.val,fillOK _ c.property.1,?_⟩,
    fun c => ⟨readTable c.val,readOK _ c.property.1,?_⟩,?_,?_⟩
  · intro i hi hik
    let j : Fin k := ⟨i-1,by omega⟩
    have e₁ : j.val+1 = i := by dsimp [j]; omega
    rw [← e₁,fillEntry _ _ _ (by omega)]
    rw [← e j, ← c.property.2 j]
    have e₃ : n+1-(j.val+1) = n-j.val := by omega
    apply congrArg (fun p : MagogTrapCell n k => (c.val p : ℤ))
    apply Subtype.ext
    exact Prod.ext rfl e₃
  · intro j
    have t := c.property.2 (j.val+1) (by omega) (by omega)
    rw [← e j,show n+1-(j.val+1) = n-j.val by omega] at t
    exact Int.ofNat_injective t
  · intro c
    apply Subtype.ext
    funext p
    exact fillEntry _ _ _ p.2
  · intro c
    apply Subtype.ext
    funext i j
    change fillTable (readTable (k := k) (n := n) c.val) i j = c.val i j
    unfold fillTable
    split
    · rfl
    · exact (c.property.1.2 i j (by omega)).symm

private def asList (a : Fin k → ℕ) (j : ℕ) : ℤ :=
  if hj : 1 ≤ j ∧ j ≤ k then (a ⟨j-1,by omega⟩ : ℤ) else 0

private theorem agreesList (a : Fin k → ℕ) : agrees a (asList a) := by
  intro i
  unfold asList
  rw [dif_pos (by omega)]
  rfl

private theorem getNat {b : ℕ → ℤ} (h : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ b j) :
    agrees (fun i : Fin k => (b (i.val+1)).toNat) b := by
  intro i
  exact Int.toNat_of_nonneg (h _ (by omega) (by omega))

private theorem atRow {a : Fin k → ℕ} {b : ℕ → ℤ} (e : agrees a b)
    (i : ℕ) (hi : 1 ≤ i) (h : i ≤ k) : b i = (a ⟨i-1,by omega⟩ : ℤ) := by
  rw [e]
  simp only
  rw [Nat.sub_add_cancel hi]

private theorem barIff (hk : 1 ≤ k) {a : Fin k → ℕ} {b : ℕ → ℤ} (e : agrees a b) :
    InMagogBar k n a ↔ InOverlineLand k n b := by
  have first := e ⟨0,by omega⟩
  have last := atRow e k hk le_rfl
  constructor
  · rintro ⟨_,hn,ho,hm⟩
    refine ⟨hk,hn,?_,?_,?_⟩
    · have := ho hk
      change (a ⟨0,hk⟩ : ℤ) = b 1 at first
      omega
    · intro i hi hi'
      have y := atRow e i hi (by omega)
      have x := e ⟨i,hi'⟩
      have h := hm ⟨i-1,by omega⟩ (by simp only;omega)
      simp only [Nat.sub_add_cancel hi] at h
      simp only at x
      omega
    · omega
  · rintro ⟨_,hn,ho,hm,_⟩
    refine ⟨hk,hn,fun h => ?_,?_⟩
    · change (a ⟨0,hk⟩ : ℤ) = b 1 at first
      omega
    · intro i hi
      have x := hm (i.val+1) (by omega) hi
      rw [← e i,← e ⟨i.val+1,hi⟩] at x
      omega

private def embedRow (k : ℕ) : Fin k ↪ ℕ :=
  ⟨fun i => i.val+1,fun i j h => Fin.ext (Nat.add_right_cancel h)⟩

private theorem sumEq (hk : 1 ≤ k) (hn : k < n)
    {a : Fin k → ℕ} {b : ℕ → ℤ} (e : agrees a b) (hp : ∀ i, 1 ≤ a i) :
    (∑ S : Finset (Fin k), (-1 : ℤ)^S.card * magogB k hk n (shiftSub a S)) =
      ∑ T ∈ (Finset.Icc 1 k).powerset, (-1 : ℤ)^T.card *
        (Bk k n (fun i => if i ∈ T then b i - 1 else b i) : ℤ) := by
  refine Finset.sum_bij (fun S _ => S.map (embedRow k)) ?_
    (fun S _ T _ h => Finset.map_injective _ h) ?_ ?_
  · intro S _
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,j.isLt⟩
  · intro T hT
    let S := Finset.univ.filter fun i : Fin k => i.val+1 ∈ T
    refine ⟨S,Finset.mem_univ _,?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp hT hi)
      let j : Fin k := ⟨i-1,by omega⟩
      have h : j.val+1 = i := Nat.sub_add_cancel ha
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h.symm ▸ hi⟩,h⟩
  · intro S _
    rw [Finset.card_map]
    apply congrArg (fun z : ℤ => (-1 : ℤ)^S.card * z)
    apply unpackCount hk hn.le
    intro i
    have h : i.val+1 ∈ S.map (embedRow k) ↔ i ∈ S := by
      change embedRow k i ∈ S.map (embedRow k) ↔ _
      simp
    simp only [shiftSub,h,← e i]
    split <;> have := hp i <;> omega

private def validRows (k n : ℕ) (b : ℕ → ℤ) :=
  ∀ i, 1 ≤ i → i ≤ k → 1 ≤ b i ∧ b i ≤ n ∧ (i < k → b (i+1) ≤ b i)

private theorem validIff (hk : 1 ≤ k) {a : Fin k → ℕ} {b : ℕ → ℤ} (e : agrees a b) :
    validRows k n b ↔
    a ⟨0,hk⟩ ≤ n ∧ (∀ i, 1 ≤ a i) ∧
      (∀ i : Fin k, (hi : i.val+1 < k) → a ⟨i.val+1,hi⟩ ≤ a i) := by
  constructor
  · intro h
    have upper := (h 1 le_rfl hk).2.1
    rw [← e ⟨0,hk⟩] at upper
    refine ⟨by omega,fun i => ?_,fun i hi => ?_⟩
    · have lo := (h (i.val+1) (by omega) i.isLt).1
      rw [← e i] at lo
      omega
    · have sub := (h (i.val+1) (by omega) i.isLt).2.2 hi
      rw [← e i,← e ⟨i.val+1,hi⟩] at sub
      omega
  · rintro ⟨ho,hp,hm⟩
    have sub : ∀ i, 1 ≤ i → i < k → b (i+1) ≤ b i := by
      intro i hi h
      rw [← e ⟨i,h⟩,atRow e i hi h.le]
      have q := hm ⟨i-1,by omega⟩ (by simp only;omega)
      simp only [Nat.sub_add_cancel hi] at q
      omega
    have le : ∀ i, 1 ≤ i → i ≤ k → b i ≤ n := by
      intro i
      induction i with
      | zero => omega
      | succ j ih =>
        intro hi hj
        by_cases hz : j = 0
        · subst j
          rw [← e ⟨0,hk⟩]
          omega
        · exact (sub j (by omega) hj).trans (ih (by omega) (by omega))
    intro i hi hi'
    refine ⟨?_,le i hi hi',sub i hi⟩
    rw [atRow e i hi hi']
    exact_mod_cast hp _

private theorem negativeEmpty {b : ℕ → ℤ} {i : ℕ} (hi : 1 ≤ i) (hk : i ≤ k)
    (neg : b i < 0) : Bk k n b = 0 := by
  unfold Bk
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨c,_,ha⟩
  have q := ha i hi hk
  omega

private theorem countEmptyRows (b : ℕ → ℤ) : Bk 0 n b = 1 := by
  let T := {c : ℕ → ℕ → ℕ // IsMagog 0 n c ∧
    ∀ i, 1 ≤ i → i ≤ 0 → (c i (n+1-i) : ℤ) = b i}
  have ne : Nonempty T := ⟨⟨fun _ _ => 0,by simp [IsMagog]; constructor <;> intros <;> omega⟩⟩
  have eq : Subsingleton T := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    funext i j
    exact (x.property.1.2 i j (by omega)).trans (y.property.1.2 i j (by omega)).symm
  exact Nat.card_unique (α := T)

private theorem toBar {b : ℕ → ℤ} (h : InOverlineLand k n b) :
    Bk k n b = 0 ∨ ∃ a, agrees (k := k) a b ∧ InMagogBar k n a := by
  by_cases hc : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ b j
  · have e := getNat hc
    exact Or.inr ⟨_,e,(barIff h.1 e).mpr h⟩
  · push Not at hc
    obtain ⟨j,hj,hk,hb⟩ := hc
    exact Or.inl (negativeEmpty hj hk hb)

private theorem lastEq (hk : 1 ≤ k) {a : Fin k → ℕ} {b : ℕ → ℤ}
    (e : agrees a b) :
    (if a ⟨k-1,by omega⟩ = 1 then (1 : ℤ) else 0) = deltaZ (b k) 1 := by
  unfold deltaZ
  rw [atRow e k hk le_rfl]
  simp

private theorem removeLast (hk : 2 ≤ k) {a : Fin k → ℕ} {b : ℕ → ℤ}
    (e : agrees a b) :
    magogB (k-1) (by omega) k (fun i : Fin (k-1) => a ⟨i.val,by omega⟩) =
      (Bk (k-1) k b : ℤ) := by
  apply unpackCount (by omega) (by omega)
  intro i
  exact e ⟨i.val,by omega⟩

private theorem baseValues (h : MagogRecSystem magogB)
    {b : ℕ → ℤ} (hb : InOverlineLand 1 1 b) :
    (Bk 1 1 b : ℤ) = deltaZ (b 1) 1 := by
  have e : agrees (k := 1) (fun i => (b (i.val+1)).toNat) b := by
    apply getNat
    intro j hj hj'
    rw [show j = 1 by omega]
    exact hb.2.2.2.2
  rw [← unpackCount le_rfl le_rfl e,← lastEq le_rfl e]
  exact h.2.2.2.2.2 _ ((barIff le_rfl e).mpr hb)

private theorem lastValues (h : MagogRecSystem magogB) (hk : 1 ≤ k)
    {b : ℕ → ℤ} (hb : InOverlineLand k k b) :
    (Bk k k b : ℤ) = (Bk (k-1) k b : ℤ) * deltaZ (b k) 1 := by
  by_cases hy : k = 1
  · subst k
    rw [show 1-1 = (0 : ℕ) from rfl,countEmptyRows]
    simpa only [Nat.cast_one,one_mul] using baseValues h hb
  have ht : 2 ≤ k := by omega
  by_cases hc : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ b j
  · have e := getNat hc
    rw [← unpackCount hk le_rfl e,← removeLast ht e,← lastEq hk e]
    exact h.2.2.2.2.1 k ht _ ((barIff hk e).mpr hb)
  · push Not at hc
    obtain ⟨i,hi,hi',hneg⟩ := hc
    have bottom : 0 ≤ b k := hb.2.2.2.2
    have lt : i < k := lt_of_le_of_ne hi' (by rintro rfl;omega)
    rw [negativeEmpty hi hi' hneg,negativeEmpty hi (show i ≤ k-1 by omega) hneg]
    simp

private theorem forwardRelations (h : MagogRecSystem magogB) :
    Audit.A3004s24.claim_1 := by
  intro k hk
  refine ⟨?_,?_,?_,?_,fun b hb => lastValues h hk hb,fun b hb => baseValues h hb⟩
  · intro n b hn hb
    have e : agrees (k := k) (fun i => (b (i.val+1)).toNat) b :=
      getNat (fun i hi hj => le_trans (by decide : (0:ℤ) ≤ 1) (hb.2 i hi hj).1)
    obtain ⟨ho,hp,hm⟩ := (validIff hk e).mp hb.2
    rw [← sumEq hk hn e hp,← unpackCount hk (show k ≤ n-1 by omega) e]
    exact h.1 k hk n _ hn ho hp hm
  · intro n b hb i hi hi' hl
    rcases toBar hb with hz | ⟨a,e,ha⟩
    · exact hz
    apply Int.ofNat_injective
    change (Bk k n b : ℤ) = 0
    rw [← unpackCount hk hb.2.1 e]
    apply h.2.1 k hk n a ha
    refine ⟨⟨i-1,by omega⟩,by simp only;omega,?_⟩
    rw [atRow e i hi (by omega),← e ⟨i,hi'⟩] at hl
    simp only [Nat.sub_add_cancel hi]
    omega
  · intro n b hb hz
    rcases toBar hb with z | ⟨a,e,ha⟩
    · exact z
    apply Int.ofNat_injective
    change (Bk k n b : ℤ) = 0
    rw [← unpackCount hk hb.2.1 e]
    apply h.2.2.1 k hk n a ha
    rw [atRow e k hk le_rfl] at hz
    omega
  · intro n b hb hz
    rcases toBar hb with z | ⟨a,e,ha⟩
    · exact z
    apply Int.ofNat_injective
    change (Bk k n b : ℤ) = 0
    rw [← unpackCount hk hb.2.1 e]
    apply h.2.2.2.1 k hk n a ha
    rw [← e ⟨0,hk⟩] at hz
    omega

theorem solution : Audit.A3004.claim_24 ↔ Audit.A3004s24.claim_1 := by
  refine ⟨forwardRelations,?_⟩
  intro h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k hk n a hn ho hp hm
    have e := agreesList a
    rw [sumEq hk hn e hp,unpackCount hk (show k ≤ n-1 by omega) e]
    exact (h k hk).1 n _ hn ⟨hn.le,(validIff hk e).mpr ⟨ho,hp,hm⟩⟩
  · rintro k hk n a hb ⟨i,hi,hl⟩
    have e := agreesList a
    rw [unpackCount hk hb.2.1 e]
    have hz := (h k hk).2.1 n _ ((barIff hk e).mp hb) (i.val+1) (by omega) hi
    rw [← e i,← e ⟨i.val+1,hi⟩] at hz
    rw [hz (by omega)]
    rfl
  · intro k hk n a hb hx
    have e := agreesList a
    rw [unpackCount hk hb.2.1 e]
    have hz := (h k hk).2.2.1 n _ ((barIff hk e).mp hb)
    rw [atRow e k hk le_rfl] at hz
    rw [hz (by omega)]
    rfl
  · intro k hk n a hb hx
    have e := agreesList a
    rw [unpackCount hk hb.2.1 e]
    have hz := (h k hk).2.2.2.1 n _ ((barIff hk e).mp hb)
    rw [← e ⟨0,hk⟩] at hz
    rw [hz (by omega)]
    rfl
  · intro k hk a hb
    have e := agreesList a
    have ho : 1 ≤ k := by omega
    rw [unpackCount ho le_rfl e,removeLast hk e,lastEq ho e]
    exact (h k ho).2.2.2.2.1 _ ((barIff ho e).mp hb)
  · intro a hb
    have e := agreesList a
    rw [unpackCount le_rfl le_rfl e]
    have v := (h 1 le_rfl).2.2.2.2.2 _ ((barIff le_rfl e).mp hb)
    rw [← lastEq le_rfl e] at v
    exact v

end Sub.S3004s24
