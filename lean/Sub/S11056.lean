import Mathlib
import Audit.A3489

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11056

open Audit.A3489 Finset
open scoped Classical

def kcSame (N m k j : ℕ) (b : Fin N → Bool) (t : ℕ → Bool) : Prop :=
  ∀ q : ℕ, ∀ h : j + q*k < N, q ∉ chainFreeIndices N m k j → t q = b ⟨j+q*k,h⟩

def kcPart (N m k j : ℕ) (t : ℕ → Bool) : ℤ :=
  ∑ q ∈ range (chainLen N k j),
    if q ∈ chainFreeIndices N m k j ∨ q+1 ∈ chainFreeIndices N m k j then
      spinVal (t q) * spinVal (t (q+1)) else 0

def kcRun (a c : ℕ) (t : ℕ → Bool) : ℤ :=
  ∑ q ∈ Ico a c, spinVal (t q) * spinVal (t (q+1))

def kcInt (a b v g : ℤ) : Prop :=
  a ≤ v ∧ v ≤ b ∧ g ∣ v-a

def kcEnds (n : ℕ) (l r : Bool) : ℤ × ℤ :=
  (if (l = r) ↔ Even n then -(n:ℤ) else -((n:ℤ)-2), if l = r then (n:ℤ) else (n:ℤ)-2)

theorem kcSLe {N k j q : ℕ} (hk : 1 ≤ k) (hj : j < N) :
    q ≤ chainLen N k j ↔ j + q * k < N := by
  rw [chainLen, Nat.le_div_iff_mul_le hk]
  omega

theorem kcSEdge {N k j q : ℕ} (hk : 1 ≤ k) (hj : j < N) :
    q < chainLen N k j ↔ j + q * k < N - k := by
  rw [← Nat.succ_le_iff, kcSLe hk hj, Nat.succ_mul]
  omega

theorem kcSMod {k : ℕ} (j : Fin k) (q : ℕ) : (j.val + q * k) % k = j.val := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem kcSDiv {k : ℕ} (j : Fin k) (q : ℕ) : (j.val + q * k) / k = q := by
  rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, zero_add]

theorem kcSJoin (i k : ℕ) : i % k + i / k * k = i := by
  rw [Nat.mul_comm, Nat.mod_add_div]

theorem kcSSum {N k : ℕ} (hk : 1 ≤ k) (hkn : k < N)
    (f : Fin (N - k) → ℤ) (g : Fin k → ℕ → ℤ)
    (h : ∀ (j : Fin k) (q : ℕ) (hl : j.val + q * k < N - k),
      g j q = f ⟨j.val + q * k, hl⟩) :
    ∑ j, ∑ q ∈ range (chainLen N k j.val), g j q = ∑ i, f i := by
  rw [sum_sigma']
  refine sum_bij' (fun y hy => ⟨y.1.val + y.2 * k, (kcSEdge hk (lt_trans y.1.isLt hkn)).mp
    (mem_range.mp (mem_sigma.mp hy).2)⟩)
    (fun i _ => ⟨⟨i.val % k, Nat.mod_lt _ hk⟩, i.val / k⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    apply mem_sigma.mpr
    refine ⟨mem_univ _, mem_range.mpr ?_⟩
    apply (kcSEdge hk (lt_trans (Nat.mod_lt _ hk) hkn)).mpr
    rw [kcSJoin]
    exact i.isLt
  · rintro ⟨j, q⟩ _
    exact Sigma.ext (Fin.ext (kcSMod j q)) (heq_of_eq (kcSDiv j q))
  · intro i _
    exact Fin.ext (kcSJoin i.val k)
  · rintro ⟨j, q⟩ _
    exact h j q _

theorem kcSMem {N m k j q : ℕ} (hk : 1 ≤ k) (h : j + q * k < N) :
    q ∈ chainFreeIndices N m k j ↔ ¬ isFixed N m ⟨j + q * k, h⟩ = true := by
  have hq : q ≤ chainLen N k j := (kcSLe hk (by omega)).mpr h
  simp [chainFreeIndices, isFixed, Nat.lt_succ_of_le hq]
  omega

theorem kcSCorr {N m k : ℕ} (hk : 1 ≤ k) (hkn : k < N)
    {s : Fin N → Bool} {t : Fin k → ℕ → Bool}
    (hst : ∀ (j : Fin k) (q : ℕ) (h : j.val + q * k < N), t j q = s ⟨j.val + q * k, h⟩) :
    ∑ j, kcPart N m k j.val (t j) = freeCorr N m s k := by
  unfold kcPart freeCorr
  apply kcSSum hk hkn
  intro j q hl
  have h0 : j.val + q*k < N := by omega
  have h1 : j.val + (q+1)*k < N := by rw [Nat.succ_mul]; omega
  have he : (⟨j.val + (q+1)*k, h1⟩ : Fin N) = ⟨j.val + q*k + k, by omega⟩ :=
    Fin.ext (by simp [Nat.succ_mul, Nat.add_assoc])
  simp only [kcSMem hk h0, kcSMem hk h1, hst _ _ h0, hst _ _ h1, he]
  simp

theorem kcSBoundary {N m k : ℕ} (hk : 1 ≤ k)
    {b s : Fin N → Bool} {t : Fin k → ℕ → Bool}
    (hst : ∀ (j : Fin k) (q : ℕ) (h : j.val + q * k < N), t j q = s ⟨j.val + q * k, h⟩) :
    agreesOnBoundary N m b s ↔ ∀ j, kcSame N m k j.val b (t j) := by
  constructor
  · intro hs j q h hf
    rw [hst j q h]
    apply hs
    exact not_not.mp (mt (kcSMem hk h).mpr hf)
  · intro ht i hi
    let j : Fin k := ⟨i.val % k, Nat.mod_lt _ hk⟩
    let q := i.val / k
    have h : j.val + q*k < N := by
      change i.val % k + i.val / k * k < N
      rw [kcSJoin]
      exact i.isLt
    have he : (⟨j.val + q*k, h⟩ : Fin N) = i := Fin.ext (kcSJoin _ _)
    have hf : q ∉ chainFreeIndices N m k j.val := by
      rw [kcSMem hk h, he]
      exact not_not.mpr hi
    have eq := ht j q h hf
    rw [hst _ _ h, he] at eq
    exact eq

theorem kcSplit (N m k : ℕ) (hk : 1 ≤ k) (hkn : k < N) (b : Fin N → Bool) (v : ℤ) :
    (∃ s : Fin N → Bool, agreesOnBoundary N m b s ∧ freeCorr N m s k = v) ↔
    ∃ t : Fin k → ℕ → Bool, (∀ j, kcSame N m k j.val b (t j)) ∧
      ∑ j, kcPart N m k j.val (t j) = v := by
  constructor
  · rintro ⟨s, hs, hv⟩
    let t := fun (j : Fin k) (q : ℕ) =>
      if h : j.val + q*k < N then s ⟨j.val + q*k, h⟩ else false
    have hst (j : Fin k) (q : ℕ) (h : j.val + q*k < N) :
        t j q = s ⟨j.val + q*k, h⟩ := by simp [t, h]
    exact ⟨t, (kcSBoundary hk hst).mp hs, (kcSCorr hk hkn hst).trans hv⟩
  · rintro ⟨t, ht, hv⟩
    let s := fun i : Fin N => t ⟨i.val % k, Nat.mod_lt _ hk⟩ (i.val / k)
    have hst (j : Fin k) (q : ℕ) (h : j.val + q*k < N) :
        t j q = s ⟨j.val + q*k, h⟩ := by
      exact congrArg₂ t (Fin.ext (kcSMod j q).symm) (kcSDiv j q).symm
    exact ⟨s, (kcSBoundary hk hst).mpr ht, (kcSCorr hk hkn hst).symm.trans hv⟩

theorem kcAMerge (a b c d g G v : ℤ)
    (ha : kcInt a b b G) (hc : kcInt c d d g)
    (hg : g = G ∨ G = 2 ∧ g = 4 ∧ a < b)
    (hv : kcInt (c+a) (d+b) v G) :
    ∃ x y, kcInt a b x G ∧ kcInt c d y g ∧ y+x = v := by
  unfold kcInt at *
  by_cases h : v ≤ c+b
  · refine ⟨v-c, c, ⟨by omega, by omega, ?_⟩, ⟨le_rfl, by omega, ?_⟩, by omega⟩
    · rw [sub_sub]
      exact hv.2.2
    · simp
  rcases hg with rfl | ⟨rfl, rfl, hab⟩
  · refine ⟨b, v-b, ha, ⟨by omega, by omega, ?_⟩, by omega⟩
    rw [show v-b-c = (v-(c+a))-(b-a) by ring]
    exact dvd_sub hv.2.2 ha.2.2
  · by_cases ht : 4 ∣ v-b-c
    · exact ⟨b, v-b, by omega⟩
    · exact ⟨b-2, v-b+2, by omega⟩

theorem kcATotal {k : ℕ} (lo hi g : Fin k → ℤ) (G : ℤ)
    (hg : ∀ i, G ∣ g i) (s : Finset (Fin k)) (w : Fin k → ℤ)
    (hw : ∀ i ∈ s, kcInt (lo i) (hi i) (w i) (g i)) :
    kcInt (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) (∑ i ∈ s, w i) G := by
  refine ⟨sum_le_sum fun i hi' => (hw i hi').1, sum_le_sum fun i hi' => (hw i hi').2.1, ?_⟩
  rw [← sum_sub_distrib]
  exact dvd_sum fun i hi' => (hg i).trans (hw i hi').2.2

theorem kcAChoose {k : ℕ} (lo hi g : Fin k → ℤ) (G : ℤ)
    (hv : ∀ i, kcInt (lo i) (hi i) (hi i) (g i))
    (hg : ∀ i, g i = G ∨ G = 2 ∧ g i = 4)
    (j : Fin k) (hj : g j = G) (hl : G = 2 → lo j < hi j)
    (s : Finset (Fin k)) (v : ℤ)
    (h : kcInt (∑ i ∈ insert j s, lo i) (∑ i ∈ insert j s, hi i) v G) :
    ∃ w : Fin k → ℤ, (∀ i ∈ insert j s, kcInt (lo i) (hi i) (w i) (g i)) ∧
      ∑ i ∈ insert j s, w i = v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [insert_empty_eq, sum_singleton] at h
    exact ⟨fun _ => v, by simpa [hj] using h, by simp⟩
  | @insert i s hi' ih =>
    by_cases hij : i = j
    · subst i
      rw [insert_idem] at h ⊢
      exact ih v h
    have hnot : i ∉ insert j s := by simp [hij, hi']
    rw [insert_comm j i, sum_insert hnot, sum_insert hnot] at h
    rw [insert_comm j i]
    have hd : ∀ i, G ∣ g i := by
      intro a
      rcases hg a with he | ⟨he, hf⟩
      · rw [he]
      · rw [he, hf]; norm_num
    have ht := kcATotal lo hi g G hd (insert j s) hi (fun a _ => hv a)
    obtain ⟨x, y, hx, hy, hxy⟩ := kcAMerge _ _ _ _ _ _ _ ht (hv i) (by
      rcases hg i with he | ⟨he, hf⟩
      · exact Or.inl he
      · exact Or.inr ⟨he, hf, sum_lt_sum (fun a _ => (hv a).1)
          ⟨j, mem_insert_self _ _, hl he⟩⟩) h
    obtain ⟨w, hw, hwx⟩ := ih x hx
    refine ⟨Function.update w i y, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · simpa using hy
      · have hne : a ≠ i := fun he => hnot (he ▸ ha')
        simpa [hne] using hw a ha'
    · rw [sum_insert hnot, Function.update_self]
      have hsum : ∑ a ∈ insert j s, Function.update w i y a = ∑ a ∈ insert j s, w a :=
        sum_congr rfl fun a ha => by
          have hne : a ≠ i := fun he => hnot (he ▸ ha)
          simp [hne]
      rw [hsum, hwx, hxy]

theorem kcAdd {k : ℕ} (lo hi g : Fin k → ℤ) (G : ℤ)
    (hv : ∀ j, kcInt (lo j) (hi j) (hi j) (g j))
    (hg : (G = 4 ∧ ∀ j, g j = 4) ∨
      (G = 2 ∧ (∀ j, g j = 2 ∨ g j = 4) ∧ ∃ j, g j = 2 ∧ lo j < hi j))
    (v : ℤ) :
    (∃ w : Fin k → ℤ, (∀ j, kcInt (lo j) (hi j) (w j) (g j)) ∧ ∑ j, w j = v) ↔
    kcInt (∑ j, lo j) (∑ j, hi j) v G := by
  have ht : ∀ i, g i = G ∨ G = 2 ∧ g i = 4 := by
    intro i
    rcases hg with ⟨rfl, hall⟩ | ⟨rfl, hall, _⟩
    · exact Or.inl (hall i)
    · rcases hall i with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine kcATotal lo hi g G ?_ univ w (fun i _ => hw i)
    intro i
    rcases ht i with hi | ⟨hG, hi⟩
    · rw [hi]
    · rw [hG, hi]; norm_num
  · intro h
    rcases (univ : Finset (Fin k)).eq_empty_or_nonempty with hem | ⟨j, _⟩
    · rw [hem, sum_empty, sum_empty] at h
      exact ⟨hi, hv, by rw [hem, sum_empty]; exact le_antisymm h.1 h.2.1⟩
    have ha : ∃ a, g a = G ∧ (G = 2 → lo a < hi a) := by
      rcases hg with ⟨rfl, hall⟩ | ⟨rfl, _, a, ha, hl⟩
      · exact ⟨j, hall j, by norm_num⟩
      · exact ⟨a, ha, fun _ => hl⟩
    obtain ⟨a, hag, hal⟩ := ha
    have hs := kcAChoose lo hi g G hv ht a hag hal univ v
    simpa using hs (by simpa using h)

theorem kcRStep (a c : ℕ) (h : a ≤ c) (l r : Bool) (v : ℤ) :
    (∃ t : ℕ → Bool, t a = l ∧ t (c+1) = r ∧ kcRun a (c+1) t = v) ↔
    ∃ z : Bool, ∃ t : ℕ → Bool,
      t a = l ∧ t c = z ∧ kcRun a c t = v - spinVal z * spinVal r := by
  constructor
  · rintro ⟨t, hl, hr, hv⟩
    refine ⟨t c, t, hl, rfl, eq_sub_iff_add_eq.mpr ?_⟩
    rwa [kcRun, sum_Ico_succ_top h, hr] at hv
  · rintro ⟨z, t, hl, hz, hv⟩
    let u : ℕ → Bool := fun i => if i ≤ c then t i else r
    have he : ∀ i ≤ c, u i = t i := fun i hi => ite_eq_left hi
    have hr : u (c+1) = r := ite_eq_right (by omega)
    have hu : kcRun a c u = kcRun a c t := by
      refine sum_congr rfl fun i hi => ?_
      have := (mem_Ico.mp hi).2
      rw [he i (by omega), he (i+1) (by omega)]
    refine ⟨u, (he a h).trans hl, hr, ?_⟩
    rw [kcRun, sum_Ico_succ_top h, hr, he c le_rfl, hz]
    exact eq_sub_iff_add_eq.mp (hu.trans hv)

theorem kcRForm (a c : ℕ) (h : a ≤ c) (l r : Bool) (v : ℤ) :
    (∃ t : ℕ → Bool, t a = l ∧ t c = r ∧ kcRun a c t = v) ↔
      -((c:ℤ)-a) ≤ v ∧ v ≤ (c:ℤ)-a ∧ (4:ℤ) ∣ v - (c-a:ℤ) + (if l = r then 0 else 2) := by
  induction c, h using Nat.le_induction generalizing r v with
  | base =>
    constructor
    · rintro ⟨t, rfl, rfl, rfl⟩
      simp [kcRun]
    · intro hv
      refine ⟨fun _ => l, rfl, ?_, ?_⟩
      · split at hv <;> omega
      · simp only [kcRun, Ico_self, sum_empty]
        omega
  | succ c h ih =>
    rw [kcRStep a c h]
    simp only [Bool.exists_bool, ih]
    cases l <;> cases r <;> norm_num [spinVal] <;> omega

theorem kcBoth (a c : ℕ) (h : a < c) (l r : Bool) (v : ℤ) :
    (∃ t : ℕ → Bool, t a = l ∧ t c = r ∧ kcRun a c t = v) ↔
      kcInt (kcEnds (c-a) l r).1 (kcEnds (c-a) l r).2 v 4 := by
  rw [kcRForm a c h.le]
  by_cases he : l = r <;> by_cases hp : Even (c-a) <;>
    simp [kcInt, kcEnds, he, hp, Nat.cast_sub h.le] <;>
    simp [Nat.even_iff] at hp <;> omega

theorem kcSome (a c : ℕ) (h : a < c) (l r : Bool) (pl pr : Prop) (ho : ¬ (pl ∧ pr)) (v : ℤ) :
    (∃ t : ℕ → Bool, (pl → t a = l) ∧ (pr → t c = r) ∧ kcRun a c t = v) ↔
      kcInt (-((c:ℤ)-a)) ((c:ℤ)-a) v 2 := by
  have he :
      (∃ t : ℕ → Bool, (pl → t a = l) ∧ (pr → t c = r) ∧ kcRun a c t = v) ↔
      ∃ x y : Bool, (pl → x = l) ∧ (pr → y = r) ∧
        ∃ t : ℕ → Bool, t a = x ∧ t c = y ∧ kcRun a c t = v := by
    constructor
    · rintro ⟨t, hl, hr, hv⟩
      exact ⟨t a, t c, hl, hr, t, rfl, rfl, hv⟩
    · rintro ⟨x, y, hl, hr, t, rfl, rfl, hv⟩
      exact ⟨t, hl, hr, hv⟩
  rw [he]
  simp only [kcRForm a c h.le, Bool.exists_bool, kcInt]
  by_cases hp : pl
  · have hq : ¬pr := fun hr => ho ⟨hp, hr⟩
    cases l <;> simp [hp, hq] <;> omega
  · by_cases hq : pr
    · cases r <;> simp [hp, hq] <;> omega
    · simp [hp, hq]
      omega

theorem kcFill {N m k j l r : ℕ} (hl : l ∈ chainFreeIndices N m k j)
    (hr : r ∈ chainFreeIndices N m k j)
    (hlm : ∀ i ∈ chainFreeIndices N m k j, l ≤ i)
    (hrm : ∀ i ∈ chainFreeIndices N m k j, i ≤ r) (q : ℕ) :
    q ∈ chainFreeIndices N m k j ↔ l ≤ q ∧ q ≤ r := by
  constructor
  · exact fun h => ⟨hlm q h,hrm q h⟩
  · rintro ⟨h1,h2⟩
    simp only [chainFreeIndices, mem_filter, mem_range] at hl hr ⊢
    exact ⟨h2.trans_lt hr.1,hl.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k h1) j),
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right k h2) j) hr.2.2⟩

theorem kcWindow {N m k j l r a c : ℕ} (hl : l ≤ r) (hr : r ≤ chainLen N k j)
    (ha : a = if l = 0 then 0 else l-1)
    (hc : c = if r = chainLen N k j then chainLen N k j else r+1)
    (hQ : ∀ q, q ∈ chainFreeIndices N m k j ↔ l ≤ q ∧ q ≤ r)
    (t : ℕ → Bool) : kcPart N m k j t = kcRun a c t := by
  unfold kcPart kcRun
  rw [← sum_filter]
  congr 1
  ext q
  simp only [mem_filter,mem_range,hQ,mem_Ico]
  split_ifs at ha hc <;> omega

theorem kcConstrain {N m k j l r a c : ℕ} (b : Fin N → Bool)
    (hl : l ≤ r) (hr : r ≤ chainLen N k j)
    (ha : a = if l = 0 then 0 else l-1)
    (hc : c = if r = chainLen N k j then chainLen N k j else r+1)
    (ha' : j+a*k < N) (hc' : j+c*k < N)
    (hQ : ∀ q, q ∈ chainFreeIndices N m k j ↔ l ≤ q ∧ q ≤ r)
    (v : ℤ) :
    (∃ t, kcSame N m k j b t ∧ kcPart N m k j t = v) ↔
    ∃ t, (0 < l → t a = b ⟨j+a*k,ha'⟩) ∧
       (r < chainLen N k j → t c = b ⟨j+c*k,hc'⟩) ∧ kcRun a c t = v := by
  constructor
  · rintro ⟨t,ht,hv⟩
    rw [kcWindow hl hr ha hc hQ] at hv
    refine ⟨t,fun h => ht a ha' ?_,fun h => ht c hc' ?_,hv⟩
    · rw [hQ]; split at ha <;> omega
    · rw [hQ]; split at hc <;> omega
  · rintro ⟨t,h1,h2,hv⟩
    let s := fun q : ℕ => if h : j+q*k < N then
      if q ∈ chainFreeIndices N m k j then t q else b ⟨j+q*k,h⟩ else false
    have hs (q : ℕ) (haq : a ≤ q) (hqc : q ≤ c) : s q = t q := by
      have hq : j+q*k < N := (Nat.add_le_add_left (Nat.mul_le_mul_right k hqc) j).trans_lt hc'
      unfold s
      rw [dite_eq_left hq]
      split
      · rfl
      rename_i hn
      rw [hQ] at hn
      rcases lt_or_ge q l with hlt|hge
      · have eq : q = a := by split at ha <;> omega
        subst q
        exact (h1 (by omega)).symm
      · have eq : q = c := by split at hc <;> omega
        subst q
        exact (h2 (by split at hc <;> omega)).symm
    refine ⟨s,?_,?_⟩
    · intro q hq hn
      simp [s,hq,hn]
    · rw [kcWindow hl hr ha hc hQ, ← hv]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_Ico] at hq
      rw [hs q hq.1 hq.2.le, hs (q+1) (by omega) (by omega)]

theorem kcCap (n : ℕ) (hn : 0 < n) (l r : Bool) :
    kcInt (kcEnds n l r).1 (kcEnds n l r).2 (kcEnds n l r).2 4 := by
  cases l <;> cases r <;> simp [kcInt,kcEnds,Nat.even_iff] <;> split_ifs <;> omega

def kcValid (N m k j : ℕ) (b : Fin N → Bool) (g : ℤ) : Prop :=
  let u := chainUExtremes N m b k j
  (g = 2 ∨ g = 4) ∧ (k ≤ m → g = 4) ∧ (m < k → j = m → g = 2 ∧ u.1 < u.2) ∧
    kcInt u.1 u.2 u.2 g ∧
    ∀ v, (∃ t, kcSame N m k j b t ∧ kcPart N m k j t = v) ↔ kcInt u.1 u.2 v g

theorem kcZero {N m k j : ℕ} (b : Fin N → Bool) (h : m < k → j ≠ m)
    (hu : chainUExtremes N m b k j = (0,0))
    (hz : ∀ t, kcPart N m k j t = 0) :
    kcValid N m k j b 4 := by
  unfold kcValid
  rw [hu]
  refine ⟨Or.inr rfl,fun _ => rfl,fun h1 h2 => (h h1 h2).elim,by simp [kcInt],?_⟩
  intro v
  constructor
  · rintro ⟨t,_,rfl⟩
    simp [hz,kcInt]
  · intro hv
    let t := fun q => if h : j+q*k < N then b ⟨j+q*k,h⟩ else false
    refine ⟨t,?_,(hz t).trans (le_antisymm hv.1 hv.2.1)⟩
    intro q hq _
    simp [t,hq]

theorem kcRange {N m k j : ℕ} (b : Fin N → Bool) (hm : 2*m < N)
    (hk : 1 ≤ k) (hkn : k < N-m) (hj : j < k) :
    ∃ g : ℤ, kcValid N m k j b g := by
  let L := chainLen N k j
  let Q := chainFreeIndices N m k j
  have hjN : j < N := by omega
  have hstart (he : j = m) : 0 ∈ Q ∧ 1 ≤ L := by
    have h1 : 1 ≤ chainLen N k j := (kcSLe hk hjN).mpr (by simp; omega)
    exact ⟨by simp [Q,chainFreeIndices,he]; omega,h1⟩
  by_cases hL : L = 0
  · refine ⟨4,kcZero b (fun _ he => by have := (hstart he).2; omega) ?_ ?_⟩
    · simp [chainUExtremes,show chainLen N k j = 0 from hL]
    · intro t; simp [kcPart,show chainLen N k j = 0 from hL]
  by_cases hQ : Q.Nonempty
  swap
  · refine ⟨4,kcZero b (fun _ he => hQ ⟨0,(hstart he).1⟩) ?_ ?_⟩
    · simp [chainUExtremes,show ¬ (chainFreeIndices N m k j).Nonempty from hQ]
    · intro t; simp [kcPart,show chainFreeIndices N m k j = ∅ from not_nonempty_iff_eq_empty.mp hQ]
  let l := Q.min' hQ
  let r := Q.max' hQ
  let a := if l = 0 then 0 else l-1
  let c := if r = L then L else r+1
  have hl : l ∈ Q := min'_mem Q hQ
  have hr : r ∈ Q := max'_mem Q hQ
  have hfull : ∀ q, q ∈ Q ↔ l ≤ q ∧ q ≤ r :=
    kcFill hl hr (fun _ h => min'_le _ _ h) (fun _ h => le_max' _ _ h)
  have hlr := (hfull l).mp hl |>.2
  have hrl : r ≤ L := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)
  have ha : a ≤ l := by unfold a; split <;> omega
  have hc : c ≤ L := by unfold c; split <;> omega
  have hac : a < c := by unfold a c; split_ifs <;> omega
  have ha' := (kcSLe hk hjN).mp (ha.trans (hlr.trans hrl))
  have hc' := (kcSLe hk hjN).mp hc
  let sa := b ⟨j+a*k,ha'⟩
  let sc := b ⟨j+c*k,hc'⟩
  have hcon := kcConstrain b hlr hrl (a := a) (c := c) rfl rfl ha' hc' hfull
  have hleft (he : j = m) : l = 0 := Nat.eq_zero_of_le_zero ((hfull 0).mp (hstart he).1).1
  by_cases hb : 0 < l ∧ r < L
  · have hu : chainUExtremes N m b k j = kcEnds (c-a) sa sc := by
      unfold chainUExtremes
      dsimp only
      rw [dite_eq_right hL, dite_eq_left hQ]
      rw [dite_eq_left hb,dite_eq_left (And.intro ha' hc'),kcEnds,Nat.cast_sub hac.le]
    refine ⟨4,?_⟩
    unfold kcValid
    rw [hu]
    refine ⟨Or.inr rfl,fun _ => rfl,fun _ he => by have := hleft he; omega,
      kcCap _ (by omega) _ _,?_⟩
    intro v
    rw [hcon, ← kcBoth a c hac sa sc v]
    simp only [hb.1,show r < chainLen N k j from hb.2, true_implies,sa,sc]
  · have hu : chainUExtremes N m b k j = (-((c:ℤ)-a), (c:ℤ)-a) := by
      unfold chainUExtremes
      dsimp only
      rw [dite_eq_right hL, dite_eq_left hQ]
      rw [dite_eq_right hb]
    have hm' : ¬ k ≤ m := by
      intro hkm
      have hl' := (mem_filter.mp hl).2.1
      have hr' := (mem_filter.mp hr).2.2
      have hp : 0 < l := by
        by_contra! hle
        have he : l = 0 := by omega
        rw [he,zero_mul] at hl'
        omega
      have he : r+1 ≤ L := (kcSLe hk hjN).mpr (by rw [Nat.succ_mul]; omega)
      exact hb ⟨hp,he⟩
    refine ⟨2,?_⟩
    unfold kcValid
    rw [hu]
    refine ⟨Or.inl rfl,fun h => (hm' h).elim,fun _ _ => ⟨rfl,by dsimp; omega⟩,
      by unfold kcInt; dsimp; omega,?_⟩
    intro v
    rw [hcon]
    exact kcSome a c hac sa sc _ _ hb v

theorem kcTrivial (N m k : ℕ) (b : Fin N → Bool) (h : N ≤ 2*m ∨ N-m ≤ k) :
    (∀ s, freeCorr N m s k = 0) ∧ ukMin N m b k = 0 ∧ ukMax N m b k = 0 := by
  have hu (j : Fin k) : chainUExtremes N m b k j.val = (0,0) := by
    have ht : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)
    by_cases hl : chainLen N k j.val = 0
    · simp [chainUExtremes,hl]
    have hq : ¬ (chainFreeIndices N m k j.val).Nonempty := by
      rintro ⟨q,hq⟩
      simp only [chainFreeIndices,mem_filter,mem_range] at hq
      have hj : j.val < N := by
        have : j.val ≤ j.val+q*k := by omega
        omega
      have he : j.val + 1*k < N := (kcSLe ht hj).mp (by omega)
      rw [one_mul] at he
      by_cases h0 : q = 0
      · simp only [h0,zero_mul] at hq; omega
      · have := Nat.mul_le_mul_right k (show 1 ≤ q by omega)
        rw [one_mul] at this
        omega
    simp [chainUExtremes,hq]
  refine ⟨fun s => ?_, by simp [ukMin,hu], by simp [ukMax,hu]⟩
  refine sum_eq_zero fun i _ => ?_
  simp [isFixed]; omega

-- [NOTE] L494-515, L527-573. The spin indices are zero-based. Empty contributing chains have zero range. When k exceeds m the chain starting at index m is free on the left and has at least one edge.
-- [REPAIR] L286-297, L544-549. The frozen claim takes positive lengths and positive lags k < N-m with 2m < N, the part of the problem where the middle is nonempty and free products may occur.
-- [NOTE] kcTrivial also proves that if 2m ≥ N or k ≥ N-m the extrema and every free contribution are zero. In that case the original assignment b realizes the unique allowed value.
theorem prove_claim_17 : claim_17 := by
  intro N m k b v _ hm hk hkn
  choose g hg using (fun j : Fin k => kcRange b hm hk hkn j.isLt)
  let lo := fun j : Fin k => (chainUExtremes N m b k j.val).1
  let hi := fun j : Fin k => (chainUExtremes N m b k j.val).2
  have hg' : ((granularity m k : ℤ) = 4 ∧ ∀ j, g j = 4) ∨
      ((granularity m k : ℤ) = 2 ∧ (∀ j, g j = 2 ∨ g j = 4) ∧
        ∃ j, g j = 2 ∧ lo j < hi j) := by
    rcases le_or_gt k m with h|h
    · exact Or.inl ⟨by simp [granularity,h], fun j => (hg j).2.1 h⟩
    · exact Or.inr ⟨by simp [granularity,not_le.mpr h],fun j => (hg j).1,
        ⟨⟨m,h⟩,(hg ⟨m,h⟩).2.2.1 h rfl⟩⟩
  change _ ↔ kcInt (∑ j, lo j) (∑ j, hi j) v (granularity m k)
  rw [kcSplit N m k hk (by omega), ← kcAdd lo hi g _ (fun j => (hg j).2.2.2.1) hg']
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨fun j => kcPart N m k j.val (t j),
      fun j => ((hg j).2.2.2.2 _).mp ⟨t j, ht j,rfl⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    choose t ht hv using (fun j => ((hg j).2.2.2.2 _).mpr (hw j))
    exact ⟨t,ht,sum_congr rfl fun j _ => hv j⟩

end Sub.S11056
