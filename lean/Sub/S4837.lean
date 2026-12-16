import Audit.A4427
import Audit.A4427s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4837

open Finset
open scoped Classical
open Audit.A4427
open Audit.A4427s10

variable {m n k : ℕ}

theorem by_representatives {α β : Type} [Fintype β] (f : α → β) (c : ℕ) :
    (Set.range f).ncard ≤ c ↔ ∀ S : Finset α, Set.InjOn f ↑S → S.card ≤ c := by
  constructor
  · intro h S j
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard_of_injOn (t:=Set.range f) f (fun x _ => Set.mem_range_self x) j).trans h
  intro h
  let r : Set.range f → α := fun x => Classical.choose x.property
  have section_r (v : Set.range f) : f (r v) = v.val := Classical.choose_spec v.property
  have ji : Function.Injective r := by
    intro u v e
    exact Subtype.ext ((section_r u).symm.trans ((congrArg f e).trans (section_r v)))
  have b := h (univ.image r) (by
    intro u i v j e
    obtain ⟨x,_,rfl⟩ := mem_image.mp i
    obtain ⟨y,_,rfl⟩ := mem_image.mp j
    rw [section_r,section_r] at e
    exact congrArg r (Subtype.ext e))
  rw [card_image_of_injective _ ji,card_univ] at b
  change Nat.card (Set.range f) ≤ c
  rwa [Nat.card_eq_fintype_card]

noncomputable def codeVec : Option (Fin k) → Fin k → ℝ
  | none => fun _ => 0
  | some r => fun j => if j = r then 1 else 0

theorem code_injective : Function.Injective (codeVec (k:=k)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => simp [codeVec] at *; simpa using congrFun h j
  | some i =>
    have v := congrFun h i
    cases b with
    | none => simp [codeVec] at v
    | some j =>
      by_cases q : i = j
      · exact congrArg some q
      simp [codeVec,q] at v

theorem monetary (f : Profits n k) (g : Columns m n k) (p : Prices m) (t : Fin n) (j : Fin k) :
    ConvexGain m n k f g p t j = net f g p t j := by
  simp only [ConvexGain,net,mul_comm]

theorem optimal_action (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) : ∃ u, bestAction z u := by
  by_cases h : ∀ j, z j ≤ 0
  · exact ⟨none,h⟩
  push Not at h
  obtain ⟨j,u⟩ := h
  obtain ⟨r,_,w⟩ := exists_max_image univ z ⟨⟨0,hk⟩,mem_univ _⟩
  exact ⟨some r,u.trans_le (w j (mem_univ _)),fun i => w i (mem_univ _)⟩

theorem realize {f : Profits n k} {g : Columns m n k} {p : Prices m}
    (x : Fin n → Option (Fin k)) (h : ∀ t, bestAction (net f g p t) (x t)) :
    IsConvexAlloc m n k f g p (fun t => codeVec (x t)) := by
  intro t
  have b := h t
  simp only [monetary]
  cases i : x t with
  | none =>
    rw [i] at b
    exact .inl (fun j => ⟨b j,rfl⟩)
  | some r =>
    rw [i] at b
    exact .inr ⟨r,b.1,b.2,fun _ => rfl⟩

theorem recover {f : Profits n k} {g : Columns m n k} {p : Prices m}
    {v : Fin n → Fin k → ℝ} (h : IsConvexAlloc m n k f g p v) (t : Fin n) :
    ∃ u, bestAction (net f g p t) u ∧ codeVec u = v t := by
  have b := h t
  simp only [monetary] at b
  rcases b with j|⟨j,u,l,w⟩
  · exact ⟨none,fun i => (j i).1,funext (fun i => (j i).2.symm)⟩
  exact ⟨some j,⟨u,l⟩,funext (fun i => (w i).symm)⟩

theorem solution : Audit.A4427.claim_10 ↔ Audit.A4427s10.claim_1 := by
  constructor
  · intro h m n k hm hn hk f g i j choose best
    let allP (p : Prices m) (t : Fin n) :=
      if v : ∀ a, 0 ≤ p a then choose ⟨p,v⟩ t else
        Classical.choose (optimal_action k hk (net f g p t))
    have eq (p : {p : Prices m // ∀ i, 0 ≤ p i}) (t : Fin n) :
        allP p.val t = choose p t := by simp [allP,p.property]
    have ha (p : Prices m) (t : Fin n) : bestAction (net f g p t) (allP p t) := by
      unfold allP
      split
      · next v => exact best ⟨p,v⟩ t
      exact Classical.choose_spec (optimal_action k hk (net f g p t))
    apply (by_representatives choose _).mpr
    intro S inj
    apply h m n k f g hm hn hk ⟨i,j⟩ (fun p t => codeVec (allP p t)) (fun p => realize _ (ha p)) S
    intro p u q v ne
    by_contra! w
    apply ne
    apply inj u v
    funext t
    rw [← eq p,← eq q]
    exact code_injective (w t)
  intro h m n k f g hm hn hk data code ok S distinct
  have existsCode (p : {p : Prices m // ∀ i, 0 ≤ p i}) (t : Fin n) :=
    recover (ok p.val) t
  choose c hc ec using existsCode
  apply (by_representatives c _).mp (h m n k hm hn hk f g data.1 data.2 c hc) S
  intro p i q j e
  by_contra ne
  obtain ⟨t,l⟩ := distinct p i q j ne
  exact l ((ec p t).symm.trans ((congrArg codeVec (congrFun e t)).trans (ec q t)))

end Sub.S4837
