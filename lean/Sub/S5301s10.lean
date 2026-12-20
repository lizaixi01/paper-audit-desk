import Mathlib
import Audit.A5301
import Audit.A5301s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5301s10

-- Revalidation of the structural proof in Sub.S8422 originally submitted by ysuny1172.
open Audit.A5301
open Audit.A5301s10 (fuzzy rightVal)

theorem curves (f : U → U) : ICond f ↔ fuzzy f := by
  rw [cond_eq]
  exact ⟨fun e => ⟨e ▸ ranti f,fun t => (congrFun e t).symm⟩,
    fun h => funext fun t => (h.2 t).symm⟩

def wrap (f : U → U) (p : fuzzy f) : Fuz := ⟨f,(curves f).mpr p⟩
theorem readBack (f : Fuz) : fuzzy f.val := (curves f.val).mp f.property
open Audit.A5301s10 (ordinary arch combine assocC archRule greatest iter Curve)

theorem fromNorm {T : Op} : Tri T ↔ ordinary T := by
  refine ⟨fun h => ⟨h.comm,h.assoc,fun _ _ _ l => h.mono le_rfl l,h.one⟩,?_⟩
  rintro ⟨c,a,m,o⟩
  refine ⟨⟨o,c,?_⟩,a⟩
  intro x y z w p q
  exact (m _ q).trans ((c x w).le.trans ((m _ p).trans (c _ _).le))

theorem fromArch {T : Op} : Arch T ↔ arch T := by
  have powers (x : U) (n) : series T x n=iter T x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [series,iter,ih]
  constructor
  · intro a x y p q
    obtain ⟨n,l⟩ := small_power a p.2.ne q.1
    exact ⟨n,(powers x n).symm.trans_lt l⟩
  intro a x y u
  by_cases e : x=⊤
  · exact Or.inl e
  by_cases b : y=⊥
  · exact Or.inr b
  have l : y ≤ x := u 0
  have t := lt_top_iff_ne_top.mpr e
  have p := bot_lt_iff_ne_bot.mpr b
  obtain ⟨n,s⟩ := a x y ⟨p.trans_le l,t⟩ ⟨p,l.trans_lt t⟩
  exact (s.not_ge ((u n).trans_eq (powers x n))).elim

theorem topValue : (⊤ : Fuz).val=greatest := by
  rw [←rect_top]
  funext t
  exact rect_eval _ _ _
theorem botValue : (⊥ : Fuz).val=0 := funext bot_eval

def same (A : Fuz → Fuz → Fuz) (B : Curve → Curve → Curve) :=
  ∀ f g : Fuz, (A f g).val=B f.val g.val

variable {A : Fuz → Fuz → Fuz} {B : Curve → Curve → Curve}
theorem samePow (h : same A B) (f : Fuz) (n) :
    (series A f n).val=iter B f.val n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [series,iter,h,ih]

theorem sameLimit (h : same A B) :
    (∀ f : Fuz, f < ⊤ → (⨅ n, series A f n) = ⊥) ↔
    ∀ f, fuzzy f → f < greatest → ∀ g, fuzzy g → (∀ n, g ≤ iter B f n) → g=0 := by
  constructor
  · intro k f p l g q u
    let i := wrap f p
    let j := wrap g q
    have ni : i < ⊤ := by
      change i.val < (⊤ : Fuz).val
      rw [topValue];exact l
    have b : j ≤ ⨅ n, series A i n := by
      apply le_iInf
      intro n
      change j.val ≤ (series A i n).val
      rw [samePow h]
      exact u n
    have e : j=⊥ := bot_unique (b.trans_eq (k i ni))
    exact (congrArg (fun r : Fuz => r.val) e).trans botValue
  intro k f t
  let j := ⨅ n, series A f n
  have e : j.val=0 := k _ (readBack f) (by rw [←topValue];exact t) _ (readBack j)
    (fun n => by rw [←samePow h];exact (show j ≤ series A f n from iInf_le _ n))
  exact Subtype.ext (e.trans botValue.symm)

theorem sameAssoc (h : same A B) : AssocF A ↔ assocC B := by
  have law (f g k : Fuz) : A (A f g) k=A f (A g k) ↔
      B (B f.val g.val) k.val=B f.val (B g.val k.val) := by
    have cast (p q : Fuz) : p=q ↔ p.val=q.val :=
      ⟨fun e => congrArg (fun f : Fuz => f.val) e,fun e => Subtype.ext e⟩
    rw [cast,h,h,h,h]
  exact ⟨fun a _ _ _ p q s => (law (wrap _ p) (wrap _ q) (wrap _ s)).mp (a _ _ _),
    fun b f g k => (law f g k).mpr (b _ _ _ (readBack f) (readBack g) (readBack k))⟩
theorem sameRule (h : same A B) : (Tri A ∧ Arch A) ↔ archRule B := by
  constructor
  · rintro ⟨t,a⟩
    refine ⟨?_,?_,?_,(sameAssoc h).mp t.assoc,?_⟩
    · intro x y p q
      change fuzzy (B (wrap x p).val (wrap y q).val) ∧
        B (wrap x p).val (wrap y q).val=B (wrap y q).val (wrap x p).val
      rw [←h,←h,t.comm]
      exact ⟨readBack _,rfl⟩
    · intro x p
      change B (wrap x p).val greatest=x
      rw [←topValue,←h,t.one];rfl
    · intro x y z p q s l
      change B (wrap x p).val (wrap y q).val ≤ B (wrap x p).val (wrap z s).val
      rw [←h,←h]
      exact t.mono le_rfl (show wrap y q ≤ wrap z s from l)
    intro x y p q r
    have l (n) : wrap y q ≤ series A (wrap x p) n := by
      change y ≤ (series A (wrap x p) n).val
      rw [samePow h];exact r n
    exact (a _ _ l).imp
      (fun e => (congrArg (fun f : Fuz => f.val) e).trans topValue)
      (fun e => (congrArg (fun f : Fuz => f.val) e).trans botValue)
  rintro ⟨c,o,m,k,a⟩
  have comm (f g : Fuz) : A f g=A g f := by
    apply Subtype.ext
    rw [h,h]
    exact (c _ _ (readBack f) (readBack g)).2
  have mono (f : Fuz) {g k : Fuz} (t : g ≤ k) : A f g ≤ A f k := by
    change (A f g).val ≤ (A f k).val
    rw [h,h]
    exact m _ _ _ (readBack f) (readBack g) (readBack k) t
  refine ⟨⟨⟨?_,comm,?_⟩,(sameAssoc h).mpr k⟩,?_⟩
  · intro x
    apply Subtype.ext
    rw [h,topValue]
    exact o _ (readBack x)
  · intro x y z w p q
    exact (mono x q).trans ((comm x w).le.trans ((mono w p).trans (comm _ _).le))
  intro x y r
  have e := a _ _ (readBack x) (readBack y) (fun n => by rw [←samePow h];exact r n)
  exact e.imp (fun u => Subtype.ext (u.trans topValue.symm))
    (fun u => Subtype.ext (u.trans botValue.symm))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5301.claim_10 ↔ Audit.A5301s10.claim_1 := by
  have eq {T S : Op} (s : Tri S) : same (starF T S) (combine T S) :=
    fun f g => funext (star_eval s f g)
  constructor
  · intro u T S t s a b
    have z := fromNorm.mpr s
    have k := eq (T:=T) z
    have p := u T S (fromNorm.mpr t) z (fromArch.mpr a) (fromArch.mpr b)
    exact ⟨(sameLimit k).mp p.1,fun i => (sameRule k).mp (p.2 ((sameAssoc k).mpr i))⟩
  intro u T S t s a b
  have k := eq (T:=T) s
  have p := u T S (fromNorm.mp t) (fromNorm.mp s) (fromArch.mp a) (fromArch.mp b)
  exact ⟨(sameLimit k).mpr p.1,fun i => (sameRule k).mpr (p.2 ((sameAssoc k).mp i))⟩

end Sub.S5301s10
