import MaxCaps

/-! For an undeleted active host the two parts of every trajectory
    cut depend only on (q,h) and (q,b) respectively. Check the
    105 entries of each table once, then use them at every host. -/
namespace Erdos151.Cap21.Limit.MaxScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Slice)

structure Fast where
  c : Caps
  left : ℕ
  right : ℕ

namespace Fast

def entry (t q b : ℕ) := Caps.get t (105-(22-q)*(23-q)/2+b)

def leftPart (q h : ℕ) (j : Slice) :=
  let c := max 0 (min ((q:ℤ)-8) ((j.r-1+2*(P.width-(h:ℤ)))/3))
  j.value (-20) c 0 0

def rightPart (q b : ℕ) (j : Slice) :=
  let e := (q:ℤ)-8
  let w := min (max 0 ((3*e+2*(b:ℤ)-2*P.width-j.r+3)/3)) (max 0 e)
  j.value (-20) 0 (e-w) 0

def checked (t : Fast) :=
  (interval 8 21).all fun q => (interval 0 (21-q)).all fun b =>
    decide ((t.c.p.b.cuts.map (leftPart q b)).sum = entry t.left q b ∧
      (t.c.p.b.cuts.map (rightPart q b)).sum = entry t.right q b)

def score (t : Fast) (x : CutRow) :=
  P.host t.c.p.b 0 x +
    (if 2*(x.h:ℤ) ≤ -20+2*P.width then (t.c.p.b.reserve:ℤ) else 0) +
    (entry t.left x.q x.h + entry t.right x.q x.b)

def test (t : Fast) (m : ℕ) :=
  (rows P true m).all fun x => !t.c.p.active x ||
    (interval x.h x.b).all fun b =>
      decide (t.score x + t.c.value x.q x.r b -
        ((t.c.p.crossing:ℤ)-t.c.p.bare)*((x.b:ℤ)-b) ≤ t.c.p.l.stay)

theorem sum (js : List Slice) (x : CutRow) (on : x.live = true) :
    (js.map (fun j => P.cut j (-20) x false 0 0)).sum =
      (js.map (leftPart x.q x.h)).sum + (js.map (rightPart x.q x.b)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have one : P.cut j (-20) x false 0 0 = leftPart x.q x.h j + rightPart x.q x.b j := by
      simp only [Model.cut,leftPart,rightPart,Slice.value,CutRow.excess,on,if_true,
        Bool.false_and,Bool.false_eq_true,if_false]
      split <;> ring
    simp only [List.map_cons,List.sum_cons,one,ih]
    ring

theorem sound {t : Fast} {m : ℕ} (hm : m ≤ 21) (table : t.checked) (ok : t.test m) :
    t.c.stayTest m := by
  apply List.all_eq_true.mpr
  intro x mem
  have h := List.all_eq_true.mp ok x mem
  have eq : t.c.p.cap x = t.score x := by
    have v : P.valid x ∧ x.live = true := by
      unfold rows at mem
      split at mem
      · simp at mem
      · simp only [List.mem_flatMap,List.mem_map,if_true] at mem
        obtain ⟨b,hb,a,ha,q,hq,rfl⟩ := mem
        change b ∈ interval 0 (21-m) at hb
        simp only [interval,List.mem_map,List.mem_range] at hb ha hq
        obtain ⟨_,_,rfl⟩ := hb
        obtain ⟨_,_,rfl⟩ := ha
        obtain ⟨_,_,rfl⟩ := hq
        simp [Model.valid,CutRow.d,P,atOrder,model179] at *
        omega
    obtain ⟨v,on⟩ := v
    have lo := v.2.2.2.2 on
    have md : x.m+x.b ≤ 21 := v.2.1
    have qm := v.2.2.2.1
    have lim : x.h ≤ x.b := Nat.sub_le ..
    have row := List.all_eq_true.mp table x.q (in_interval lo (by omega))
    have a := (of_decide_eq_true (List.all_eq_true.mp row x.h (in_interval (by omega) (by omega)))).1
    have b := (of_decide_eq_true (List.all_eq_true.mp row x.b (in_interval (by omega) (by omega)))).2
    unfold Plan.cap Model.stay score
    rw [sum _ x on,a,b]
  simp only [eq]
  exact h

#print axioms sound
end Fast
end Erdos151.Cap21.Limit.MaxScreen
