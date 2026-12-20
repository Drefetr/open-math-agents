import order67_lean.pathrank.Ten
import order67_lean.pathrank.Relax

/-! Unprescribed TenPrice accounting. Every term is evaluated on Q itself.
The small-link test needs no path placement or prescribed rank estimate. -/

namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33 PathRank
open scoped Classical

variable {G Q : Host} {v : V}

/-- Ordered link size counts each incident triangle twice. The only
nonzero adjustment is the signed price on light-heavy incidences. -/
noncomputable def score (Q : Host) (v : V) : Int :=
  52 * linkPairs Q v - tenAdjustment Q (fun _ => False) v

noncomputable def slack (Q : Host) (v : V) : Int :=
  488 * keep (support Q v) 1 + 1680 * weight Q v - score Q v

/-- Exactly the exceptional range to which to apply the degree-ten test. -/
def TenTest (Q : Host) : Prop :=
  ∀ v, degree Q v = 10 → count (highIn Q (fun _ => False) v) ≤ 4 → score Q v < 3776

def PriceTests (Q : Host) : Prop :=
  NineLocal Q (fun _ => False) ∧ TenTest Q

/-- Optional reuse of the unfiltered path catalogue. No prescribed-path
implication, order filter, or rank estimate enters this step. -/
theorem ofRaw (k : K4Free G) (w : Witness G Q)
    (cov : RawCover Q (fun _ => False)) (ten : TenTest Q) : PriceTests Q := by
  refine ⟨?_,ten⟩
  intro v h sm
  obtain ⟨g,hg,m,hm,⟨a⟩⟩ := cov v h sm
  have ok := List.all_eq_true.mp checkedSlack g hg
  unfold Group.tenCheck at ok
  have test := of_decide_eq_true (List.all_eq_true.mp ok m hm)
  rw [a.ordered_transfer,a.ten_transfer id (fun i hi => minimum k w i hi.1),a.size] at test
  exact test

/-- Strengthen PathRank.tenMany by retaining the extra slack for five
or more heavy positions. Transfer the price discount on every mixed
pair in the link to its heavy endpoint. -/
theorem manyHeavy (k : K4Free Q) (m : Minimal Q) (d : degree Q v = 10)
    (many : 5 ≤ count (highIn Q (fun _ => False) v)) : score Q v ≤ 3595 := by
  let X : Set67 := fun _ => False
  let S := Q.adj v
  let R := highIn Q X v
  have aux : score Q v + 304 * (count R : Int) +
      22 * mass Q S R ≤ 484 * (degree Q v : Int) + 22 * mass Q R S + 22 * mass Q R R := by
    rw [score,link_into]
    change 52 * mass Q S S - total (fun i => keep (S i) (tenSigned Q X v i)) +
      304 * (count R : Int) + 22 * mass Q S R ≤
      484 * (count S : Int) + 22 * mass Q R S + 22 * mass Q R R
    unfold mass
    rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_mul,← total_mul,
      ← total_mul,← total_sub,← total_add,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    by_cases e : Q.adj v i
    · have hi : into Q S i + 4 ≤ degree Q v :=
        (R13.root_strong k m (show support Q v from ⟨_,e⟩)).codegree k e
      have dark : ¬ outsideLight Q X v := fun t => by have := t.2; omega
      have pj : into Q R i ≤ into Q S i := count_mono fun _ t => ⟨t.1.1,t.2⟩
      have eq : tenFee Q X v i = tenPrice (into Q S i) (into Q R i) := by
        unfold tenFee
        congr 1
        apply congrArg count
        funext z
        exact propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
      have line : 52 * (into Q S i : Int) + tenPrice (into Q S i) (into Q R i) +
          22 * into Q R i ≤ 484 := by
        unfold tenPrice
        split <;> omega
      have yes : S i := e
      have iffR : R i ↔ ¬ outsideLight Q X i := ⟨fun h => h.2,fun h => ⟨e,h⟩⟩
      by_cases light : outsideLight Q X i <;>
        simp only [keep,tenSigned,dark,yes,iffR,eq,light,not_true,not_false_eq_true,
          if_true,if_false] <;> omega
    · have no : ¬ S i := e
      have noR : ¬ R i := fun h => e h.1
      simp [keep,no,noR]
  let F := cut Q R
  have tf : ∀ i j l, ¬ Tri F i j l := fun i j l t =>
    k v i j l t.1.2.1.1 t.2.1.2.1.1 t.2.2.2.1.1 (t.mono (cut_sub ..))
  have eq : mass F R R = mass Q R R := by
    apply total_congr
    intro i
    by_cases h : R i
    · have same : into F R i = into Q R i :=
        Nat.le_antisymm (count_mono fun _ t => ⟨t.1,t.2.1⟩)
          (count_mono fun _ t => ⟨t.1,t.2,h,t.1⟩)
      simp [same]
    · simp [keep,h]
  have b := Weighted27.mantel tf R
  rw [eq] at b
  rw [mass_symm Q S R,d] at aux
  have size : count R ≤ degree Q v := count_mono fun _ t => t.1
  change 5 ≤ count R at many
  have cases : count R = 5 ∨ count R = 6 ∨ count R = 7 ∨ count R = 8 ∨
      count R = 9 ∨ count R = 10 := by omega
  rcases cases with h|h|h|h|h|h <;> rw [h] at b aux <;> omega

theorem tenStrict (k : K4Free Q) (m : Minimal Q) (test : TenTest Q) (d : degree Q v = 10) :
    score Q v < 3776 := by
  by_cases few : count (highIn Q (fun _ => False) v) ≤ 4
  · exact test v d few
  have := manyHeavy k m d (by omega)
  omega

/-- Eight and nine use every seed mask without filtering on paths.
At degree eleven or more, 484 per spoke leaves more than 72 units. -/
theorem localSlack (k : K4Free G) (c : Cap G) (w : Witness G Q)
    (tests : PriceTests Q) (v : V) :
    0 ≤ slack Q v ∧ (10 ≤ degree Q v → 72 < slack Q v) := by
  have sub := w.1.trans (marked_sub G)
  have kq := k.mono sub
  have top i := Nat.le_trans (degree_mono sub i) (degree_le k c i)
  by_cases h : support Q v
  · have bound : score Q v ≤ 488 + 1680 * ((degree Q v : Int) - 8) ∧
        (10 ≤ degree Q v → score Q v + 72 < 488 + 1680 * ((degree Q v : Int) - 8)) := by
      by_cases sm : degree Q v ≤ 9
      · exact ⟨tests.1 v ⟨h,id⟩ sm,by omega⟩
      by_cases d : degree Q v = 10
      · have := tenStrict kq w.2 tests.2 d
        omega
      have : score Q v ≤ 484 * (degree Q v : Int) := spoke_bound kq w.2 top h
      omega
    simp only [slack,weight,keep,if_pos h]
    omega
  · have off : ∀ j, ¬ Q.adj v j := fun _ e => h ⟨_,e⟩
    have nil (j) : degree (cut Q (Q.adj v)) j = 0 := count_empty fun _ e => off j e.2.1
    simp [slack,score,keep,h,weight,isolated h,linkPairs,← sum_degree,nil,
      tenAdjustment,neighbours,off]

/-- Each additional triangle above rank costs exactly 312. -/
theorem slackIdentity (Q : Host) :
    total (slack Q) + 312 * (triangles Q - edges Q) =
      1524 * exc Q - 760 * (order Q : Int) := by
  unfold slack score
  rw [total_sub,total_add,total_sub,total_mul,total_mul,total_mul,indicator,
    sum_weight,ten_cancel]
  have tri : total (linkPairs Q) = 6 * triangles Q := triangle_count _
  have tw := twice_edges Q
  unfold exc
  unfold order at *
  omega

theorem slackBound (m : Minimal Q) :
    total (slack Q) ≤ 1524 * exc Q - 760 * (order Q : Int) := by
  have := (rank_iff Q).mp (triangle_rank m)
  have := slackIdentity Q
  omega

theorem nonnegTotal {f : V → Int} (pos : ∀ x, 0 ≤ f x) : 0 ≤ total f := by
  have := total_le (f := fun _ => 0) pos
  rwa [total_zero] at this

theorem pointBound {f : V → Int} (pos : ∀ x, 0 ≤ f x) (i : V) : f i ≤ total f := by
  have a : total (fun v => keep (v = i) (f i)) ≤ total f := by
    apply total_le
    intro v
    by_cases h : v = i
    · simp [keep,h]
    simpa [keep,h] using pos v
  rw [total_keep,count_singleton] at a
  simpa using a

theorem weakPrice (k : K4Free G) (c : Cap G) (w : Witness G Q) (tests : PriceTests Q) :
    760 * (order Q : Int) ≤ 1524 * exc Q := by
  have := nonnegTotal (fun v => (localSlack k c w tests v).1)
  have := slackBound w.2
  omega

/-- Equality here means N = 2F. The price inequality itself can have slack. -/
structure EqualityData (Q : Host) : Prop where
  degrees : ∀ v, support Q v → degree Q v = 8 ∨ degree Q v = 9
  nines : (count (fun v => degree Q v = 9) : Int) = exc Q
  eights : (count (fun v => degree Q v = 8) : Int) = exc Q
  nonneg : ∀ v, 0 ≤ slack Q v
  budget : total (slack Q) = 2 * (order Q : Int)
  tight : triangles Q = edges Q

theorem priceEquality (k : K4Free G) (c : Cap G) (w : Witness G Q) (tests : PriceTests Q)
    (hi : order Q ≤ 37) (eq : (order Q : Int) = 2 * exc Q) : EqualityData Q := by
  have nn := fun v => (localSlack k c w tests v).1
  have idn := slackIdentity Q
  have rk := (rank_iff Q).mp (triangle_rank w.2)
  have tt := nonnegTotal nn
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  have deg : ∀ v, support Q v → degree Q v = 8 ∨ degree Q v = 9 := by
    intro i s
    have lo := minimum k w i s
    have p := pointBound nn i
    have := (localSlack k c w tests i).2
    omega
  have nines : (count (fun v => degree Q v = 9) : Int) = exc Q := by
    rw [← indicator,exc,← sum_weight]
    apply total_congr
    intro i
    by_cases s : support Q i
    · rcases deg i s with d|d <;> simp [weight,keep,s,d]
    simp [weight,keep,s,isolated s]
  refine ⟨deg,nines,?_,nn,by omega,by omega⟩
  have sum : (count (fun v => degree Q v = 8) : Int) + count (fun v => degree Q v = 9) =
      (order Q : Int) := by
    unfold order
    rw [← indicator,← indicator,← indicator,← total_add]
    apply total_congr
    intro i
    by_cases s : support Q i
    · rcases deg i s with d|d <;> simp [keep,s,d]
    simp [keep,s,isolated s]
  omega

end Erdos151.Order67.LowerDensity
