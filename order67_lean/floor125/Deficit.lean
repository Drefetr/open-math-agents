import order67_lean.floor125.Caps
import order67_lean.floor125.Remainder

/-! Partial sets of common starts at the 65-edge boundary. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {x y : V} {C : Set67}

def PartialTest (Q : Host) : Prop :=
  ∀ x (C : Set67), (degree Q x = 8 ∨ degree Q x = 9) →
    (∀ v, C v → Q.adj x v) → degree Q x ≤ count C + 1 →
    (∀ v, C v → ¬ Blue (remGraph Q x) (prescribed Q x v)) →
    65 < edges (remGraph Q x)

/-- If the starts contain no edge, separating them from the one
possible omission gives a bipartition of the whole link. -/
theorem adjacent_starts (m : Minimal Q) (hx : support Q x)
    (sub : ∀ v, C v → Q.adj x v) (many : degree Q x ≤ count C + 1) :
    ∃ i j, C i ∧ C j ∧ Q.adj i j := by
  apply Classical.byContradiction
  intro no
  apply WitnessCore.no_split m hx
  refine ⟨fun v => decide (C v),?_⟩
  intro i j _ _ hi hj e same
  have ij := decide_eq_decide.mp same
  have ni : ¬ C i := fun a => no ⟨i,j,a,ij.mp a,e⟩
  have nj : ¬ C j := fun a => ni (ij.mpr a)
  have a := count_lt (S := C) (T := fun v => C v ∨ v = i)
    (fun _ h => .inl h) (.inr rfl) ni
  have b := count_lt (S := fun v => C v ∨ v = i) (T := Q.adj x)
    (fun v h => h.elim (sub v) (fun z => z.symm ▸ hi))
    hj (fun h => nj (h.resolve_right fun t => Q.loopless _ (t ▸ e)))
  unfold degree at many
  omega

/-- If no start permits deletion, all of C sees y. At degree four
the two disjoint prescribed neighbourhoods would partition the link. -/
theorem deficient (k : K4Free Q) (m : Minimal Q) (floor : Failure65 Q)
    (sizes : ∀ i v, Q.adj i v → count (prescribed Q i v) ≤ 9)
    (hx : support Q x) (sub : ∀ v, C v → Q.adj x v)
    (many : degree Q x ≤ count C + 1)
    (bad : ∀ v, C v → ¬ Blue (remGraph Q x) (prescribed Q x v))
    (few : edges (remGraph Q x) ≤ 65)
    (hy : remSet Q x y) (low : degree (remGraph Q x) y ≤ 7) :
    5 ≤ degree (remGraph Q x) y ∧ ∀ v, C v → Q.adj v y := by
  let R := remGraph Q x
  have inc : Sub R Q := cut_sub ..
  have tf (v) : NoTriangle R (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono inc)
  have must (v) (cv : C v) (del : ¬ Blue (minus R y) (prescribed Q x v)) : False := by
    have e := sub v cv
    have col : Colourable R := m.2 _ inc (fun rev => (rev e).2.1.2.1 rfl)
    have le : Sub (minus R y) R := cut_sub ..
    have b := floor _ _ (le.trans inc) (k.mono (le.trans inc)) (col.mono le)
      (fun i j l a b c t => tf v i j l a b c (t.mono le)) (sizes x v e) del
    rw [twice_edges] at b
    have := minus_edges R y
    have z : 1 ≤ degree R y := rem_positive m hy
    change edges R ≤ 65 at few
    omega
  have sees (v) (cv : C v) : Q.adj v y :=
    Classical.byContradiction fun miss =>
      must v cv (missed_restores (k.mono inc) (bad v cv) low (fun a => miss a.1))
  refine ⟨Nat.le_of_not_gt ?_,sees⟩
  intro less
  have dy : degree R y ≤ 4 := Nat.le_of_lt_succ less
  let A := fun v z => prescribed Q x v z ∧ R.adj y z
  have two (v) (cv : C v) : 2 ≤ count (A v) :=
    Nat.le_of_not_gt fun t => must v cv (small_restores (k.mono inc) (tf v)
      (bad v cv) (.inr ⟨dy,Nat.le_of_lt_succ t⟩))
  obtain ⟨i,j,ci,cj,e⟩ := adjacent_starts m hx sub many
  have dis (z) (a : A i z) (b : A j z) : False :=
    k y i j z (Q.symm (sees _ ci)) (Q.symm (sees _ cj)) a.2.1 ⟨e,b.1.1,Q.symm a.1.1⟩
  have part (z) (yz : R.adj y z) : A i z ∨ A j z := by
    apply Classical.byContradiction
    intro miss
    have := count_lt (S := fun u => A i u ∨ A j u) (T := R.adj y)
      (fun _ h => h.elim And.right And.right) yz miss
    have := count_disjoint_le (S := A i) (T := A j) (U := fun u => A i u ∨ A j u)
      (fun _ h => .inl h) (fun _ h => .inr h) dis
    have := two _ ci
    have := two _ cj
    unfold degree at dy
    omega
  apply must i ci
  apply restore_spokes (bad i ci) (fun z => decide (A i z))
  · intro a b ya yb ab same
    have eq := decide_eq_decide.mp same
    have ne (v) (cv : C v) (p : A v a) (q : A v b) : False :=
      k y v a b (Q.symm (sees v cv)) ya.1 yb.1 ⟨p.1.1,ab.1,Q.symm q.1.1⟩
    by_cases ai : A i a
    · exact ne i ci ai (eq.mp ai)
    exact ne j cj ((part a ya).resolve_left ai)
      ((part b yb).resolve_left (fun h => ai (eq.mpr h)))
  · exact fun t pt yt => decide_eq_true (show A i t from ⟨pt,yt⟩)

theorem cap16 (caps : AllCaps40 Q) {v} (hv : support Q v) : excess Q v ≤ 16 := by
  have b := caps v hv
  have := b.range
  have := b.eight
  have := b.nine
  have := b.ten
  have := b.eleven
  have := b.twelve
  have := mult_nonneg Q v 11
  have := mult_nonneg Q v 12
  omega

theorem partial_test (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (floor : Failure65 Q) : PartialTest Q := by
  intro x C d sub many bad
  apply Int.lt_of_not_ge
  intro few
  have hx := exists_nbr (show 1 ≤ degree Q x by omega)
  obtain ⟨v,_,cv,_,_⟩ := adjacent_starts m hx sub many
  let R := remGraph Q x
  let D := fun i => remSet Q x i ∧ degree R i ≤ 7
  have full (i) (h : D i) : degree R i = 5 ∧ degree Q i = 12 ∧ Q.adj v i ∧ degree Q x = 8 := by
    obtain ⟨a,b⟩ := deficient k m floor (fun _ _ => prescribe_size40 m caps)
      hx sub many bad few h.1 h.2
    have c : count C ≤ into Q (Q.adj x) i := count_mono
      (fun z hz => ⟨sub z hz,Q.symm (b _ hz)⟩)
    have := rem_degree h.1
    have := (caps i h.1.1).range
    unfold R
    exact ⟨by omega,by omega,b _ cv,by omega⟩
  have deficit : total (fun i => keep (remSet Q x i) 8 - keep (D i) 3) ≤
      total (fun i => (degree R i : Int)) := by
    apply total_le
    intro i
    by_cases a : D i
    · simp only [keep,if_pos a.1,if_pos a,(full i a).1]
      decide
    by_cases b : remSet Q x i
    · have : 8 ≤ degree R i := Nat.le_of_not_gt fun t => a ⟨b,Nat.le_of_lt_succ t⟩
      simp [keep,b,a]; omega
    · simp [keep,b,a]
  rw [total_sub,total_keep,total_keep,sum_degree,twice_edges] at deficit
  have size := rem_size n hx
  change edges R ≤ 65 at few
  have eq : degree Q x = 8 := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := D) (fun i h => no (full i h).2.2.2)
    omega
  have heavy : total (fun i => keep (D i) 4) ≤ excess Q v := by
    unfold excess neighbours
    apply total_le
    intro i
    by_cases a : D i
    · have t := (full i a).2.2.1
      rw [incident_weight t]
      simp [keep,a,t,(full i a).2.1]
    · by_cases t : Q.adj v i
      · have := (caps i ⟨v,Q.symm t⟩).range.1
        rw [incident_weight t]
        simp [keep,t,a]; omega
      · simp [keep,a,t]
  rw [total_keep] at heavy
  have := cap16 caps (v := v) ⟨x,Q.symm (sub v cv)⟩
  omega

end Erdos151.Order67.Floor125
