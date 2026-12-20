import order67_lean.pathrank.Core

/-! Pivot reductions for the order-18 and order-19 prescribed obstructions.
All degrees except the slack budget and the lost spoke count are taken in H.
The head-colouring searches remain separate inputs. -/

namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {Q H : Host} {v x y z w : V} {A B C X : Set67}

private def Joined (H : Host) (A B : Set67) : Prop :=
  ∀ i, A i → ∀ j, B j → H.adj i j

/-- A subgraph suffices. Independence of the three parts follows below. -/
def Has333 (H : Host) : Prop :=
  ∃ A B C : Set67, count A = 3 ∧ count B = 3 ∧ count C = 3 ∧
    (∀ i, A i → ∀ j, B j → H.adj i j) ∧
    (∀ i, B i → ∀ j, C j → H.adj i j) ∧
    (∀ i, C i → ∀ j, A j → H.adj i j)

private theorem Joined.flip (h : Joined H A B) : Joined H B A :=
  fun i hi j hj => H.symm (h j hj i hi)

private theorem member3 (size : count A = 3) : ∃ i, A i := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := A) (fun i h => no ⟨i,h⟩)
  omega

private theorem pair_unique {R : Set67} {i j a b : V}
    (small : count R ≤ 2) (ri : R i) (rj : R j) (ij : H.adj i j)
    (ra : R a) (rb : R b) (ab : H.adj a b) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have uniq {p q : V} (rp : R p) (rq : R q) (ip : i ≠ p) (iq : i ≠ q) : p = q := by
    let rest : Set67 := fun u => R u ∧ i ≠ u
    have lt := count_lt (S := rest) (fun _ h => h.1) ri (fun h => h.2 rfl)
    exact one (A := rest) (by omega) ⟨rp,ip⟩ ⟨rq,iq⟩
  have ne : i ≠ j := fun e => H.loopless _ (e ▸ ij)
  by_cases ia : i = a
  · exact .inl ⟨ia,uniq rj rb ne (fun e => H.loopless _ ((ia.symm.trans e) ▸ ab))⟩
  by_cases ib : i = b
  · exact .inr ⟨ib,uniq rj ra ne ia⟩
  exact (H.loopless _ (uniq ra rb ia ib ▸ ab)).elim

/-- With a K₃,₃ in a link, separate all vertices seeing A from the rest.
By K₄-freeness all uncut edges lie off the six positions. -/
theorem degree_of_link33 (k : K4Free H) (bad : ¬ WitnessCore.Split H (H.adj w))
    (na : count A = 3) (nb : count B = 3)
    (sa : ∀ i, A i → H.adj w i) (sb : ∀ i, B i → H.adj w i)
    (ab : ∀ i, A i → ∀ j, B j → H.adj i j) : 9 ≤ degree H w := by
  apply Classical.byContradiction
  intro small
  let U := fun i => A i ∨ B i
  let R := fun i => H.adj w i ∧ ¬ U i
  have six := count_disjoint_le (S := A) (T := B) (U := U)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun i a b => H.loopless _ (ab i a i b))
  have room := count_disjoint_le (S := U) (T := R) (U := H.adj w)
    (fun i h => h.elim (sa i) (sb i)) (fun _ h => h.1) (fun _ h r => r.2 h)
  unfold degree at small
  have two : count R ≤ 2 := by omega
  obtain ⟨a,ha⟩ := member3 na
  obtain ⟨b,hb⟩ := member3 nb
  let sees := fun i => ∃ j, A j ∧ H.adj i j
  have loc {i j : V} (wi : H.adj w i) (wj : H.adj w j) (ij : H.adj i j)
      (eq : sees i ↔ sees j) : R i := by
    refine ⟨wi,?_⟩
    rintro (ai|bi)
    · obtain ⟨u,au,iu⟩ := eq.mpr ⟨i,ai,H.symm ij⟩
      exact k w i u b wi (sa u au) (sb b hb) ⟨iu,ab u au b hb,H.symm (ab i ai b hb)⟩
    · obtain ⟨u,au,ju⟩ := eq.mp ⟨a,ha,H.symm (ab a ha i bi)⟩
      exact k w i j u wi wj (sa u au) ⟨ij,ju,ab u au i bi⟩
  apply bad
  refine ⟨fun i => decide (sees i),?_⟩
  intro i j s t wi wj ij eq ws wt st es
  have e : sees i ↔ sees j := decide_eq_decide.mp eq
  have f : sees s ↔ sees t := decide_eq_decide.mp es
  exact pair_unique two (loc wi wj ij e) (loc wj wi (H.symm ij) e.symm) ij
    (loc ws wt st f) (loc wt ws (H.symm st) f.symm) st

/-- On the outside light vertices an edge has at most one outside light
common neighbour. This is the two-star/four-star input from Path19. -/
def OutsideDiamond (H : Host) (X : Set67) : Prop :=
  ∀ w i j t, ¬ X w → ¬ X i → ¬ X j → ¬ X t →
    degree H w = 8 → degree H i = 8 → degree H j = 8 → degree H t = 8 →
    H.adj w i → H.adj w j → H.adj w t → H.adj i j → H.adj i t → j = t

/-- With at most one path neighbour, the remaining matching admits a cut.
Put the path neighbour on the first side. Put the endpoint of each pair
that sees this neighbour on the other side, breaking ties by vertex order.
This step uses no classification of eight-position links. -/
theorem two_path_contacts (k : K4Free H) (bad : ¬ WitnessCore.Split H (H.adj w))
    (hw : support H w) (out : ¬ X w) (diamond : OutsideDiamond H X)
    (light : ∀ i, support H i → ¬ X i → degree H i = 8) : 2 ≤ into H X w := by
  apply Classical.byContradiction
  intro few
  let touch := fun i => ∃ a, X a ∧ H.adj w a ∧ H.adj i a
  let first := fun i => X i ∨ (¬ touch i ∧ ∃ j, H.adj w j ∧ ¬ X j ∧ H.adj i j ∧
    (touch j ∨ i < j))
  have rule {i j : V} (wi : H.adj w i) (wj : H.adj w j) (ij : H.adj i j)
      (oi : ¬ X i) (oj : ¬ X j) : first i ↔ ¬ touch i ∧ (touch j ∨ i < j) := by
    constructor
    · intro h
      obtain ⟨nt,t,wt,ot,it,d⟩ := h.resolve_left oi
      have eq := diamond w i t j out oi ot oj (light w hw out)
        (light i ⟨w,H.symm wi⟩ oi) (light t ⟨w,H.symm wt⟩ ot)
        (light j ⟨w,H.symm wj⟩ oj) wi wt wj it ij
      exact ⟨nt,eq ▸ d⟩
    · exact fun h => .inr ⟨h.1,j,wj,oj,ij,h.2⟩
  have uniq {a b : V} (xa : X a) (xb : X b) (wa : H.adj w a) (wb : H.adj w b) : a = b :=
    one (A := fun i => X i ∧ H.adj w i) (show into H X w ≤ 1 by omega) ⟨xa,wa⟩ ⟨xb,wb⟩
  apply bad
  refine ⟨fun i => decide (first i),?_⟩
  intro i j _ _ wi wj ij eq
  exfalso
  have e : first i ↔ first j := decide_eq_decide.mp eq
  by_cases xi : X i
  · rcases e.mp (.inl xi) with xj|h
    · exact H.loopless _ (uniq xi xj wi wj ▸ ij)
    · exact h.1 ⟨i,xi,wi,H.symm ij⟩
  by_cases xj : X j
  · exact ((e.mpr (.inl xj)).resolve_left xi).1 ⟨j,xj,wj,ij⟩
  rw [rule wi wj ij xi xj,rule wj wi (H.symm ij) xj xi] at e
  have ne : i ≠ j := fun h => H.loopless _ (h ▸ ij)
  by_cases ti : touch i
  · have tj : touch j := Classical.byContradiction fun no => (e.mpr ⟨no,.inl ti⟩).1 ti
    obtain ⟨a,xa,wa,ia⟩ := ti
    obtain ⟨b,xb,wb,jb⟩ := tj
    exact k w i j b wi wj wb ⟨ij,jb,H.symm (uniq xa xb wa wb ▸ ia)⟩
  by_cases tj : touch j
  · exact (e.mp ⟨ti,.inl tj⟩).1 tj
  simp only [ti,tj,not_false_eq_true,false_or,true_and] at e
  change i.val < j.val ↔ j.val < i.val at e
  have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
  by_cases h : i.val < j.val
  · have := e.mp h; omega
  have : ¬ j.val < i.val := fun z => h (e.mpr z)
  omega

/-- A nonnegative TenPrice slack vector with the degree-13 lower price. -/
def PivotSlack (Q : Host) : Prop :=
  ∃ f : V → Int, (∀ i, 0 ≤ f i) ∧ (∀ i, degree Q i = 13 → 2036 ≤ f i) ∧
    total f ≤ 1524 * Lower33.exc Q - 760 * (order Q : Int)

theorem at_most_two_thirteens (slack : PivotSlack Q) (size : 29 ≤ order Q)
    (exc : Lower33.exc Q ≤ 18) : count (fun i => degree Q i = 13) ≤ 2 := by
  obtain ⟨f,pos,price,lim⟩ := slack
  have bound : total (fun i => keep (degree Q i = 13) 2036) ≤ total f := by
    apply total_le
    intro i
    by_cases h : degree Q i = 13
    · simpa [keep,h] using price i h
    · simpa [keep,h] using pos i
  let big : Set67 := fun i => degree Q i = 13
  change count big ≤ 2
  rw [total_keep] at bound
  change (count big : Int) * 2036 ≤ total f at bound
  omega

private theorem path_three (x y z : V) : count (pathSet x y z) ≤ 3 := by
  let Y := fun i => i = y ∨ i = z
  have two := count_cover_le (U := Y) (S := fun i => i = y)
    (T := fun i => i = z) (fun _ h => h)
  have three := count_cover_le (U := pathSet x y z) (S := fun i => i = x)
    (T := Y) (fun _ h => h)
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  omega

/-- In a complete tripartite subgraph each part is independent, hence
cannot be consumed by the three vertices of the path. -/
private theorem free_position (k : K4Free H) (xy : H.adj x y) (z : V)
    (na : count A = 3) (nb : count B = 3) (nc : count C = 3)
    (ab : Joined H A B) (bc : Joined H B C) (ca : Joined H C A) :
    ∃ i, A i ∧ ¬ pathSet x y z i := by
  apply Classical.byContradiction
  intro no
  have sub (i : V) (h : A i) : pathSet x y z i :=
    Classical.byContradiction fun e => no ⟨i,h,e⟩
  have allA (i : V) (h : pathSet x y z i) : A i := by
    apply Classical.byContradiction
    intro miss
    have lt := count_lt sub h miss
    have upper := path_three x y z
    omega
  have ax := allA x (.inl rfl)
  have ay := allA y (.inr (.inl rfl))
  obtain ⟨b,hb⟩ := member3 nb
  obtain ⟨c,hc⟩ := member3 nc
  exact k x y b c xy (ab x ax b hb) (H.symm (ca c hc x ax))
    ⟨ab y ay b hb,bc b hb c hc,ca c hc y ay⟩

namespace PathCore

/-- The residual triangle meets each part once and avoids the path. The
middle misses one of its vertices, whose link contains a K₃,₃. -/
theorem pivot18 (p : PathCore Q H v x y z) (k : K4Free Q) (trip : Has333 H) :
    ∃ w, support H w ∧ ¬ pathSet x y z w ∧ ¬ H.adj w y ∧ 9 ≤ degree H w := by
  obtain ⟨A,B,C,na,nb,nc,ab,bc,ca⟩ := trip
  have h4 := k.mono p.subQ
  obtain ⟨a,ha,oa⟩ := free_position h4 p.xy z na nb nc ab bc ca
  obtain ⟨b,hb,ob⟩ := free_position h4 p.xy z nb nc na bc ca ab
  obtain ⟨c,hc,oc⟩ := free_position h4 p.xy z nc na nb ca ab bc
  have sa : support H a := ⟨b,ab a ha b hb⟩
  have sb : support H b := ⟨c,bc b hb c hc⟩
  have sc : support H c := ⟨a,ca c hc a ha⟩
  by_cases ay : H.adj a y
  case neg =>
    exact ⟨a,sa,oa,ay,degree_of_link33 h4 (p.no_split sa oa) nb nc
      (ab a ha) (Joined.flip ca a ha) bc⟩
  by_cases by' : H.adj b y
  case neg =>
    exact ⟨b,sb,ob,by',degree_of_link33 h4 (p.no_split sb ob) nc na
      (bc b hb) (Joined.flip ab b hb) ca⟩
  have cy : ¬ H.adj c y := fun e => h4 y a b c (H.symm ay) (H.symm by') (H.symm e)
    ⟨ab a ha b hb,bc b hb c hc,ca c hc a ha⟩
  exact ⟨c,sc,oc,cy,degree_of_link33 h4 (p.no_split sc oc) na nb
    (ca c hc) (Joined.flip bc c hc) ab⟩

/-- Each path vertex lost its spoke to v. There are at most 35 incidences
in H on the path and at least four go to the two prescribed edges. -/
theorem path_contacts (p : PathCore Q H v x y z) (d : ∀ i, degree Q i ≤ 13)
    (few : count (fun i => degree Q i = 13) ≤ 2) :
    mass H (pathSet x y z) (complement (pathSet x y z)) ≤ 31 := by
  let X := pathSet x y z
  let big := fun i => degree Q i = 13
  have sub : ∀ i, X i → Q.adj v i := by
    rintro i (rfl|rfl|rfl)
    · exact p.path.vx
    · exact p.path.vy
    · exact p.path.vz
  have path (i) (hi : X i) : 1 ≤ into H X i := by
    have pos : ∃ j, X j ∧ H.adj i j := by
      rcases hi with rfl|rfl|rfl
      · exact ⟨y,.inr (.inl rfl),p.xy⟩
      · exact ⟨z,.inr (.inr rfl),p.yz⟩
      · exact ⟨y,.inr (.inl rfl),H.symm p.yz⟩
    obtain ⟨j,hj⟩ := pos
    have le : count (fun u => u = j) ≤ into H X i :=
      count_mono fun _ e => e.symm ▸ hj
    rw [count_singleton] at le
    exact le
  have two : 2 ≤ into H X y := by
    have le := count_disjoint_le (S := fun i => i = x) (T := fun i => i = z)
      (U := fun i => X i ∧ H.adj y i)
      (fun _ e => e.symm ▸ (show X x ∧ H.adj y x from ⟨.inl rfl,H.symm p.xy⟩))
      (fun _ e => e.symm ▸ (show X z ∧ H.adj y z from ⟨.inr (.inr rfl),p.yz⟩))
      (fun _ e h => p.path.ne (e.symm.trans h))
    rw [count_singleton,count_singleton] at le
    exact le
  have bound : mass H X (complement X) + (count (fun i => i = y) : Int) ≤
      (count X : Int) * 10 + (count big : Int) := by
    unfold mass
    rw [← indicator,← total_keep,← indicator,← total_add,← total_add]
    apply total_le
    intro i
    by_cases hi : X i
    · have lt : degree H i < degree Q i :=
        count_lt (fun _ e => p.subQ e) (Q.symm (sub i hi)) (fun e => (p.sub e).2.2 rfl)
      have di := d i
      have pi := path i hi
      have eq := partition_degree H X i
      simp only [keep,hi,if_true,big]
      by_cases e : i = y
      · subst i; simp only [if_true]; split <;> omega
      · simp only [e,if_false]; split <;> omega
    · have ne : i ≠ y := fun h => hi (h.symm ▸ (show X y from .inr (.inl rfl)))
      simp only [keep,hi,ne,if_false]
      split <;> omega
  rw [count_singleton] at bound
  have size : count X ≤ 3 := path_three x y z
  change count big ≤ 2 at few
  change mass H X (complement X) ≤ 31
  omega

/-- If all sixteen outside positions were eights, their links would
force 32 contacts against a budget of 31. -/
theorem pivot19 (p : PathCore Q H v x y z) (k : K4Free Q) (d : ∀ i, degree Q i ≤ 13)
    (few : count (fun i => degree Q i = 13) ≤ 2) (size : order H = 19)
    (diamond : OutsideDiamond H (pathSet x y z)) :
    ∃ w, support H w ∧ ¬ pathSet x y z w ∧ 9 ≤ degree H w := by
  let X := pathSet x y z
  let W := fun i => support H i ∧ ¬ X i
  have cover : order H ≤ count X + count W :=
    count_cover_le (fun i hi => (Classical.em (X i)).imp_right (fun h => ⟨hi,h⟩))
  have nx : count X ≤ 3 := path_three x y z
  have upper := p.path_contacts d few
  change mass H X (complement X) ≤ 31 at upper
  rw [mass_symm] at upper
  apply Classical.byContradiction
  intro no
  have light (i) (hi : support H i) (out : ¬ X i) : degree H i = 8 := by
    have lo := p.minimum k hi out
    have hi' : ¬ 9 ≤ degree H i := fun e => no ⟨i,hi,out,e⟩
    omega
  have lower : (count W : Int) * 2 ≤ mass H (complement X) X := by
    unfold mass
    rw [← total_keep]
    apply total_le
    intro i
    by_cases h : W i
    · have c : 2 ≤ into H X i := two_path_contacts (k.mono p.subQ) (p.no_split h.1 h.2)
        h.1 h.2 diamond light
      simp only [keep,h,complement,h.2,not_false_eq_true,if_true]
      omega
    · simp only [keep,h,if_false]
      split <;> omega
  omega

end PathCore

/-- The historical head-colouring obligations, restricted to this H and path.
The first field covers Path17 and the nontripartite result of Path18.
The second covers Path17 and inside8. The third includes the Path19
near-tripartite, joined-pair and complete tripartite residuals. -/
structure PivotTests (H : Host) (x y z : V) : Prop where
  small : order H ≤ 18 → ¬ Has333 H → Blue H (pathSet x y z)
  eight : order H ≤ 18 → ∀ w, support H w → ¬ pathSet x y z w →
    ¬ H.adj w y → 9 ≤ degree H w → Blue H (pathSet x y z)
  nine : order H = 19 → ∀ w, support H w → ¬ pathSet x y z w →
    9 ≤ degree H w → Blue H (pathSet x y z)

theorem PathCore.order19 (p : PathCore Q H v x y z) (k : K4Free Q)
    (tests : PivotTests H x y z) : 19 ≤ order H := by
  apply Nat.le_of_not_gt
  intro small
  by_cases trip : Has333 H
  · obtain ⟨i,si,oi,mi,di⟩ := p.pivot18 k trip
    exact p.fails (tests.eight (by omega) i si oi mi di)
  · exact p.fails (tests.small (by omega) trip)

theorem PathCore.order20 (p : PathCore Q H v x y z) (k : K4Free Q)
    (d : ∀ i, degree Q i ≤ 13) (tests : PivotTests H x y z)
    (few : count (fun i => degree Q i = 13) ≤ 2)
    (diamond : OutsideDiamond H (pathSet x y z)) : 20 ≤ order H := by
  have lo := p.order19 k tests
  apply Nat.le_of_not_gt
  intro small
  have size : order H = 19 := by omega
  obtain ⟨i,si,oi,di⟩ := p.pivot19 k d few size diamond
  exact p.fails (tests.nine size i si oi di)

/-! The nine-position check can also be used directly in the nontripartite
case at order 18. When the pivot has degree eight, the unpadded exceptional
row constructions have eight rows instead of nine. We keep the required
certificate separate from both the enumeration and the pivot proof. -/

/-- Remaining supported vertices, without the pivot or its rows. -/
def residual (H : Host) (w : V) : Set67 :=
  fun i => support H i ∧ i ≠ w ∧ ¬ H.adj w i

theorem residual_size (hw : support H w) :
    1 + degree H w + count (residual H w) = order H := by
  let A := fun i => i = w ∨ H.adj w i
  have size : count (fun i => i = w) + count (H.adj w) = count A :=
    Nat.le_antisymm (count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ e h => H.loopless _ (e ▸ h))) (count_cover_le (fun _ h => h))
  rw [count_singleton] at size
  unfold degree
  rw [size]
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun i h => h.elim (fun e => e.symm ▸ hw)
      (fun wi => ⟨w,H.symm wi⟩)) (fun _ h => h.1)
      (fun _ a h => a.elim h.2.1 h.2.2)
  · apply count_cover_le
    intro i h
    by_cases a : A i
    · exact .inl a
    · exact .inr ⟨h,fun e => a (.inl e),fun e => a (.inr e)⟩

/-- A padded residual exception cannot contain a padding isolate. All three
exception families have a nonempty complete join covering all nine slots.
Take the independent pair against the other seven in the joined-pair case,
and B against A ∪ C in the tripartite cases (the missing edge is in AC).
Here `D` is the residual after padding inside the ambient vertex type. -/
theorem exceptional_rows {D : Host} (hw : support H w) (small : order H ≤ 19)
    (sub : Sub D (cut H (residual H w)))
    (nine : count (fun i => A i ∨ B i) = 9)
    (a : ∃ i, A i) (b : ∃ j, B j)
    (join : ∀ i, A i → ∀ j, B j → D.adj i j) :
    9 ≤ count (residual H w) ∧ degree H w ≤ 9 ∧
    (order H = 19 → 9 ≤ degree H w → degree H w = 9) := by
  obtain ⟨i,ai⟩ := a
  obtain ⟨j,bj⟩ := b
  have le : count (fun i => A i ∨ B i) ≤ count (residual H w) := by
    apply count_mono
    rintro t (at'|bt)
    · exact (sub (join t at' j bj)).2.1
    · exact (sub (join i ai t bt)).2.2
  rw [nine] at le
  have := residual_size hw
  exact ⟨le,by omega,by omega⟩

/-- Edges between rows are blue. The crossing's first argument is always
the non-row vertex. In the standard construction the isolated pivot lies
in the non-row set, has no head and sends only red spokes. -/
noncomputable def stitch (S : Set67) (r g : Paint) : Paint := fun i j =>
  if S i then (if S j then true else g j i)
  else if S j then g i j else r i j

/-- Conditions also usable in the explicit exceptional constructions.
The row set may omit a vertex if a construction moves it into the
residual graph. Edges incident to the pivot are checked as well. -/
structure RowRules (H : Host) (S : Set67) (r g : Paint) : Prop where
  inner : Good (cut H (complement S)) r
  disjoint : ∀ i j t, S i → S j → ¬ S t → Tri H i j t → ¬ (g t i = true ∧ g t j = true)
  mixed : ∀ i j s, ¬ S i → ¬ S j → S s → Tri H i j s → ¬ (r i j = g j s ∧ g j s = g i s)

theorem RowRules.good {S : Set67} {r g : Paint} (data : RowRules H S r g)
    (tf : NoTriangle H S) : Good H (stitch S r g) := by
  constructor
  · intro i j
    by_cases a : S i <;> by_cases b : S j <;> simp [stitch,a,b,data.inner.1 i j]
  · rintro i j t ij jt ti ⟨u,v'⟩
    have tri : Tri H i j t := ⟨ij,jt,ti⟩
    by_cases a : S i <;> by_cases b : S j <;> by_cases c : S t <;>
      simp only [stitch,a,b,c,if_true,if_false] at u v'
    · exact tf i j t a b c tri
    · exact data.disjoint i j t a b c tri ⟨(u.trans v').symm,u.symm⟩
    · exact data.disjoint t i j c a b tri.rotate.rotate ⟨v',u.trans v'⟩
    · exact data.mixed j t i b c a tri.rotate ⟨v',(u.trans v').symm⟩
    · exact data.disjoint j t i b c a tri.rotate ⟨u,v'.symm⟩
    · exact data.mixed t i j c a b tri.rotate.rotate ⟨(u.trans v').symm,u⟩
    · exact data.mixed i j t a b c tri ⟨u,v'⟩
    · exact data.inner.2 i j t ⟨ij,a,b⟩ ⟨jt,b,c⟩ ⟨ti,c,a⟩ ⟨u,v'⟩

noncomputable def headColour (h : V → V → Prop) : Paint :=
  fun i j => decide (¬ (h i j ∨ h j i))

noncomputable def headCross (H : Host) (h : V → V → Prop) : Paint :=
  fun i s => decide (∃ j, h i j ∧ H.adj j s)

/-- The two directly checked conditions on a partial head assignment.
Every blue residual edge with two heads has a triangle on its four labels. -/
structure HeadRules (H : Host) (S : Set67) (h : V → V → Prop) : Prop where
  arc : ∀ i j, h i j → H.adj i j
  unique : ∀ i j t, h i j → h i t → j = t
  inner : Good (cut H (complement S)) (headColour h)
  conflict : ∀ i j a b, ¬ S i → ¬ S j → H.adj i j → headColour h i j = true →
    h i a → h j b → ¬ NoTriangle H (fun u => u = i ∨ u = j ∨ u = a ∨ u = b)

/-- Correctness of the head rule. A red residual edge is selected at
one end and a shared blue contact on a blue edge would complete a K₄. -/
theorem HeadRules.rows {S : Set67} {h : V → V → Prop} (data : HeadRules H S h)
    (k : K4Free H) : RowRules H S (headColour h) (headCross H h) := by
  refine ⟨data.inner,?_,?_⟩
  · rintro i j t _ _ _ tri ⟨u,b⟩
    obtain ⟨a,ta,ai⟩ := of_decide_eq_true u
    obtain ⟨d,td,dj⟩ := of_decide_eq_true b
    have eq := data.unique t a d ta td
    exact k a i j t ai (eq.symm ▸ dj) (H.symm (data.arc t a ta)) tri
  · rintro i j s oi oj _ tri ⟨u,b⟩
    by_cases blue : headColour h i j = true
    · obtain ⟨a,ia,as'⟩ := of_decide_eq_true ((u.trans b).symm.trans blue)
      obtain ⟨d,jd,ds⟩ := of_decide_eq_true (u.symm.trans blue)
      have hit (t : V) (ht : t = i ∨ t = j ∨ t = a ∨ t = d) : H.adj s t := by
        rcases ht with rfl|rfl|rfl|rfl
        · exact tri.2.2
        · exact H.symm tri.2.1
        · exact H.symm as'
        · exact H.symm ds
      exact data.conflict i j a d oi oj tri.1 blue ia jd
        (fun t u' v' a' b' c' => k s t u' v' (hit t a') (hit u' b') (hit v' c'))
    · have arc : h i j ∨ h j i := Classical.byContradiction fun no => blue (decide_eq_true no)
      rcases arc with ij|ji
      · have hi : headCross H h i s = true := decide_eq_true ⟨j,ij,tri.2.1⟩
        exact blue ((u.trans b).trans hi)
      · have hj : headCross H h j s = true := decide_eq_true ⟨i,ji,H.symm tri.2.2⟩
        exact blue (u.trans hj)

/-- Certificate for one path placement at a pivot. -/
def RowPlacement (H : Host) (w x y z : V) : Prop :=
  ∃ (S : Set67) (r g : Paint), (∀ i, S i → H.adj w i) ∧
    count (fun i => H.adj w i ∧ ¬ S i) ≤ 1 ∧
    RowRules H S r g ∧ stitch S r g x y = stitch S r g y z

theorem HeadRules.placement {h : V → V → Prop} (data : HeadRules H (H.adj w) h)
    (k : K4Free H)
    (eq : stitch (H.adj w) (headColour h) (headCross H h) x y =
          stitch (H.adj w) (headColour h) (headCross H h) y z) :
    RowPlacement H w x y z :=
  ⟨_,_,_,fun _ e => e,by rw [count_empty (fun _ h => h.2 h.1)]; decide,data.rows k,eq⟩

theorem RowPlacement.blue (place : RowPlacement H w x y z) (k : K4Free H)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) : Blue H (pathSet x y z) := by
  obtain ⟨S,r,g,sub,_,data,eq⟩ := place
  have good := data.good (fun i j t a b c => k w i j t (sub i a) (sub j b) (sub t c))
  apply (PathCore.blue_iff_red xy yz xz).mpr
  by_cases red : stitch S r g x y = false
  · exact ⟨_,good,red,eq.symm.trans red⟩
  refine ⟨fun i j => !stitch S r g i j,⟨fun i j => congrArg Bool.not (good.1 i j),?_⟩,
    by simp [red],by simp [← eq,red]⟩
  rintro i j t ij jt ti ⟨a,b⟩
  exact good.2 i j t ij jt ti ⟨by simpa using a,by simpa using b⟩

/-- A single finite placement problem for both orders. At exactly nine
residual vertices there are at most nine rows. The exceptional graphs
of Path19 have no isolate, excluding their use on a padded residual. -/
def NinePositionTest (H : Host) (x y z : V) : Prop :=
  order H ≤ 19 → ∀ w, support H w → ¬ pathSet x y z w → 8 ≤ degree H w →
    count (residual H w) ≤ 9 → (count (residual H w) = 9 → degree H w ≤ 9) →
    RowPlacement H w x y z

theorem PathCore.of_nine_positions (p : PathCore Q H v x y z) (k : K4Free Q)
    (test : NinePositionTest H x y z) : PivotTests H x y z := by
  have usePivot (i : V) (si : support H i) (oi : ¬ pathSet x y z i)
      (n : order H ≤ 19) (limit : order H ≤ degree H i + 10) :
      Blue H (pathSet x y z) := by
    have eq := residual_size si
    have place := test n i si oi (p.minimum k si oi) (by omega) (by omega)
    exact place.blue (k.mono p.subQ) p.xy p.yz p.xz
  refine ⟨?_,?_,?_⟩
  · intro n _
    obtain ⟨i,ix,iy⟩ := p.triangles.1
    have si : support H i := ⟨x,ix⟩
    have oi : ¬ pathSet x y z i := by
      rintro (rfl|rfl|rfl)
      · exact H.loopless _ ix
      · exact H.loopless _ iy
      · exact p.xz (H.symm ix)
    have := p.minimum k si oi
    exact usePivot i si oi (by omega) (by omega)
  · intro n i si oi _ di
    exact usePivot i si oi (by omega) (by omega)
  · intro n i si oi di
    exact usePivot i si oi (by omega) (by omega)

#print axioms exceptional_rows
#print axioms PathCore.order19
#print axioms PathCore.order20
#print axioms at_most_two_thirteens
#print axioms PathCore.of_nine_positions
#print axioms HeadRules.placement

end Erdos151.Order67.PathRank
