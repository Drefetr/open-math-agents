import Order67G11ZeroPrismLabels

/-! A defect-two major anchor sees a pair from each row. At least one
horizontal edge has no other support. Each opposite endpoint therefore
needs a second support to one of the two endpoints on the first row.
Triangle-freeness makes the two cross edges a matching. -/
namespace Erdos151.Order67.G11.PureAnchor.Prism

open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

structure Bar (G : SimpleGraph V) (x y : V) (T : Finset V) (a b : V) : Prop where
  row : Row G x T
  left : a ∈ T
  right : b ∈ T
  diff : a ≠ b
  first : y ∈ labels G x a
  second : y ∈ labels G x b

def Again (G : SimpleGraph V) (x y a b : V) : Prop :=
  ∃ q ∈ (S G x).erase y, a ∈ J G x q ∧ b ∈ J G x q

def Mate (G : SimpleGraph V) (x a c : V) : Prop :=
  G.Adj a c ∧ labels G x a = labels G x c

def Aligned (G : SimpleGraph V) (x a b c d : V) : Prop :=
  (Mate G x a c ∧ Mate G x b d) ∨ (Mate G x a d ∧ Mate G x b c)

variable {G : SimpleGraph V} {x y q a b c d : V} {T U : Finset V}

theorem Bar.swap (R : Bar G x y T a b) : Bar G x y T b a :=
  ⟨R.row,R.right,R.left,R.diff.symm,R.second,R.first⟩

theorem Bar.adj (R : Bar G x y T a b) : G.Adj a b :=
  (R.row.edge a R.left b R.right R.diff).1

theorem Mate.rev (e : Mate G x a b) : Mate G x b a := ⟨e.1.symm,e.2.symm⟩

theorem Aligned.rev (h : Aligned G x a b c d) : Aligned G x c d a b := by
  rcases h with h | h
  · exact .inl ⟨h.1.rev,h.2.rev⟩
  · exact .inr ⟨h.2.rev,h.1.rev⟩

private theorem Bar.other (R : Bar G x y T a b) (H : Tight G x) (h : Again G x y a b) :
    ∃ q ∈ extra G x, a ∈ J G x q ∧ b ∈ J G x q ∧ (J G x q).card ≤ 2 := by
  obtain ⟨q,hq,aq,bq⟩ := h
  obtain ⟨ne,sy⟩ := mem_erase.mp hq
  have small : q ∉ major G x := by
    intro m
    exact R.row.unique H R.left R.right R.diff R.first R.second (mem_filter.mpr ⟨m,aq⟩)
      ne (mem_filter.mpr ⟨m,bq⟩)
  have low : m G x q ≤ 1 := by
    by_contra! bad
    exact small (mem_filter.mpr ⟨sy,bad⟩)
  exact ⟨q,H.exception sy aq small,aq,bq,H.toBase.minor_size sy low⟩

private theorem Bar.once (R : Bar G x y T a b) (R' : Bar G x y U c d)
    (H : Tight G x) (sep : Disjoint T U) (h : Again G x y a b) : ¬ Again G x y c d := by
  intro k
  obtain ⟨q,hq,aq,bq,low⟩ := R.other H h
  obtain ⟨p,hp,cp,_,_⟩ := R'.other H k
  have eq := H.same_extra hp hq
  have ac : a ≠ c := fun e => disjoint_left.mp sep (e ▸ R.left) R'.left
  have bc : b ≠ c := fun e => disjoint_left.mp sep (e ▸ R.right) R'.left
  exact (not_lt_of_ge low) (two_lt_card_iff.mpr
    ⟨a,b,c,aq,bq,eq ▸ cp,R.diff,ac,bc⟩)

private theorem Bar.cross (R : Bar G x y T a b) (H : Tight G x) (cost : m G x y = 2)
    (once : ¬ Again G x y a b) (cy : y ∈ labels G x c) (ac : a ≠ c) (bc : b ≠ c) :
    (G.Adj a c ∧ Again G x y a c) ∨ (G.Adj b c ∧ Again G x y b c) := by
  have sy := (mem_filter.mp (label_sub G x a R.first)).1
  have sub : ({a,b,c} : Finset V) ⊆ J G x y := insert_subset (inJ R.first)
    (insert_subset (inJ R.second) (singleton_subset_iff.mpr (inJ cy)))
  have sz : m G x y + 1 ≤ ({a,b,c} : Finset V).card := by simp [R.diff,ac,bc,cost]
  obtain ⟨q,hq,i,hi,j,hj,e,qi,qj⟩ := support_J H.h4 H.pure H.cap sy sub sz
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact (e.ne rfl).elim
  · exact (once ⟨q,hq,qi,qj⟩).elim
  · exact .inl ⟨e,q,hq,qi,qj⟩
  · exact (once ⟨q,hq,qj,qi⟩).elim
  · exact (e.ne rfl).elim
  · exact .inr ⟨e,q,hq,qi,qj⟩
  · exact .inl ⟨e.symm,q,hq,qj,qi⟩
  · exact .inr ⟨e.symm,q,hq,qj,qi⟩
  · exact (e.ne rfl).elim

private theorem Bar.align_using (R : Bar G x y T a b) (R' : Bar G x y U c d)
    (H : Tight G x) (ac : G.Adj a c) (bd : G.Adj b d)
    (big : q ∈ major G x) (ne : q ≠ y) (aq : a ∈ J G x q) (cq : c ∈ J G x q) :
    Mate G x a c ∧ Mate G x b d := by
  have q1 : q ∈ labels G x a := mem_filter.mpr ⟨big,aq⟩
  have q2 : q ∈ labels G x c := mem_filter.mpr ⟨big,cq⟩
  have mb := R.row.unique H R.left R.right R.diff R.first R.second q1 ne
  have md := R'.row.unique H R'.left R'.right R'.diff R'.first R'.second q2 ne
  exact ⟨⟨ac,(R.row.by_two H R.left R.first q1 ne).trans
      (R'.row.by_two H R'.left R'.first q2 ne).symm⟩,
    ⟨bd,(R.row.erase H R.right big mb).trans (R'.row.erase H R'.right big md).symm⟩⟩

private theorem Bar.matching (R : Bar G x y T a b) (R' : Bar G x y U c d)
    (H : Tight G x) (once : ¬ Again G x y a b)
    (ac : G.Adj a c) (bd : G.Adj b d)
    (ac2 : Again G x y a c) (bd2 : Again G x y b d) :
    Mate G x a c ∧ Mate G x b d := by
  obtain ⟨q,hq,aq,cq⟩ := ac2
  obtain ⟨p,hp,bp,dp⟩ := bd2
  by_cases mq : q ∈ major G x
  · exact R.align_using R' H ac bd mq (mem_erase.mp hq).1 aq cq
  by_cases mp : p ∈ major G x
  · exact (R.swap.align_using R'.swap H bd ac mp (mem_erase.mp hp).1 bp dp).symm
  have eq := H.same_extra (H.exception (mem_of_mem_erase hp) bp mp)
    (H.exception (mem_of_mem_erase hq) aq mq)
  exact (once ⟨q,hq,aq,eq ▸ bp⟩).elim

private theorem Bar.oriented (R : Bar G x y T a b) (R' : Bar G x y U c d)
    (H : Tight G x) (cost : m G x y = 2) (sep : Disjoint T U) (once : ¬ Again G x y a b) :
    Aligned G x a b c d := by
  have diff {i j} (hi : i ∈ T) (hj : j ∈ U) : i ≠ j :=
    fun e => disjoint_left.mp sep (e ▸ hi) hj
  have p := R.cross H cost once R'.first (diff R.left R'.left) (diff R.right R'.left)
  have q := R.cross H cost once R'.second (diff R.left R'.right) (diff R.right R'.right)
  rcases p with ⟨ac,ac2⟩ | ⟨bc,bc2⟩ <;> rcases q with ⟨ad,ad2⟩ | ⟨bd,bd2⟩
  · exact (free_J G x y H.h4 a (inJ R.first) c (inJ R'.first) d (inJ R'.second)
      ⟨ac,ad,R'.adj⟩).elim
  · exact .inl (R.matching R' H once ac bd ac2 bd2)
  · exact .inr (R.matching R'.swap H once ad bc ad2 bc2)
  · exact (free_J G x y H.h4 b (inJ R.second) c (inJ R'.first) d (inJ R'.second)
      ⟨bc,bd,R'.adj⟩).elim

theorem Bar.aligned (R : Bar G x y T a b) (R' : Bar G x y U c d)
    (H : Tight G x) (cost : m G x y = 2) (sep : Disjoint T U) : Aligned G x a b c d := by
  by_cases h : Again G x y a b
  · exact (R'.oriented R H cost sep.symm (R.once R' H sep h)).rev
  exact R.oriented R' H cost sep h

theorem Row.across (R : Row G x T) (R' : Row G x U) (H : Tight G x)
    (sep : Disjoint T U) (ha : a ∈ T) : ∃ c ∈ U, Mate G x a c := by
  obtain ⟨y,ay,cost⟩ := R.two_anchor H ha
  have big := label_sub G x a ay
  obtain ⟨b,hb,ab,by'⟩ := R.partner H ha big
  obtain ⟨c,hc,d,hd,cd,cy,dy⟩ := R'.members H big
  have first : Bar G x y T a b := ⟨R,ha,hb,ab,ay,by'⟩
  have second : Bar G x y U c d := ⟨R',hc,hd,cd,cy,dy⟩
  rcases first.aligned second H cost sep with h|h
  · exact ⟨c,hc,h.1⟩
  · exact ⟨d,hd,h.1⟩

end Erdos151.Order67.G11.PureAnchor.Prism
