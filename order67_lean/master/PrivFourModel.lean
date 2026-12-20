import order67_lean.master.PrivFourValue

/-! The pairwise independence and charge bounds imply all replay clauses. -/
namespace Erdos151.Order67.Master.Priv.Four
open Reduction Exterior41 Private41
open scoped Classical

namespace Pack
variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}
  {a b : Nat}
variable (w : Pack M W I D u r q)
include w

theorem lex (f : fit a b) {t} (ta : t ≠ a) (tb : t ≠ b) (ht : t < 6)
    (on : value M D u r q (symbol a t) = true)
    (off : value M D u r q (symbol b t) = false) :
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ value M D u r q (symbol a j) = false ∧
      value M D u r q (symbol b j) = true := by
  rcases f with ⟨ab,hb|⟨⟨la,lb,eq⟩,hb⟩|⟨la,hb⟩⟩
  · have ha := Nat.lt_trans ab hb
    rw [symbolW ha ht ta] at on
    rw [symbolW hb ht tb] at off
    obtain ⟨j,lt,na,nb,x,y⟩ := Lay.swapRows (Lay.symm M u) (fun _ => by simp [Lay.adj,M.loopless])
      (w.canonical a b ab hb) ab (by omega) (by omega) ta tb on off
    have hj := Nat.lt_trans lt ht
    exact ⟨j,lt,na,nb,by rwa [symbolW ha hj na],by rwa [symbolW hb hj nb]⟩
  · have ha := Nat.lt_trans ab hb
    rw [symbolQuad la ha ht,eq] at on
    rw [symbolQuad lb hb ht] at off
    have lt : idx a < idx b := by unfold idx; unfold grp at eq; omega
    obtain ⟨j,jt,x,y⟩ := lexical (w.inner _ (index hb) _ _ lt (localIndex _)) ht on off
    have hj := Nat.lt_trans jt ht
    exact ⟨j,jt,by omega,by omega,by rwa [symbolQuad la ha hj,eq],by rwa [symbolQuad lb hb hj]⟩
  · have ha := Nat.lt_trans ab hb
    have lb : 22 ≤ b := by omega
    rw [symbolMark la ha ht] at on
    rw [symbolMark lb hb ht] at off
    obtain ⟨j,jt,x,y⟩ := lexical (w.outer (a-22) (b-22) (by omega) (by omega)) ht on off
    have hj := Nat.lt_trans jt ht
    exact ⟨j,jt,by omega,by omega,by rwa [symbolMark la ha hj],by rwa [symbolMark lb hb hj]⟩

variable (h : Base M A W I D)
include h

theorem double (x i) (hx : x < 6) (hi : i < 4) :
    value M D u r q (flag i x) = true ↔ 2 ≤ (tested i x).countP (value M D u r q) := by
  have eq : (tested i x).countP (value M D u r q) = into M (D (r i)) (u x) := by
    rw [tested,if_pos hi,List.countP_map]
    apply (w.row i hi).measure (h.quads _ (w.groups.mem _ hi)) (M.adj (u x))
    intro j hj
    have lo : x < slot i j := by unfold slot; omega
    have up : slot i j < 22 := by unfold slot; omega
    simp [pairLt lo up,entryVertex i j hj,baseVertex hx]
  rw [bitFlag hi hx,eq]
  simp [heavy]

theorem room (x) (hx : x < 6) : (tested 4 x).countP (value M D u r q) ≤ 3 := by
  let heavySet := fun z => I z ∧ 2 ≤ into M (D z) (u x)
  have heavyCount : ((List.range 4).map (fun i => flag i x)).countP (value M D u r q) =
      count heavySet := by
    rw [List.countP_map]
    apply w.groups.measure h.four (fun z => 2 ≤ into M (D z) (u x))
    intro i hi
    simp [bitFlag hi hx,heavy]
  have baseCount : (((List.range 6).filter fun y => y != x).map (pair x)).countP
      (value M D u r q) = into M W (u x) := by
    rw [List.countP_map,List.countP_filter]
    apply w.base.measure h.six (M.adj (u x))
    intro y hy
    by_cases e : x = y
    · subst y; simp [M.loopless]
    simp [pairEdge (show x < 22 by omega) (show y < 22 by omega) e,baseVertex hx,baseVertex hy,
      Ne.symm e]
  have charge : (count heavySet : Int) ≤ used M A D (u x) := by
    rw [← indicator]
    unfold used over
    apply total_le
    intro z
    by_cases hz : heavySet z
    · have := hz.2
      simp only [keep,if_pos hz,if_pos (h.sub _ hz.1)]
      omega
    · simp only [keep,if_neg hz]
      split <;> omega
  have := h.cand.room (u x)
  have := h.ten
  rw [tested,if_neg (by decide : ¬4 < 4),List.countP_append,baseCount,heavyCount]
  omega

theorem apart (ab : a < b) (hb : b < 22) (s : same a b) :
    value M D u r q (pair a b) = false := by
  have ha := Nat.lt_trans ab hb
  have eb := w.assigned s.2.1 hb
  rw [← s.2.2] at eb
  apply Bool.eq_false_iff.mpr
  intro e
  exact h.cand.ind _ (h.sub _ (w.groups.mem _ (index ha))) _ _ (w.assigned s.1 ha) eb
    ((pairLt ab hb).mp e)

theorem alpha (J S : List Nat) (l : large J S)
    (free : ∀ a ∈ S, ∀ b ∈ S, a < b → value M D u r q (pair a b) = false) : False := by
  obtain ⟨nd,small,bd,ndS,p,big⟩ := l
  simp only [List.all_eq_true,decide_eq_true_eq] at bd p
  have lt (a) (ha : a ∈ S) := (p a ha).1
  have nj := w.groups.card nd bd
  have ns := (w.all h).card ndS lt
  have sub (x) (hx : image r J x) := h.sub x (w.groups.sub bd hx)
  have incl (x) (hx : image (vertex u q) S x) : zone W (image r J) D x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    by_cases e : a < 6
    · exact .inl (by rw [baseVertex e]; exact w.base.mem _ e)
    have la := Nat.le_of_not_gt e
    exact .inr ⟨_,List.mem_map.mpr ⟨_,(p a ha).2 la,rfl⟩,w.assigned la (lt _ ha)⟩
  have non (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ab : a < b) :
      ¬M.adj (vertex u q a) (vertex u q b) := by
    intro e
    have d := (pairLt (D := D) (r := r) ab (lt b hb)).mpr e
    rw [free a ha b hb ab] at d
    contradiction
  have ind : Independent M (image (vertex u q) S) := by
    intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rcases Nat.lt_trichotomy a b with ab|rfl|ba
    · exact non a ha b hb ab
    · exact M.loopless _
    · exact fun e => non b hb a ha ba (M.symm e)
  have := h.cand.pairs _ sub (by omega) _ incl ind
  have := h.ten
  omega

theorem model : Model (value M D u r q) := by
  refine ⟨neg,w.room h,w.double h,?_,fun _ _ => w.apart h,
    fun _ _ f _ => w.lex f,w.alpha h⟩
  intro a b z ab bz hz d e v
  rw [pairLt ab (by omega)] at d
  rw [pairLt (Nat.lt_trans ab bz) hz] at e
  rw [pairLt bz hz] at v
  exact h.cand.tf _ _ _ ⟨d,v,M.symm e⟩

end Pack
end Erdos151.Order67.Master.Priv.Four
