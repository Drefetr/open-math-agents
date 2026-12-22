import order67_lean.master.PrivPairValue

/-! The pairwise independence and charge bounds imply all replay clauses. -/
namespace Erdos151.Order67.Master.Priv.Pair
open Reduction Exterior41 Private41
open scoped Classical

namespace Pack
variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}
  {a b : Nat}
variable (w : Pack M W I D u r q)
include w

theorem lex (f : fit a b) (eqDeg : b < 11 → into M W (u a) = into M W (u b)) {t} (ta : t ≠ a) (tb : t ≠ b) (ht : t < 11)
    (on : value M W D u r q (symbol a t) = true)
    (off : value M W D u r q (symbol b t) = false) :
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ value M W D u r q (symbol a j) = false ∧
      value M W D u r q (symbol b j) = true := by
  rcases f with ⟨ab,hb|⟨⟨la,lb,eq⟩,hb⟩|⟨la,hb⟩⟩
  · have ha := Nat.lt_trans ab hb
    rw [symbolW ha ht ta] at on
    rw [symbolW hb ht tb] at off
    obtain ⟨j,lt,na,nb,x,y⟩ := Lay.swapRows (Lay.symm M u) (fun _ => by simp [Lay.adj,M.loopless])
      (w.canonical a b ab hb (eqDeg hb)) ab (by omega) (by omega) ta tb on off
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
    have lb : 27 ≤ b := by omega
    rw [symbolMark la ha ht] at on
    rw [symbolMark lb hb ht] at off
    obtain ⟨j,jt,x,y⟩ := lexical (w.outer (a-27) (b-27) (by omega) (by omega)) ht on off
    have hj := Nat.lt_trans jt ht
    exact ⟨j,jt,by omega,by omega,by rwa [symbolMark la ha hj],by rwa [symbolMark lb hb hj]⟩

variable (h : Base M A W I D)
include h

theorem double (x i) (hx : x < 11) (hi : i < 4) :
    value M W D u r q (flag i x) = true ↔ 2 ≤ (hits i x).countP (value M W D u r q) := by
  have eq : (hits i x).countP (value M W D u r q) = into M (D (r i)) (u x) := by
    rw [hits,List.countP_map]
    apply (w.row i hi).measure (h.quads _ (w.groups.mem _ hi)) (M.adj (u x))
    intro j hj
    have lo : x < slot i j := by unfold slot; omega
    have up : slot i j < 27 := by unfold slot; omega
    simp [pairLt lo up,entryVertex i j hj,baseVertex hx]
  rw [bitFlag hi hx,eq]
  simp [heavy]

theorem degreeValue {x} (hx : x < 11) : deg (value M W D u r q) x = into M W (u x) := by
  unfold deg Pair.row
  rw [List.countP_map,List.countP_filter]
  apply w.base.measure h.eleven (M.adj (u x))
  intro y hy
  by_cases e : x = y
  · subst y; simp [M.loopless]
  simp [pairEdge (show x < 27 by omega) (show y < 27 by omega) e,baseVertex hx,baseVertex hy,
    Ne.symm e]

theorem band :
    ∃ a b, allowed a b ∧ (∀ x, x < 11 → (value M W D u r q (low x) = true ↔ x < a)) ∧
      (∀ x, x < 11 → (value M W D u r q (high x) = true ↔ 11 < x+1+b)) ∧
        a ≤ 11 ∧ b ≤ 11 := by
  let S := fun v => W v ∧ into M W v = 2
  let T := fun v => W v ∧ into M W v = 4
  let B := fun v => W v ∧ into M W v < 4
  have eq : count B + count T = 11 := by
    have lo := count_disjoint_le (S := B) (T := T) (U := W)
      (fun _ s => s.1) (fun _ t => t.1) (fun _ s t => (Nat.ne_of_lt s.2) t.2)
    have hi := count_cover_le (S := B) (T := T) (U := W) (fun v wv => by
      have := h.degree _ wv
      by_cases l : into M W v < 4
      · exact .inl ⟨wv,l⟩
      exact .inr ⟨wv,by omega⟩)
    rw [h.eleven] at lo hi
    omega
  refine ⟨count S,count T,h.degreeSum,?_,?_,?_,by omega⟩
  · intro x hx
    rw [bitLow hx]
    let f := fun j => decide (into M W (u j) = 2)
    have size : (List.range 11).countP f = count S :=
      w.base.measure h.eleven (fun v => into M W v = 2) (fun _ _ => by simp [f])
    have ordered (i j) (ij : i < j) (hj : j < 11) (d : f j = true) : f i = true := by
      have := w.sorted i j ij hj
      have := h.degree _ (w.base.mem i (by omega))
      simp only [f,decide_eq_true_eq] at d ⊢
      omega
    simpa [f] using initial size ordered hx
  · intro x hx
    rw [bitHigh hx]
    let f := fun j => decide (into M W (u j) < 4)
    have size : (List.range 11).countP f = count B :=
      w.base.measure h.eleven (fun v => into M W v < 4) (fun _ _ => by simp [f])
    have ordered (i j) (ij : i < j) (hj : j < 11) (d : f j = true) : f i = true := by
      have := w.sorted i j ij hj
      simp only [f,decide_eq_true_eq] at d ⊢
      omega
    have e := initial size ordered hx
    simp only [f,decide_eq_true_eq] at e
    have := h.degree _ (w.base.mem x hx)
    omega
  · rw [← h.eleven]
    exact count_mono fun _ s => s.1

theorem charged (x) (hx : x < 11) : (Pair.used x).countP (value M W D u r q) + deg (value M W D u r q) x ≤ 4 := by
  let heavySet := fun z => I z ∧ 2 ≤ into M (D z) (u x)
  have heavyCount : ((List.range 4).map (fun i => flag i x)).countP (value M W D u r q) =
      count heavySet := by
    rw [List.countP_map]
    apply w.groups.measure h.four (fun z => 2 ≤ into M (D z) (u x))
    intro i hi
    simp [bitFlag hi hx,heavy]
  have charge : (count heavySet : Int) ≤ Private41.used M A D (u x) := by
    rw [← indicator]
    unfold Private41.used over
    apply total_le
    intro z
    by_cases hz : heavySet z
    · have := hz.2
      simp only [keep,if_pos hz,if_pos (h.sub _ hz.1)]
      omega
    · simp only [keep,if_neg hz]
      split <;> omega
  have := h.room (u x) (w.base.mem x hx)
  have := h.nine
  rw [Pair.used,heavyCount,w.degreeValue h hx]
  omega

theorem apart (ab : a < b) (hb : b < 27) (s : same a b) :
    value M W D u r q (pair a b) = false := by
  have ha := Nat.lt_trans ab hb
  have eb := w.assigned s.2.1 hb
  rw [← s.2.2] at eb
  apply Bool.eq_false_iff.mpr
  intro e
  exact h.ind _ (h.sub _ (w.groups.mem _ (index ha))) _ _ (w.assigned s.1 ha) eb
    ((pairLt ab hb).mp e)

theorem alpha (J S : List Nat) (l : large J S)
    (free : ∀ a ∈ S, ∀ b ∈ S, a < b → value M W D u r q (pair a b) = false) : False := by
  obtain ⟨nd,small,bd,ndS,p,big⟩ := l
  simp only [List.all_eq_true,decide_eq_true_eq] at bd p
  have lt (a) (ha : a ∈ S) := (p a ha).1
  have nj := w.groups.card nd bd
  have ns := (w.all h).card ndS lt
  have sub (x) (hx : image r J x) := h.sub x (w.groups.sub bd hx)
  have incl (x) (hx : image (vertex u q) S x) : zone W (image r J) D x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    by_cases e : a < 11
    · exact .inl (by rw [baseVertex e]; exact w.base.mem _ e)
    have la := Nat.le_of_not_gt e
    exact .inr ⟨_,List.mem_map.mpr ⟨_,(p a ha).2 la,rfl⟩,w.assigned la (lt _ ha)⟩
  have non (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ab : a < b) :
      ¬M.adj (vertex u q a) (vertex u q b) := by
    intro e
    have d := (pairLt (W := W) (D := D) (r := r) ab (lt b hb)).mpr e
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
  have := h.pairs _ sub (by omega) _ incl ind
  have := h.nine
  omega

theorem model : Model (value M W D u r q) := by
  refine ⟨neg,?_,?_,?_,w.band h,?_,w.charged h,w.double h,?_,fun _ _ => w.apart h,?_,w.alpha h⟩
  · intro x hx
    rw [w.degreeValue h hx]
    exact h.degree _ (w.base.mem x hx)
  · intro x hx
    rw [bitLow hx,w.degreeValue h hx]
  · intro x hx
    rw [bitHigh hx,w.degreeValue h hx]
  · intro x y xy hy
    rw [w.degreeValue h (Nat.lt_trans xy hy),w.degreeValue h hy]
    exact w.sorted x y xy hy
  · intro a b z ha ab bz hz d e v
    rw [pairLt ab (by omega)] at d
    rw [pairLt (Nat.lt_trans ab bz) hz] at e
    rw [pairLt bz hz] at v
    have wa : W (vertex u q a) := by rw [baseVertex ha]; exact w.base.mem a ha
    exact h.tf _ wa _ _ ⟨d,v,M.symm e⟩
  · intro a b f eq t ta tb ht x y
    apply w.lex f _ ta tb ht x y
    intro hb
    rw [← w.degreeValue h (Nat.lt_trans f.1 hb),← w.degreeValue h hb]
    exact eq hb

end Pack
end Erdos151.Order67.Master.Priv.Pair
