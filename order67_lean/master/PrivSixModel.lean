import order67_lean.master.PrivSixValue

/-! The pairwise independence and charge bounds imply all replay clauses. -/
namespace Erdos151.Order67.Master.Priv.Six
open Reduction Exterior41 Private41
open scoped Classical

namespace Pack
variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}
  {a b : Nat}
variable (w : Pack M W I D u r q)
include w

theorem lex (f : fit a b) {t} (ta : t ≠ a) (tb : t ≠ b) (ht : t < 5)
    (on : value M A W D u r q (symbol a t) = true)
    (off : value M A W D u r q (symbol b t) = false) :
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ value M A W D u r q (symbol a j) = false ∧
      value M A W D u r q (symbol b j) = true := by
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
    obtain ⟨j,jt,x,y⟩ := Pair.lexical (w.inner _ (index hb) _ _ lt (localIndex _)) ht on off
    have hj := Nat.lt_trans jt ht
    exact ⟨j,jt,by omega,by omega,by rwa [symbolQuad la ha hj,eq],by rwa [symbolQuad lb hb hj]⟩
  · have ha := Nat.lt_trans ab hb
    have lb : 29 ≤ b := by omega
    rw [symbolMark la ha ht] at on
    rw [symbolMark lb hb ht] at off
    obtain ⟨j,jt,x,y⟩ := Pair.lexical (w.outer (a-29) (b-29) (by omega) (by omega)) ht on off
    have hj := Nat.lt_trans jt ht
    exact ⟨j,jt,by omega,by omega,by rwa [symbolMark la ha hj],by rwa [symbolMark lb hb hj]⟩

variable (h : Base M A W I D)
include h

theorem double (x i) (hx : x < 5) (hi : i < 6) :
    value M A W D u r q (flag i x) = true ↔ 2 ≤ (tested i x).countP (value M A W D u r q) := by
  have eq : (tested i x).countP (value M A W D u r q) = into M (D (r i)) (u x) := by
    rw [tested,if_pos hi,List.countP_map]
    apply (w.row i hi).measure (h.quads _ (w.groups.mem _ hi)) (M.adj (u x))
    intro j hj
    have lo : x < slot i j := by unfold slot; omega
    have up : slot i j < 29 := by unfold slot; omega
    simp [pairLt lo up,entryVertex i j hj,baseVertex hx]
  rw [bitFlag hi hx,eq]
  simp [heavy]

theorem room (x) (hx : x < 5) : (tested 6 x).countP (value M A W D u r q) ≤ 3 := by
  let heavySet := fun z => I z ∧ 2 ≤ into M (D z) (u x)
  have heavyCount : ((List.range 6).map (fun i => flag i x)).countP (value M A W D u r q) =
      count heavySet := by
    rw [List.countP_map]
    apply w.groups.measure h.six (fun z => 2 ≤ into M (D z) (u x))
    intro i hi
    simp [bitFlag hi hx,heavy]
  have baseCount : (((List.range 5).filter fun y => y != x).map (pair x)).countP
      (value M A W D u r q) = into M W (u x) := by
    rw [List.countP_map,List.countP_filter]
    apply w.base.measure h.five (M.adj (u x))
    intro y hy
    by_cases e : x = y
    · subst y; simp [M.loopless]
    simp [pairEdge (show x < 29 by omega) (show y < 29 by omega) e,baseVertex hx,baseVertex hy,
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
  rw [tested,if_neg (by decide : ¬6 < 6),List.countP_append,baseCount,heavyCount]
  omega

theorem apart (J : List Nat) (ab : a < b) (hb : b < 29) (s : same a b) :
    value M A W D u r q (visible J a b) = false := by
  have ha := Nat.lt_trans ab hb
  have eb := w.assigned s.2.1 hb
  rw [← s.2.2] at eb
  apply Bool.eq_false_iff.mpr
  intro e
  exact viewGroup h.cand J (h.sub _ (w.groups.mem _ (index ha))) (w.assigned s.1 ha) eb
    ((w.visibleEdge J ab hb).mp e)

theorem alpha (J S : List Nat) (l : large J S)
    (free : ∀ a ∈ S, ∀ b ∈ S, a < b → value M A W D u r q (visible J a b) = false) : False := by
  obtain ⟨nd,small,bd,ndS,p,big⟩ := l
  simp only [List.all_eq_true,decide_eq_true_eq] at bd p
  have lt (a) (ha : a ∈ S) := (p a ha).1
  have nj := w.groups.card nd bd
  have ns := (w.all h).card ndS lt
  have sub (x) (hx : image r J x) := h.sub x (w.groups.sub bd hx)
  have incl (x) (hx : image (vertex u q) S x) : zone W (image r J) D x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    by_cases e : a < 5
    · exact .inl (by rw [baseVertex e]; exact w.base.mem _ e)
    have la := Nat.le_of_not_gt e
    exact .inr ⟨_,List.mem_map.mpr ⟨_,(p a ha).2 la,rfl⟩,w.assigned la (lt _ ha)⟩
  have non (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ab : a < b) :
      ¬view M A W D J (vertex u q a) (vertex u q b) := by
    intro e
    have d := (w.visibleEdge J ab (lt b hb)).mpr e
    rw [free a ha b hb ab] at d
    contradiction
  have ind : ∀ x y, image (vertex u q) S x → image (vertex u q) S y → ¬view M A W D J x y := by
    intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rcases Nat.lt_trichotomy a b with ab|rfl|ba
    · exact non a ha b hb ab
    · rcases (w.all h).mem a (lt a ha) with wm|⟨z,iz,dz⟩
      · rw [viewWithin wm]
        exact M.loopless _
      · exact viewGroup h.cand J (h.sub _ iz) dz dz
    · exact fun e => non b hb a ha ba (viewSymm e)
  have := h.ten
  by_cases le : J.length ≤ 2
  · simp only [view,if_pos le] at ind
    have := h.cand.pairs _ sub (by omega) _ incl ind
    omega
  · simp only [view,if_neg le] at ind
    have := h.cand.enlarged _ sub _ incl ind
    omega

theorem model : Model (value M A W D u r q) := by
  refine ⟨neg,w.room h,w.double h,?_,?_,fun J _ _ => w.apart h J,
    fun _ _ f _ => w.lex f,w.alpha h⟩
  · intro a b z ab bz hz d e v
    rw [pairLt ab (by omega)] at d
    rw [pairLt (Nat.lt_trans ab bz) hz] at e
    rw [pairLt bz hz] at v
    exact h.cand.tf _ _ _ ⟨d,v,M.symm e⟩
  · intro a b z _ ab hb hz za zb d e v
    rw [extraEdge ab hb] at d
    rw [pairEdge (by omega) hz (Ne.symm za)] at e
    rw [pairEdge hb hz (Ne.symm zb)] at v
    rcases d with edge|⟨_,_,avoid,_⟩
    · exact h.cand.tf _ _ _ ⟨edge,v,M.symm e⟩
    · exact avoid ⟨_,M.symm e,M.symm v⟩

end Pack
end Erdos151.Order67.Master.Priv.Six
