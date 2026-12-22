import order67_lean.master.PrivLayPack

/-! Interpret every input clause on a canonical labelling of the layout. -/
namespace Erdos151.Order67.Master.Priv.Lay
open Reduction Exterior41 Private41 Private41.Rows Private41.Mask17
open scoped Classical

noncomputable def eval (F : Host) (g : Nat → V) :=
  signed (fun x y => adj F g x (y+1))

variable {F : Host} {A U T : Set67} {D : V → Set67} {i j k : V} {c : Nat → Nat}
  {g : Nat → V} {a b : Nat}

theorem symm (F : Host) (g : Nat → V) (x y : Nat) : adj F g x y = adj F g y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [adj,decide_eq_true_eq]
  exact ⟨F.symm,F.symm⟩

theorem rawLT (lt : a < b) (hb : b < 17) : eval F g (raw a b) = adj F g a b := by
  have e : raw a b = atom a (b-1) := by
    have le : a ≤ b-1 := by omega
    simp [raw,atom,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt),
      Nat.min_eq_left le,Nat.max_eq_right le]
  unfold eval
  rw [e,signed_atom _ (show a ≤ b-1 by omega) (by omega),show b-1+1 = b by omega]

theorem decode (ha : a < 17) (hb : b < 17) (ne : a ≠ b) :
    eval F g (raw a b) = adj F g a b := by
  by_cases lt : a < b
  · exact rawLT lt hb
  rw [show raw a b = raw b a by simp [raw,Nat.min_comm,Nat.max_comm],
    rawLT (show b < a by omega) ha,symm]

theorem decodeEdge (ha : a < 17) (hb : b < 17) (ne : a ≠ b) :
    eval F g (raw a b) = true ↔ F.adj (g a) (g b) := by
  simp [decode ha hb ne,adj]

namespace Canonical
variable (w : Canonical F U T D i j k c g) (m : Layout F A U T D) (t : Three T i j k)
include w m

theorem degree (ha : a < 17) (e : c a = 0) : (near a).countP (eval F g) = 5 := by
  unfold near
  rw [List.countP_map,List.countP_filter,← m.sat _ (w.zero _ ha e)]
  apply w.labels.measure m.n (F.adj (g a))
  intro b hb
  by_cases h : a = b
  · subst b; simp [F.loopless]
  simp [decodeEdge ha hb h,Ne.symm h]

include t

theorem disjoint (ha : a < 17) (hb : b < 17) (h : Same c a b) : adj F g a b = false := by
  have y := w.other b hb (by rw [← h.1]; exact h.2)
  rw [← h.1] at y
  simp [adj,m.family.ind _ (m.sub _ (inside t _)) _ _ (w.other a ha h.2) y]

theorem lex (fit : Align c a b) {r : Nat} (oth : Other c a b r) (hr : r < 17)
    (x : eval F g (raw a r) = true) (y : eval F g (raw b r) = false) :
    ∃ j, j < r ∧ Other c a b j ∧ eval F g (raw a j) = false ∧ eval F g (raw b j) = true := by
  have ha := Nat.lt_trans fit.1 fit.2.1
  have hb := fit.2.1
  rw [decode ha hr (Ne.symm oth.1)] at x
  rw [decode hb hr (Ne.symm oth.2.1)] at y
  obtain ⟨z,lt,na,nb,u,v⟩ := swapRows (symm F g) (fun _ => by simp [adj,F.loopless])
    (w.ordered _ _ fit) fit.1 hb hr oth.1 oth.2.1 x y
  have hz := Nat.lt_trans lt hr
  refine ⟨z,lt,⟨na,nb,?_⟩,by rwa [decode ha hz (Ne.symm na)],
    by rwa [decode hb hz (Ne.symm nb)]⟩
  intro same
  have d := w.disjoint m t hb hz (by unfold Same; rw [← fit.2.2]; exact same)
  rw [d] at v
  contradiction

theorem alpha (z : Nat) (S : List Nat) (large : Large c z S)
    (free : ∀ a ∈ S, ∀ b ∈ S, a < b → eval F g (raw a b) = false) : False := by
  obtain ⟨nd,bd,sizes⟩ := large
  simp only [List.all_eq_true,decide_eq_true_eq] at bd sizes
  have card := w.labels.card nd bd
  have non (a) (ha : a ∈ S) (b) (hb : b ∈ S) (lt : a < b) : ¬F.adj (g a) (g b) := by
    intro e
    have h := (decodeEdge (bd a ha) (bd b hb) (Nat.ne_of_lt lt)).mpr e
    rw [free a ha b hb lt] at h
    contradiction
  have ind : Independent F (image g S) := by
    intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rcases Nat.lt_trichotomy a b with lt|rfl|gt
    · exact non a ha b hb lt
    · exact F.loopless _
    · exact fun e => non b hb a ha gt (F.symm e)
  rcases sizes with many|⟨big,part⟩
  · have := m.bound _ (fun _ h => w.labels.sub bd h) ind
    omega
  by_cases zero : z = 0
  · rw [if_pos zero] at big
    have sub (x) (h : image g S x) : U x := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact w.zero _ (bd _ ha) ((part a ha).elim id (fun e => e.trans zero))
    have := m.alpha _ sub ind
    omega
  have sub (x) (h : image g S x) : zone U (fun y => y = anchor i j k z) D x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    rcases part a ha with e|e
    · exact .inl (w.zero a (bd a ha) e)
    exact .inr ⟨anchor i j k (c a),by rw [e],w.other a (bd a ha) (by rwa [e])⟩
  have lim := m.family.bound (fun y => y = anchor i j k z)
    (fun _ e => e.symm ▸ m.sub _ (inside t z)) _ sub ind
  rw [m.a,count_singleton] at lim
  rw [if_neg zero] at big
  omega

theorem model : Model (eval F g) c := by
  refine ⟨signed_neg _,fun _ => w.degree m,?_,?_,fun _ _ fit _ => w.lex m t fit,w.alpha m t⟩
  · intro a b z ab bz hz x y v
    rw [rawLT ab (by omega)] at x
    rw [rawLT (Nat.lt_trans ab bz) hz] at y
    rw [rawLT bz hz] at v
    simp only [adj,decide_eq_true_eq] at x y v
    exact m.family.tf _ _ _ ⟨x,v,F.symm y⟩
  · rintro a b ⟨lt,hb,e⟩ ne
    rw [rawLT lt hb]
    exact w.disjoint m t (by omega) hb ⟨e,ne⟩

end Canonical
end Erdos151.Order67.Master.Priv.Lay
