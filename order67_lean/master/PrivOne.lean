import order67_lean.master.PrivOneTrace
import order67_lean.master.PrivOnePack

/-! Even one separated triple is impossible in the presence of the four.
Every independence test uses at most two anchor groups. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41
namespace Priv.One
open Lay

variable {M : Host} {A W : Set67} {D : V → Set67} {x y : V} {g : Nat → V}
  {a b : Nat}
namespace Ordered
variable (w : Ordered M W D x y g) (h : Base M A W D x y)
include w h

theorem separated (r a b) (sp : Separated r a b) (ea : eval M g (raw r a) = true)
    (eb : eval M g (raw r b) = true) : False := by
  obtain ⟨hr,lo,ab,hb⟩ := sp
  have zoneR : W (g r) ∨ D x (g r) := by
    by_cases lr : r < 7
    · exact .inl (w.zero _ (by omega) (by simp [parts,blocks,lr]))
    have z : parts r = 1 := by simp [parts,blocks,lr,hr]
    have t := w.other r (by omega) (by rw [z];decide)
    rw [z] at t
    exact .inr t
  have trio (i) (hi : 11 ≤ i) (li : i < 14) : D y (g i) := by
    have z : parts i = 2 := by simp [parts,blocks,li,show ¬i < 7 by omega,Nat.not_lt.mpr hi]
    have t := w.other i li (by rw [z];decide)
    rw [z] at t
    exact t
  rw [decodeEdge (by omega) (by omega) (by omega)] at ea eb
  have eq := one (A := fun z => D y z ∧ M.adj (g r) z) (h.separated _ zoneR)
    ⟨trio a lo (by omega),ea⟩ ⟨trio b (by omega) hb,eb⟩
  exact (Nat.ne_of_lt ab) (w.labels.inj a b (by omega) hb eq)

theorem disjoint (ha : a < 14) (hb : b < 14) (e : Same parts a b) : adj M g a b = false := by
  have z := w.other b hb (by rw [← e.1]; exact e.2)
  rw [← e.1] at z
  simp [adj,h.cand.ind _ (h.anchor _) _ _ (w.other a ha e.2) z]

theorem lex (fit : One.Align parts a b) {r : Nat} (oth : Other parts a b r) (hr : r < 14)
    (u : eval M g (raw a r) = true) (v : eval M g (raw b r) = false) :
    ∃ j, j < r ∧ Other parts a b j ∧ eval M g (raw a j) = false ∧ eval M g (raw b j) = true := by
  have ha := Nat.lt_trans fit.1 fit.2.1
  have hb := fit.2.1
  rw [decode (by omega) (by omega) (Ne.symm oth.1)] at u
  rw [decode (by omega) (by omega) (Ne.symm oth.2.1)] at v
  obtain ⟨z,lt,na,nb,low,high⟩ := swapRows (symm M g) (fun _ => by simp [adj,M.loopless])
    (w.ordered _ _ fit) fit.1 (by omega) (by omega) oth.1 oth.2.1 u v
  have hz := Nat.lt_trans lt hr
  refine ⟨z,lt,⟨na,nb,?_⟩,by rwa [decode (by omega) (by omega) (Ne.symm na)],
    by rwa [decode (by omega) (by omega) (Ne.symm nb)]⟩
  intro same
  have d := w.disjoint h hb hz (by unfold Same; rw [← fit.2.2]; exact same)
  rw [d] at high
  contradiction

theorem alpha (z : Nat) (S : List Nat) (large : One.Large parts z S)
    (free : ∀ a ∈ S, ∀ b ∈ S, a < b → eval M g (raw a b) = false) : False := by
  obtain ⟨nd,bd,sizes⟩ := large
  simp only [List.all_eq_true,decide_eq_true_eq] at bd sizes
  have card := w.labels.card nd bd
  have non (a) (ha : a ∈ S) (b) (hb : b ∈ S) (lt : a < b) : ¬M.adj (g a) (g b) := by
    intro e
    have := bd b hb
    have d := (decodeEdge (by omega) (by omega) (Nat.ne_of_lt lt)).mpr e
    rw [free a ha b hb lt] at d
    contradiction
  have ind : Independent M (image g S) := by
    intro r s hr hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    rcases Nat.lt_trichotomy a b with lt|rfl|gt
    · exact non a ha b hb lt
    · exact M.loopless _
    · exact fun e => non b hb a ha gt (M.symm e)
  have ten := h.ten
  rcases sizes with many|⟨big,member⟩
  · let I := fun i => i = x ∨ i = y
    have sub (i) (t : I i) : A i := t.elim (fun e => e.symm ▸ h.ax) (fun e => e.symm ▸ h.ay)
    have small : count I ≤ 2 := by
      have le := count_cover_le (U := I) (S := fun i => i = x)
        (T := fun i => i = y) (fun _ a => a)
      rw [count_singleton,count_singleton] at le
      exact le
    have incl (v) (hv : image g S v) : zone W I D v := by
      rcases w.labels.sub bd hv with (r|r)|r
      · exact .inl r
      · exact .inr ⟨x,.inl rfl,r⟩
      · exact .inr ⟨y,.inr rfl,r⟩
    have := h.cand.pairs I sub small _ incl ind
    omega
  by_cases zero : z = 0
  · rw [if_pos zero] at big
    have sub (v) (hv : image g S v) : zone W (fun _ => False) D v := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact .inl (w.zero _ (bd _ ha) ((member a ha).elim id (fun e => e.trans zero)))
    have lim := h.cand.pairs (fun _ => False) (fun _ no => no.elim)
      (by rw [count_empty (fun _ no => no)];decide) _ sub ind
    rw [count_empty (fun _ no => no)] at lim
    omega
  have sub (v) (hv : image g S v) : zone W (fun i => i = part x y z) D v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    rcases member a ha with e|e
    · exact .inl (w.zero a (bd a ha) e)
    exact .inr ⟨part x y (parts a),by rw [e],w.other a (bd a ha) (by rwa [e])⟩
  have lim := h.cand.pairs (fun i => i = part x y z)
    (fun _ e => e.symm ▸ h.anchor z) (by rw [count_singleton];decide) _ sub ind
  rw [count_singleton] at lim
  rw [if_neg zero] at big
  omega

theorem model : One.Model (eval M g) parts := by
  refine ⟨signed_neg _,w.separated h,?_,?_,fun _ _ fit _ => w.lex h fit,w.alpha h⟩
  · intro a b z ab bz hz u v r
    rw [rawLT ab (by omega)] at u
    rw [rawLT (Nat.lt_trans ab bz) (by omega)] at v
    rw [rawLT bz (by omega)] at r
    simp only [adj,decide_eq_true_eq] at u v r
    exact h.cand.tf _ _ _ ⟨u,r,M.symm v⟩
  · rintro a b ⟨lt,hb,e⟩ ne
    rw [rawLT lt (by omega)]
    exact w.disjoint h (by omega) hb ⟨e,ne⟩

end Ordered
end Priv.One

theorem noOneQuad : OneQuad.Test := by
  intro M A W D x L r
  have pos : 0 < count L := by have := r.cases; omega
  obtain ⟨y,ly⟩ := Eighteen.pick pos
  have h : Priv.One.Base M A W D x y := ⟨r.candidate,r.ten,r.seven,r.quad,
    (r.triple y ly).1,r.size,(r.triple y ly).2,r.masks y ly⟩
  obtain ⟨_,w⟩ := h.canonical
  exact Priv.One.Trace.impossible (w.model h)

end Erdos151.Order67.Master
