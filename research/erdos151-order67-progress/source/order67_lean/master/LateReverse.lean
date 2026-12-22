import order67_lean.master.LateRings

/-! Simultaneously reverse all cycles at one root. Each other star can
change in only one position, just as in a single-cycle reversal. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch
open scoped Classical

variable {Q : Host} {a : Choice} {x y z w : V} {e d : V × V}

noncomputable def flip (Q : Host) (a : Choice) (y : V) (e : V × V) : V × V :=
  if p : ∃ x, On Q a y x ∧ pair y x = e then pair y (succ Q a y p.choose) else e

noncomputable def rev (Q : Host) (a : Choice) (y : V) : Choice :=
  a.map (flip Q a y)

theorem move (p : On Q a y x) :
    flip Q a y (pair y x) = pair y (succ Q a y x) := by
  have ex : ∃ z, On Q a y z ∧ pair y z = pair y x := ⟨x,p,rfl⟩
  rw [flip,dif_pos ex,single ex.choose_spec.2]

theorem fixed (no : ¬∃ x, On Q a y x ∧ pair y x = e) : flip Q a y e = e :=
  dif_neg no

theorem flip_inj (h : Fits Q a) (y : V) : ∀ e d, flip Q a y e = flip Q a y d → e = d := by
  have moveIn {x} (p : On Q a y x) : ∃ u, On Q a y u ∧ pair y u = flip Q a y (pair y x) :=
    ⟨_,On.along h p next,(move p).symm⟩
  intro e d eq
  by_cases mov : ∃ x, On Q a y x ∧ pair y x = e
  · obtain ⟨x,p,rfl⟩ := mov
    have md : ∃ z, On Q a y z ∧ pair y z = d := by
      apply Classical.byContradiction
      intro no
      rw [fixed no] at eq
      exact no (eq ▸ moveIn p)
    obtain ⟨z,q,rfl⟩ := md
    rw [move p,move q] at eq
    have same := single eq
    have back : Reaches (succ Q a y) (succ Q a y x) z := by rw [same];exact q.2
    obtain ⟨n,r⟩ := (p.2.down next).first
    rw [r.last p.2 rfl,r.last back same.symm]
  rw [fixed mov] at eq
  by_cases md : ∃ z, On Q a y z ∧ pair y z = d
  · obtain ⟨z,q,rfl⟩ := md
    exact (mov (eq.symm ▸ moveIn q)).elim
  rw [fixed md] at eq
  exact eq

theorem flip_mem (h : Fits Q a) (y : V) : e ∈ rev Q a y ↔ e ∈ a := by
  rw [rev,List.mem_map]
  constructor
  · rintro ⟨d,hd,rfl⟩
    by_cases mov : ∃ x, On Q a y x ∧ pair y x = d
    · obtain ⟨x,p,rfl⟩ := mov
      rw [move p]
      exact mempair h (spoke h p.1).1
    rw [fixed mov]
    exact hd
  intro he
  by_cases mov : ∃ x, On Q a y x ∧ pair y x = e
  · obtain ⟨x,p,rfl⟩ := mov
    obtain ⟨n,r⟩ := p.2.first
    have q := On.along h p (z := walk (succ Q a y) x n) ⟨n,rfl⟩
    refine ⟨_,mempair h q.1,?_⟩
    rw [move q,← step (f := succ Q a y),r.returns]
  exact ⟨e,he,fixed mov⟩

theorem paired_map {ts : List Index3} {f : V × V → V × V}
    (p : Paired a ts) (ok : ∀ e t, (e,t) ∈ a.zip ts → OnTriangle (f e) t) :
    Paired (a.map f) ts := by
  induction p with
  | nil => exact .nil
  | cons on _ ih =>
    simp only [List.zip_cons_cons,List.mem_cons] at ok
    exact .cons (ok _ _ (.inl rfl)) (ih (fun e t a => ok e t (.inr a)))

theorem revFits (h : Fits Q a) (y : V) : Fits Q (rev Q a y) := by
  refine ⟨?_,fun x z => (flip_mem h y).trans (h.2.1 x z),paired_map h.2.2 ?_⟩
  · rw [rev,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (flip_inj h y _ _ eq)) h.1
  intro e t row
  by_cases mov : ∃ x, On Q a y x ∧ pair y x = e
  · obtain ⟨x,p,rfl⟩ := mov
    rw [move p]
    have s := succTip h (show Row Q a y x t from row)
    exact (forms (pairedSnd h.2.2 row) (endpoints (h.2.2.row row).2).1 s.1 (Ne.symm s.2.1)).2
  rw [fixed mov]
  exact (h.2.2.row row).2

theorem maprow {ts : List Index3} {t : Index3} {f : V × V → V × V}
    (p : Paired a ts) (r : (e,t) ∈ a.zip ts) : (f e,t) ∈ (a.map f).zip ts := by
  induction p with
  | nil => contradiction
  | cons on _ ih =>
    rw [List.zip_cons_cons,List.mem_cons] at r
    rw [List.map_cons,List.zip_cons_cons,List.mem_cons]
    rcases r with hr|hr
    · cases hr;exact .inl rfl
    exact .inr (ih hr)

theorem revPred (h : Fits Q a) (p : On Q a y x) {n : Nat} (r : First (succ Q a y) x n) :
    succ Q (rev Q a y) x y = walk (succ Q a y) x n := by
  let z := walk (succ Q a y) x n
  have q : On Q a y z := On.along h p ⟨n,rfl⟩
  obtain ⟨t,row⟩ := existsRow h q.1
  have rt : succ Q a y z = x := r.returns
  have row' : Row Q (rev Q a y) y x t := by
    have m := maprow (f := flip Q a y) h.2.2 row
    rw [move q,rt] at m
    exact m
  rw [symm (revFits h y) (Q.symm p.1)]
  have turn := (succTip h row).turn (endpoints (h.2.2.row row).2).2
    (fun e => Q.loopless _ (e ▸ q.1))
  rw [rt] at turn
  obtain ⟨i,j⟩ := endpoints ((revFits h y).2.2.row row').2
  exact turn.unique (succTip (revFits h y) row') i j (fun e => Q.loopless _ (e ▸ p.1))

theorem unchanged (h : Fits Q a) (xy : x ≠ y) (no : z ≠ y ∨ ¬ On Q a y x) :
    succ Q (rev Q a y) x z = succ Q a x z := by
  have fixedAt : flip Q a y (pair x z) = pair x z := by
    apply fixed
    rintro ⟨w,p,eq⟩
    rcases eqs eq with eq|⟨rfl,rfl⟩
    · exact xy eq.1.symm
    exact no.elim (fun e => e rfl) (fun e => e p)
  by_cases e : Q.adj x z
  · obtain ⟨t,r⟩ := existsRow h e
    have r' : Row Q (rev Q a y) x z t := by
      have m := maprow (f := flip Q a y) h.2.2 r
      rw [fixedAt] at m
      exact m
    obtain ⟨i,j⟩ := endpoints (h.2.2.row r).2
    exact (succTip h r).unique (succTip (revFits h y) r') i j
      (fun eq => Q.loopless _ (eq ▸ e))
  have out {b} (fit : Fits Q b) : ¬ ∃ w, ∃ t, Row Q b x z t ∧ Tip t x z w := by
    rintro ⟨_,t,m,_⟩
    have a := (fit.2.2.row m).1
    unfold pair at a
    split at a
    · exact e ((fit.2.1 _ _).mp a).1
    exact e (Q.symm ((fit.2.1 _ _).mp a).1)
  rw [succ,dif_neg (out (revFits h y)),succ,dif_neg (out h)]

theorem revUpdate (h : Fits Q a) (e : Q.adj x y) :
    Update (succ Q a x) (succ Q (rev Q a y) x) y :=
  fun _ z => unchanged h (fun eq => Q.loopless _ (eq ▸ e)) (.inl z)

end Erdos151.Order67.Master.Orbit
