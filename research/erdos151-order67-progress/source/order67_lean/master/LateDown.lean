import order67_lean.master.LateUpper

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

abbrev Arcs := List (Nat × Nat)

def sweep (r : Rows) : Arcs :=
  (List.range 14).flatMap fun i =>
    ((List.range i).filter fun j => (row r i).testBit j).map (fun j => (i,j))

def queue (r : Rows) (bonus : Nat) : Arcs :=
  let z := sweep r
  let f := fun e : Nat × Nat => !(bonus.testBit (14*e.1+e.2))
  z.filter f ++ z.filter (fun e => !(f e))

def mirror (r : Rows) :=
  (List.range 14).all fun i => (List.range 14).all fun j =>
    !((row r i).testBit j) || (i != j && (row r j).testBit i)

inductive Trace where
  | endAt (k : Nat)
  | pin (q : Nat) (next : Trace)
  | branch (yes no : Trace)

def audit (r : Rows) : Arcs → Trace → Bool
  | [], .endAt k => mirror r && catalogue[k]? == some r
  | (i,j) :: more, .pin q next =>
      i < 14 && j < 14 && pop q == 8 && free (remove r i j) q && audit r more next
  | (i,j) :: more, .branch yes no =>
      i < 14 && j < 14 && audit r more yes && audit (remove r i j) more no
  | _,_ => false

variable {G : Host} {D : Set67} {a : Order D} {r : Rows} {l : Arcs}

def Known (G : Host) {D : Set67} (a : Order D) (r : Rows) (l : Arcs) :=
  ∀ i j, j.val < i.val → bit (row r i.val) j →
    G.adj (a.f i) (a.f j) ∨ (i.val,j.val) ∈ l

theorem initial (bonus : Nat) : Known G a r (queue r bonus) := by
  intro i j lt h
  right
  unfold queue
  apply (List.filter_append_perm _ _).mem_iff.mpr
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr
    ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr lt,h⟩,rfl⟩⟩

theorem Known.yes {i j : Pos} (old : Known G a r ((i.val,j.val)::l))
    (e : G.adj (a.f i) (a.f j)) : Known G a r l := by
  intro x y lt h
  rcases old x y lt h with f|f
  · exact .inl f
  rcases List.mem_cons.mp f with d|d
  · have dx : x = i := Fin.ext (congrArg Prod.fst d)
    have dy : y = j := Fin.ext (congrArg Prod.snd d)
    exact .inl (dx.symm ▸ dy.symm ▸ e)
  exact .inr d

theorem Known.no {i j : Nat} (old : Known G a r ((i,j)::l)) :
    Known G a (remove r i j) l := by
  intro x y lt h
  have g := (unset_bit _ _ _ _ _).mp h
  have p := (unset_bit _ _ _ _ _).mp g.1
  rcases old x y lt p.1 with f|f
  · exact .inl f
  rcases List.mem_cons.mp f with d|d
  · exact (p.2 ⟨congrArg Prod.fst d,congrArg Prod.snd d⟩).elim
  exact .inr d

theorem Known.full (old : Known G a r []) (sym : mirror r = true) (inside : Inside G a r) :
    Nonempty (Panel G D r) := by
  refine ⟨⟨a.f,a.inj,a.ran,fun i j => ⟨inside i j,?_⟩⟩⟩
  intro h
  have g := List.all_eq_true.mp (List.all_eq_true.mp sym i.val (List.mem_range.mpr i.isLt))
      j.val (List.mem_range.mpr j.isLt)
  simp only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at g
  by_cases lt : j.val < i.val
  · exact (old i j lt h).resolve_right (by simp)
  exact G.symm ((old j i (by omega) g.2).resolve_right (by simp))

def Exact (G : Host) (D : Set67) := ∃ s ∈ catalogue, Nonempty (Panel G D s)

theorem audit_ok (b : BareFree G D) (c : SafeCap G D 7)
    (inside : Inside G a r) (old : Known G a r l) {t : Trace} (ok : audit r l t = true) :
    Exact G D := by
  induction l generalizing r t with
  | nil =>
    cases t with
    | endAt k =>
      simp only [audit,Bool.and_eq_true,beq_iff_eq] at ok
      exact ⟨_,List.mem_of_getElem? ok.2,old.full ok.1 inside⟩
    | _ => cases ok
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    cases t with
    | endAt k => cases ok
    | pin q next =>
      simp only [audit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨li,lj⟩,q8⟩,tf⟩,ok⟩ := ok
      have adj : G.adj (a.f ⟨i,li⟩) (a.f ⟨j,lj⟩) := by
        apply Classical.byContradiction
        intro miss
        have z := (inside.remove miss).seven b c tf
        omega
      exact ih inside (old.yes adj) ok
    | branch yes no =>
      simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨li,lj⟩,ok⟩,other⟩ := ok
      by_cases adj : G.adj (a.f ⟨i,li⟩) (a.f ⟨j,lj⟩)
      · exact ih inside (old.yes adj) ok
      exact ih (inside.remove adj) old.no other

def Complete (r : Rows) := ∀ G D, BareFree G D → SafeCap G D 7 →
  ∀ a : Order D, Inside G a r → Exact G D

theorem down (r : Rows) (bonus : Nat) (t : Trace) (ok : audit r (queue r bonus) t = true) :
    Complete r :=
  fun _ _ b c _ s => audit_ok b c s (initial bonus) ok

end Erdos151.Order67.Master.Region14
