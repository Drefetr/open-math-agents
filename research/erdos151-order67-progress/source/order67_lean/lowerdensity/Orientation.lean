import order67_lean.lowerdensity.Arrows
import order67_lean.floor125.Assignment

/-! At triangle equality each edge has an assigned triangle. Use its
third vertex as successor in both endpoint stars. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Floor125

private theorem assigned {es : List (V × V)} {ts : List Index3}
    (p : Paired es ts) {e : V × V} (h : e ∈ es) :
    ∃ t, t ∈ ts ∧ (e,t) ∈ es.zip ts := by
  induction p with
  | nil => contradiction
  | cons on _ ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_self ..,List.mem_cons_self ..⟩
    obtain ⟨t,mem,row⟩ := ih h
    exact ⟨t,List.mem_cons_of_mem _ mem,List.mem_cons_of_mem _ row⟩

private def Third (Q : Host) (e : V × V) (t : Index3) (z : V) : Prop :=
  Q.adj e.1 z ∧ Q.adj e.2 z ∧
    ∀ (s : Sign V) (b : Bool), SymmetricSign s →
      (s e.1 z = some b ∨ s e.2 z = some b) → Has s b t.1 t.2.1 t.2.2

private theorem third {Q : Host} {e : V × V} {t : Index3}
    (mem : t ∈ triangleList Q) (on : OnTriangle e t) : ∃ z, Third Q e t z := by
  obtain ⟨_,_,xy,yz,zx⟩ := listed_triangle mem
  rcases on with rfl | rfl | rfl
  · refine ⟨_, Q.symm zx, yz, ?_⟩
    rintro s b sym (h | h)
    · exact .inr (.inr ((sym _ _).trans h))
    · exact .inr (.inl h)
  · refine ⟨_, Q.symm xy, zx, ?_⟩
    rintro s b sym (h | h)
    · exact .inl ((sym _ _).trans h)
    · exact .inr (.inr h)
  · refine ⟨_, xy, Q.symm yz, ?_⟩
    rintro s b sym (h | h)
    · exact .inl h
    · exact .inr (.inl ((sym _ _).trans h))

theorem orientation {Q : Host} (m : Minimal Q) (eq : triangles Q = edges Q) :
    Nonempty (Arrows Q) := by
  obtain ⟨es,nd,inc,p⟩ := assignment m eq
  have unique (e : V × V) : ∃ z, ∀ t, (e,t) ∈ es.zip (triangleList Q) → Third Q e t z := by
    by_cases h : e ∈ es
    · obtain ⟨t,mem,row⟩ := assigned p h
      obtain ⟨z,ok⟩ := third mem (p.row row).2
      exact ⟨z,fun u hu => (p.unique nd row hu) ▸ ok⟩
    · exact ⟨0,fun _ hu => (h (p.row hu).1).elim⟩
  let g := fun e => (unique e).choose
  let f := fun x y : V => if x < y then g (x,y) else g (y,x)
  have turn (x y : V) (ne : x ≠ y) (lt : ¬ x < y) : y < x :=
    Nat.lt_of_le_of_ne (Nat.le_of_not_lt lt) (fun h => ne (Fin.ext h.symm))
  have sym (x y : V) : f x y = f y x := by
    by_cases h : x = y
    · rw [h]
    unfold f
    by_cases lt : x < y
    · have no : ¬ y < x := Nat.not_lt.mpr (Nat.le_of_lt lt)
      rw [if_pos lt,if_neg no]
    · rw [if_neg lt,if_pos (turn _ _ h lt)]
  have forward (x y : V) (xy : Q.adj x y) (lt : x < y) :
      Q.adj x (f x y) ∧ Q.adj y (f x y) := by
    obtain ⟨t,_,row⟩ := assigned p ((inc x y).mpr ⟨xy,lt⟩)
    have z := (unique (x,y)).choose_spec t row
    rw [show f x y = g (x,y) from if_pos lt]
    exact ⟨z.1,z.2.1⟩
  refine ⟨⟨f,sym,?_,?_⟩⟩
  · intro x y xy
    by_cases lt : x < y
    · exact (forward x y xy lt).1
    have ne : x ≠ y := fun h => Q.loopless y (h ▸ xy)
    rw [sym]
    exact (forward y x (Q.symm xy) (turn _ _ ne lt)).2
  · intro s hs sub hit opp
    apply no_alternation m nd inc p s
    refine ⟨hs,sub,hit,?_⟩
    rintro ⟨x,y⟩ t row b h
    have lt := ((inc x y).mp (p.row row).1).2
    have next := opp x y b h
    rw [show f x y = g (x,y) from if_pos lt] at next
    exact ((unique (x,y)).choose_spec t row).2.2 s (!b) hs next

end Erdos151.Order67.LowerDensity
