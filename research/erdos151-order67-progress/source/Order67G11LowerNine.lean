import Std

/-!
At most five deletions of a nine-vertex link extend an admissible
eight-vertex link. The baseline classifies admissible eight-vertex links
up to isomorphism by seven codes. Start with one such deletion and label
the deleted vertex 8. Its neighbourhood must be an independent subset
of vertices 0 through 7. The finite calculation uses a few explicitly
chosen cuts and low-degree witnesses on each of the seven rows.
-/
namespace Erdos151.Order67.G11.LowerNine

abbrev Edge := Nat × Nat
def old := List.range 8
def allNine := List.range 9
def edges (g : Nat) : List Edge :=
  old.flatMap fun i => (old.filter fun j => i < j && g.testBit (9*i+j)).map (i, ·)
def extend (g a : Nat) := edges g ++ (old.filter (a.testBit ·)).map (·,8)
def independent (g a : Nat) : Bool :=
  (edges g).all fun e => !(a.testBit e.1 && a.testBit e.2)

/-- A cut with at most one uncut edge after deletion of i, or a
surviving vertex of degree at most one. Test 256+j examines vertex j. -/
def fails (E : List Edge) (i c : Nat) : Bool :=
  if c < 256 then
    ((E.filter fun (u,v) => u != i && v != i && c.testBit u == c.testBit v).length ≤ 1)
  else
    let j := c-256
    j < 9 && j != i &&
      (E.filter fun (u,v) => u != i && v != i && (u == j || v == j)).length ≤ 1

def kept (E : List Edge) (tests : List Nat) (i : Nat) : Bool :=
  tests.all fun c => !(fails E i c)
def check (g : Nat) (tests : List Nat) (a : Nat) : Bool :=
  !independent g a || (allNine.filter (kept (extend g a) tests)).length ≤ 5

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem row0 : ∀ a : Fin 256, check 1109223297410855649822 [158,121,260,225,94,124] a.val = true := by
  decide +kernel

theorem row1 : ∀ a : Fin 256, check 1109151239816800944670 [124,158,225,262] a.val = true := by
  decide +kernel

theorem row2 : ∀ a : Fin 256, check 443449409088627425822 [222,225,57,258] a.val = true := by
  decide +kernel

theorem row3 : ∀ a : Fin 256, check 814613713472350085646 [264,177,142,90,167,121] a.val = true := by
  decide +kernel

theorem row4 : ∀ a : Fin 256, check 222012060104430739982 [241,206,166,90] a.val = true := by
  decide +kernel

theorem row5 : ∀ a : Fin 256, check 222011778625159062030 [264,241,206,60,174,121] a.val = true := by
  decide +kernel

theorem row6 : ∀ a : Fin 256, check 961901401333488181774 [60,181,110,260,259] a.val = true := by
  decide +kernel

/-- The seven codes coincide with G11Core.Eight.codes8. -/
def codes : List Nat :=
  [1109223297410855649822,1109151239816800944670,443449409088627425822,
   814613713472350085646,222012060104430739982,222011778625159062030,
   961901401333488181774]

theorem tests_exist {g : Nat} (hg : g ∈ codes) (a : Fin 256) :
    ∃ tests, check g tests a.val = true := by
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,row0 a⟩
  · exact ⟨_,row1 a⟩
  · exact ⟨_,row2 a⟩
  · exact ⟨_,row3 a⟩
  · exact ⟨_,row4 a⟩
  · exact ⟨_,row5 a⟩
  · exact ⟨_,row6 a⟩

/-- The predicate good can select any subset of the deletions passing
the necessary degree and cut conditions. -/
theorem at_most_five {g : Nat} (hg : g ∈ codes) (a : Fin 256)
    (ind : independent g a.val = true) (good : Nat → Bool)
    (passes : ∀ i ∈ allNine, good i = true → ∀ c, fails (extend g a.val) i c = false) :
    (allNine.filter good).length ≤ 5 := by
  obtain ⟨tests,ok⟩ := tests_exist hg a
  let test := kept (extend g a.val) tests
  have count : (allNine.filter test).length ≤ 5 := by
    simpa [check,ind,test] using ok
  have eq : (allNine.filter good).filter test = allNine.filter good := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨h,hg⟩ := List.mem_filter.mp hi
    exact List.all_eq_true.mpr fun c _ => by simp [passes i h hg c]
  have comm : (allNine.filter good).filter test = (allNine.filter test).filter good := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [← eq,comm]
  exact Nat.le_trans (List.length_filter_le _ _) count

#print axioms at_most_five
end Erdos151.Order67.G11.LowerNine
