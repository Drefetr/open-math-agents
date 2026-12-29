import Assembly

/-! The six-site replacement of 39, for one unit of independence.
    An edge of the input graph is exposed as the Bool summand. -/
namespace Erdos151.RamseyRelative.Four
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_cons weight_nil)

inductive Port where
  | a | b | c | d | e | f
  deriving DecidableEq
open Port

def sites : Enumeration Port := ⟨[a,b,c,d,e,f], by decide, by intro i; cases i <;> decide⟩
def ends : Enumeration Bool := ⟨[false,true], by decide, by intro i; cases i <;> decide⟩

def edge : Port → Port → Bool
  | a,b | b,a | a,c | c,a | c,d | d,c | d,b | b,d
  | b,e | e,b | e,f | f,e | f,a | a,f => true
  | _,_ => false

abbrev link (i j : Port) := edge i j = true
abbrev pair (i j : Bool) := i ≠ j

variable {α : Type} {K : α → α → Prop} {U : Bool → α → Prop}
  {t : Enumeration α} {q : Nat} {z w : α}

def outer (K : α → α → Prop) (U : Bool → α → Prop) (z x : α) :=
  K z x ∧ ¬ U false x ∧ ¬ U true x

def rows (K : α → α → Prop) (U : Bool → α → Prop) (z w : α) : Port → α → Prop
  | a => outer K U z
  | b => outer K U w
  | c | e => U false
  | d | f => U true

theorem order (s : Enumeration α) :
    (s.sum sites).card allV = (s.sum ends).card allV + 4 := by
  rw [Enumeration.card_sum, Enumeration.card_sum]
  change s.card allV + sites.card allV = s.card allV + ends.card allV + 4
  have h : sites.card allV = 6 := by simp [sites, Enumeration.card, allV]
  have g : ends.card allV = 2 := by simp [ends, Enumeration.card, allV]
  omega

private theorem shape : Host link ∧ TriangleFreeOn link allV := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; cases i <;> cases j <;> decide
  · intro i; cases i <;> decide
  · intro i j k _ _ _
    cases i <;> cases j <;> cases k <;> decide

private theorem extra (h : Good (t.sum ends) q (graph K pair U))
    (I : α → Prop) (ii : Independent K I) (i : Bool) (hi : Apart I (U i)) :
    t.card I + 1 ≤ q := by
  have v := cap_iff.mp h.2.2 (fun j => j = i) I
    (by rintro _ _ rfl rfl; exact fun ne => ne rfl) ii
    (by intro j hj; subst j; exact hi)
  have s : ends.card (fun j => j = i) = 1 := by
    cases i <;> simp [Enumeration.card, ends]
  rwa [s] at v

private theorem two (h : Good (t.sum ends) q (graph K pair U))
    (hz : ∃ i, U i z) (I : α → Prop) (ii : Independent K I)
    (ic : Apart I (U false)) (id' : Apart I (U true))
    (iz : Apart I (outer K U z)) : t.card I + 2 ≤ q := by
  have hk := (graph_host_iff.mp h.1).1
  obtain ⟨i, ui⟩ := hz
  have miss : ∀ j, Apart I (U j) := by intro j; cases j; exact ic; exact id'
  have fresh : ¬ I z := fun k => miss i z k ui
  have hI := ind_insert hk.symm z (hk.irr z) ii
    (fun x hx k => iz x hx ⟨k, ic x hx, id' x hx⟩)
  have sep := (triangle_iff.mp h.2.1).2.2.2
  have hit : Apart (DegreeThree.Insert z I) (U (!i)) := by
    rintro x (rfl|hx) ux
    · exact sep i (!i) (by cases i <;> decide) _ ui ux
    · exact miss _ x hx ux
  have k := extra h _ hI _ hit
  rw [t.counts z I fresh] at k
  omega

open Classical in
noncomputable def tag (S : Port → Prop) (i : Port) : Nat := if S i then 1 else 0

private theorem atMost (S : Port → Prop) (h : Independent link S)
    (i j : Port) (ij : link i j) : tag S i + tag S j ≤ 1 := by
  by_cases x : S i
  · simp [tag, x, (show ¬ S j from fun y => h i j x y ij)]
  · by_cases y : S j <;> simp [tag, x, y]

private theorem bound (h : Good (t.sum ends) q (graph K pair U))
    (hz : ∃ i, U i z) (hw : ∃ i, U i w)
    (S : Port → Prop) (I : α → Prop) (s : Independent link S)
    (ii : Independent K I) (away : ∀ i, S i → Apart I (rows K U z w i)) :
    t.card I + sites.card S ≤ q + 1 := by
  have H : sites.card S = tag S a + (tag S b + (tag S c + (tag S d +
      (tag S e + (tag S f + 0))))) := rfl
  have ab := atMost S s a b rfl
  have cd := atMost S s c d rfl
  have ef := atMost S s e f rfl
  have ac := atMost S s a c rfl
  have be := atMost S s b e rfl
  have bd := atMost S s b d rfl
  have af := atMost S s a f rfl
  have zero (i : Port) (u : ¬ Apart I (rows K U z w i)) : tag S i = 0 := by
    simp [tag, (show ¬ S i from fun k => u (away i k))]
  by_cases ic : Apart I (U false)
  · have one := extra h I ii false ic
    by_cases id' : Apart I (U true)
    · by_cases iz : Apart I (outer K U z)
      · have twoZ := two h hz I ii ic id' iz
        omega
      · by_cases iw : Apart I (outer K U w)
        · have twoW := two h hw I ii ic id' iw
          omega
        · have za := zero a iz
          have zb := zero b iw
          omega
    · have zd := zero d id'
      have zf := zero f id'
      omega
  · have zc := zero c ic
    have ze := zero e ic
    by_cases id' : Apart I (U true)
    · have one := extra h I ii true id'
      omega
    · have zd := zero d id'
      have zf := zero f id'
      have old := cap_iff.mp h.2.2 (fun _ => False) I
        (by intro _ _ k; contradiction) ii (by intro _ k; contradiction)
      omega

/-- Replace adjacent c,d by the six sites. The two witnesses see at
    least one endpoint each and have disjoint neighbourhoods off the
    endpoint rows. They need not lie on opposite sides of the edge. -/
theorem four_more (h : Good (t.sum ends) q (graph K pair U))
    (hz : ∃ i, U i z) (hw : ∃ i, U i w)
    (disj : Apart (outer K U z) (outer K U w)) :
    Good (t.sum sites) (q+1) (graph K link (rows K U z w)) := by
  have hk := (graph_host_iff.mp h.1).1
  obtain ⟨tf, _, ind, sep⟩ := triangle_iff.mp h.2.1
  refine ⟨graph_host hk shape.1, triangle_iff.mpr ⟨tf, shape.2, ?_, ?_⟩,
    cap_iff.mpr (bound h hz hw)⟩
  · have sub (v : α) : Independent K (outer K U v) :=
      fun x y vx vy xy => tf v x y trivial trivial trivial vx.1 xy (hk.symm v y vy.1)
    intro i
    cases i
    · exact sub z
    · exact sub w
    · exact ind false
    · exact ind true
    · exact ind false
    · exact ind true
  · have rev {A B : α → Prop} (k : Apart A B) : Apart B A :=
      fun x y z' => k x z' y
    have off (v : α) (i : Bool) : Apart (outer K U v) (U i) := by
      intro x hx hit
      cases i
      · exact hx.2.1 hit
      · exact hx.2.2 hit
    have cd := sep false true (by decide)
    intro i j ij
    cases i <;> cases j <;> simp only [link, edge, Bool.false_eq_true] at ij <;>
      first | contradiction | exact disj | exact rev disj | exact cd | exact rev cd
            | exact off z false | exact off z true | exact off w false | exact off w true
            | exact rev (off z false) | exact rev (off z true)
            | exact rev (off w false) | exact rev (off w true)

#print axioms order
#print axioms four_more
end Erdos151.RamseyRelative.Four
