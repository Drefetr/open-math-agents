import Order67ThirteenHighElevenFourOverlap

/-! Neither possible odd overlap can pay for the five high neighbours of a selected ten. -/
namespace Erdos151.Order67.FourHigh
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open scoped Classical
variable {G : Graph} {H I : Finset (Fin 67)}

theorem grade_of_thin (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) {y} (hy : y∈H) :
    bareDegree G y≤10 ∧ (bareContacts G H y≤4 → bareDegree G y≤9) ∧
    (bareContacts G H y≤2 → bareDegree G y≤8) := by
  have cap := rank_eleven_high_bare_degree_le_ten_round4 c hH ha hy
  have sp := bare_row_cut (G:=G) (H:=H) y
  have ten (g : bareDegree G y=10) := (rank_eleven_six_spoke_ten c hH ha cut hy g).1
  have small (g : 9≤bareDegree G y) : spokes G H y≤6 := by
    have s : (ElevenHighThirteen.lows H).filter (Bare G y) ⊆ univ.filter fun z =>
        Bare G y z ∧ bareDegree G z≤5 :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,c.lowGrade z (mem_sdiff.mp (mem_filter.mp hz).1).2⟩
    exact (card_le_card s).trans (cut y g)
  refine ⟨cap,?_,?_⟩
  · intro d
    by_contra! b
    have := ten (by omega)
    omega
  · intro d
    by_contra! b
    have := small b
    omega

theorem exclude_four_pattern (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet I) (sub : I⊆H) (four : I.card=4)
    {w} (hw : w∈I) (dw : bareContacts G H w=3)
    (ten : ∀ x∈I.erase w, bareDegree G x=10 ∧ bareContacts G H x=5)
    (two : ∀ z∈H \ I, bareContacts G I z=2) : False := by
  classical
  obtain ⟨x,hx,odd⟩ := odd_overlap ind hw dw two
  obtain ⟨gx,dx⟩ := ten x hx
  let P := H.filter (Bare G x)
  let W := H.filter (Bare G w)
  have pc : P.card=5 := dx
  have cost : 46+((P∩W).card-2)≤∑ y∈P,bareDegree G y :=
    five_high_overlap_floor c hH ha cut ind sub hw hx gx dx
  have lim := complementary_degree_bounds ind sub hH four two (mem_erase.mp hx).2 hw dx dw
  change (P∩W).card=1 ∨ (P∩W).card=3 at odd
  change ∀ y∈P, (y∈W → bareContacts G H y≤3+(P∩W).card) ∧
      (y∉W → bareContacts G H y+(P∩W).card≤5) at lim
  have grades (y) (hy : y∈P) := grade_of_thin c hH ha cut (mem_filter.mp hy).1
  rcases odd with one|three
  · have row (y) (hy : y∈P) : bareDegree G y≤9 := by
      apply (grades y hy).2.1
      by_cases m : y∈W
      · have := (lim y hy).1 m; omega
      · have := (lim y hy).2 m; omega
    have b := sum_le_sum row
    rw [sum_const,smul_eq_mul,pc] at b
    omega
  · have row (y) (hy : y∈P \ W) : bareDegree G y≤8 := by
      obtain ⟨yp,yn⟩ := mem_sdiff.mp hy
      have := (lim y yp).2 yn
      exact (grades y yp).2.2 (by omega)
    have b := sum_le_sum row
    have z := sum_le_sum (s:=P∩W) (fun y hy => (grades y (mem_inter.mp hy).1).1)
    rw [sum_const,smul_eq_mul] at b z
    have eq := sum_sdiff (f:=bareDegree G) (show P∩W⊆P from inter_subset_left)
    rw [sdiff_inter_self_left] at eq
    have size := card_sdiff_add_card_inter P W
    omega

#print axioms grade_of_thin
#print axioms exclude_four_pattern
end Erdos151.Order67.FourHigh
