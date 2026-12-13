import Order67ThirteenHighTwelveThreeMarksMaxNineEndpoint
import Order67ThirteenHighTwelveMarkedPrivateFloor

/-! A grade-nine probe can miss at most one of the two high contacts at all five omitted highs together. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes effective)
open scoped Classical

theorem three_mark_endpoint_missing_high_contacts {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (e : Endpoint G H I)
    (hn : e.J.card = 12) (hk : e.markCount = 3)
    {x : Fin 67} (hx : x ∈ H \ e.J) (hr : e.retainedLow x = 4)
    (hxTwo : 2 ≤ bareContacts G (e.J ∩ H) x) :
    (∑ z ∈ H \ e.J, (2-bareContacts G (e.J ∩ H) z)) + e.deficit + e.lowExcess ≤ 1 := by
  let O := H \ e.J
  let d := bareContacts G (e.J ∩ H)
  have each (z : Fin 67) (_ : z ∈ O) :
      (2-d z)+(if z=x then 4 else 0) ≤ e.retainedLow z+(2-e.totalContacts z) := by
    have he := bareContacts_partition (G := G) (I := e.J) (H := H) z
    change e.retainedLow z+d z = e.totalContacts z at he
    by_cases hz : z = x
    · subst z
      change 2 ≤ d x at hxTwo
      simp only [if_true]
      omega
    · simp only [hz,if_false,add_zero]
      omega
  have hSum := sum_le_sum each
  have one : (∑ z ∈ O, if z=x then 4 else (0 : ℕ)) = 4 := by simp [show x ∈ O from hx]
  rw [sum_add_distrib,one,sum_add_distrib] at hSum
  have hBal := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H] at hBal
  change effective G e.J + (∑ z ∈ O,e.retainedLow z) + _ + e.lowExcess +
    (∑ z ∈ O,(2-e.totalContacts z)) + e.deficit = 5*e.J.card+26+e.markCount at hBal
  have heff := e.floor_le ctx
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  change (∑ z ∈ O,(2-d z))+e.deficit+e.lowExcess ≤ 1
  omega

theorem three_marks_nine_seven_with_missing_high_contacts {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (ha : G.indepNum = 12) (h : Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) {x : Fin 67} (hxH : x ∈ H)
    (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧
      e.retainedLow x = 4 ∧ (∑ z ∈ H \ e.J, (2-bareContacts G (e.J ∩ H) z)) +
        e.deficit + e.lowExcess ≤ 1 ∧ bareRow G x ∩ H ⊆ e.J := by
  obtain ⟨e,hxJ,hKeep,hn,hw,hk,hr,_,_⟩ := three_marks_max_nine_nine_seven_endpoint ctx hH ha h hm hCap hxH hx9 hx7
  have hSub : bareRow G x ∩ H ⊆ (e.J ∩ H).filter (Bare G x) := fun z hz =>
    mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hz,(mem_inter.mp hz).2⟩,(mem_filter.mp (mem_inter.mp hz).1).2⟩
  have hs := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have hLe := card_le_card hSub
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hLe
  change bareContacts G H x ≤ bareContacts G (e.J ∩ H) x at hLe
  exact ⟨e,hxJ,hn,hw,hk,hr,three_mark_endpoint_missing_high_contacts ctx hH e hn hk
    (mem_sdiff.mpr ⟨hxH,hxJ⟩) hr (by omega),hKeep⟩

#print axioms three_mark_endpoint_missing_high_contacts
#print axioms three_marks_nine_seven_with_missing_high_contacts
end Erdos151.Order67.AfterIsolation
