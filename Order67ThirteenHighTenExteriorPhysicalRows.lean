import Order67ThirteenHighTenExteriorHistogramSum
import Order67ThirteenHighTenEightNeighbourContacts

/-! The individual rows of the exterior certificate hold for the neighbours of the actual pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph EightExterior
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open scoped Classical

theorem eight_exterior_physical_row {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (hc : H.card=13) (ha : G.indepNum=10)
    (high : ∀ z∈H, 6≤bareDegree G z) (hy : y∈H)
    (h1 : 1≤bareContacts G H y) (h5 : bareContacts G H y≤5) (p q : Bool)
    (term8 : ((bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) → p=true)
    (term9 : bareContacts G H y=2 → bareDegree G y=9 → q=true) :
    rowOK (bareContacts G H y) (bareDegree G y) (ordinaryContacts G (lows H) y-purity G y) p q=true := by
  classical
  simp only [rowOK,decide_eq_true_eq]
  obtain ⟨hdb,hg,hthin,_,hl⟩ := initial_high_caps ctx hc ha hy
  have hb := high y hy
  have hg10 := (le_min_iff.mp hg).1
  have hg7 := (le_min_iff.mp hg).2
  have sp := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) y
  have sOrd : spokes G H y ≤ ordinaryContacts G (lows H) y :=
    ElevenHighThirteen.bare_contacts_le_ordinary_contacts (lows H) y
  have hp : purity G y≤1 := by unfold purity; split <;> decide
  have cost := eight_neighbour_row_score ctx hc ha high hy h1
  have pure9 (h : bareDegree G y=9) (d : bareContacts G H y≤3) :=
    grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha (fun z hz => (by decide : 5≤6).trans (high z hz)) h d
  have hBound : (ordinaryContacts G (lows H) y-purity G y)+bareContacts G H y≤
      (if bareDegree G y=10 then 9 else if bareDegree G y=9 then 11 else 13) := by
    split_ifs at hl ⊢ <;> omega
  refine ⟨h1,h5,hb,hg10,hg7,hthin,?_,by omega,hBound,cost,?_,?_,?_,fun h g l => term8 (Or.inl ⟨h,g,l⟩),
    fun h g l => term8 (Or.inr ⟨h,g,l⟩),term9⟩
  · split_ifs at hBound <;> omega
  · intro h
    have t := thin_high_low_score ctx ha hb (hthin (by omega)) h (fun g => pure9 g h)
    omega
  · intro h
    obtain ⟨t,u⟩ := one_high_low_score ctx ha hy hb (by omega) h
    split_ifs with g
    · have := u g
      omega
    · omega
  · intro g h
    have pp := pure9 g h
    rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes pp,show purity G y=1 by simp [purity,pp]]
    omega

#print axioms eight_exterior_physical_row
end Erdos151.Order67.RankTenJoint