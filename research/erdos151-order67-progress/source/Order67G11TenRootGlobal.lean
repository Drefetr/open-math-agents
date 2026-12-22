import Order67G11TenRootShort
import Order67G11TransferClip

/-! Either the low vertices supply at least 29 units of bare-neighbour
shortfall, or every pure ten with at most six high neighbours receives
at least 126 units after clipping. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

open Erdos151.Order67.G11.Frontier

theorem clip_or_short (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hc : highCount G = 26) :
    29 ≤ (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) ∨
    ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ 6 →
      126 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases goal : ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ 6 →
      126 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x
  · exact Or.inr goal
  left
  push Not at goal
  obtain ⟨x,pure,d,t,low⟩ := goal
  have lo : 13 ≤ (Z G x).card := by
    have num : (outsiderSet G x).card = 56 := by
      rw [← cover_outsiders_eq_outsiderSet, coverOutsiders_card,d]
    have := clipped_count G x
    have := pure_out_high pure
    omega
  have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
    by_cases dom : ∃ y, G.Adj x y ∧ G.Adj z y
    · obtain ⟨y,xy,zy⟩ := dom
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    exact False.elim (low.not_ge (Transfer.clipped10_of_missing h4 cap pure d (mem_filter.mp hz).1 dom))
  have R : Root G x := ⟨h4,cap,pure,d,pos⟩
  have contact := R.contact
  have floor : 124 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
    by_contra! contrary
    have T : Tight G x 11 := ⟨R,by omega,local_of_tested tested⟩
    exact T.big_impossible (by decide) lo
  have few (v) (ho : v ∈ outsiderSet G x) (single : contactB G x v ≤ 1) : v ∉ highSet G := by
    intro hv
    have sub : 4-contactLambda2 G x v ≤ clipSlack G x :=
      single_le_sum (f:=fun u => 4-contactLambda2 G x u) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ho,hv⟩)
    rw [pure_cost pure] at sub
    omega
  have lowZ (z) (hz : z ∈ Z G x) : z ∉ highSet G := by
    refine few z (mem_filter.mp hz).1 ?_
    have eq : contactB G x z = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      fun _ h => (mem_filter.mp hz).2 _ (mem_filter.mp h).1 (low_bare_flip G (mem_filter.mp h).2))
    omega
  have lowP (y) (_ : y ∈ S G x) (z) (hz : z ∈ P G x y) : z ∉ highSet G := by
    refine few z (mem_filter.mp hz).1 ?_
    apply le_trans _ (card_singleton y).le
    apply card_le_card
    intro w hw
    exact mem_singleton.mpr ((mem_filter.mp hz).2.2 w (mem_filter.mp hw).1 (low_bare_flip G (mem_filter.mp hw).2))
  have C : Tight G x 10 := ⟨R,by omega,local_of_tested tested⟩
  exact C.shortfall lo lowZ lowP

#print axioms clip_or_short

end Erdos151.Order67.G11.PureAnchor.Ten
