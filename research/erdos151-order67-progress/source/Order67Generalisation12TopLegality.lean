import Order67Generalisation12CompactCheck
import Order67Generalisation13RankTwelveExcluded

/-! For the order-67 stages the local numerical contact test follows from the physical spoke bound. -/
namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem top_contact_table : ∀ d b : Fin 14, b.val≤d.val →
    contactFloor fourteenStage d.val b.val ≤ 28*d.val-178 := by decide +kernel

theorem top_contact_of_seven {d b t : Nat} (hd : d≤13) (hb : b≤d) (ht : t≤b) (seven : b-t≤7) :
    contactFloor fourteenStage d b ≤ 2*(4*(b-t)+12*t+11*(d-b)) := by
  have bound := top_contact_table ⟨d,by omega⟩ ⟨b,by omega⟩ hb
  change contactFloor fourteenStage d b ≤ 28*d-178 at bound
  omega

theorem actual_top_type_allowed {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (k : Nat)
    (hk : k≤G.degree v-bareDegree G v) (child : 66-G.degree v+k≤59) :
    let H := univ.filter fun z => 6≤bareDegree G z
    typeAllowed fourteenStage (G.degree v) (bareDegree G v) k (bareContacts G H v)=true ∧
    typeAllowed fifteenStage (G.degree v) (bareDegree G v) k (bareContacts G H v)=true := by
  classical
  intro H
  let B := univ.filter (Bare G v)
  let R := H.filter (Bare G v)
  let L := univ.filter fun z => Bare G v z ∧ bareDegree G z≤5
  have split : B \ R=L := by
    ext z
    by_cases h : Bare G v z <;> simp [B,R,L,H,h] <;> omega
  have sub : R⊆B := fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have ht : bareContacts G H v≤bareDegree G v := card_le_card sub
  have seven : bareDegree G v-bareContacts G H v≤7 := by
    change B.card-R.card≤7
    rw [←card_sdiff_of_subset sub,split]
    exact G13.seven_low_spokes hG cap v
  have hb : bareDegree G v≤G.degree v := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_le_card (fun z hz => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2.1)
  have hd : G.degree v≤13 := by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have test := top_contact_of_seven hd hb ht seven
  constructor
  · unfold typeAllowed
    apply decide_eq_true
    exact ⟨hd,hb,hk,ht,child,test,by intro _ h; omega⟩
  · unfold typeAllowed
    apply decide_eq_true
    exact ⟨hd,hb,hk,ht,child,test,by intro _ h; omega⟩

#print axioms top_contact_table
#print axioms top_contact_of_seven
#print axioms actual_top_type_allowed
end Erdos151.Order67.G12
