import Order67ThirteenHighTwelveBareSupport
import Order67ThirteenHighTenJointProjection

/-! Transport the omitted-high costs and the leaf count to thirteen bare-graph labels. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels selectedLabels_map labeled_contacts)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
variable {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}

def contacts (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (S : Finset (Fin 13)) (i : Fin 13) : ℕ :=
  (S.filter (F.Adj i)).card

theorem omitted_map (hImage : univ.map e = H) : (univ \ selectedLabels e J).map e = H \ J := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact mem_sdiff.mpr ⟨hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩,
      fun hj => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  · intro hy
    obtain ⟨hyH,hyJ⟩ := mem_sdiff.mp hy
    rw [← hImage] at hyH
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hyH
    exact mem_map.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h => hyJ (mem_filter.mp h).2⟩,rfl⟩

theorem projected_contacts (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    contacts F (selectedLabels e J) i = bareContacts G (J ∩ H) (e i) ∧
    contacts F univ i = bareContacts G H (e i) := by
  simp only [contacts,labeled_contacts hAdj,selectedLabels_map hImage,hImage,and_self]

theorem projected_shortages (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    let S := selectedLabels e J
    (∑ j ∈ univ \ S, (2 - contacts F S j)) = ∑ v ∈ H \ J, (2 - bareContacts G (J ∩ H) v) ∧
    (∑ j ∈ (univ \ S).erase i, (2 - contacts F S j)) =
      ∑ v ∈ (H \ J).erase (e i), (2 - bareContacts G (J ∩ H) v) := by
  intro S
  have hh : ∀ (A : Finset (Fin 13)), (∑ j ∈ A, (2 - contacts F S j)) =
      ∑ v ∈ A.map e, (2 - bareContacts G (J ∩ H) v) := by
    intro A
    rw [sum_map]
    exact sum_congr rfl (fun j _ => congrArg (2 - ·) (projected_contacts hImage hAdj j).1)
  have hO : (univ \ S).map e = H \ J := omitted_map hImage
  rw [hh (univ \ S),hh ((univ \ S).erase i),map_erase,hO]
  exact ⟨rfl,rfl⟩

theorem projected_costs {cap : Fin 13 → ℕ} (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i) :
    let S := selectedLabels e J
    RankTenJoint.gradeBonus G H J ≤ (∑ i ∈ S, (cap i - 5)) ∧
    (∑ i ∈ S, (7 - (cap i - contacts F univ i))) ≤ ∑ y ∈ J ∩ H, (7 - spokes G H y) := by
  intro S
  have hm : S.map e = J ∩ H := selectedLabels_map hImage
  unfold RankTenJoint.gradeBonus
  rw [← hm,sum_map,sum_map]
  constructor
  · exact sum_le_sum (fun i _ => Nat.sub_le_sub_right (hCap i) 5)
  · apply sum_le_sum
    intro i _
    rw [(projected_contacts (J := J) hImage hAdj i).2]
    have h := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
    have hb := hCap i
    omega

theorem projected_maximum_leaves {cap : Fin 13 → ℕ} (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i)
    (hLeaves : 4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card) :
    4 ≤ ((selectedLabels e J).filter (fun i => contacts F univ i = 1 ∧ 8 ≤ cap i)).card := by
  have hm := selectedLabels_map (J := J) hImage
  rw [← hm,filter_map,card_map] at hLeaves
  apply hLeaves.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hiS,hb,hc⟩ := mem_filter.mp hi
  change bareDegree G (e i) = 8 at hb
  change spokes G H (e i) = 7 at hc
  have h := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
  have hd := (projected_contacts (J := J) hImage hAdj i).2
  have hu := hCap i
  exact mem_filter.mpr ⟨hiS,by omega,by omega⟩

#print axioms projected_shortages
#print axioms projected_costs
#print axioms projected_maximum_leaves
end Erdos151.Order67.RankTwelveSupport
