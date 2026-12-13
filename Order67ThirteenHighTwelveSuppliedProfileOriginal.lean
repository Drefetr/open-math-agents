import Order67ThirteenHighTwelveSuppliedDegreeBank
import Order67ThirteenHighMarkDegreeCutoff
import Order67ThirteenHighTwelveGradeElevenTrace

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open ElevenHighThirteen (spokes)
open scoped Classical

def Realizes (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (p : Profile) : Prop :=
  (H.filter fun z => spokes G H z=8).card = p.marks ∧
  ∃ e : Fin 13 ↪ Fin 67, univ.map e=H ∧
    (∀ i j : Fin 13, (row p.rows i).testBit j = true ↔ Bare G (e i) (e j)) ∧
    (∀ i : Fin 13, bareDegree G (e i) ≤ p.b i) ∧
    (∀ i : Fin 13, 8 ≤ p.b i → bareDegree G (e i)=p.b i)

theorem degree_test_of_original {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum=12)
    {p : Profile} :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    Realizes G H p → DegreeTest p := by
  intro H h
  let M := H.filter fun z => spokes G H z=8
  obtain ⟨hM,e,hImg,hr,hCap,hFix⟩ := h
  change M.card=p.marks at hM
  have hD (i : Fin 13) : p.d i = bareContacts G H (e i) := by
    have hset : (univ.filter fun j : Fin 13 => (row p.rows i).testBit j=true).map e = H.filter (Bare G (e i)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
        exact mem_filter.mpr ⟨hImg ▸ mem_map.mpr ⟨j,mem_univ _,rfl⟩,(hr i j).mp (mem_filter.mp hj).2⟩
      · intro hz
        obtain ⟨hH,hB⟩ := mem_filter.mp hz
        rw [← hImg] at hH
        obtain ⟨j,_,rfl⟩ := mem_map.mp hH
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hr i j).mpr hB⟩,rfl⟩
    change pop13 (row p.rows i) = (H.filter (Bare G (e i))).card
    rw [pop13_correct,bitCount_eq_card,← hset,card_map]
  have index (x : Fin 67) (hx : x ∈ H) : ∃ i, e i=x := by
    obtain ⟨i,_,hi⟩ := mem_map.mp (hImg.symm ▸ hx)
    exact ⟨i,hi⟩
  constructor
  · intro hFew
    obtain ⟨x,hx,h10,h5⟩ := (rank_twelve_original_mark_degree_cuts hG hc hn ha).2.1 (by omega : M.card ≤ 2)
    obtain ⟨i,rfl⟩ := index x hx
    exact ⟨i,h10.trans (hCap i),by rw [hD]; exact h5⟩
  · intro hThree
    have hm : M.card=3 := hM.trans hThree
    obtain ⟨x,hx,h3⟩ := AfterIsolation.rank_twelve_original_three_marks_unmarked_degree_at_least_three hG hc hn ha hm
    obtain ⟨i,rfl⟩ := index x (mem_sdiff.mp hx).1
    refine ⟨⟨i,by rw [hD]; exact h3⟩,?_⟩
    intro hSub
    have hLow (z : Fin 67) (hz : z ∈ H \ M) : bareContacts G H z≤3 := by
      obtain ⟨j,rfl⟩ := index z (mem_sdiff.mp hz).1
      exact (hD j) ▸ hSub j
    obtain ⟨z,hz,h7,h2⟩ := AfterIsolation.rank_twelve_original_three_mark_subcubic_needs_seven hG hc hn ha hm hLow
    obtain ⟨j,rfl⟩ := index z (mem_sdiff.mp hz).1
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e j)
    change spokes G H (e j)=7 at h7
    change bareContacts G H (e j)≤2 at h2
    have hd := hD j
    have hb := hCap j
    exact ⟨j,by omega,by omega,fun hh => by have := hFix j hh; omega⟩

theorem rank_twelve_original_supplied_profile_degree_reduction {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) (k : Fin 134) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    Realizes G H (suppliedProfiles[k.val]?.getD default) → k.val ∈ remainingIndices := by
  intro H hp
  rw [← supplied_degree_screen,List.mem_filter]
  exact ⟨List.mem_range.mpr k.isLt,decide_eq_true (degree_test_of_original hG hc hn ha hp)⟩

#print axioms degree_test_of_original
#print axioms rank_twelve_original_supplied_profile_degree_reduction
end Erdos151.Order67.RankTwelveProfile
