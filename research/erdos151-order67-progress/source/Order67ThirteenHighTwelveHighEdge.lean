import Order67ThirteenHighTwelveFewMarksEleven

/-! An ordinary high edge has disjoint bare high rows. Isolated marks occupy neither row. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}

theorem adjacent_high_contact_bound (h : Conclusion G H) (hH : H.card = 13)
    (hx : x ∈ H) (hy : y ∈ H) (hxy : G.Adj x y) :
    bareContacts G H x + bareContacts G H y + (H.filter (fun z => spokes G H z = 8)).card ≤ 13 := by
  let M := H.filter (fun z => spokes G H z = 8)
  let N (u : Fin 67) := H.filter (Bare G u)
  have hSub (u : Fin 67) (hu : u ∈ H) : N u ⊆ H \ M := by
    intro z hz
    obtain ⟨hzH,huz⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzH,fun hzM => (h.1 z hzH (mem_filter.mp hzM).2).1 u hu huz.1.symm⟩
  have hd : Disjoint (N x) (N y) := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    have hxz : Bare G x z := (mem_filter.mp hzX).2
    have hyz : Bare G y z := (mem_filter.mp hzY).2
    exact hxz.2 ⟨y,hxy.symm,hyz.1⟩
  have hb := card_le_card (union_subset (hSub x hx) (hSub y hy))
  rw [card_union_of_disjoint hd] at hb
  have hp := card_sdiff_add_card_inter H M
  rw [inter_eq_right.mpr (show M ⊆ H from filter_subset _ _),hH] at hp
  change (N x).card + (N y).card + M.card ≤ 13
  omega

private theorem high_partition (x : Fin 67) : bareDegree G x = spokes G H x + bareContacts G H x := by
  simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
    (bareContacts_partition (I := univ) (H := H) (G := G) x).symm

theorem grade_eleven_neighbours_below_ten (h : Conclusion G H) (hH : H.card = 13)
    (hm : 2 ≤ (H.filter (fun z => spokes G H z = 8)).card)
    (hx : x ∈ H) (hb : bareDegree G x = 11) (hy : y ∈ H) (hxy : G.Adj x y) :
    bareDegree G y ≤ 9 := by
  have he := adjacent_high_contact_bound h hH hx hy hxy
  have hx15 := (h.2 x hx).2 (by omega)
  by_contra! hBig
  have hy15 := (h.2 y hy).2 hBig
  have hpx := high_partition (G := G) (H := H) x
  have hpy := high_partition (G := G) (H := H) y
  omega

theorem grade_eleven_high_population (h : Conclusion G H) (hH : H.card = 13)
    (hm : 2 ≤ (H.filter (fun z => spokes G H z = 8)).card)
    (hx : x ∈ H) (hb : bareDegree G x = 11) :
    (H.filter (fun z => 10 ≤ bareDegree G z)).card + (H.filter (fun z => spokes G H z = 8)).card ≤
      2 + spokes G H x := by
  let M := H.filter (fun z => spokes G H z = 8)
  let T := H.filter (fun z => 10 ≤ bareDegree G z)
  have hd : Disjoint M T := disjoint_left.mpr (fun z hzM hzT => by
    have hh := marked_grade h z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2
    have hh' := (mem_filter.mp hzT).2
    omega)
  have hn : H.filter (Bare G x) ⊆ H \ (M ∪ T) := by
    intro z hz
    obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzH,fun hzMT => ?_⟩
    rcases mem_union.mp hzMT with hzM | hzT
    · exact (h.1 z hzH (mem_filter.mp hzM).2).1 x hx hxz.1.symm
    · have hh := grade_eleven_neighbours_below_ten h hH hm hx hb hzH hxz.1
      have hh' := (mem_filter.mp hzT).2
      omega
  have hp := card_sdiff_add_card_inter H (M ∪ T)
  rw [inter_eq_right.mpr (union_subset (filter_subset _ _) (filter_subset _ _)),card_union_of_disjoint hd,hH] at hp
  have hc : bareContacts G H x ≤ (H \ (M ∪ T)).card := card_le_card hn
  have hpx := high_partition (G := G) (H := H) x
  change T.card + M.card ≤ 2 + spokes G H x
  omega

#print axioms adjacent_high_contact_bound
#print axioms grade_eleven_neighbours_below_ten
#print axioms grade_eleven_high_population
end Erdos151.Order67.AfterIsolation
