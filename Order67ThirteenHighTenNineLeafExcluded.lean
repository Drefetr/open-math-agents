import Order67ThirteenHighTenNineNeighbourWeight
import Order67ThirteenHighTenThreeHighTriangles
import Order67ThirteenHighTenImpureNeighbourTriangle

/-! A grade-ten root with nine high bare neighbours cannot have nine high leaves. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem rank_ten_original_nine_neighbours_have_another_contact {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      ∃ y ∈ H.filter (Bare G x), 2 ≤ bareContacts G H y := by
  intro H x hx10 hx9
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  let sc (y : Fin 67) := 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y-purity G y
  let T := P.filter (fun y => sc y = 13)
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  obtain ⟨hxH,hPc,_,hPJ,_,hI,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = ManyHigh.bareRow G x ∩ H at hPJ
  change P.card = 9 at hPc
  have hSub : P ⊆ ManyHigh.bareRow G x := hPJ ▸ inter_subset_left
  have hInd : G.IsIndepSet P := hI.mono (coe_subset.mpr hSub)
  have hPH : P ⊆ H := filter_subset _ _
  have hxP : x ∉ P := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hQc : Q.card = 3 := by
    change (H \ insert x P).card = 3
    rw [card_sdiff_of_subset (insert_subset hxH hPH),card_insert_of_notMem hxP,hH,hPc]
  by_contra! hNo
  have hOne (y : Fin 67) (hy : y ∈ P) : bareContacts G H y = 1 := by
    have hb := (mem_filter.mp hy).2
    have hp : 0 < bareContacts G H y := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,⟨hb.1.symm,fun ⟨w,h₁,h₂⟩ => hb.2 ⟨w,h₂,h₁⟩⟩⟩⟩
    have := hNo y hy
    omega
  have hEight (y : Fin 67) (hy : y ∈ P) : bareDegree G y ≤ 8 := by
    have hs := (hRows y hy).2.2.2.1
    have hh := hOne y hy
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    omega
  have hSc (y : Fin 67) (hy : y ∈ P) := one_high_low_score ctx ha (hPH hy) (hHigh y (hPH hy)) (hEight y hy) (hOne y hy)
  obtain ⟨hE,hDemand⟩ := nine_high_neighbourhood_weight_two ctx hH ha hHigh hx10 hx9 sc (fun _ _ => by dsimp [sc]; omega)
  change _ ≤ ∑ y ∈ P,sc y at hDemand
  have hPay (y : Fin 67) (hy : y ∈ P) : sc y ≤ 12+(if sc y = 13 then 1 else 0) := by
    have hu := (hSc y hy).1
    dsimp [sc] at *
    split <;> omega
  have hSum := sum_le_sum hPay
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hPc] at hSum
  change _ ≤ 9*12+T.card at hSum
  have hAtLeast : 8 ≤ T.card := by omega
  have hQH : Q ⊆ H := sdiff_subset
  have hDeg (q : Fin 67) (_ : q ∈ Q) : G.degree q ≤ 13 := degree_le_thirteen_of_no_safe_fourteen hG
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (hn S hSafe)) q
  have hDis : Disjoint Q T := Finset.disjoint_left.mpr (fun j hj ht =>
    (mem_sdiff.mp hj).2 (mem_insert_of_mem (mem_filter.mp ht).1))
  have hBound := three_high_triangle_witnesses_le_seven hQc hDis (fun q hq => hHigh q (hQH hq)) hDeg
  suffices hRowsQ : ∀ y ∈ T, ∃ u ∈ Q, ∃ v ∈ Q, G.Adj u v ∧ G.Adj y u ∧ G.Adj y v by
    have := hBound hRowsQ
    omega
  intro y hy
  obtain ⟨hyP,hy13⟩ := mem_filter.mp hy
  have hb := hEight y hyP
  have he : bareDegree G y = 8 := by
    by_contra! hne
    have := (hSc y hyP).2 (by omega)
    change 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y-purity G y = 13 at hy13
    omega
  have hLP (v : Fin 67) (hv : v ∉ H) (hyv : G.Adj y v) : Bare G y v := by
    by_contra hnB
    have hvN : v ∈ nonbareOrdinary G y ∩ lows H := mem_inter.mpr
      ⟨mem_filter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv,hnB⟩,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
    have hh := one_high_nonbare_low_extra_budget ctx ha (hPH hyP) (hHigh y (hPH hyP)) (hOne y hyP).le
      (T := {v}) (by simp) (singleton_subset_iff.mpr hvN)
    simp [he] at hh
  have hImp : ¬ PureAt G y := by
    intro hp
    change 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y-purity G y=13 at hy13
    rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hp,show purity G y = 1 by simp [purity,hp]] at hy13
    have := hOne y hyP
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    omega
  exact impure_low_pure_neighbour_triangle hyP (mem_filter.mp hyP).2 hInd hLP hImp

#print axioms rank_ten_original_nine_neighbours_have_another_contact
end Erdos151.Order67.RankTenJoint
