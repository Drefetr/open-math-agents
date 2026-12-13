import Order67ThirteenHighTenTopScoreSecondTen
import Order67ThirteenHighTwelveEndpointRawOmittedSetFloor

/-! The three four-contact neighbours each add a separate excess at the same endpoint. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem rank_ten_original_eight_neighbours_top_score_excluded {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y)) ≠ 61 := by
  intro H x hx hx8 P he hl
  have h13 : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  obtain ⟨y,I,e,hy,h2,h7,hxJ,h10,h4,_⟩ := rank_ten_original_top_score_two_contact_probe hG hc hn ha x hx hx8 he hl
  change bareContacts G H y=2 at h2
  change 7≤bareContacts G e.J y at h7
  let A := H \ P
  let Q := P.filter fun q => bareContacts G H q=4
  have hP : P ⊆ H := filter_subset _ _
  have hPc : P.card=8 := hx8
  have hAc : A.card=5 := by rw [show A=H \ P from rfl,card_sdiff_of_subset hP,h13,hPc]
  have hQc : Q.card=3 := (rank_ten_original_eight_neighbours_top_low_score hG hc hn ha x hx hx8 he hl).2.2.1
  have hout (q : Fin 67) (hq : q∈P) : q∉e.J := fun hh =>
    e.independent hxJ hh (mem_filter.mp hq).2.1.ne (mem_filter.mp hq).2.1
  have hSel : e.J∩H ⊆ A := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun hp => hout z hp (mem_inter.mp hz).1⟩
  have hPind : G.IsIndepSet (↑P : Set (Fin 67)) := by
    intro z hz v hv hne
    apply TwelveHighUpper.bare_row_independent (G:=G) x _ _ hne
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have charge (q : Fin 67) (hq : q∈Q) : 1 ≤ bareContacts G e.J q-2 := by
    obtain ⟨hqP,hq4⟩ := mem_filter.mp hq
    let R := H.filter (Bare G q)
    have hRc : R.card=4 := hq4
    have hR : R ⊆ A := by
      intro z hz
      obtain ⟨hzH,hzB⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨hzH,fun hp => hPind hqP hp hzB.1.ne hzB.1⟩
    have hUnion := card_le_card (union_subset hR hSel)
    have hPart := card_union_add_card_inter R (e.J∩H)
    have hCommon : R ∩ (e.J∩H) ⊆ e.J.filter (Bare G q) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).1,(mem_filter.mp (mem_inter.mp hz).1).2⟩
    have hBound := card_le_card hCommon
    change (e.J∩H).card=4 at h4
    change _ ≤ bareContacts G e.J q at hBound
    omega
  have hThree := sum_le_sum charge
  rw [sum_const,smul_eq_mul,mul_one,hQc] at hThree
  have hNot : y∉Q := fun h => (by have hh : bareContacts G H y=4 := (mem_filter.mp h).2; omega)
  have hAll : ∀ v∈insert y Q, v∉e.J := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hout _ hy
    · exact hout _ (mem_filter.mp hv).1
  have hCost := AfterIsolation.endpoint_raw_omitted_set_floor ctx e hAll
  rw [sum_insert hNot] at hCost
  have hfloor : e.floor=63 := by simp [Endpoint.floor,h10]
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J∩H,bareDegree G z at hRaw
  have hSum := sum_le_sum (s:=e.J∩H) (g:=fun _ => 10)
    (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J∩H).card=4 at h4
  omega

#print axioms rank_ten_original_eight_neighbours_top_score_excluded
end Erdos151.Order67.RankTenJoint
