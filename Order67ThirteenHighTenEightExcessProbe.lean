import Order67ThirteenHighTenTopScoreSecondTen
import Order67ThirteenHighTenEightExcessLedger
import Order67ThirteenHighTwelveEndpointRawOmittedSetFloor

/-! The three four-contact neighbours each add a separate excess at the same endpoint. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical


theorem eight_excess_two_contact_probe {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10) (hxH : x∈H)
    (hx8 : bareContacts G H x=8) (hy : y∈H.filter (Bare G x)) (h2 : bareContacts G H y=2)
    (h8 : 8≤bareDegree G y) (h9g : bareDegree G y≤9)
    (hs : 28≤2*(2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y))+2) :
    let P := H.filter (Bare G x)
    bareDegree G y+(P.filter fun q => bareContacts G H q=4).card≤10 := by
  intro P
  let W := nonbareOrdinary G y ∩ lows H
  have hT : ∃ T ⊆ W, G.IsIndepSet T ∧ bareDegree G y+T.card=9 := by
    by_cases hg : bareDegree G y=9
    · exact ⟨∅,empty_subset _,by simp,by simp [hg]⟩
    have hgrade : bareDegree G y=8 := by omega
    have pos : W.Nonempty := by
      by_contra hem
      have heq : W=∅ := not_nonempty_iff_eq_empty.mp hem
      have hSub : (lows H).filter (G.Adj y) ⊆ (lows H).filter (Bare G y) := by
        intro z hz
        obtain ⟨hzL,hzy⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hzL,?_⟩
        by_contra hb
        have inW : z∈W := mem_inter.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzy,hb⟩,hzL⟩
        simp [heq] at inW
      have hh := card_le_card hSub
      change ordinaryContacts G (lows H) y≤bareContacts G (lows H) y at hh
      have hcut := (ManyHigh.bare_row_cut (G:=G) (H:=H) y).1
      rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2] at hcut
      change bareContacts G H y+bareContacts G (lows H) y=bareDegree G y at hcut
      omega
    obtain ⟨z,hz⟩ := pos
    exact ⟨{z},singleton_subset_iff.mpr hz,by simp,by simp [hgrade]⟩
  obtain ⟨T,hTW,hIT,h9⟩ := hT
  have hSub : T ⊆ nonbareOrdinary G y := hTW.trans inter_subset_left
  obtain ⟨hInd,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hIT hSub
  let I := bareRow G y ∪ T
  have hSize : I.card=9 := by rw [show I=bareRow G y ∪ T from rfl,card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]; exact h9
  have hIH : I∩H=bareRow G y∩H := by
    ext z
    simp only [I,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.elim id (fun ht => False.elim ((mem_sdiff.mp (mem_inter.mp (hTW ht)).2).2 h.2)),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hWidth : (I∩H).card=2 := by rwa [hIH,(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2]
  have hA (z : Fin 67) (hz : z∈I) : G.Adj y z := by
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).2.1
    · exact (G.mem_neighborFinset _ _).mp (mem_filter.mp (hSub h)).1
  obtain ⟨e,h10,h4,hret,hMass⟩ := two_contact_nine_start_terminal ctx ha (mem_filter.mp hy).1
    (by omega : 7≤bareDegree G y) hInd hSize hWidth subset_union_left hA
  have hxJ : x∈e.J := hret (hIH ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩,hxH⟩)
  have hC := e.retains_contacts (bareRow G y) (show bareRow G y ⊆ I from subset_union_left)
  have heq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hC
  change bareDegree G y ≤ bareContacts G e.J y+e.steps at hC
  have hS : e.J.card=I.card+e.steps := e.size
  let A := H \ P
  let Q := P.filter fun q => bareContacts G H q=4
  have hP : P ⊆ H := filter_subset _ _
  have hPc : P.card=8 := hx8
  have hAc : A.card=5 := by rw [show A=H \ P from rfl,card_sdiff_of_subset hP,h13,hPc]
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
  rw [sum_const,smul_eq_mul,mul_one] at hThree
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
  change bareDegree G y+Q.card≤10
  omega

#print axioms eight_excess_two_contact_probe
end Erdos151.Order67.RankTenJoint
