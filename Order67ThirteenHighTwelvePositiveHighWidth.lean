import Order67ThirteenHighTwelveMarkedTwoLargeHighs
import Order67ThirteenHighTwelvePositiveLargeGradeCut

/-! On the positive-mark face an independent set of twelve highs leaves too few high neighbours for the required large pair. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem large_high_needs_two_high_contacts {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : Conclusion G H) {x : Fin 67} (hxH : x ∈ H) (hg : 9 ≤ bareDegree G x) :
    2 ≤ bareContacts G H x := by
  have h8 := ctx.spokesCap x hxH
  have hm := marked_grade h x hxH
  have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  by_cases he : spokes G H x = 8
  · have := hm he
    omega
  · omega

theorem positive_independent_high_width_le_eleven {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHi : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hm : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card)
    (hI : G.IsIndepSet I) : (I ∩ H).card ≤ 11 := by
  obtain ⟨u,hu⟩ := card_pos.mp hm
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have h2 := marked_row_two_large_highs ctx hH ha hHi h (mem_filter.mp hu).1 (mem_filter.mp hu).2 e
  let A := (e.J ∩ H).filter (fun z => 9 ≤ bareDegree G z)
  by_contra! hh
  have hp := card_sdiff_add_card_inter H I
  rw [inter_comm] at hp
  have hSmall : (H \ I).card ≤ 1 := by omega
  have hSub : A ⊆ H \ I := by
    intro z hz
    obtain ⟨hzSel,hg⟩ := mem_filter.mp hz
    have hzH := (mem_inter.mp hzSel).2
    refine mem_sdiff.mpr ⟨hzH,?_⟩
    intro hzI
    have hs : H.filter (Bare G z) ⊆ H \ I := by
      intro y hy
      obtain ⟨hyH,hb⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hyH,fun hyI => hI hzI hyI hb.1.ne hb.1⟩
    have hC := (large_high_needs_two_high_contacts ctx h hzH hg).trans (card_le_card hs)
    omega
  have hA := card_le_card hSub
  change 2 ≤ A.card at h2
  omega

theorem positive_high_spoke_floor {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHi : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hm : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card)
    {x : Fin 67} (hx : x ∈ H) :
    bareDegree G x + (H.filter (fun z => spokes G H z = 8)).card ≤ 11 + spokes G H x := by
  let N := H.filter (Bare G x)
  let M := H.filter (fun z => spokes G H z = 8)
  have hN : N ⊆ H := filter_subset _ _
  have hM : M ⊆ H := filter_subset _ _
  have hIso (v : Fin 67) (hv : v ∈ M) := (h.1 v (hM hv) (mem_filter.mp hv).2).1
  have hDis : Disjoint N M := disjoint_left.mpr (fun v hv hM => hIso v hM x hx (mem_filter.mp hv).2.1.symm)
  have hSub : N ∪ M ⊆ H := union_subset hN hM
  have hInd : G.IsIndepSet (↑(N ∪ M : Finset (Fin 67)) : Set (Fin 67)) := by
    intro a ha b hb hne hadj
    rcases mem_union.mp ha with haN | haM
    · rcases mem_union.mp hb with hbN | hbM
      · exact (mem_filter.mp haN).2.2 ⟨b,(mem_filter.mp hbN).2.1.symm,hadj.symm⟩
      · exact hIso b hbM a (hN haN) hadj.symm
    · exact hIso a haM b (hSub hb) hadj
  have hh := positive_independent_high_width_le_eleven ctx hH ha hHi h hm hInd
  rw [inter_eq_left.mpr hSub,card_union_of_disjoint hDis] at hh
  change bareContacts G H x + M.card ≤ 11 at hh
  have hS := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  change bareDegree G x + M.card ≤ 11 + spokes G H x
  omega

theorem original_positive_high_width_and_spokes {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let m := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ m → (∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 11) ∧
      (∀ x ∈ H, bareDegree G x + m ≤ 11 + spokes G H x) := by
  intro H m hm
  have hH : H.card = 13 := hc
  have hHi (z : Fin 67) (hz : z ∈ H) : 5 ≤ bareDegree G z := (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hg
    exact hz (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have h := original_graph_after_isolation hG hc hn ha hm
  exact ⟨fun _ hI => positive_independent_high_width_le_eleven ctx hH ha hHi h hm hI,
    fun _ hx => positive_high_spoke_floor ctx hH ha hHi h hm hx⟩

#print axioms original_positive_high_width_and_spokes
#print axioms large_high_needs_two_high_contacts
#print axioms positive_independent_high_width_le_eleven
#print axioms positive_high_spoke_floor
end Erdos151.Order67.AfterIsolation
