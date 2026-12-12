import Order67ThirteenHighTwelveThreeMarksSixSpokesEndpoint
import Order67ThirteenHighTwelveGradeElevenSpokeGap

/-! A three-mark graph contains an unmarked high of high degree at most three. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem five_spoke_terminal_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hFive : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 5)
    {x : Fin 67} (hx : x ∈ H) (e : Endpoint G H (bareRow G x))
    (hType : (bareDegree G x = 10 ∧ ∀ y ∈ H, bareDegree G y ≤ 10) ∨
      (spokes G H x = 8 ∧ ∀ y ∈ H, bareDegree G y ≤ 9)) : False := by
  have hb8 : 8 ≤ bareDegree G x := by
    rcases hType with hh|hh
    · omega
    · exact (marked_grade h x hx hh.1).ge
  have hStart := TwelveHighUpper.bare_row_card (G := G) x
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx ha.le
    (show 7 ≤ (bareRow G x).card by omega) (fun _ hz => (mem_filter.mp hz).2.1) e
  have hIso (z : Fin 67) (hz : z ∈ H) (h8 : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      (h.1 z hz h8).1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2.1))
  have hI := e.isolated_budget ctx hH hIso hx hout
  change e.marks.card = 3 at hm
  rw [hm] at hI
  let S := e.J ∩ H
  have hMark : S.filter (fun z => spokes G H z = 8) = e.J ∩ e.marks := by
    ext z
    simp [S,Endpoint.marks,and_assoc]
  have hEach (z : Fin 67) (hz : z ∈ S) :
      2 ≤ (if spokes G H z = 8 then 2 else 0) + (7-spokes G H z) := by
    split
    · omega
    · rename_i h8
      have := hFive z (mem_inter.mp hz).2 h8
      omega
  have hDef := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,hMark,sum_const,smul_eq_mul] at hDef
  change e.width*2 ≤ e.markCount*2 + e.deficit at hDef
  have hRaw (b : Nat) (hB : ∀ z ∈ H, bareDegree G z ≤ b) :
      e.raw ≤ 5*(e.J \ H).card + e.width*b := by
    have hS := sum_le_sum (s := S) (fun z hz => hB z (mem_inter.mp hz).2)
    rw [sum_const,smul_eq_mul] at hS
    exact (ctx.raw_partition_bound e.J).trans (Nat.add_le_add_left hS _)
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hFloor := e.raw_root_floor ctx hx hout
  obtain ⟨hN,hW,hRet,hTotal⟩ := e.bare_row_bounds
  have hFree : bareRow G x ∩ e.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz =>
    (h.1 z (mem_filter.mp (mem_inter.mp hz).2).1 (mem_filter.mp (mem_inter.mp hz).2).2).1
      x hx (mem_filter.mp (mem_inter.mp hz).1).2.1.symm)
  have hGrow := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  simp only [hFree,empty_sdiff,card_empty,Nat.add_zero,Nat.zero_add] at hGrow
  change e.markCount ≤ 2*e.steps at hGrow
  have hK : e.markCount ≤ 3 := (card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)).trans_eq hm
  rcases hType with ⟨hb,hTop⟩|⟨h8,hTop⟩
  · have hOff : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hx h8; omega
    rw [if_neg hOff] at hI
    have hR := hRaw 10 hTop
    rcases hf with hf|hf|hf|hf <;> omega
  · have hb := marked_grade h x hx h8
    have hSub : e.J ∩ e.marks ⊆ e.marks.erase x := fun z hz =>
      mem_erase.mpr ⟨fun he => hout (he ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
    have hFew := card_le_card hSub
    rw [card_erase_of_mem (show x ∈ e.marks from mem_filter.mpr ⟨hx,h8⟩),hm] at hFew
    change e.markCount ≤ 3-1 at hFew
    rw [if_pos h8] at hI
    have hR := hRaw 9 hTop
    rcases hf with hf|hf|hf|hf <;> omega

theorem rank_twelve_original_three_marks_small_unmarked_degree {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    ∃ z ∈ H, spokes G H z ≠ 8 ∧ 6 ≤ spokes G H z ∧ bareContacts G H z ≤ 3 := by
  intro H hm
  have hH : H.card = 13 := hc
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ (H.filter (fun z => spokes G H z = 8)).card by omega)
  suffices hex : ∃ z ∈ H, spokes G H z ≠ 8 ∧ 6 ≤ spokes G H z by
    obtain ⟨z,hz,hoff,hs⟩ := hex
    refine ⟨z,hz,hoff,hs,?_⟩
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    have hLimit := (h.2 z hz).2
    change 10 ≤ bareDegree G z → bareDegree G z + spokes G H z ≤ 15 at hLimit
    omega
  by_contra! hSmall
  have hFive (z : Fin 67) (hz : z ∈ H) (hOff : spokes G H z ≠ 8) : spokes G H z ≤ 5 := by
    have := hSmall z hz hOff
    omega
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hb
    exact hz (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hTop (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 10 := by
    have h11 := (h.2 z hz).1
    by_contra! hb
    have he := (RankTwelveSupport.rank_twelve_original_grade_eleven_spoke_gap hG hc hn ha
      (show bareDegree G z = 11 by omega)).2.1
    change (H.filter fun y => spokes G H y = 8).card ≤ 2 at he
    omega
  by_cases hTen : ∃ z ∈ H, bareDegree G z = 10
  · obtain ⟨z,hz,hb⟩ := hTen
    obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) z)
    exact five_spoke_terminal_impossible ctx hc ha h hm hFive hz e (Or.inl ⟨hb,hTop⟩)
  · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (H.filter (fun z => spokes G H z = 8)).card)
    obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) z)
    apply five_spoke_terminal_impossible ctx hc ha h hm hFive (mem_filter.mp hz).1 e
    refine Or.inr ⟨(mem_filter.mp hz).2,fun y hy => ?_⟩
    have hB := hTop y hy
    have hN : bareDegree G y ≠ 10 := fun hb => hTen ⟨y,hy,hb⟩
    omega

#print axioms rank_twelve_original_three_marks_small_unmarked_degree
end Erdos151.Order67.AfterIsolation
