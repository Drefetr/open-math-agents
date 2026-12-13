import Order67ThirteenHighTwelveThreeMarksMaxNineEndpoint
import Order67ThirteenHighTwelveFiveMarksTwoTens

/-! With one mark and maximum grade nine, each (9,7) root retains both old high neighbours
in a six-high probe consisting entirely of (9,7) roots. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem one_mark_nine_seven_terminal {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=12) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z=8)).card=1) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    {x : Fin 67} (hx : x ∈ H) (hx9 : bareDegree G x=9) (hx7 : spokes G H x=7) :
    let M := H.filter (fun z => spokes G H z=8)
    ∃ e : Endpoint G H (bareRow G x), e.J.card=11 ∧ e.width=6 ∧
      e.J ∩ H ⊆ H \ M ∧ (∀ z ∈ e.J ∩ H, bareDegree G z=9 ∧ spokes G H z=7) ∧
      (∀ z ∈ H, Bare G x z → z ∈ e.J ∩ H) ∧
      (∀ z ∈ H \ e.J, bareContacts G (e.J ∩ H) z ≤ 2) := by
  intro M
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  obtain ⟨hs,hw,hr,ht⟩ := e.bare_row_bounds
  have hi := e.independent.card_le_indepNum.trans_eq ha
  have hxJ : x ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent
    (show 0 < e.retainedLow x by omega)
  have hIso (y : Fin 67) (hy : y ∈ H) (hy8 : spokes G H y=8) : bareContacts G H y=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun z hz =>
      (h.1 y hy hy8).1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1))
  have hBud := e.isolated_budget ctx hH hIso hx hxJ
  rw [if_neg (show spokes G H x ≠ 8 by omega)] at hBud
  have hNoTen : ((e.J ∩ H).filter (fun j => bareDegree G j=10)).card=0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun z hz => by
      have hd := hCap z (mem_inter.mp (mem_filter.mp hz).1).2
      have he := (mem_filter.mp hz).2
      omega)
  have hRaw := (e.raw_with_grade_ten_count ctx (marked_grade h) (fun y hy => (hCap y hy).trans (by decide))
    (fun y hy => (hCap y hy).trans (Nat.le_add_right _ _))).1
  rw [hNoTen] at hRaw
  have hFloor := e.raw_root_floor ctx hx hxJ
  have hmC : e.marks.card=1 := hm
  have hk : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have facts : e.J.card=11 ∧ e.floor=74 ∧ e.width=6 ∧ e.markCount=0 ∧ e.deficit=0 ∧
      e.raw=79 ∧ (bareRow G x ∩ H) \ e.J=∅ := by
    have hSat : e.J.card=11 ∧ e.floor=74 ∧ e.width=6 ∧ e.markCount=0 ∧ e.deficit=0 ∧
        e.raw=79 ∧ ((bareRow G x ∩ H) \ e.J).card=0 := by
      rcases e.floor_cases (by omega) ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
    exact ⟨hSat.1,hSat.2.1,hSat.2.2.1,hSat.2.2.2.1,hSat.2.2.2.2.1,hSat.2.2.2.2.2.1,card_eq_zero.mp hSat.2.2.2.2.2.2⟩
  obtain ⟨hn,hf,hw6,hk0,hDef,hr79,hKeep⟩ := facts
  have hNo (z : Fin 67) (hz : z ∈ e.J ∩ H) : z ∉ M := by
    intro hzM
    have hPos : 0 < e.markCount := card_pos.mpr ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,hzM⟩⟩
    omega
  have hLow := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width = e.J.card at hLow
  have hUp := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ j ∈ e.J ∩ H,bareDegree G j at hUp
  have hEach (z : Fin 67) (hz : z ∈ e.J ∩ H) := hCap z (mem_inter.mp hz).2
  have hSum := sum_le_sum hEach
  have hConst : (∑ _j ∈ e.J ∩ H,(9 : ℕ)) = 54 := by simp [show (e.J ∩ H).card=6 from hw6]
  have hEq := (sum_eq_sum_iff_of_le hEach).mp (show (∑ j ∈ e.J ∩ H,bareDegree G j) =
    ∑ _j ∈ e.J ∩ H,9 by omega)
  have hTypes (z : Fin 67) (hz : z ∈ e.J ∩ H) : bareDegree G z=9 ∧ spokes G H z=7 := by
    have hd := single_le_sum (f := fun y => 7-spokes G H y) (fun _ _ => Nat.zero_le _) hz
    change 7-spokes G H z ≤ e.deficit at hd
    have hs := ctx.spokesCap z (mem_inter.mp hz).2
    have h8 : spokes G H z ≠ 8 := fun he => hNo z hz (mem_filter.mpr ⟨(mem_inter.mp hz).2,he⟩)
    exact ⟨hEq z hz,by omega⟩
  refine ⟨e,hn,hw6,fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,hNo z hz⟩,hTypes,
    fun z hz hb => mem_inter.mpr ⟨sdiff_eq_empty_iff_subset.mp hKeep
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,hz⟩),hz⟩,?_⟩
  intro z hz
  by_cases he : z=x
  · subst z
    have hc := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    exact (card_le_card (filter_subset_filter (Bare G x) inter_subset_right)).trans
      (show bareContacts G H x ≤ 2 by omega)
  have hXZ : ({x,z} : Finset (Fin 67)) ⊆ H \ e.J :=
    insert_subset (mem_sdiff.mpr ⟨hx,hxJ⟩) (singleton_subset_iff.mpr hz)
  have hPay := endpoint_high_set_raw_floor ctx e _ hXZ
  rw [sum_pair (Ne.symm he)] at hPay
  have hC : bareContacts G (e.J ∩ H) z ≤ e.totalContacts z := card_le_card (filter_subset_filter _ inter_subset_left)
  omega

#print axioms one_mark_nine_seven_terminal
end Erdos151.Order67.AfterIsolation
