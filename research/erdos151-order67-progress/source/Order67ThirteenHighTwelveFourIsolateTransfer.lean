import Order67ThirteenHighTwelveFourIsolateLabels
import Order67ThirteenHighTwelveRelaxedMarkedWindow
import Order67ThirteenHighTwelveFourIsolateChecks
import Order67ThirteenHighTwelveNineConeFast

namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem four_bare_isolates_require_first_mark_survivor {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (h : AfterIsolation.Conclusion G H) :
    let M := H.filter fun z => spokes G H z=8
    let Z := H.filter fun z => bareContacts G H z=0
    1 ≤ M.card → M.card ≤ 3 → 4 ≤ Z.card →
      ∃ k : Fin 1897, ∀ p, firstMarkReplay (nineExpectedRows k) p=false := by
  intro M Z hm h3 h4
  have hIso (z : Fin 67) (hz : z ∈ Z) (y : Fin 67) (hy : y ∈ H) : ¬ Bare G z y := by
    have hc := (mem_filter.mp hz).2
    change (H.filter (Bare G z)).card=0 at hc
    exact fun hb => notMem_empty y (card_eq_zero.mp hc ▸ mem_filter.mpr ⟨hy,hb⟩)
  have hMZ : M ⊆ Z := by
    intro z hz
    obtain ⟨hzH,h8⟩ := mem_filter.mp hz
    have hi := (h.1 z hzH h8).1
    refine mem_filter.mpr ⟨hzH,?_⟩
    change (H.filter (Bare G z)).card=0
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hi y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  obtain ⟨k,e,F,hImg,h9,hTrue,hZ,hAdj,hRows⟩ :=
    four_bare_isolates_have_nine_core hH hMZ (filter_subset _ _) hm h3 h4 hIso
  let N := (univ : Finset (Fin 13)).filter (fun i => 9 ≤ i.val ∧ i.val < 12)
  have hWord : setWord N=3584 := by decide +kernel
  have hSub : selectedLabels e M ⊆ N :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,hTrue i (mem_filter.mp hi).2⟩
  have hGrade (i : Fin 13) (hi : i ∈ N) : bareDegree G (e i) ≤ 8 := by
    have hz := hZ i (mem_filter.mp hi).2.1
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
    have h0 : bareContacts G H (e i)=0 := (mem_filter.mp hz).2
    have h8 := ctx.spokesCap _ (mem_filter.mp hz).1
    omega
  have hReal : bareDegree G (e 9)=8 := AfterIsolation.marked_grade h _ (mem_filter.mp h9).1 (mem_filter.mp h9).2
  refine ⟨k,?_⟩
  intro p
  have hc := positive_relaxed_caps_enclose_original ctx hH ha hHigh h hImg hAdj hRows hSub hGrade (packedSteps 8 p) 9
  rw [hReal,hWord] at hc
  change decide (row (capsAfter (fun a c => positiveFastRootWindow a c 3584)
    (nineDirectRows (nineCoreRows k) 0) (packedSteps 8 p) (positiveElevenCaps (nineDirectRows (nineCoreRows k) 0) 3584)) 9 < 8) = false
  rw [nine_direct_correct _ (nine_core_rows_bounded k) (by decide : 0 < 512)]
  exact decide_eq_false (Nat.not_lt.mpr hc)

#print axioms four_bare_isolates_require_first_mark_survivor
end Erdos151.Order67.RankTwelveSupport
