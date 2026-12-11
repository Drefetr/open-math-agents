import Order67ThirteenHighTwelveNoEightSixAPathThreeIsolates

/-! A terminal rooted at an A isolate selects both endpoints of any A path. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_six_a_path_isolate_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hv : v ∈ sixAIsolates G H)
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧ (J ∩ H).card = 6 ∧
      (bareRow G v ∩ H) ⊆ J ∧ a ∈ J ∧ d ∈ J := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hvA := (mem_filter.mp hv).1
  have hvIso := (mem_filter.mp hv).2
  have hvType := (mem_filter.mp hvA).2
  have hva : v ≠ a := by intro he; subst v; exact (hvIso b hb) hab
  have hvb : v ≠ b := by intro he; subst v; exact (hvIso a ha) hab.symm
  have hvd : v ≠ d := by intro he; subst v; exact (hvIso b hb) hbd.symm
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes (mem_filter.mp hvA).1 hvType.1 hvType.2
  let O := A \ J
  let X := A ∩ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    (mem_filter.mp hvA).1 hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z
    simp [X, A, and_assoc, and_left_comm, and_comm]
  rw [hEq] at hFour
  have hParts := card_sdiff_add_card_inter A J
  change O.card + X.card = A.card at hParts
  change A.card = 6 at hA6
  have hO2 : O.card ≤ 2 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ O := mem_sdiff.mpr ⟨hvA, hvJ⟩
  have hNoThree : ∀ x y, x ∈ O → y ∈ O → v ≠ x → v ≠ y → x ≠ y → False := by
    intro x y hx hy hvx hvy hxy
    have hs : ({v,x,y} : Finset (Fin 67)) ⊆ O := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc := card_le_card hs
    have ht : ({v,x,y} : Finset (Fin 67)).card = 3 := by simp [hvx, hvy, hxy]
    omega
  have hbJ : b ∉ J := by
    intro hbJ
    have haJ : a ∉ J := fun haJ => (hJ haJ hbJ hab.ne) hab
    have hdJ : d ∉ J := fun hdJ => (hJ hbJ hdJ hbd.ne) hbd
    exact hNoThree a d (mem_sdiff.mpr ⟨ha, haJ⟩) (mem_sdiff.mpr ⟨hd, hdJ⟩) hva hvd had
  have haJ : a ∈ J := by
    by_contra haJ
    exact hNoThree b a (mem_sdiff.mpr ⟨hb, hbJ⟩) (mem_sdiff.mpr ⟨ha, haJ⟩) hvb hva hab.ne.symm
  have hdJ : d ∈ J := by
    by_contra hdJ
    exact hNoThree b d (mem_sdiff.mpr ⟨hb, hbJ⟩) (mem_sdiff.mpr ⟨hd, hdJ⟩) hvb hvd hbd.ne
  exact ⟨J, hJ, hJ11, hWidth, hKeep, haJ, hdJ⟩

#print axioms rank_twelve_no_eight_six_a_path_isolate_terminal
end Erdos151.Order67
