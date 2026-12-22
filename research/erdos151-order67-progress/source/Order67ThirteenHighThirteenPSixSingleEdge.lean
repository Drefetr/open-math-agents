import Order67SevenPDisjointCapacityAudit
import Order67SixPTwoEdgesAudit
import Order67ThirteenHighThirteenPSevenSupport
import Order67SixPIsolateTerminalLowCap

/-! Uniform capacity contradiction used in the six-P internal-edge case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Classical
open ElevenHighThirteen (spokes)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- Three selected P-hubs with exterior pairs disjoint from the root's pair
cannot fit in an isolate terminal. -/
theorem six_P_common_selected_capacity_false
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u v : Fin 67} {Iu Iv A : Finset (Fin 67)}
    (huP : u ∈ eightTenHighs G H)
    (hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    (T : EightTenThirteenTerminal G H u Iu)
    (hvP : v ∈ eightTenHighs G H)
    (hIsoV : ∀ w ∈ eightTenHighs G H, ¬ Bare G v w)
    (Tv : EightTenThirteenTerminal G H v Iv)
    (hvIu : v ∈ Iu)
    (hA : A ⊆ (Iu ∩ Iv) ∩ eightTenHighs G H)
    (hUne : ∀ x ∈ A, x ≠ v)
    (hA3 : 3 ≤ A.card) : False := by
  classical
  have hProfile := isolated_terminal_pair_profile
    hG hNo14 hH hLow hSpokes hAlpha hQ hvP hIsoV Tv
  have hSpokeDeficit : spokeDeficit G H Iv = 2 := hProfile.2
  have hSix : 6 ≤ (exclusiveLows G H v).card := by
    have hCount := Tv.exclusiveCount
    omega
  have hCap : ∀ y ∉ H, y ∉ Iu → bareContacts G Iu y ≤ 2 := by
    intro y hyH hyI
    exact six_P_isolate_terminal_low_cap hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hIsoU T hyI hyH
  have hPairs : ∀ x ∈ A,
      Disjoint (H.filter (Bare G v)) (H.filter (Bare G x)) := by
    intro x hx
    apply Finset.disjoint_left.mpr
    intro z hzV hzX
    have hzVI : z ∈ Iv := (mem_inter.mp (Tv.oldHighs hzV)).1
    have hxI : x ∈ Iv := (mem_inter.mp (mem_inter.mp (hA hx)).1).2
    have hzx : Bare G x z := (mem_filter.mp hzX).2
    exact Tv.independent hxI hzVI hzx.1.ne hzx.1
  have hAcard := disjoint_high_pairs_capacity hG hNo14 hH hLow hSpokes
    hAlpha.le T.independent hvIu hvP (by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp (hA hx)).1).1,
        (mem_inter.mp (hA hx)).2⟩) hUne hPairs hSix hCap
  omega

#print axioms six_P_common_selected_capacity_false


/-- Three isolated P-hubs around one internal edge force three P-hubs to be
selected in both of two isolate terminals. -/
theorem six_P_edge_and_three_isolates_impossible
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP6 : (eightTenHighs G H).card = 6)
    {a b : Fin 67} (ha : a ∈ eightTenHighs G H)
    (hb : b ∈ eightTenHighs G H) (hab : Bare G a b)
    {R : Finset (Fin 67)} (hR : R ⊆ eightTenHighs G H)
    (hRcard : 3 ≤ R.card)
    (hRend : ∀ u ∈ R, u ≠ a ∧ u ≠ b)
    (hRiso : ∀ u ∈ R, ∀ w ∈ eightTenHighs G H, ¬ Bare G u w) : False := by
  classical
  let hasTerminal : ∀ u : R, ∃ I, EightTenThirteenTerminal G H u.1 I := by
    intro u
    exact eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le (hR u.2)
  let J : R → Finset (Fin 67) := fun u => Classical.choose (hasTerminal u)
  have hT (u : R) : EightTenThirteenTerminal G H u.1 (J u) :=
    Classical.choose_spec (hasTerminal u)
  let ep : R → Fin 67 := fun u => if a ∈ J u then b else a
  have hOmitInP (u : R) : ep u ∈ eightTenHighs G H := by
    dsimp [ep]
    split_ifs <;> assumption
  have hOmitNotJ (u : R) : ep u ∉ J u := by
    dsimp [ep]
    split_ifs with haJ
    · intro hbJ
      exact (hT u).independent haJ hbJ hab.1.ne hab.1
    · exact haJ
  have huNotJ (u : R) : u.1 ∉ J u := eightTen_hub_not_mem (hT u)
  have huNeOmit (u : R) : u.1 ≠ ep u := by
    dsimp [ep]
    split_ifs
    · exact (hRend u.1 u.2).2
    · exact (hRend u.1 u.2).1
  have hOmitted (u : R) :
      eightTenHighs G H \ J u = {u.1, ep u} := by
    have hExterior := isolated_terminal_exterior hG hNo14 hH hLow hSpokes
      hAlpha hQ (hR u.2) (hRiso u.1 u.2) (hT u)
    have hSelected : (J u ∩ eightTenHighs G H).card = 4 := hExterior.2.2
    have hMissCard : (eightTenHighs G H \ J u).card = 2 := by
      have hCard := card_sdiff_add_card_inter (eightTenHighs G H) (J u)
      rw [inter_comm, hP6, hSelected] at hCard
      omega
    have hPairSub : ({u.1, ep u} : Finset (Fin 67)) ⊆
        eightTenHighs G H \ J u := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_sdiff.mpr ⟨hR u.2, huNotJ u⟩
      · exact mem_sdiff.mpr ⟨hOmitInP u, hOmitNotJ u⟩
    have hPairCard : ({u.1, ep u} : Finset (Fin 67)).card = 2 :=
      card_pair (huNeOmit u)
    exact (eq_of_subset_of_card_le hPairSub (by rw [hMissCard, hPairCard])).symm
  have hOmitRange (u : R) : ep u ∈ ({a, b} : Finset (Fin 67)) := by
    dsimp [ep]
    split_ifs <;> simp
  let O := R.attach.image ep
  have hOSub : O ⊆ ({a, b} : Finset (Fin 67)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact hOmitRange u
  have hOCard : O.card ≤ 2 := by
    have := card_le_card hOSub
    have hPairCard : ({a, b} : Finset (Fin 67)).card = 2 := card_pair hab.1.ne
    simpa [hPairCard] using this
  have hNotInj : ¬ Function.Injective ep := by
    intro hinj
    have hImage : O.card = R.card := by
      calc
        O.card = (R.attach.image ep).card := rfl
        _ = R.attach.card := card_image_of_injective R.attach hinj
        _ = R.card := card_attach
    rw [hImage] at hOCard
    omega
  obtain ⟨x, y, hxyOmit, hxy⟩ : ∃ x y : R, ep x = ep y ∧ x ≠ y := by
    by_contra hNo
    apply hNotInj
    intro x y hEq
    by_contra hne
    exact hNo ⟨x, y, hEq, hne⟩
  let e := ep x
  have heqOmit : ep y = e := hxyOmit.symm
  have hAcard : (eightTenHighs G H \ ({x.1, y.1, e} : Finset (Fin 67))).card = 3 := by
    have hvalxy : x.1 ≠ y.1 := by
      intro he
      exact hxy (Subtype.ext he)
    have hDistinct : x.1 ≠ y.1 ∧ x.1 ≠ e ∧ y.1 ≠ e := by
      refine ⟨hvalxy, ?_, ?_⟩
      · exact huNeOmit x
      · rw [← heqOmit]
        exact huNeOmit y
    have hTripleCard : ({x.1, y.1, e} : Finset (Fin 67)).card = 3 := by
      simp [hDistinct.1, hDistinct.2.1, hDistinct.2.2]
    have hTripleSub : ({x.1, y.1, e} : Finset (Fin 67)) ⊆ eightTenHighs G H := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hR x.2
      · exact hR y.2
      · exact hOmitInP x
    rw [card_sdiff_of_subset hTripleSub, hP6, hTripleCard]
  let A := eightTenHighs G H \ ({x.1, y.1, e} : Finset (Fin 67))
  have hACommon : A ⊆ (J x ∩ J y) ∩ eightTenHighs G H := by
    intro z hz
    have hzP : z ∈ eightTenHighs G H := (mem_sdiff.mp hz).1
    have hzMiss : z ∉ ({x.1, y.1, e} : Finset (Fin 67)) :=
      (mem_sdiff.mp hz).2
    have hzJx : z ∈ J x := by
      by_contra hzNot
      have hzOut : z ∈ eightTenHighs G H \ J x := mem_sdiff.mpr ⟨hzP, hzNot⟩
      rw [hOmitted x] at hzOut
      have hzOmit := hzOut
      simp only [mem_insert, mem_singleton] at hzOmit
      rcases hzOmit with rfl | rfl
      · exact hzMiss (by simp)
      · exact hzMiss (by simp [e])
    have hzJy : z ∈ J y := by
      by_contra hzNot
      have hzOut : z ∈ eightTenHighs G H \ J y := mem_sdiff.mpr ⟨hzP, hzNot⟩
      rw [hOmitted y] at hzOut
      have hzOmit := hzOut
      simp only [mem_insert, mem_singleton] at hzOmit
      rcases hzOmit with rfl | rfl
      · exact hzMiss (by simp)
      · exact hzMiss (by simp [e, heqOmit])
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hzJx, hzJy⟩, hzP⟩
  have hyJx : y.1 ∈ J x := by
    have hyP := hR y.2
    by_contra hyNot
    have hyOut : y.1 ∈ eightTenHighs G H \ J x := mem_sdiff.mpr ⟨hyP, hyNot⟩
    rw [hOmitted x] at hyOut
    have hyOmit := hyOut
    simp only [mem_insert, mem_singleton] at hyOmit
    rcases hyOmit with hyx | hye
    · exact hxy (Subtype.ext hyx.symm)
    · have hyeRange : y.1 ∈ ({a, b} : Finset (Fin 67)) := by
        simpa [hye] using hOmitRange x
      simp only [mem_insert, mem_singleton] at hyeRange
      rcases hyeRange with hya | hyb
      · exact (hRend y.1 y.2).1 hya
      · exact (hRend y.1 y.2).2 hyb
  have hAne : ∀ z ∈ A, z ≠ y.1 := by
    intro z hz hEq
    subst z
    exact (mem_sdiff.mp hz).2 (by simp [e])
  have hA3 : 3 ≤ A.card := by
    dsimp [A]
    rw [hAcard]
  exact six_P_common_selected_capacity_false hG hNo14 hH hLow hSpokes hAlpha hQ
    (hR x.2) (hRiso x.1 x.2) (hT x)
    (hR y.2) (hRiso y.1 y.2) (hT y) hyJx hACommon hAne hA3

#print axioms six_P_edge_and_three_isolates_impossible

end Erdos151.Order67.ThirteenHighThirteen
