import Order67TwoExactFourSupports
import Order67TwoExactFiveSupports

/-! Exact nonmark support cuts for two paired eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private def pairedBareGraph {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  ⟨Bare G, ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩⟩,
   ⟨fun _ h => h.1.ne rfl⟩⟩

/-- The two exact supports from a paired-leaf profile are incompatible.
The local obstruction when every nonmark has at most six spokes is
supplied as a separate premise. -/
theorem paired_exact_supports_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} (H W S T : Finset (Fin n))
    (hW : W.card = 12) (hSW : S ⊆ W) (hTW : T ⊆ W)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T)
    (hDegree : ∀ z ∈ W, bareDegree G z =
      bareContacts G (univ \ H) z + bareContacts G W z)
    (hGrade : ∀ z ∈ W, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 7)
    (hTen : ∃ z ∈ W, bareDegree G z = 10)
    (hNoSixSpokeCore : (∀ z ∈ W, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ W, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False)
    (hCrossS : ∀ z ∈ W \ S, bareContacts G S z = 2)
    (hCrossT : ∀ z ∈ W \ T, bareContacts G T z = 2)
    (hBothFourOverlap : S.card = 4 → T.card = 4 → (S ∩ T).card ≤ 2)
    (hBothSixOverlap : S.card = 6 → T.card = 6 → (S ∩ T).card ≤ 3)
    (hSProfile : (S.card = 4 ∧ ∀ z ∈ S, bareDegree G z = 10 ∧
        bareContacts G (univ \ H) z = 6) ∨
      (S.card = 6 ∧ ∀ z ∈ S, bareDegree G z = 9 ∧
        bareContacts G (univ \ H) z = 7))
    (hTProfile : (T.card = 4 ∧ ∀ z ∈ T, bareDegree G z = 10 ∧
        bareContacts G (univ \ H) z = 6) ∨
      (T.card = 6 ∧ ∀ z ∈ T, bareDegree G z = 9 ∧
        bareContacts G (univ \ H) z = 7)) : False := by
  classical
  let B := pairedBareGraph G
  have hSIndBare : B.IsIndepSet S := fun _ hx _ hy hxy hEdge => hSInd hx hy hxy hEdge.1
  have hTIndBare : B.IsIndepSet T := fun _ hx _ hy hxy hEdge => hTInd hx hy hxy hEdge.1
  have hTriangle (x y z : Fin n) (hxy : B.Adj x y) (hyz : B.Adj y z) :
      ¬ B.Adj x z := fun hxz => hxy.2 ⟨z, hxz.1.symm, hyz.1.symm⟩
  have hMixed {U V : Finset (Fin n)}
      (hU : U.card = 4) (hV : V.card = 6) (hUW : U ⊆ W) (hVW : V ⊆ W)
      (hUGrade : ∀ z ∈ U, bareDegree G z = 10)
      (hVGrade : ∀ z ∈ V, bareDegree G z = 9)
      (hUCross : ∀ z ∈ W \ U, bareContacts G U z = 2)
      (hVCross : ∀ z ∈ W \ V, bareContacts G V z = 2) : False := by
    have hDis : Disjoint U V := Finset.disjoint_left.mpr (by
      intro z hzU hzV
      have h1 := hUGrade z hzU
      have h2 := hVGrade z hzV
      omega)
    apply exact_four_six_bare_crossings_forbidden U V hU hV
    · intro z hz
      exact hVCross z (mem_sdiff.mpr ⟨hUW hz, Finset.disjoint_left.mp hDis hz⟩)
    · intro z hz
      exact hUCross z (mem_sdiff.mpr ⟨hVW hz, Finset.disjoint_left.mp hDis.symm hz⟩)
  rcases hSProfile with ⟨hSCard, hSTypes⟩ | ⟨hSCard, hSTypes⟩ <;>
    rcases hTProfile with ⟨hTCard, hTTypes⟩ | ⟨hTCard, hTTypes⟩
  · have hD : ∀ z ∈ S ∪ T, (W.filter (B.Adj z)).card = 4 := by
      intro z hz
      have hWz := (union_subset hSW hTW) hz
      have hh := hDegree z hWz
      change bareContacts G W z = 4
      obtain hzS | hzT := mem_union.mp hz
      · obtain ⟨hb, hc⟩ := hSTypes z hzS
        omega
      · obtain ⟨hb, hc⟩ := hTTypes z hzT
        omega
    obtain ⟨_, hExterior⟩ :=
      two_exact_four_supports_disjoint_and_exterior_degree (G := B) W S T
        hW hSCard hTCard hSW hTW (hBothFourOverlap hSCard hTCard) hSIndBare
        hTriangle hD hCrossS hCrossT
    have hAllSix : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 6 := by
      intro z hzW
      by_cases hz : z ∈ S ∪ T
      · obtain hzS | hzT := mem_union.mp hz
        · exact (hSTypes z hzS).2.le
        · exact (hTTypes z hzT).2.le
      · have hNeighbors := hExterior z (mem_sdiff.mpr ⟨hzW, hz⟩)
        change 4 ≤ bareContacts G W z at hNeighbors
        have hTotal := hDegree z hzW
        have hMax := hGrade z hzW
        omega
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < S.card by omega)
    exact hNoSixSpokeCore hAllSix z (hSW hz) (hSTypes z hz).1 (hSTypes z hz).2
  · exact hMixed hSCard hTCard hSW hTW
      (fun z hz => (hSTypes z hz).1) (fun z hz => (hTTypes z hz).1) hCrossS hCrossT
  · exact hMixed hTCard hSCard hTW hSW
      (fun z hz => (hTTypes z hz).1) (fun z hz => (hSTypes z hz).1) hCrossT hCrossS
  · have hD : ∀ z ∈ S ∪ T, (W.filter (B.Adj z)).card = 2 := by
      intro z hz
      have hWz := (union_subset hSW hTW) hz
      have hh := hDegree z hWz
      change bareContacts G W z = 2
      obtain hzS | hzT := mem_union.mp hz
      · obtain ⟨hb, hc⟩ := hSTypes z hzS
        omega
      · obtain ⟨hb, hc⟩ := hTTypes z hzT
        omega
    have hSatS : ∀ z ∈ S \ T, W.filter (B.Adj z) = (T \ S).filter (B.Adj z) := by
      intro z hz
      obtain ⟨hzS, hzT⟩ := mem_sdiff.mp hz
      exact support_degree_two_saturated W S T z hSIndBare hTW hzS
        (hD z (mem_union_left _ hzS)).le
        (hCrossT z (mem_sdiff.mpr ⟨hSW hzS, hzT⟩)).ge
    have hSatT : ∀ z ∈ T \ S, W.filter (B.Adj z) = (S \ T).filter (B.Adj z) := by
      intro z hz
      obtain ⟨hzT, hzS⟩ := mem_sdiff.mp hz
      exact support_degree_two_saturated W T S z hTIndBare hSW hzT
        (hD z (mem_union_right _ hzT)).le
        (hCrossS z (mem_sdiff.mpr ⟨hTW hzT, hzS⟩)).ge
    have hAllTwo := two_exact_supports_degree_two_of_inter_card_le_three (G := B) W S T
      hSW (hBothSixOverlap hSCard hTCard) hTriangle hD hCrossS hSatS hSatT
    obtain ⟨z, hz, hb⟩ := hTen
    have hNeighbors := hAllTwo z hz
    change bareContacts G W z = 2 at hNeighbors
    have hTotal := hDegree z hz
    have hLow := hSpokes z hz
    omega

end Erdos151.Order67
