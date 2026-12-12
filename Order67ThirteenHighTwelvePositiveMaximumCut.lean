import Order67ThirteenHighTwelvePositiveMaximumWidth
import Order67ThirteenHighTwelveSmallCutOriginal

/-! A labelled reconstruction of the actual high graph at every positive-mark maximum, using a core of order at most seven. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def positiveCoreList (r : Nat) : List (SimpleGraph (Fin r)) :=
  match r with
  | 6 => atlasEightReps6
  | 7 => atlasEightReps7
  | n => smallCoreList n

theorem positive_core_coverage {r : Nat} (hl : 1 ≤ r) (ht : r ≤ 7)
    (B : SimpleGraph (Fin r)) (hB : AtlasTriangleFree B) :
    ∃ Q ∈ positiveCoreList r, Nonempty (B ≃g Q) := by
  interval_cases r
  · exact atlasEightCover1 B hB
  · exact atlasEightCover2 B hB
  · exact atlasEightCover3 B hB
  · exact atlasEightCover4 B hB
  · exact atlasEightCover5 B hB
  · exact atlasEightCover6 B hB
  · exact atlasEightCover7 B hB

theorem positive_cut_of_given_maximum {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    let M := H.filter (fun v => spokes G H v = 8)
    1 ≤ M.card →
    ∃ (r w : Nat) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → Nat)
      (e : Fin 13 ↪ Fin 67), r = (H \ I).card ∧ w = (I ∩ H).card ∧
      1 ≤ r ∧ r ≤ 7 ∧ B ∈ positiveCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧
      univ.map e = H ∧ (∀ i j, (indexedCut hw B m).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i : Fin r, e (cutIndex hw (.inl i)) ∈ H \ I) ∧
      (∀ j, e (insideLabel hw j) ∈ I ∩ H) := by
  intro H M hPos
  have hH : H.card = 13 := hc
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hNo hLow v⟩
  have h := AfterIsolation.original_graph_after_isolation hG hc hNo ha hPos
  have hWidth := (AfterIsolation.positive_maximum_width_and_marks ctx hH ha h hI hn).2.2.1
  let r := (H \ I).card
  let w := (I ∩ H).card
  have hw : r+w=13 := by
    have hp := card_sdiff_add_card_inter H I
    rwa [inter_comm,hH] at hp
  have hUpper : w ≤ 12 := (card_le_card inter_subset_left).trans_eq hn
  change 6 ≤ w at hWidth
  have hLowR : 1 ≤ r := by omega
  have hHighR : r ≤ 7 := by omega
  have cover (Q : SimpleGraph (Fin r)) (hq : AtlasTriangleFree Q) :
      ∃ i : {B // B ∈ positiveCoreList r}, Nonempty (Q ≃g i.val) := by
    obtain ⟨U,hu,hi⟩ := positive_core_coverage hLowR hHighR Q hq
    exact ⟨⟨U,hu⟩,hi⟩
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut (G := G) (H := H \ I) (rfl : (H \ I).card = r) _ cover
  obtain ⟨m,e,hm,hb,hImg,hAdj,hOut,hSel,_⟩ :=
    sorted_incidence_cut hw (rfl : (I ∩ H).card=w) hI ho hB
  refine ⟨r,w,hw,k.val,m,e,rfl,rfl,hLowR,hHighR,k.property,hm,hb,hImg,hAdj,?_,hSel⟩
  intro i
  rw [hOut,← ho]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

#print axioms positive_core_coverage
#print axioms positive_cut_of_given_maximum
end Erdos151.Order67.RankTwelveSupport
