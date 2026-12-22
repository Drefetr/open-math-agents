import Order67ThirteenHighTwelveFourLeafSorted
import Order67ThirteenHighTwelveLabeledBareWindow
import Order67ThirteenHighTwelveMaximumWindow

/-! Finite obligations for a zero-mark original graph, using the grades of the labelled vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

def initialCap (d : ℕ) : ℕ :=
  min (7+d) (if d ≤ 2 then 8 else if d ≤ 4 then 9 else 10)

theorem initial_grade_cap {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ y ∈ H, spokes G H y ≤ 7)
    (hNoA : ∀ y ∈ H, bareDegree G y = 9 → spokes G H y ≠ 7)
    {x : Fin 67} (hx : x ∈ H) : bareDegree G x ≤ initialCap (bareContacts G H x) := by
  have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have h7 := hSp x hx
  have hTop := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hx
  have h10 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hx
  have h9 := hNoA x hx
  unfold initialCap
  apply le_min (by omega)
  split_ifs <;> omega

def leafLabel (a : Fin 4) : Fin 13 := finSumFinEquiv (.inr a : Fin 9 ⊕ Fin 4)

def Feasible (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] : Prop :=
  ∃ (grade : Fin 13 → ℕ), (∀ i, 6 ≤ grade i ∧ contacts F univ i ≤ grade i ∧
      grade i ≤ initialCap (contacts F univ i)) ∧
    (∃ i, grade i = 10) ∧ (∀ a, grade (leafLabel a) = 8) ∧
    ∀ cap : Fin 13 → ℕ, (∀ i, grade i ≤ cap i) →
      (∃ S, MaxWindowOn F cap S ∧ ∀ a, leafLabel a ∈ S) ∧
      (∀ i, 7 ≤ grade i → BareWindow F cap i (grade i))

theorem four_leaf_feasible_of_original {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (k : Fin 1897) (parent : Fin 4 → Fin 9), Monotone parent ∧
      Feasible (fourLeafFinGraph (atlasGraphAtNine k) parent) := by
  intro H hSp
  obtain ⟨I,hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.isIndepSet
  have hn : I.card = 12 := hMax.card_eq.trans hAlpha
  obtain ⟨k,p,e,hMono,hImage,hAdj,hLeaf⟩ := rank_twelve_no_mark_four_leaf_sorted hG hHigh hNo14 hAlpha hI hn hSp
  change univ.map e = H at hImage
  let F := fourLeafFinGraph (atlasGraphAtNine k) p
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,fun y hy => (hSp y hy).trans (by decide)⟩
  have hMem (i : Fin 13) : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨hTen,hNoA⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hHigh hNo14 hAlpha hSp
  obtain ⟨x,hx,hx10⟩ := hTen
  change x ∈ H at hx
  rw [← hImage] at hx
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  refine ⟨k,p,hMono,(fun i => bareDegree G (e i)),?_,⟨z,hx10⟩,fun a => (hLeaf a).2,?_⟩
  · intro i
    refine ⟨(mem_filter.mp (hMem i)).2,?_,?_⟩
    · rw [(projected_contacts (J := I) (F := F) hImage hAdj i).2]
      have h := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
      change bareContacts G H (e i) ≤ bareDegree G (e i)
      omega
    rw [(projected_contacts (J := I) (F := F) hImage hAdj i).2]
    exact initial_grade_cap ctx hH hAlpha hSp hNoA (hMem i)
  · intro cap hCap
    refine ⟨⟨selectedLabels e I,maximum_window_of_original ctx hH hAlpha hSp hI hn hImage hAdj hCap,
      fun a => mem_filter.mpr ⟨mem_univ _,(hLeaf a).1⟩⟩,?_⟩
    exact bare_window_of_original ctx hH hAlpha (fun y hy => Nat.le_trans (by decide : 5 ≤ 6) (mem_filter.mp hy).2)
      hSp (rank_twelve_no_eight_original_maximum_four_eight_seven hG hHigh hNo14 hAlpha hSp) hImage hAdj hCap

#print axioms initial_grade_cap
#print axioms four_leaf_feasible_of_original
end Erdos151.Order67.RankTwelveSupport
