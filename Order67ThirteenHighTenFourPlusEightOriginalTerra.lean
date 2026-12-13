import Order67ThirteenHighTenFourPlusEightDegreeTerra
import Order67ThirteenHighTenFiveProfile

/-! Original four common grade-ten highs force all eight exterior highs thin. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem four_plus_eight_original_exterior_degree_le_four {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ (P : Finset (Fin 67)) (u : Fin 67), P⊆H → P.card=4 → G.IsIndepSet P →
      u∈H \ P → (∀ p∈P,bareDegree G p=10 ∧ bareContacts G H p=5) →
      (∀ p∈P,Bare G u p) →
      (∀ v∈H \ insert u P,2≤bareContacts G P v) →
      ∀ v∈H \ insert u P,bareContacts G H v≤4 := by
  intro H P u hP hPc hInd hu hRows huP hMin
  let U := H \ insert u P
  have hH : H.card=13 := hc
  have huH : u∈H := (mem_sdiff.mp hu).1
  have huPnot : u∉P := (mem_sdiff.mp hu).2
  have hU : U⊆H := sdiff_subset
  have huU : u∉U := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hIns : insert u P⊆H := insert_subset huH hP
  have hUc : U.card=8 := by
    dsimp [U]
    rw [card_sdiff_of_subset hIns,card_insert_of_notMem huPnot,hPc,hH]
  have hCover : H⊆P∪insert u U := by
    intro v hv
    by_cases hp : v∈P
    · exact mem_union_left _ hp
    · by_cases h : v=u
      · exact mem_union_right _ (h ▸ mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hv,fun hm => by
          rcases mem_insert.mp hm with hh|hh <;> contradiction⟩))
  have row (p : Fin 67) (hp : p∈P) : bareContacts G U p=4 := by
    have hpU : u∈H.filter (Bare G p) := mem_filter.mpr ⟨huH,RankTwelveCrossing.flipBare (huP p hp)⟩
    have eq : H.filter (Bare G p)=insert u (U.filter (Bare G p)) := by
      ext z
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hzH,hzB⟩
        by_cases hzu : z=u
        · exact Or.inl hzu
        · right
          refine ⟨mem_sdiff.mpr ⟨hzH,?_⟩,hzB⟩
          intro hi
          rcases mem_insert.mp hi with h|hzP
          · exact hzu h
          · exact hInd hp hzP hzB.1.ne hzB.1
      · rintro (rfl|⟨hzU,hzB⟩)
        · exact mem_filter.mp hpU
        · exact ⟨hU hzU,hzB⟩
    have hnU : u∉U.filter (Bare G p) := fun h => huU (mem_filter.mp h).1
    have hCard := congrArg Finset.card eq
    rw [card_insert_of_notMem hnU] at hCard
    have hd := (hRows p hp).2
    change (H.filter (Bare G p)).card=5 at hd
    change (U.filter (Bare G p)).card=4
    omega
  have hSum := sum_congr rfl row
  rw [sum_const,smul_eq_mul,hPc] at hSum
  rw [sum_bareContacts_comm] at hSum
  have hLe : ∀ z∈U,2≤bareContacts G P z := hMin
  have hEqSum : (∑ z∈U,(2 : Nat))=∑ z∈U,bareContacts G P z := by
    rw [sum_const,smul_eq_mul,hUc]
    omega
  have hTwo (z : Fin 67) (hz : z∈U) : bareContacts G P z=2 := by
    have eq := (sum_eq_sum_iff_of_le hLe).mp hEqSum z hz
    omega
  have hPair (a : Fin 67) (haP : a∈P) (b : Fin 67) (hbP : b∈P) (hab : a≠b) :
      ((H.filter (Bare G a))∩(H.filter (Bare G b))).card≤3 := by
    have no : ¬Bare G a b := fun h => hInd haP hbP hab h.1
    have aG := hRows a haP
    have overlap := TenSlack.five_overlap hG hc hn ha a aG.1 aG.2 b (Ne.symm hab) no
    have cap := (TenSlack.rank_ten_original_five_profile hG hc hn ha a aG.1 aG.2).2.1
    change ((H.filter (Bare G b))∩(H.filter (Bare G a))).card+44≤∑ v∈H.filter (Bare G a),bareDegree G v at overlap
    change (∑ v∈H.filter (Bare G a),bareDegree G v)≤47 at cap
    have symm : ((H.filter (Bare G a))∩(H.filter (Bare G b))).card=
        ((H.filter (Bare G b))∩(H.filter (Bare G a))).card := by rw [inter_comm]
    rw [symm]
    omega
  intro v hv
  exact four_plus_eight_exterior_degree_le_four hP hU huH huU hCover hPc huP hTwo hPair hv

#print axioms four_plus_eight_original_exterior_degree_le_four
end Erdos151.Order67.RankTenJoint
