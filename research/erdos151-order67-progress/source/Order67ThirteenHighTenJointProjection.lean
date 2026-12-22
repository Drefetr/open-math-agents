import Order67HighCutProjection
import Order67ThirteenHighTenJointProbe

/-! Project the selected highs of a genuine probe to arbitrary atlas labels. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
variable {F : SimpleGraph (Fin 13)} {e : Fin 13 ↪ Fin 67}
variable [DecidableRel F.Adj]

noncomputable def selectedLabels (e : Fin 13 ↪ Fin 67) (J : Finset (Fin 67)) : Finset (Fin 13) :=
  univ.filter (fun i => e i ∈ J)

theorem selectedLabels_map (hImage : univ.map e = H) : (selectedLabels e J).map e = J ∩ H := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    have hiJ := (mem_filter.mp hi).2
    rw [mem_inter,← hImage]
    exact ⟨hiJ,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  · intro hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
    rw [← hImage] at hyH
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hyH
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hyJ⟩,rfl⟩

theorem labeled_selected_shape (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (hJ : G.IsIndepSet J) :
    AtlasIndependentMask F (selectedLabels e J) ∧ (selectedLabels e J).card = (J ∩ H).card := by
  refine ⟨?_,?_⟩
  · intro i hi j hj hij
    have hBare := (hAdj i j).mp hij
    exact hJ (mem_filter.mp hi).2 (mem_filter.mp hj).2 hBare.1.ne hBare.1
  · rw [← selectedLabels_map (J := J) hImage,card_map]

theorem labeled_contacts (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (S : Finset (Fin 13)) (i : Fin 13) :
    (S.filter (F.Adj i)).card = bareContacts G (S.map e) (e i) := by
  unfold bareContacts
  rw [filter_map,card_map]
  apply congrArg card
  ext j
  simp only [mem_filter,Function.comp_apply]
  exact and_congr_right (fun _ => hAdj i j)

theorem labeled_bare_high_excess (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) :
    let S := selectedLabels e J
    (∑ i ∈ univ \ S, ((S.filter (F.Adj i)).card - 2)) = bareHighExcess G H J := by
  intro S
  have hO : (univ \ S).map e = H \ J := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      obtain ⟨hiU,hiS⟩ := mem_sdiff.mp hi
      rw [mem_sdiff,← hImage]
      exact ⟨mem_map.mpr ⟨i,hiU,rfl⟩,fun h => hiS (mem_filter.mpr ⟨hiU,h⟩)⟩
    · intro hy
      obtain ⟨hyH,hyJ⟩ := mem_sdiff.mp hy
      rw [← hImage] at hyH
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hyH
      exact mem_map.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h => hyJ (mem_filter.mp h).2⟩,rfl⟩
  unfold bareHighExcess
  rw [← hO,sum_map]
  apply sum_congr rfl
  intro i _
  rw [labeled_contacts hAdj S i]
  change (bareContacts G ((selectedLabels e J).map e) (e i) - 2) = _
  rw [selectedLabels_map hImage]

theorem labeled_eligible_extras (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    let W := (selectedLabels e J).filter (fun j => ¬ F.Adj i j ∧ ∀ k, F.Adj i k → ¬ F.Adj j k)
    W.map e = eligibleHighExtras G H J (e i) := by
  intro W
  have hMem (k : Fin 13) : e k ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨k,mem_univ _,rfl⟩
  ext y
  constructor
  · intro hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    obtain ⟨hjS,hjNo,hjTwo⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hjS).2,hMem j⟩,
      fun h => hjNo ((hAdj i j).mpr h),?_⟩
    intro z hz hiz hjz
    rw [← hImage] at hz
    obtain ⟨k,_,rfl⟩ := mem_map.mp hz
    exact hjTwo k ((hAdj i k).mpr hiz) ((hAdj j k).mpr hjz)
  · intro hy
    obtain ⟨hyJH,hyNo,hyTwo⟩ := mem_filter.mp hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyJH
    rw [← hImage] at hyH
    obtain ⟨j,_,rfl⟩ := mem_map.mp hyH
    refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hyJ⟩,
      fun h => hyNo ((hAdj i j).mp h),?_⟩,rfl⟩
    intro k hik hjk
    exact hyTwo (e k) (hMem k) ((hAdj i k).mp hik) ((hAdj j k).mp hjk)

#print axioms selectedLabels_map
#print axioms labeled_selected_shape
#print axioms labeled_contacts
#print axioms labeled_bare_high_excess
#print axioms labeled_eligible_extras
end Erdos151.Order67.RankTenJoint
