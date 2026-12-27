import LiveModel

/-! Recover the labels from one actual series and its terminal colouring.
    The score bound must be taken at the chosen peak, before erasing z. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)}
  {z : Fin M.n} {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p m : ℤ}

def label {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z y : Fin n) : Label :=
  ⟨into (bare G) (univ \ T.erase z) y,
    if y ∈ liveSet G T then 1 else 0,
    if y ∈ liveSet G T then incidence (markedGraph G) z y else 0,
    if y ∈ liveSet G T then extraAt G T y else 0⟩

def degrees {n : ℕ} (v : Bool → Fin n → ℕ) (y : Fin n) : ℤ :=
  (v false y : ℤ) + v true y

theorem remaining (s : Series M.C M.q M.beta G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (y) (hy : y ∈ T.erase z ∩ activeSet G) :
    marked (cutRow G y) (degrees (fun i => graphDegree (side (untrimmed good) i)) y)
      (label G T z y).loss = into (markedGraph G) (T.erase z ∩ activeSet G) y ∧
    ((cutRow G y).b:ℤ) - (label G T z y).loss = into (bare G) (T.erase z) y := by
  have pair := sides_active_load (singleton_subset_iff.mpr (mem_inter.mp hy).1) (untrimmed good)
  simp only [loadOn,sum_singleton,weighted] at pair
  have split : into (markedGraph G) (T.erase z ∩ activeSet G) y +
      into (markedGraph G) (activeSet G)ᶜ y = into (markedGraph G) (T.erase z) y := by
    rw [show T.erase z ∩ activeSet G = T.erase z \ (activeSet G)ᶜ by ext; simp]
    exact sum_sdiff s.inactiveRemain
  have total : into (bare G) (univ \ T.erase z) y + into (bare G) (T.erase z) y =
      into (bare G) univ y := sum_sdiff (subset_univ _)
  have hr : ((cutRow G y).r : ℤ) = into (markedGraph G) (activeSet G)ᶜ y := by
    rw [row_r,into_card]; rfl
  have hb : ((cutRow G y).b : ℤ) = into (bare G) univ y := by rw [into_card]; rfl
  simp only [marked,degrees,label,hr,hb]
  omega

theorem valid_record (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (y) (hy : y ∈ T.erase z ∩ activeSet G) :
    Valid (m+2*M.width) (cutRow G y)
      (degrees (fun i => graphDegree (side (untrimmed good) i)) y) (label G T z y) := by
  obtain ⟨markedEq,bareEq⟩ := remaining (M:=M) s good y hy
  have hh : ((cutRow G y).h : ℤ) = into (bare G) (activeSet G)ᶜ y := by
    rw [row_h,into_card]; rfl
  have hq : ((cutRow G y).q : ℤ) = into (markedGraph G) (activeSet G) y := by
    rw [into_card]; rfl
  rw [Valid,markedEq,bareEq,hh,hq]
  refine ⟨into_nonneg _ _ _,into_mono _ s.inactiveRemain _,into_nonneg _ _ _,?_⟩
  by_cases mem : y ∈ liveSet G T
  · have hz := s.last.2.1
    have zmem := live_in_active (G:=G) (P:=T) (mem_filter.mpr ⟨hz.mem,hz⟩)
    have drop : into (markedGraph G) (T.erase z ∩ activeSet G) y +
        incidence (markedGraph G) z y = into (markedGraph G) (T ∩ activeSet G) y := by
      rw [show T.erase z ∩ activeSet G = (T ∩ activeSet G).erase z by ext; simp,
        show incidence (markedGraph G) z y = incidence (markedGraph G) y z by
          simp only [incidence,(markedGraph G).adj_comm (u := z) (v := y)]]
      exact sum_erase_add _ _ zmem
    have bit : incidence (markedGraph G) z y = 0 ∨ incidence (markedGraph G) z y = 1 := by
      unfold incidence
      split <;> simp
    have top := into_mono (markedGraph G) (inter_subset_right (s₁ := T) (s₂ := activeSet G)) y
    have bot := into_mono (markedGraph G) (live_in_active (G:=G) (P:=T)) y
    have score := low y mem
    have nn := live_weight_nonneg h4 mem
    have before := into_mono (bare G) (erase_subset z T) y
    simp only [label,if_pos mem,Model.width]
    unfold adaptiveScore gapAt shortfall deficit extraAt at score
    unfold extraAt
    exact ⟨by omega,Or.inr ⟨trivial,by omega,by omega,nn,by omega,by omega⟩⟩
  · simp only [label,if_neg mem,add_zero]
    exact ⟨into_mono _ inter_subset_right _,Or.inl ⟨trivial,trivial,trivial⟩⟩

theorem budget_record (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let S := T.erase z ∩ activeSet G
    let u := label G T z
    Budget M 1 (t.e z) t.seven.crossing t.seven.slack2 (∑ y ∈ S, (u y).loss)
      (∑ y ∈ S, gap (cutRow G y) (degrees v y) (u y).loss)
      (∑ y ∈ S, (u y).onSet) (∑ y ∈ S, (u y).link) (∑ y ∈ S, (u y).extra) := by
  intro v t S u
  obtain ⟨_,hz,num,en,eq⟩ := s.last
  have mem : z ∈ liveSet G T := mem_filter.mpr ⟨hz.mem,hz⟩
  have smaller : S.filter (fun y => y ∈ liveSet G T) = (liveSet G T).erase z := by
    ext y
    simp only [S,mem_filter,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h =>
      ⟨⟨⟨h.1,(mem_filter.mp h.2).1⟩,(mem_inter.mp (live_in_active h.2)).2⟩,h.2⟩⟩
  have last : t.e z = extraAt G T z := by simp only [t,Trial.record,eq]
  have charge : ∑ y ∈ S, gap (cutRow G y) (degrees v y) (u y).loss =
      ∑ y ∈ S, sevenGap G (T.erase z) y := by
    refine sum_congr rfl fun y hy => ?_
    exact congrArg (fun a : ℤ => max 0 (7 - a)) (remaining (M:=M) s good y hy).1
  rw [Budget,charge,last]
  refine ⟨(Trial.crossing_record s v).symm,?_,?_,?_,?_⟩
  · rw [show t.seven.slack2 = _ from Trial.slack_record s good]
    exact mul_le_mul_of_nonneg_left (s.sevenBound h4) (by decide)
  · simp only [u,label,← sum_filter,smaller,sum_const,nsmul_eq_mul,mul_one,one_mul]
    have := card_erase_add_one mem
    omega
  · have zero : incidence (markedGraph G) z z = 0 := by simp [incidence]
    have add := sum_erase_add (liveSet G T) (incidence (markedGraph G) z) mem
    simp only [u,label,← sum_filter,smaller,mul_one,extraAt,into]
    omega
  · rw [energy_sum,← sum_erase_add _ _ mem] at en
    simp only [u,label,← sum_filter,smaller,one_mul,extraAt]
    exact en

#print axioms remaining
#print axioms valid_record
#print axioms budget_record
end
end Erdos151.PriceCheck.Paired.Live
