import Order67ThirteenHighTwelveSevenSpokeComponentConversion
import Order67ThirteenHighTwelveEightTenFiniteBudget
import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveEightTenComponentDegree

/-! The numerical and graph-side component classification for six hubs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

def sixTenIsolates : SevenTenComponentProfile := List.replicate 6 (1,false)
def sixTenP2FourIsolates : SevenTenComponentProfile := (2,false) :: List.replicate 4 (1,false)
def sixTenP3ThreeIsolates : SevenTenComponentProfile := (3,false) :: List.replicate 3 (1,false)

def sixTenDeficitAt (profile : SevenTenComponentProfile) (p : ℕ) : ℕ :=
  max (2 - eightTenDegreeAt profile p) (6 - (5 - sevenTenMatchingCountAt profile p))

def sixTenDeficits (profile : SevenTenComponentProfile) : List ℕ :=
  (List.range 6).map (sixTenDeficitAt profile)

def sixTenFeasible (profile : SevenTenComponentProfile) : Bool :=
  let ds := sixTenDeficits profile
  ds.all fun d => decide (d ≤ 2 ∧ 24 + ds.sum + 2 * d ≤ 45)

private theorem sixTenProfileCheck :
    ∀ profile ∈ sevenTenComponentProfiles 6, sixTenFeasible profile = true →
      profile.Perm sixTenIsolates ∨ profile.Perm sixTenP2FourIsolates ∨
        profile.Perm sixTenP3ThreeIsolates := by
  decide +kernel

private theorem sixTenMatchingWidth_ofFn {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (hTotal : (∑ c, size c) = 6)
    (hPos : ∀ c, 0 < size c) (hCycle : ∀ c, cycle c = true → 4 ≤ size c)
    (p : Σ c : Fin k, Fin (size c)) :
    5 - sevenTenMatchingCountAt (List.ofFn fun c => (size c,cycle c))
        (finSigmaFinEquiv (n := size) p).val =
      ∑ c, componentWidthCap size cycle p c := by
  let profile : SevenTenComponentProfile := List.ofFn fun c : Fin k => (size c,cycle c)
  let flat := (finSigmaFinEquiv (n := size) p).val
  have hCount : sevenTenComponentVertexCount profile = 6 := by
    simp [profile,sevenTenComponentVertexCount,List.map_ofFn,List.sum_ofFn,hTotal]
  have hValid : sevenTenComponentProfileValid profile := by
    intro x hx
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨hPos c,hCycle c⟩
  have hLoc := eight_ten_locate_sigma_label size cycle p.1 p.2 0
  have hPosition : sevenTenComponentLocate profile flat =
      some ⟨p.1.val,size p.1,cycle p.1,p.2.val⟩ := by
    simpa [profile,flat,sevenTenComponentLocate,eightTenComponentLocate] using hLoc
  have hMatch := sevenTenMatchingWidth_of_nth hValid (sevenTenProfileComponentAt_ofFn size cycle p.1) p.2.isLt
  change 5 - sevenTenMatchingCountAt profile flat = _
  rw [sevenTenMatchingCountAt,hPosition,← sevenTenWidthSumFrom_ofFn]
  change 5 - sevenTenMatchingCountFrom p.1.val p.2.val profile = _
  simpa [hCount] using hMatch

private theorem sixTenFeasible_of_fin_budget (profile : SevenTenComponentProfile)
    (hPoint : ∀ p : Fin 6, sixTenDeficitAt profile p.val ≤ 2)
    (hBudget : ∀ p : Fin 6,
      24 + (∑ q : Fin 6, sixTenDeficitAt profile q.val) + 2 * sixTenDeficitAt profile p.val ≤ 45) :
    sixTenFeasible profile = true := by
  have hSum : (sixTenDeficits profile).sum = ∑ q : Fin 6, sixTenDeficitAt profile q.val := by
    unfold sixTenDeficits
    rw [sevenTenListRangeSum_eq_finsetRangeSum,Fin.sum_univ_eq_sum_range]
  unfold sixTenFeasible
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
  let q : Fin 6 := ⟨p,List.mem_range.mp hp⟩
  refine decide_eq_true ⟨hPoint q,?_⟩
  rw [hSum]
  exact hBudget q

open Classical in
theorem rank_twelve_six_ten_eight_component_classification
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h6 : (eightTenHighs G H).card = 6) :
    ∃ (k : ℕ) (size : Fin k → ℕ) (cycle : Fin k → Bool),
    ∃ e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H),
      (∑ c, size c) = 6 ∧
      (∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val) ∧
      ((List.ofFn (fun c => (size c,cycle c))).Perm sixTenIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sixTenP2FourIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sixTenP3ThreeIsolates) := by
  let P := eightTenHighs G H
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep⟩ := rank_twelve_eight_ten_component_index (G := G) (H := H)
  have hTotal6 : (∑ c, size c) = 6 := hTotal.trans h6
  let profile : SevenTenComponentProfile := List.ofFn (fun j => (size j,cycle j))
  have hValid : sevenTenComponentProfileValid profile := by
    intro p hp
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hPos c,hCycle c⟩
  have hSize : sevenTenComponentVertexCount profile = 6 := by
    change ((List.ofFn (fun c => (size c,cycle c))).map Prod.fst).sum = 6
    rw [List.map_ofFn,List.sum_ofFn]
    exact hTotal6
  let f : (Σ c : Fin k, Fin (size c)) ≃ Fin 6 := finSigmaFinEquiv.trans (finCongr hTotal6)
  let g : Fin 6 ≃ P := f.symm.trans e
  let d (u : Fin 6) := sixTenDeficitAt profile u.val
  have hd (u : Fin 6) : d u ≤ max (2 - bareContacts G P (g u).val)
      (6 - highSupportWidth (Bare G) P (g u).val) := by
    obtain ⟨⟨c,i⟩,rfl⟩ := f.surjective u
    have hg : g (f ⟨c,i⟩) = e ⟨c,i⟩ := by simp [g]
    rw [hg]
    let j := (finSigmaFinEquiv (n := size) ⟨c,i⟩).val
    change max (2 - eightTenDegreeAt profile j)
      (6 - (5 - sevenTenMatchingCountAt profile j)) ≤ _
    apply max_le_max
    · exact Nat.sub_le_sub_left (eight_ten_component_internal_degree_cap size cycle e hAdj hSep c i) 2
    · apply Nat.sub_le_sub_left
      rw [sixTenMatchingWidth_ofFn size cycle hTotal6 hPos hCycle ⟨c,i⟩]
      exact eight_ten_component_width_cap size cycle e hCycle hAdj ⟨c,i⟩
  obtain ⟨hD2,hBudget⟩ := rank_twelve_eight_ten_reindexed_budget ctx hH hAlpha g d hd
  have hFeasible := sixTenFeasible_of_fin_budget profile hD2 (by simpa using hBudget)
  exact ⟨k,size,cycle,e,hTotal6,hAdj,hSep,
    sixTenProfileCheck profile (sevenTenComponentProfile_mem_profiles hSize hValid) hFeasible⟩

#print axioms rank_twelve_six_ten_eight_component_classification
end Erdos151.Order67.RankTwelveCrossing
