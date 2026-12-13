import Order67ThirteenHighTwelveMaximumOrbitPhysical

/-! An original three-mark graph produces a surviving class under every checked rooted relabelling. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem rank_twelve_original_maximum_root_orbit_survivor {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 → (∃ y ∈ H, 4≤bareContacts G H y) →
    ∃ (k : Fin 1897) (m : Fin 512), highMaximumEligible (nineExpectedRows k) m = true ∧
      (∀ v ∈ H, bareContacts G H v ≤ pop13 m) ∧
      ∀ target code, OrbitCompatible (nineExpectedRows k) m target code →
        ∀ p, maxRootMarkReplay (nineExpectedRows k) target p=false := by
  intro H M h3 hv
  obtain ⟨k,m,e,hImg,hM,hbits,hD,hTri,hCase,_⟩ := rank_twelve_original_three_mark_rooted_grade_replay hG hc hn ha h3
  let a := nineDirectRows (nineCoreRows k) m
  let d (i : Fin 13) := pop13 (row a i)
  change ∀ i : Fin 13, d i=bareContacts G H (e i) at hD
  change univ.map e = H at hImg
  obtain ⟨y,hy,hy7⟩ := hv
  obtain ⟨j,_,hj⟩ := mem_map.mp (hImg.symm ▸ hy)
  have hd7 : 4≤d j := by rw [hD,hj]; exact hy7
  have hm : 1≤M.card := by omega
  have hMax := (AfterIsolation.rank_twelve_original_unmarked_width_budget hG hc hn ha hm).2
  have hMem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hCap (i : Fin 13) : d i≤7 := by
    have hh := hMax (e i) (hMem i)
    have he := hD i
    change bareContacts G H (e i)+M.card≤10 at hh
    omega
  have hMaxRoot : 4≤d 12 ∧ ∀ i, d i≤d 12 := by
    rcases hCase with ⟨hs,_⟩ | ⟨hr,ht⟩
    · have hh : d j≤3 := hs j
      omega
    · exact ⟨hr,ht⟩
  have hRoot : row a 12=m.val := (congrArg (fun r => row r 12)
    (nine_direct_correct _ (nine_core_rows_bounded k) m.isLt)).trans (nine_cone_root_row _ m.isLt)
  have hvalue : pop13 m.val = d 12 := by change _=pop13 (row a 12); rw [hRoot]
  refine ⟨k,m,?_,?_,?_⟩
  · have hval : pop13 m.val=d 12 := by change _=pop13 (row a 12); rw [hRoot]
    apply high_maximum_eligible_of_physical
    · exact ⟨hval.symm ▸ hMaxRoot.1,hval.symm ▸ hCap 12⟩
    · intro i
      rw [hval]
      exact hMaxRoot.2 i
    · exact hTri
  · intro v hv
    rw [← hImg] at hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    rw [← hD,hvalue]
    exact hMaxRoot.2 i
  · intro target code hPerm
    have hHigh (z : Fin 67) (hz : z∈H) : 6≤bareDegree G z := (mem_filter.mp hz).2
    have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
      by_contra! hh
      exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have h13 : H.card=13 := hc
    have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
    have hIso := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
    exact max_mark_trace_survives_relabelling ctx hc ha hHigh hIso hImg hM hbits hPerm

theorem rank_twelve_original_three_mark_maximum_degree_spectrum {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=12)
    (cover : ∀ d, 4≤d → d≤7 → orbitMaximumInterval d 0 1897) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 → ∀ y ∈ H, bareContacts G H y≤3 := by
  intro H M h3 y hy
  by_contra! hbig
  obtain ⟨k,m,hEl,_,hSurvive⟩ := rank_twelve_original_maximum_root_orbit_survivor hG hc hn ha h3 ⟨y,hy,hbig⟩
  have hd : 4≤pop13 m ∧ pop13 m≤7 := of_decide_eq_true (Bool.and_eq_true_iff.mp hEl).1
  obtain ⟨t,c,p,hMap,hYes⟩ := cover (pop13 m) hd.1 hd.2 k (Nat.zero_le _) k.isLt m hEl rfl
  have hh := hSurvive t c hMap p
  simp [hYes] at hh

theorem rank_twelve_original_three_marks_at_most_six_of_seven_orbits {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) (seven : orbitMaximumInterval 7 0 1897) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 → ∀ y ∈ H, bareContacts G H y≤6 := by
  intro H M h3 y hy
  by_contra! hbig
  obtain ⟨k,m,hEl,hMax,hSurvive⟩ := rank_twelve_original_maximum_root_orbit_survivor hG hc hn ha h3
    ⟨y,hy,show 4≤bareContacts G H y by omega⟩
  have hd : 4≤pop13 m ∧ pop13 m≤7 := of_decide_eq_true (Bool.and_eq_true_iff.mp hEl).1
  have hh : bareContacts G H y≤pop13 m := hMax y hy
  obtain ⟨t,c,p,hMap,hYes⟩ := seven k (Nat.zero_le _) k.isLt m hEl (by omega)
  have h := hSurvive t c hMap p
  simp [hYes] at h

#print axioms rank_twelve_original_three_marks_at_most_six_of_seven_orbits
#print axioms rank_twelve_original_maximum_root_orbit_survivor
#print axioms rank_twelve_original_three_mark_maximum_degree_spectrum
end Erdos151.Order67.RankTwelveSupport
