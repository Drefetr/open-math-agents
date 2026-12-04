import Order67ZeroMarkDegreeSixXI
import Order67ZeroMarkTenCycle
import Order67SoleIsolateDomination

/-! The all-width-six XI subcase with no five-spoke grade ten. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A zero-mark labeled graph with maximum bare high degree six and a
grade-ten vertex cannot have a width-six XI at every grade-ten center when
all grade tens have at most four low spokes. -/
theorem zero_mark_all_width_six_xi_impossible
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat)
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hHigh : ∀ i, grade i ≤ 10) (hZeroMark : ∀ i, spoke i ≤ 7)
    (hNoFive : ∀ i, grade i = 10 → spoke i ≤ 4)
    (hMaxHigh : ∀ i, (neighbors i).card ≤ 6)
    (hTen : ∃ i, grade i = 10)
    (hXI : ∀ i, grade i = 10 →
      ∃ K : Finset (Fin n), G.IsIndepSet K ∧
        OrdinaryEnlargementChain G (bareNeighborhood G (e i)) K 1 ∧
        (highLabels e K).card = 6 ∧
        74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) : False := by
  classical
  let Q : Finset (Fin 14) := univ.filter fun i => grade i = 10
  let R : Finset (Fin 14) := univ.filter fun i => grade i = 9 ∧ spoke i = 7
  have hQ (i : Fin 14) : i ∈ Q ↔ grade i = 10 := by simp [Q]
  have hR (i : Fin 14) : i ∈ R ↔ grade i = 9 ∧ spoke i = 7 := by simp [R]
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro i hiQ hiR
    have hTenI := (hQ i).mp hiQ
    have hNineI := ((hR i).mp hiR).1
    omega
  have hPartition (i : Fin 14) : grade i = (neighbors i).card + spoke i := by
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := univ.map e) (e i)
    have hCross : bareContacts G (univ.map e) (e i) = (neighbors i).card := by
      simpa using bareContacts_map_high_labels e neighbors hBare univ i
    rw [univ_inter, hCross, hSpoke] at hSplit
    change spoke i + (neighbors i).card = bareDegree G (e i) at hSplit
    rw [hGrade] at hSplit
    omega
  have hSix (i : Fin 14) (hi : i ∈ Q) : (neighbors i).card = 6 := by
    have hPart := hPartition i
    have hMax := hMaxHigh i
    have hTenI := (hQ i).mp hi
    have hSpokeI := hNoFive i hTenI
    omega
  have hExact (i : Fin 14) (hi : i ∈ Q) :
      ((neighbors i).filter fun j => grade j = 10).card = 2 ∧
      (∀ j ∈ neighbors i, j ∈ Q ∨ j ∈ R) ∧
      (∀ z ∈ (univ \ neighbors i).erase i, (neighbors i ∩ neighbors z).card = 2) := by
    obtain ⟨K, hInd, hChain, hWidth, hFloor⟩ := hXI i ((hQ i).mp hi)
    have hI : (bareNeighborhood G (e i)).card = 10 := (hGrade i).trans ((hQ i).mp hi)
    obtain ⟨hSupport, hTwo, hTypes, hCap⟩ := zero_mark_degree_six_xi_exact
      e neighbors grade spoke hBare hGrade hSpoke hI (hSix i hi)
      (by intro z; simp [bareNeighborhood]) hInd hChain hLow hHigh hZeroMark hNoFive hWidth hFloor
    rw [hSupport] at hTwo hTypes hCap
    refine ⟨hTwo, ?_, hCap⟩
    intro j hj
    rcases hTypes j hj with ⟨hjTen, _⟩ | hjR
    · exact Or.inl ((hQ j).mpr hjTen)
    · exact Or.inr ((hR j).mpr hjR)
  let F : SimpleGraph (Fin 14) := {
    Adj := fun i j => j ∈ neighbors i
    symm.symm := by
      intro i j hij
      have h := (hBare i j).mp hij
      exact (hBare j i).mpr ⟨h.1.symm, fun ⟨v, hvi, hvj⟩ => h.2 ⟨v, hvj, hvi⟩⟩
    loopless.irrefl := by
      intro i hi
      exact ((hBare i i).mp hi).1.ne rfl
  }
  have hFContacts (T : Finset (Fin 14)) (i : Fin 14) :
      cycleContacts F T i = (T ∩ neighbors i).card := by
    unfold cycleContacts
    congr 1
    ext j
    simp [F]
  have hTriangle : ∀ a b c, F.Adj a b → F.Adj b c → ¬ F.Adj a c := by
    intro a b c hab hbc hac
    exact ((hBare a c).mp hac).2
      ⟨e b, ((hBare a b).mp hab).1.symm, ((hBare b c).mp hbc).1⟩
  have hTwo (i : Fin 14) (hi : i ∈ Q) : cycleContacts F Q i = 2 := by
    rw [hFContacts]
    have hFilter : Q ∩ neighbors i = (neighbors i).filter fun j => grade j = 10 := by
      ext j
      simp [hQ, and_comm]
    rw [hFilter]
    exact (hExact i hi).1
  have hFour (i : Fin 14) (hi : i ∈ Q) : cycleContacts F R i = 4 := by
    have hUnion : (Q ∩ neighbors i) ∪ (R ∩ neighbors i) = neighbors i := by
      ext j
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨_, hj⟩ | ⟨_, hj⟩) <;> exact hj
      · intro hj
        rcases (hExact i hi).2.1 j hj with h | h
        · exact Or.inl ⟨h, hj⟩
        · exact Or.inr ⟨h, hj⟩
    have hCard := card_union_of_disjoint
      (hQR.mono (inter_subset_left : Q ∩ neighbors i ⊆ Q)
        (inter_subset_left : R ∩ neighbors i ⊆ R))
    rw [hUnion, hSix i hi] at hCard
    have hTwoI := hTwo i hi
    rw [hFContacts] at hTwoI ⊢
    omega
  have hRCap (i : Fin 14) (hi : i ∈ R) : cycleContacts F Q i ≤ 2 := by
    have hPart := hPartition i
    obtain ⟨hNineI, hSevenI⟩ := (hR i).mp hi
    have hLoc : (neighbors i).card = 2 := by omega
    rw [hFContacts, ← hLoc]
    exact card_le_card inter_subset_right
  have hCap (i : Fin 14) (hi : i ∈ Q) (j : Fin 14) (_ : j ∈ Q)
      (hne : j ≠ i) (hMiss : ¬ F.Adj i j) : cycleContacts F (neighbors i) j ≤ 2 := by
    rw [hFContacts]
    have hj : j ∈ (univ \ neighbors i).erase i :=
      mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ j, hMiss⟩⟩
    exact ((hExact i hi).2.2 j hj).le
  have hNonempty : Q.Nonempty := by
    obtain ⟨i, hi⟩ := hTen
    exact ⟨i, (hQ i).mpr hi⟩
  have hTotal : Q.card + R.card ≤ 14 := by
    rw [← card_union_of_disjoint hQR]
    simpa using card_le_univ (Q ∪ R)
  exact zero_mark_all_exact_cycle_impossible Q R neighbors hNonempty hQR hTotal
    hTriangle hTwo hFour hRCap (fun _ _ _ _ h => h) hCap

end Erdos151.Order67
