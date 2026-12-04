import Order67ZeroMarkCubicTenFinish

/-! Ambient X-row raw packing projected to a labelled high graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- The symmetric triangle-free graph of bare edges on the fourteen labels. -/
def zeroMarkCubicLabelGraph (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) :
    SimpleGraph (Fin 14) where
  Adj i j := Bare G (e i) (e j)
  symm.symm := by
    rintro i j ⟨h, hNoCommon⟩
    exact ⟨h.symm, fun ⟨z, hjz, hiz⟩ => hNoCommon ⟨z, hiz, hjz⟩⟩
  loopless.irrefl := fun i h => G.irrefl h.1

open Classical in
theorem zero_mark_cubic_label_triangle_free (e : Fin 14 ↪ Fin n) :
    ∀ a b c, (zeroMarkCubicLabelGraph G e).Adj a b →
      (zeroMarkCubicLabelGraph G e).Adj b c →
      ¬ (zeroMarkCubicLabelGraph G e).Adj a c := by
  intro a b c hab hbc hac
  exact hab.2 ⟨e c, hac.1.symm, hbc.1.symm⟩

open Classical in
/-- A labelled high contact count is the corresponding intersection with
the label-neighbor set. -/
theorem zero_mark_cubic_label_contacts
    (J : SimpleGraph (Fin 14)) (neighbors : Fin 14 → Finset (Fin 14))
    (hGraph : ∀ i j, J.Adj i j ↔ j ∈ neighbors i)
    (S : Finset (Fin 14)) (i : Fin 14) :
    cycleContacts J S i = (S ∩ neighbors i).card := by
  unfold cycleContacts
  congr 1
  ext j
  simp [hGraph]

open Classical in
/-- Ambient bare grade is low spokes plus labelled bare-high degree. -/
theorem zero_mark_cubic_label_grade_split
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat) (J : SimpleGraph (Fin 14))
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGraph : ∀ i j, J.Adj i j ↔ j ∈ neighbors i)
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (i : Fin 14) : grade i = spoke i + cycleContacts J univ i := by
  have hPart := bareContacts_partition (G := G) (I := univ) (H := univ.map e) (e i)
  simp only [univ_inter] at hPart
  change bareContacts G (univ \ univ.map e) (e i) +
    bareContacts G (univ.map e) (e i) = bareDegree G (e i) at hPart
  have hHigh := bareContacts_map_high_labels e neighbors hBare univ i
  simp only [univ_inter] at hHigh
  have hGraphHigh : cycleContacts J univ i = (neighbors i).card := by
    rw [zero_mark_cubic_label_contacts J neighbors hGraph]
    simp
  rw [hSpoke i, hHigh, hGrade i] at hPart
  rw [hGraphHigh]
  exact hPart.symm

open Classical in
/-- A cubic source in one side of a complete bipartition has the opposite
side plus its outside neighbors as its full labelled high neighborhood. -/
theorem zero_mark_cubic_neighbor_partition
    (J : SimpleGraph (Fin 14)) (neighbors : Fin 14 → Finset (Fin 14))
    (A B U : Finset (Fin 14)) (x : Fin 14)
    (hGraph : ∀ i j, J.Adj i j ↔ j ∈ neighbors i)
    (hCover : A ∪ B ∪ U = univ) (hx : x ∈ A)
    (hAInd : ∀ a ∈ A, ∀ b ∈ A, ¬ J.Adj a b)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, J.Adj a b) :
    neighbors x = B ∪ U.filter (J.Adj x) := by
  ext y
  constructor
  · intro hy
    have hxy : J.Adj x y := (hGraph x y).mpr hy
    have hyAll : y ∈ A ∪ B ∪ U := by rw [hCover]; exact mem_univ y
    rcases mem_union.mp hyAll with hyAB | hyU
    · rcases mem_union.mp hyAB with hyA | hyB
      · exact False.elim (hAInd x hx y hyA hxy)
      · exact mem_union_left _ hyB
    · exact mem_union_right _ (mem_filter.mpr ⟨hyU, hxy⟩)
  · intro hy
    apply (hGraph x y).mp
    rcases mem_union.mp hy with hyB | hyU
    · exact hAB x hx y hyB
    · exact (mem_filter.mp hyU).2

open Classical in
/-- For the exact X support B∪S, the ordinary ambient packing floor gives
the labelled high-graph raw floor needed by the cubic-X theorem. -/
theorem zero_mark_cubic_ambient_x_packing
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat) (J : SimpleGraph (Fin 14))
    {I K : Finset (Fin n)} {x : Fin 14} (B S : Finset (Fin 14))
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGraph : ∀ i j, J.Adj i j ↔ j ∈ neighbors i)
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hI : I.card = 10) (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K 0)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hSpokeBound : ∀ i, spoke i ≤ 8)
    (hFloor : 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hLabels : highLabels e K = B ∪ S)
    (hDisj : Disjoint B S) (hBCard : B.card = 3) (hSCard : S.card = 3) :
    63 + 8 + (∑ j ∈ univ \ insert x (B ∪ S),
      (cycleContacts J (B ∪ S) j - 2)) ≤ (∑ j ∈ B ∪ S, grade j) + 20 := by
  have hReach : 0 < I.card := by omega
  obtain ⟨_, _, _, _, _, hRaw, _⟩ := labelled_high_terminal_budgets
    e neighbors grade spoke hBare hGrade hSpoke hReach hOld hInd hChain hLow hSpokeBound hFloor
  have hSize : (B ∪ S).card = 6 := by rw [card_union_of_disjoint hDisj, hBCard, hSCard]
  have hOff : (univ \ (B ∪ S)).erase x = univ \ insert x (B ∪ S) := by
    ext i
    simp
  rw [hI, hLabels, hSize, hOff] at hRaw
  simp only [zero_mark_cubic_label_contacts J neighbors hGraph] at hRaw ⊢
  norm_num at hRaw ⊢
  omega

end Erdos151.Order67
