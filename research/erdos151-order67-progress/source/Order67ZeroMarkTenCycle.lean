import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! A projected exact-XI obstruction for four-cycle grade-ten highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Ordinary graph contacts, used here on the projected bare high graph. -/
noncomputable def cycleContacts (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (x : Fin n) : Nat := by
  classical
  exact (A.filter (G.Adj x)).card

open Classical in
theorem cycleContacts_comm (A B : Finset (Fin n)) :
    (∑ x ∈ A, cycleContacts G B x) = ∑ y ∈ B, cycleContacts G A y := by
  calc
    _ = ∑ x ∈ A, (B.bipartiteAbove G.Adj x).card := by
      simp [cycleContacts, bipartiteAbove]
    _ = ∑ y ∈ B, (A.bipartiteBelow G.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (A.bipartiteBelow G.Adj y).card = (A.filter (G.Adj y)).card
      congr 1
      ext x
      simp only [mem_bipartiteBelow, mem_filter]
      exact and_congr_right (fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)

open Classical in
/-- Two Q contacts already exhaust an omitted high's capacity in the
source row, so it cannot also contact an R vertex chosen in that row. -/
theorem zero_mark_opposite_row_excludes_r
    (N Q R : Finset (Fin n)) (y u v r : Fin n)
    (hQR : Disjoint Q R) (huQ : u ∈ Q) (hvQ : v ∈ Q) (hrR : r ∈ R)
    (huN : u ∈ N) (hvN : v ∈ N) (hrN : r ∈ N)
    (huv : u ≠ v) (hyu : G.Adj y u) (hyv : G.Adj y v)
    (hCap : cycleContacts G N y ≤ 2) : ¬ G.Adj y r := by
  intro hyr
  have hur : u ≠ r := by
    intro h
    subst r
    exact (Finset.disjoint_left.mp hQR) huQ hrR
  have hvr : v ≠ r := by
    intro h
    subst r
    exact (Finset.disjoint_left.mp hQR) hvQ hrR
  have hSub : insert u (insert v {r}) ⊆ N.filter (G.Adj y) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨huN, hyu⟩
    · exact mem_filter.mpr ⟨hvN, hyv⟩
    · exact mem_filter.mpr ⟨hrN, hyr⟩
  have hCount := card_le_card hSub
  simp [huv, hur, hvr] at hCount
  change (N.filter (G.Adj y)).card ≤ 2 at hCap
  omega

open Classical in
/-- If a source's R-neighborhood has four vertices and each such vertex
can meet at most one selected source, its R-neighborhood consumes four
distinct vertices. The nonadjacent-source hypothesis is exactly the
consequence of the opposite-source two-crossing cap. Triangle-freeness
handles adjacent source pairs. -/
theorem zero_mark_exact_sources_bound
    (S Q R : Finset (Fin n))
    (hSQ : S ⊆ Q)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hFour : ∀ x ∈ S, cycleContacts G R x = 4)
    (hOpposite : ∀ x ∈ S, ∀ y ∈ Q, y ≠ x → ¬ G.Adj x y →
      ∀ r ∈ R, G.Adj x r → ¬ G.Adj y r) :
    4 * S.card ≤ R.card := by
  have hAtMostOne (r : Fin n) (hr : r ∈ R) : cycleContacts G S r ≤ 1 := by
    change (S.filter (G.Adj r)).card ≤ 1
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hrx⟩ := mem_filter.mp hx
    obtain ⟨hyS, hry⟩ := mem_filter.mp hy
    by_contra hne
    by_cases hxy : G.Adj x y
    · exact hTriangle r x y hrx hxy hry
    · exact hOpposite x hxS y (hSQ hyS) (Ne.symm hne) hxy r hr hrx.symm hry.symm
  have hLower : 4 * S.card = ∑ x ∈ S, cycleContacts G R x := by
    calc
      _ = ∑ _ ∈ S, (4 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ x ∈ S, cycleContacts G R x := by
        apply sum_congr rfl
        intro x hx
        exact (hFour x hx).symm
  have hUpper : (∑ r ∈ R, cycleContacts G S r) ≤ R.card := by
    calc
      _ ≤ ∑ _ ∈ R, (1 : Nat) := sum_le_sum hAtMostOne
      _ = R.card := by simp
  rw [cycleContacts_comm] at hLower
  omega

open Classical in
/-- In particular three exact sources cannot fit in at most ten R highs.
The source-to-R uniqueness follows from a four-cycle Q graph and its
opposite row's two-crossing cap. -/
theorem zero_mark_four_cycle_three_exact_impossible
    (S Q R : Finset (Fin n))
    (hSQ : S ⊆ Q) (hSources : 3 ≤ S.card) (hR : R.card ≤ 10)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hFour : ∀ x ∈ S, cycleContacts G R x = 4)
    (hOpposite : ∀ x ∈ S, ∀ y ∈ Q, y ≠ x → ¬ G.Adj x y →
      ∀ r ∈ R, G.Adj x r → ¬ G.Adj y r) : False := by
  have h := zero_mark_exact_sources_bound S Q R hSQ hTriangle hFour hOpposite
  omega

open Classical in
/-- Row-level form: the two Q witnesses and the omitted-high contact cap
make the R neighborhoods disjoint, giving the contradiction for three
exact sources. `N x` is the retained high support of source `x`. -/
theorem zero_mark_four_cycle_three_exact_of_rows
    (S Q R : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (hSQ : S ⊆ Q) (hQR : Disjoint Q R)
    (hSources : 3 ≤ S.card) (hR : R.card ≤ 10)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hFour : ∀ x ∈ S, cycleContacts G R x = 4)
    (hRetain : ∀ x ∈ S, ∀ r ∈ R, G.Adj x r → r ∈ N x)
    (hCap : ∀ x ∈ S, ∀ y ∈ Q, y ≠ x → ¬ G.Adj x y →
      cycleContacts G (N x) y ≤ 2)
    (hTwo : ∀ x ∈ S, ∀ y ∈ Q, y ≠ x → ¬ G.Adj x y →
      ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ u ∈ N x ∧ v ∈ N x ∧
        G.Adj y u ∧ G.Adj y v) : False := by
  apply zero_mark_four_cycle_three_exact_impossible S Q R hSQ hSources hR hTriangle hFour
  intro x hx y hy hne hxy r hr hxr
  obtain ⟨u, huQ, v, hvQ, huv, huN, hvN, hyu, hyv⟩ := hTwo x hx y hy hne hxy
  exact zero_mark_opposite_row_excludes_r (N x) Q R y u v r hQR huQ hvQ hr
    huN hvN (hRetain x hx r hr hxr) huv hyu hyv (hCap x hx y hy hne hxy)

open Classical in
/-- A nonempty triangle-free two-regular finite graph has at least four
vertices. -/
theorem zero_mark_two_regular_card_ge_four
    (Q : Finset (Fin n)) (hNonempty : Q.Nonempty)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hTwo : ∀ x ∈ Q, cycleContacts G Q x = 2) : 4 ≤ Q.card := by
  obtain ⟨x, hx⟩ := hNonempty
  have hNx : (Q.filter (G.Adj x)).card = 2 := hTwo x hx
  obtain ⟨y, z, hyz, hPair⟩ := card_eq_two.mp hNx
  have hyN : y ∈ Q.filter (G.Adj x) := by rw [hPair]; simp
  have hzN : z ∈ Q.filter (G.Adj x) := by rw [hPair]; simp
  obtain ⟨hyQ, hxy⟩ := mem_filter.mp hyN
  obtain ⟨hzQ, hxz⟩ := mem_filter.mp hzN
  have hxNy : x ∈ Q.filter (G.Adj y) := mem_filter.mpr ⟨hx, hxy.symm⟩
  have hErase : ((Q.filter (G.Adj y)).erase x).card = 1 := by
    rw [card_erase_of_mem hxNy]
    have hyTwo := hTwo y hyQ
    change (Q.filter (G.Adj y)).card = 2 at hyTwo
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((Q.filter (G.Adj y)).erase x).card)
  obtain ⟨hwx, hwN⟩ := mem_erase.mp hw
  obtain ⟨hwQ, hyw⟩ := mem_filter.mp hwN
  have hwy : w ≠ y := hyw.ne.symm
  have hwz : w ≠ z := by
    intro h
    subst w
    exact hTriangle x y z hxy hyw hxz
  have hxy' : x ≠ y := hxy.ne
  have hxz' : x ≠ z := hxz.ne
  have hxw : x ≠ w := hwx.symm
  have hyw' : y ≠ w := hwy.symm
  have hzw : z ≠ w := hwz.symm
  have hSub : insert x (insert y (insert z {w})) ⊆ Q := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have hCard := card_le_card hSub
  simp [hxy', hxz', hxw, hyz, hyw', hzw] at hCard
  omega

open Classical in
/-- On four two-regular highs, nonadjacent distinct vertices have the same
two neighbors. -/
theorem zero_mark_four_cycle_common_neighbors
    (Q : Finset (Fin n)) (x y : Fin n)
    (hCard : Q.card = 4) (hx : x ∈ Q) (hy : y ∈ Q)
    (hne : y ≠ x) (hxy : ¬ G.Adj x y)
    (hTwo : ∀ z ∈ Q, cycleContacts G Q z = 2) :
    ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ G.Adj x u ∧ G.Adj x v ∧
      G.Adj y u ∧ G.Adj y v := by
  let A := (Q.erase x).erase y
  have hyErase : y ∈ Q.erase x := mem_erase.mpr ⟨hne, hy⟩
  have hACard : A.card = 2 := by
    dsimp [A]
    rw [card_erase_of_mem hyErase, card_erase_of_mem hx]
    omega
  have hxSub : Q.filter (G.Adj x) ⊆ A := by
    intro z hz
    obtain ⟨hzQ, hxz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun h => hxy (h ▸ hxz),
      mem_erase.mpr ⟨hxz.ne.symm, hzQ⟩⟩
  have hySub : Q.filter (G.Adj y) ⊆ A := by
    intro z hz
    obtain ⟨hzQ, hyz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨hyz.ne.symm,
      mem_erase.mpr ⟨fun h => hxy ((h ▸ hyz).symm), hzQ⟩⟩
  have hxEq : Q.filter (G.Adj x) = A := by
    apply eq_of_subset_of_card_le hxSub
    have h := hTwo x hx
    change (Q.filter (G.Adj x)).card = 2 at h
    omega
  have hyEq : Q.filter (G.Adj y) = A := by
    apply eq_of_subset_of_card_le hySub
    have h := hTwo y hy
    change (Q.filter (G.Adj y)).card = 2 at h
    omega
  obtain ⟨u, v, huv, hPair⟩ := card_eq_two.mp hACard
  have huA : u ∈ A := by rw [hPair]; simp
  have hvA : v ∈ A := by rw [hPair]; simp
  have hux : u ∈ Q.filter (G.Adj x) := by rw [hxEq]; exact huA
  have hvx : v ∈ Q.filter (G.Adj x) := by rw [hxEq]; exact hvA
  have huy : u ∈ Q.filter (G.Adj y) := by rw [hyEq]; exact huA
  have hvy : v ∈ Q.filter (G.Adj y) := by rw [hyEq]; exact hvA
  exact ⟨u, (mem_filter.mp hux).1, v, (mem_filter.mp hvx).1, huv,
    (mem_filter.mp hux).2, (mem_filter.mp hvx).2,
    (mem_filter.mp huy).2, (mem_filter.mp hvy).2⟩

open Classical in
/-- The complete projected all-exact-XI contradiction. The total-high bound
and contact counts force four Q highs; triangle-freeness then gives the two
common Q contacts needed by each opposite-row cap. -/
theorem zero_mark_all_exact_cycle_impossible
    (Q R : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (hNonempty : Q.Nonempty) (hQR : Disjoint Q R) (hTotal : Q.card + R.card ≤ 14)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hQTwo : ∀ x ∈ Q, cycleContacts G Q x = 2)
    (hQFour : ∀ x ∈ Q, cycleContacts G R x = 4)
    (hRCap : ∀ r ∈ R, cycleContacts G Q r ≤ 2)
    (hRetain : ∀ x ∈ Q, ∀ z ∈ Q ∪ R, G.Adj x z → z ∈ N x)
    (hCap : ∀ x ∈ Q, ∀ y ∈ Q, y ≠ x → ¬ G.Adj x y →
      cycleContacts G (N x) y ≤ 2) : False := by
  have hLower : 4 * Q.card = ∑ x ∈ Q, cycleContacts G R x := by
    calc
      _ = ∑ _ ∈ Q, (4 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ x ∈ Q, cycleContacts G R x := by
        apply sum_congr rfl
        intro x hx
        exact (hQFour x hx).symm
  rw [cycleContacts_comm] at hLower
  have hUpper : (∑ r ∈ R, cycleContacts G Q r) ≤ 2 * R.card := by
    calc
      _ ≤ ∑ _ ∈ R, (2 : Nat) := sum_le_sum hRCap
      _ = 2 * R.card := by simp [Nat.mul_comm]
  have hAtLeast := zero_mark_two_regular_card_ge_four Q hNonempty hTriangle hQTwo
  have hQCard : Q.card = 4 := by omega
  have hRCard : R.card ≤ 10 := by omega
  apply zero_mark_four_cycle_three_exact_of_rows Q Q R N (subset_refl Q) hQR
    (by omega) hRCard hTriangle hQFour
  · intro x hx r hr hxr
    exact hRetain x hx r (mem_union_right Q hr) hxr
  · exact hCap
  · intro x hx y hy hne hxy
    obtain ⟨u, huQ, v, hvQ, huv, hxu, hxv, hyu, hyv⟩ :=
      zero_mark_four_cycle_common_neighbors Q x y hQCard hx hy hne hxy hQTwo
    exact ⟨u, huQ, v, hvQ, huv,
      hRetain x hx u (mem_union_left R huQ) hxu,
      hRetain x hx v (mem_union_left R hvQ) hxv, hyu, hyv⟩

end Erdos151.Order67
