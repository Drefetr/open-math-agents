import Order67Generalisation09RegularTriangleBoundLuna
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! The link of a vertex has no squares or pentagons under the G09
regularity, codegree, and safe-set hypotheses. -/

set_option maxHeartbeats 0

namespace Erdos151.Generalisation09

open Finset SimpleGraph

variable {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem neighborhood_no_four_cycle
    (hFour : G.CliqueFree 4)
    (hCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {v x a y b : Fin n}
    (hx : x ∈ G.neighborFinset v) (ha : a ∈ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset v) (hb : b ∈ G.neighborFinset v)
    (hxa : G.Adj x a) (hay : G.Adj a y)
    (hyb : G.Adj y b) (hbx : G.Adj b x)
    (hxyNe : x ≠ y) (hxaNe : x ≠ a) (hxbNe : x ≠ b)
    (hayNe : a ≠ y) (habNe : a ≠ b) (hybNe : y ≠ b) : False := by
  classical
  have hSafe := Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour v
  have hxy : ¬ G.Adj x y := by
    intro hAdj
    exact hSafe.1 x hx a ha y hy ⟨hxa, hAdj, hay⟩
  have hSub : {v, a, b} ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with htv | hta | htb
    · subst t
      apply Finset.mem_inter.mpr
      exact ⟨(G.mem_neighborFinset x v).mpr
        ((G.mem_neighborFinset v x).mp hx).symm,
        (G.mem_neighborFinset y v).mpr
        ((G.mem_neighborFinset v y).mp hy).symm⟩
    · subst t
      apply Finset.mem_inter.mpr
      exact ⟨(G.mem_neighborFinset x a).mpr hxa,
        (G.mem_neighborFinset y a).mpr hay.symm⟩
    · subst t
      apply Finset.mem_inter.mpr
      exact ⟨(G.mem_neighborFinset x b).mpr hbx.symm,
        (G.mem_neighborFinset y b).mpr hyb⟩
  have hvNeA : v ≠ a := by
    intro h
    subst a
    exact G.irrefl ((G.mem_neighborFinset v v).mp ha)
  have hvNeB : v ≠ b := by
    intro h
    subst b
    exact G.irrefl ((G.mem_neighborFinset v v).mp hb)
  have hTripleCard : ({v, a, b} : Finset (Fin n)).card = 3 := by
    simp [hvNeA, hvNeB, habNe]
  have hThree : 3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
    rw [← hTripleCard]
    exact Finset.card_le_card hSub
  have hBound := hCodegree x y hxyNe hxy
  omega

theorem neighborhood_no_five_cycle
    (hFour : G.CliqueFree 4)
    (hReg : ∀ u, G.degree u = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    (hCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {v x a y b z : Fin n}
    (hx : x ∈ G.neighborFinset v) (ha : a ∈ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset v) (hb : b ∈ G.neighborFinset v)
    (hz : z ∈ G.neighborFinset v)
    (hxa : G.Adj x a) (hay : G.Adj a y)
    (hyb : G.Adj y b) (hbz : G.Adj b z) (hzx : G.Adj z x)
    (hxyNe : x ≠ y) (hxzNe : x ≠ z) (hyaNe : y ≠ a)
    (hybNe : y ≠ b) (hyzNe : y ≠ z) (hvxNe : v ≠ x)
    (hvaNe : v ≠ a) (hvyNe : v ≠ y) (hvbNe : v ≠ b)
    (hvzNe : v ≠ z) : False := by
  classical
  have hSafe := Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour v
  have hyx : ¬ G.Adj y x := by
    intro hAdj
    exact hSafe.1 x hx a ha y hy ⟨hxa, hAdj.symm, hay⟩
  have hyz : ¬ G.Adj y z := by
    intro hAdj
    exact hSafe.1 y hy b hb z hz ⟨hyb, hAdj, hbz⟩
  have hRowXSub : {v, a} ⊆ row G y x := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with htv | hta
    · subst t
      rw [row, Finset.mem_inter]
      exact ⟨(G.mem_neighborFinset y v).mpr
        ((G.mem_neighborFinset v y).mp hy).symm,
        (G.mem_neighborFinset x v).mpr
        ((G.mem_neighborFinset v x).mp hx).symm⟩
    · subst t
      rw [row, Finset.mem_inter]
      exact ⟨(G.mem_neighborFinset y a).mpr hay.symm,
        (G.mem_neighborFinset x a).mpr hxa⟩
  have hRowZSub : {v, b} ⊆ row G y z := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with htv | htb
    · subst t
      rw [row, Finset.mem_inter]
      exact ⟨(G.mem_neighborFinset y v).mpr
        ((G.mem_neighborFinset v y).mp hy).symm,
        (G.mem_neighborFinset z v).mpr
        ((G.mem_neighborFinset v z).mp hz).symm⟩
    · subst t
      rw [row, Finset.mem_inter]
      exact ⟨(G.mem_neighborFinset y b).mpr hyb,
        (G.mem_neighborFinset z b).mpr hbz.symm⟩
  have hvNeA : v ≠ a := hvaNe
  have hvNeB : v ≠ b := hvbNe
  have hPairCardA : ({v, a} : Finset (Fin n)).card = 2 := by simp [hvNeA]
  have hPairCardB : ({v, b} : Finset (Fin n)).card = 2 := by simp [hvNeB]
  have hRowX : row G y x = {v, a} := by
    have hBound : (row G y x).card ≤ 2 := by
      exact hCodegree y x hxyNe.symm hyx
    have hEq : ({v, a} : Finset (Fin n)) = row G y x :=
      Finset.eq_of_subset_of_card_le hRowXSub (by simpa [hPairCardA] using hBound)
    exact hEq.symm
  have hRowZ : row G y z = {v, b} := by
    have hBound : (row G y z).card ≤ 2 := by
      exact hCodegree y z hyzNe hyz
    have hEq : ({v, b} : Finset (Fin n)) = row G y z :=
      Finset.eq_of_subset_of_card_le hRowZSub (by simpa [hPairCardB] using hBound)
    exact hEq.symm
  have hvY : v ∈ G.neighborFinset y :=
    (G.mem_neighborFinset y v).mpr ((G.mem_neighborFinset v y).mp hy).symm
  have haY : a ∈ G.neighborFinset y := (G.mem_neighborFinset y a).mpr hay.symm
  have hbY : b ∈ G.neighborFinset y := (G.mem_neighborFinset y b).mpr hyb
  have hxNotY : x ∉ G.neighborFinset y := fun h => hyx ((G.mem_neighborFinset y x).mp h)
  have hzNotY : z ∉ G.neighborFinset y := fun h => hyz ((G.mem_neighborFinset y z).mp h)
  exact repeated_adjacent_rows_impossible hFour hNoSafe (hReg y)
    hvY haY hbY ((G.mem_neighborFinset v a).mp ha)
    ((G.mem_neighborFinset v b).mp hb) hxNotY hzNotY hxzNe hRowX hRowZ

/-- Under the distinct-pair codegree bound, the link has no simple path of
three edges. If the endpoints are adjacent it is a square; otherwise their
active pair has a common link-neighbour, closing a pentagon. -/
theorem neighborhood_no_simple_three_path
    (hFour : G.CliqueFree 4)
    (hReg : ∀ u, G.degree u = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    (hCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {v x a y b : Fin n}
    (hx : x ∈ G.neighborFinset v) (ha : a ∈ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset v) (hb : b ∈ G.neighborFinset v)
    (hxa : G.Adj x a) (hay : G.Adj a y) (hyb : G.Adj y b)
    (hxyNe : x ≠ y) (hxaNe : x ≠ a) (hxbNe : x ≠ b) (hayNe : a ≠ y)
    (habNe : a ≠ b) (hybNe : y ≠ b) : False := by
  classical
  have hSafe := Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour v
  by_cases hxb : G.Adj x b
  · exact neighborhood_no_four_cycle hFour hCodegree hx ha hy hb hxa hay hyb hxb.symm
      hxyNe hxaNe hxbNe hayNe habNe hybNe
  · have hActX : ∃ t ∈ G.neighborFinset v, G.Adj x t := ⟨a, ha, hxa⟩
    have hActB : ∃ t ∈ G.neighborFinset v, G.Adj b t := ⟨y, hy, hyb.symm⟩
    obtain ⟨w, hw, hxw, hbw⟩ :=
      active_nonedge_has_neighbour_in_root_neighborhood
        hFour hReg hNoSafe hCodegree ((G.mem_neighborFinset v x).mp hx)
        ((G.mem_neighborFinset v b).mp hb) hxbNe hxb hActX hActB
    have hxwNe : x ≠ w := by
      intro h
      subst w
      exact G.irrefl hxw
    have hywNe : y ≠ w := by
      intro h
      subst w
      exact hSafe.1 x hx a ha y hy ⟨hxa, hxw, hay⟩
    have hvxNe : v ≠ x := by
      intro h
      subst x
      exact G.irrefl ((G.mem_neighborFinset v v).mp hx)
    have hvaNe : v ≠ a := by
      intro h
      subst a
      exact G.irrefl ((G.mem_neighborFinset v v).mp ha)
    have hvyNe : v ≠ y := by
      intro h
      subst y
      exact G.irrefl ((G.mem_neighborFinset v v).mp hy)
    have hvbNe : v ≠ b := by
      intro h
      subst b
      exact G.irrefl ((G.mem_neighborFinset v v).mp hb)
    have hvwNe : v ≠ w := by
      intro h
      subst w
      exact G.irrefl ((G.mem_neighborFinset v v).mp hw)
    exact neighborhood_no_five_cycle hFour hReg hNoSafe hCodegree hx ha hy hb hw
      hxa hay hyb hbw hxw.symm hxyNe hxwNe hayNe.symm hybNe hywNe
      hvxNe hvaNe hvyNe hvbNe hvwNe

#print axioms neighborhood_no_four_cycle
#print axioms neighborhood_no_five_cycle
#print axioms neighborhood_no_simple_three_path

end Erdos151.Generalisation09
