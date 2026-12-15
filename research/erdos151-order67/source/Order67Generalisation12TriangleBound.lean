import Order67Generalisation12CompactCheck
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! The triangle-free order bound with a fixed independence cap, used by the G12 per-root charge argument. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

private lemma isNIndepSet_map_of_induce {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (F : Set α) (s : Finset {x // x ∈ F}) (n : ℕ)
    (h : (H.induce F).IsNIndepSet n s) :
    H.IsNIndepSet n (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.induce_eq_coe_induce_top] at h
  simpa using (SimpleGraph.isNIndepSet_induce (G := H) (F := F) (s := s) (n := n)).mp h

private lemma card_partition_vertex {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (v : α) (N T : Finset α)
    (hN : N = H.neighborFinset v) (hT : T = univ \ insert v N) :
    Fintype.card α = 1 + N.card + T.card := by
  subst N
  subst T
  have hvN : v ∉ H.neighborFinset v := by simp
  have hdisj : Disjoint (insert v (H.neighborFinset v))
      (univ \ insert v (H.neighborFinset v)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxT
    exact (mem_sdiff.mp hxT).2 hx
  have hcover : insert v (H.neighborFinset v) ∪
      (univ \ insert v (H.neighborFinset v)) = (univ : Finset α) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_insert]
    tauto
  have hcard : (insert v (H.neighborFinset v)).card +
      (univ \ insert v (H.neighborFinset v)).card = Fintype.card α := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hins : (insert v (H.neighborFinset v)).card =
      (H.neighborFinset v).card + 1 := by
    rw [card_insert_of_notMem hvN]
  omega

private lemma induced_indepNum_le_pred {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (j : ℕ)
    (hj : H.indepNum ≤ j + 1) (v : α) :
    (H.induce (↑(univ \ insert v (H.neighborFinset v)) : Set α)).indepNum ≤ j := by
  classical
  let T : Finset α := univ \ insert v (H.neighborFinset v)
  by_contra hnot
  have hgt : j < (H.induce (↑T : Set α)).indepNum := Nat.lt_of_not_ge hnot
  have hlt : j + 1 ≤ (H.induce (↑T : Set α)).indepNum := by omega
  obtain ⟨s, hs⟩ := (H.induce (↑T : Set α)).exists_isNIndepSet_indepNum
  let s' : Finset α := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hs' : H.IsNIndepSet (H.induce (↑T : Set α)).indepNum s' :=
    isNIndepSet_map_of_induce H (↑T : Set α) s _ hs
  have hind' : H.IsIndepSet (s' : Set α) := hs'.isIndepSet
  have hvs' : v ∉ s' := by
    intro hv
    obtain ⟨w, hw, hwv⟩ := mem_map.mp hv
    have hwT : (w : α) ∈ T := w.property
    have hnotin : (w : α) ∉ insert v (H.neighborFinset v) := (mem_sdiff.mp hwT).2
    exact hnotin (by rw [← hwv]; exact mem_insert_self _ _)
  have hmiss : ∀ x ∈ s', ¬ H.Adj v x := by
    intro x hx hAdj
    obtain ⟨w, hw, hwx⟩ := mem_map.mp hx
    have hwT : (w : α) ∈ T := w.property
    have hnotin : (w : α) ∉ insert v (H.neighborFinset v) := (mem_sdiff.mp hwT).2
    have hwn : (w : α) ∈ H.neighborFinset v := (H.mem_neighborFinset v _).mpr (by
      simpa [← hwx] using hAdj)
    exact hnotin (mem_insert_of_mem hwn)
  have hInd : H.IsIndepSet ((insert v s' : Finset α) : Set α) := by
    intro a ha b hb hab hadj
    rw [Finset.mem_coe, mem_insert] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact hab rfl
    · exact hmiss b hb' hadj
    · exact hmiss a ha' hadj.symm
    · exact hind' ha' hb' hab hadj
  have hcard : (insert v s').card = s'.card + 1 := by
    rw [card_insert_of_notMem hvs']
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum (G := H) hInd
  have hscard : s'.card = (H.induce (↑T : Set α)).indepNum := hs'.card_eq
  omega

theorem triangle_free_card_le_privateCap :
    ∀ (j : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      (H : SimpleGraph α) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.indepNum ≤ j → Fintype.card α ≤ privateCap j := by
  classical
  intro j
  induction j with
  | zero =>
      intro α _ _ H _ hTri hj
      have hempty : ∀ v : α, False := by
        intro v
        have hsingle : H.IsIndepSet ({v} : Finset α) := by
          intro a ha b hb hab hadj
          have ha' : a = v := by simpa using ha
          have hb' : b = v := by simpa using hb
          exact hab (ha'.trans hb'.symm)
        have h1 : 1 ≤ H.indepNum := by
          have := SimpleGraph.IsIndepSet.card_le_indepNum (G := H) hsingle
          simpa using this
        omega
      have hcard : Fintype.card α = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun v => hempty v⟩
      simp [privateCap, hcard]
  | succ j ih =>
      intro α _ _ H _ hTri hj
      by_cases hne : Nonempty α
      · obtain ⟨v⟩ := hne
        let N := H.neighborFinset v
        let T : Finset α := univ \ insert v N
        have hNind : H.IsIndepSet (N : Set α) := by
          simpa [N] using H.isIndepSet_neighborSet_of_triangleFree hTri v
        have hNle : N.card ≤ j + 1 :=
          (SimpleGraph.IsIndepSet.card_le_indepNum (G := H) hNind).trans hj
        have hTj : (H.induce (↑T : Set α)).indepNum ≤ j := by
          simpa [T, N] using induced_indepNum_le_pred H j hj v
        have hTle : T.card ≤ privateCap j := by
          have htriT : (H.induce (↑T : Set α)).CliqueFree 3 := by
            intro t ht
            exact hTri (t.map ⟨Subtype.val, Subtype.val_injective⟩)
              ((SimpleGraph.isNClique_induce_iff (G := H) (↑T : Set α) t 3).mp ht)
          have h := ih (H := H.induce (↑T : Set α)) htriT hTj
          simpa using h
        have hcard := card_partition_vertex H v N T rfl rfl
        let m := privateCap j + j + 2
        have hcardle : Fintype.card α ≤ m := by omega
        have hpcap : privateCap (j + 1) = m - m * (j + 1) % 2 := by
          simp only [privateCap]
          rfl
        by_cases hpar : m * (j + 1) % 2 = 0
        · rw [hpcap, hpar, Nat.sub_zero]
          exact hcardle
        · have hmodpos : m * (j + 1) % 2 = 1 := by
            have hlt : m * (j + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
            omega
          rw [hpcap, hmodpos]
          by_contra hbig
          have hge : m ≤ Fintype.card α := by omega
          have heqcard : Fintype.card α = m := by omega
          have hnbr (w : α) : (H.neighborFinset w).card = j + 1 := by
            let Nw := H.neighborFinset w
            let Tw : Finset α := univ \ insert w Nw
            have hNwind : H.IsIndepSet (Nw : Set α) := by
              simpa [Nw] using H.isIndepSet_neighborSet_of_triangleFree hTri w
            have hNwle : Nw.card ≤ j + 1 :=
              (SimpleGraph.IsIndepSet.card_le_indepNum (G := H) hNwind).trans hj
            have hTwj : (H.induce (↑Tw : Set α)).indepNum ≤ j := by
              simpa [Tw, Nw] using induced_indepNum_le_pred H j hj w
            have hTwle : Tw.card ≤ privateCap j := by
              have htriTw : (H.induce (↑Tw : Set α)).CliqueFree 3 := by
                intro t ht
                exact hTri (t.map ⟨Subtype.val, Subtype.val_injective⟩)
                  ((SimpleGraph.isNClique_induce_iff (G := H) (↑Tw : Set α) t 3).mp ht)
              have h := ih (H := H.induce (↑Tw : Set α)) htriTw hTwj
              simpa using h
            have hcw := card_partition_vertex H w Nw Tw rfl rfl
            have hNwCard : Nw.card = (H.neighborFinset w).card := rfl
            omega
          have hsum : (∑ w : α, H.degree w) = Fintype.card α * (j + 1) := by
            have hdeg : ∀ w : α, H.degree w = j + 1 := by
              intro w
              rw [← H.card_neighborFinset_eq_degree]
              exact hnbr w
            simp [hdeg, Finset.sum_const]
          have heven : Even (Fintype.card α * (j + 1)) := by
            rw [← hsum, H.sum_degrees_eq_twice_card_edges]
            exact even_two_mul _
          have hodd : Odd (Fintype.card α * (j + 1)) := by
            rw [heqcard]
            exact Nat.odd_iff.mpr hmodpos
          exact Nat.not_even_iff_odd.mpr hodd heven
      · have hcard0 : Fintype.card α = 0 :=
          Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        simp [privateCap, hcard0]


private lemma privateCap_succ_ge (j : ℕ) :
    privateCap j + j + 1 ≤ privateCap (j + 1) := by
  simp only [privateCap]
  have h := Nat.mod_lt ((privateCap j + j + 2) * (j + 1)) (by norm_num : 0 < 2)
  omega

private lemma privateCap_step (j : ℕ) : privateCap j + 2 ≤ privateCap (j + 1) := by
  cases j with
  | zero => simp [privateCap]
  | succ k =>
      have h := privateCap_succ_ge (k + 1)
      omega

private lemma privateCap_add_two_mul_sub_le (j k : ℕ) (hk : k ≤ j) :
    privateCap k + 2 * (j - k) ≤ privateCap j := by
  induction j with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ j ih =>
      by_cases hk' : k = j + 1
      · subst k
        simp
      · have hk_le : k ≤ j := by omega
        have h := ih hk_le
        have hstep := privateCap_step j
        have hsub : j + 1 - k = (j - k) + 1 := by omega
        rw [hsub]
        omega

theorem privateCap_sub_add_two_mul_le (j z : ℕ) (hz : z ≤ j) :
    privateCap (j - z) + 2 * z ≤ privateCap j := by
  have h := privateCap_add_two_mul_sub_le j (j - z) (Nat.sub_le _ _)
  have hsub : j - (j - z) = z := by omega
  rwa [hsub] at h

#print axioms triangle_free_card_le_privateCap
end Erdos151.Order67.G12
