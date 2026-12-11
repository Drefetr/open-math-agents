import Order67ThirteenHighTwelveNoEightAGradeTenCardBounds

/-! Three P highs are impossible when there are ten A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_no_three_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r s v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10)
    (hsH : s ∈ H) (hs10 : bareDegree G s = 10)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let K : Finset (Fin 67) := {p,r,s}
  let F := sixLeafAllTBareGraph G K
  have hK3 : K.card = 3 := by simp [K, hpr, hps, hrs]
  have hAsub : A ⊆ H := filter_subset _ _
  have hOut3 : (H \ A).card = 3 := by
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 10 at hA10
    omega
  have hKsub : K ⊆ H \ A := by
    intro x hx
    simp only [K, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
    . exact mem_sdiff.mpr ⟨hrH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
    . exact mem_sdiff.mpr ⟨hsH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
  have hOut : H \ A = K := (eq_of_subset_of_card_le hKsub (by omega)).symm
  have hKH : K ⊆ H := hKsub.trans sdiff_subset
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hKcap : ∀ t ∈ K, bareContacts G K t ≤ 2 := by
    intro t ht
    have hs : K.filter (Bare G t) ⊆ K.erase t := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm, (mem_filter.mp hx).1⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem ht, hK3] at hc
    exact hc
  have hSumCap := sum_le_sum hKcap
  rw [sum_const, smul_eq_mul, hK3] at hSumCap
  have hEven := F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x : K, F.degree x = bareContacts G K x.val from
    fun x => six_leaf_all_t_graph_degree G K x] at hEven
  rw [← Finset.sum_subtype K (fun _ => Iff.rfl) (bareContacts G K)] at hEven
  have hNotSix : (∑ t ∈ K, bareContacts G K t) ≠ 6 := by
    intro hSix
    have hAll2 : ∀ t ∈ K, bareContacts G K t = 2 := by
      have hSums : (∑ t ∈ K, bareContacts G K t) = ∑ _t ∈ K, (2 : Nat) := by simp [hK3, hSix]
      exact (sum_eq_sum_iff_of_le hKcap).mp hSums
    have hFull : ∀ t ∈ K, K.filter (Bare G t) = K.erase t := by
      intro t ht
      have hSub : K.filter (Bare G t) ⊆ K.erase t := by
        intro x hx
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm, (mem_filter.mp hx).1⟩
      apply eq_of_subset_of_card_le hSub
      rw [card_erase_of_mem ht, hK3]
      change 2 ≤ bareContacts G K t
      have he := hAll2 t ht
      omega
    have hpK : p ∈ K := by simp [K]
    have hrK : r ∈ K := by simp [K]
    have hsK : s ∈ K := by simp [K]
    have hrP : r ∈ K.filter (Bare G p) := by rw [hFull p hpK]; exact mem_erase.mpr ⟨Ne.symm hpr, hrK⟩
    have hsP : s ∈ K.filter (Bare G p) := by rw [hFull p hpK]; exact mem_erase.mpr ⟨Ne.symm hps, hsK⟩
    have hsR : s ∈ K.filter (Bare G r) := by rw [hFull r hrK]; exact mem_erase.mpr ⟨Ne.symm hrs, hsK⟩
    have hPR := (mem_filter.mp hrP).2
    have hPS := (mem_filter.mp hsP).2
    have hRS := (mem_filter.mp hsR).2
    exact hPR.2 ⟨s, hPS.1.symm, hRS.1.symm⟩
  have hKsum : (∑ t ∈ K, bareContacts G K t) ≤ 4 := by omega
  have hEachFive : ∀ t ∈ K, bareContacts G H t = 5 := by
    intro t ht
    simp only [K, mem_insert, mem_singleton] at ht
    have htH : t ∈ H := hKH (by simpa [K] using ht)
    have ht10 : bareDegree G t = 10 := by rcases ht with rfl | rfl | rfl <;> assumption
    have ht5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes htH ht10 hvH hv9 hv7).2
    have hc := (bare_row_cut (G := G) (H := H) t).1
    have he : bareContacts G H t = (bareRow G t ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext x; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hTotal : (∑ t ∈ K, bareContacts G H t) = 15 := by
    rw [sum_congr rfl hEachFive, sum_const, smul_eq_mul, hK3]
  have hPartition : ∀ t, bareContacts G A t + bareContacts G K t = bareContacts G H t := by
    intro t
    have h := bareContacts_partition (G := G) (I := H) (H := A) t
    rw [inter_eq_right.mpr hAsub, hOut] at h
    omega
  have hSumPart : (∑ t ∈ K, bareContacts G A t) + (∑ t ∈ K, bareContacts G K t) = 15 := by
    rw [← sum_add_distrib, sum_congr rfl (fun t _ => hPartition t), hTotal]
  have hAContact : ∀ x ∈ A, bareContacts G K x ≤ 1 := by
    intro x hxA
    apply card_le_one.mpr
    intro t ht u hu
    have htK := (mem_filter.mp ht).1
    have huK := (mem_filter.mp hu).1
    have hxt := (mem_filter.mp ht).2
    have hxu := (mem_filter.mp hu).2
    by_contra htu
    have htH := hKH htK
    have huH := hKH huK
    have ht10 : bareDegree G t = 10 := by
      simp only [K, mem_insert, mem_singleton] at htK
      rcases htK with rfl | rfl | rfl <;> assumption
    have hu10 : bareDegree G u = 10 := by
      simp only [K, mem_insert, mem_singleton] at huK
      rcases huK with rfl | rfl | rfl <;> assumption
    have hxType := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes htH ht10 huH hu10 htu
      (mem_filter.mp hxA).1 hxType.1 hxType.2 hxt hxu
  have hUpper := sum_le_sum hAContact
  rw [sum_const, smul_eq_mul, mul_one] at hUpper
  have hCross := sum_bareContacts_comm (G := G) K A
  change A.card = 10 at hA10
  omega

#print axioms rank_twelve_no_eight_ten_a_no_three_grade_ten
end Erdos151.Order67
