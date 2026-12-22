import Order67ThirteenHighTwelveFewMarksEleven

/-! The eight high leaves of an (11,3) root leave one other unmarked high. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x z : Fin 67}

structure ElevenThreeFrame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (x z : Fin 67) : Prop where
  root_mem : x ∈ H
  spare_mem : z ∈ H
  distinct : x ≠ z
  cover : ∀ y ∈ H, spokes G H y = 8 ∨ y = x ∨ y = z ∨ Bare G x y

theorem eleven_three_frame (h : Conclusion G H) (hH : H.card = 13)
    (hm : (H.filter (fun v => spokes G H v = 8)).card = 3)
    (hx : x ∈ H) (hb : bareDegree G x = 11) (hc : spokes G H x = 3) :
    ∃ z, ElevenThreeFrame G H x z := by
  let M := H.filter (fun v => spokes G H v = 8)
  let U := (H \ M).erase x
  let A := H.filter (Bare G x)
  have hM : M ⊆ H := filter_subset _ _
  have hxU : x ∈ H \ M := mem_sdiff.mpr ⟨hx,fun hh => by have := (mem_filter.mp hh).2; omega⟩
  have hSize : U.card = 9 := by
    change ((H \ M).erase x).card = 9
    rw [card_erase_of_mem hxU,card_sdiff_of_subset hM,hH]
    change M.card = 3 at hm
    omega
  have hSub : A ⊆ U := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.1.ne.symm,mem_sdiff.mpr ⟨hyH,fun hyM =>
      (h.1 y hyH (mem_filter.mp hyM).2).1 x hx hxy.1.symm⟩⟩
  have hA : A.card = 8 := by
    obtain ⟨hf,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    change bareContacts G H x = 8
    omega
  have hOne : (U \ A).card = 1 := by rw [card_sdiff_of_subset hSub,hSize,hA]
  obtain ⟨z,hz⟩ := card_eq_one.mp hOne
  have hzIn : z ∈ U \ A := hz.symm ▸ mem_singleton_self z
  have hzU := mem_erase.mp (mem_sdiff.mp hzIn).1
  refine ⟨z,hx,(mem_sdiff.mp hzU.2).1,hzU.1.symm,?_⟩
  intro y hy
  by_cases hyM : y ∈ M
  · exact Or.inl (mem_filter.mp hyM).2
  by_cases hyx : y = x
  · exact Or.inr (Or.inl hyx)
  by_cases hyA : y ∈ A
  · exact Or.inr (Or.inr (Or.inr (mem_filter.mp hyA).2))
  have hh : y ∈ U \ A := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hy,hyM⟩⟩,hyA⟩
  rw [hz,mem_singleton] at hh
  exact Or.inr (Or.inr (Or.inl hh))

theorem ElevenThreeFrame.leaf_bound (f : ElevenThreeFrame G H x z) (ctx : ManyHigh.Context G H)
    (h : Conclusion G H) {y : Fin 67} (hy : y ∈ H) (hxy : Bare G x y) :
    bareDegree G y ≤ 9 ∧ (¬ Bare G y z → bareDegree G y ≤ 8) ∧
      (9 ≤ bareDegree G y → bareDegree G y = 9 ∧ spokes G H y = 7 ∧ Bare G y z) := by
  have hN : H.filter (Bare G y) ⊆ ({x,z} : Finset (Fin 67)) := by
    intro w hw
    obtain ⟨hwH,hyw⟩ := mem_filter.mp hw
    rcases f.cover w hwH with h8 | rfl | rfl | hxw
    · exact False.elim ((h.1 w hwH h8).1 y hy hyw.1.symm)
    · simp
    · simp
    · exact False.elim (hyw.2 ⟨x,hxy.1,hxw.1⟩)
  have hN2 : bareContacts G H y ≤ 2 := (card_le_card hN).trans (by simp [f.distinct])
  have hc : spokes G H y ≤ 7 := by
    have hs := ctx.spokesCap y hy
    have hn : spokes G H y ≠ 8 := fun h8 => (h.1 y hy h8).1 x f.root_mem hxy.1.symm
    omega
  obtain ⟨hcut,heq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) y
  have hSmall (hn : ¬ Bare G y z) : bareDegree G y ≤ 8 := by
    have hN1 : H.filter (Bare G y) ⊆ ({x} : Finset (Fin 67)) := by
      intro w hw
      rcases mem_insert.mp (hN hw) with he | hz
      · simpa using he
      · have he := mem_singleton.mp hz
        exact False.elim (hn (he ▸ (mem_filter.mp hw).2))
    have hh : bareContacts G H y ≤ 1 := (card_le_card hN1).trans (by simp)
    omega
  refine ⟨by omega,hSmall,fun hb => ⟨by omega,by omega,?_⟩⟩
  by_contra hn
  have := hSmall hn
  omega

theorem endpoint_raw_two_exceptions (e : Endpoint G H I) (ctx : ManyHigh.Context G H)
    (g a b : ℕ) (u v : Fin 67)
    (hGrades : ∀ y ∈ e.J ∩ H, bareDegree G y ≤ 5 + g + (if y = u then a else 0) + (if y = v then b else 0)) :
    e.raw ≤ 5 * e.J.card + g * e.width + a + b := by
  let S := e.J ∩ H
  have hHigh := sum_le_sum hGrades
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hHigh
  have hEach (y : Fin 67) (c : ℕ) : (∑ w ∈ S, (if w = y then c else 0)) ≤ c := by
    by_cases hy : y ∈ S <;> simp [hy]
  have h1 := hEach u a
  have h2 := hEach v b
  have hLow := sum_le_sum (s := e.J \ H) (fun w hw => ctx.lowGrade w (mem_sdiff.mp hw).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show e.J ∩ H ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter e.J H
  change (∑ w ∈ S, bareDegree G w) ≤ S.card * (5 + g) + (∑ w ∈ S, if w = u then a else 0) + (∑ w ∈ S, if w = v then b else 0) at hHigh
  rw [Nat.mul_add,Nat.mul_comm S.card g] at hHigh
  change (e.J \ H).card + S.card = e.J.card at hPart
  change (∑ w ∈ e.J \ H, bareDegree G w) + (∑ w ∈ S, bareDegree G w) = e.raw at hSplit
  change e.raw ≤ 5 * e.J.card + g * S.card + a + b
  omega

#print axioms eleven_three_frame
#print axioms ElevenThreeFrame.leaf_bound
#print axioms endpoint_raw_two_exceptions
end Erdos151.Order67.AfterIsolation
