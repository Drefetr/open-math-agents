import Order67ThirteenHighTwelveThreeMarkEndpointMissingContacts

/-! The ten unmarked highs have nine bare edges when two are leaves and the others have degree
two. An ordinary independent set contains at most five of them and at most four internal highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem ten_core_independent_leaf_widths {G : SimpleGraph (Fin 67)} {U X : Finset (Fin 67)}
    (hu : U.card = 10) (hl : (U.filter (fun z => bareContacts G U z = 1)).card = 2)
    (hd : ∀ z ∈ U, 1 ≤ bareContacts G U z ∧ bareContacts G U z ≤ 2)
    (hx : X ⊆ U) (hi : G.IsIndepSet X) :
    X.card ≤ 5 ∧ (X.filter (fun z => bareContacts G U z = 2)).card ≤ 4 := by
  let d := bareContacts G U
  let O := U \ X
  have balance (T : Finset (Fin 67)) (ht : T ⊆ U) :
      (∑ z ∈ T,d z)+(T.filter (fun z => d z = 1)).card = 2*T.card := by
    have he := sum_congr (s₁ := T) (s₂ := T) rfl (f := fun z => d z + (if d z=1 then 1 else 0))
      (g := fun _ => (2 : ℕ)) (by
        intro z hz
        obtain ⟨h1,h2⟩ := hd z (ht hz)
        change 1 ≤ d z at h1
        change d z ≤ 2 at h2
        split <;> omega)
    rw [sum_add_distrib,← sum_filter] at he
    simpa [Nat.mul_comm] using he
  have hZero (z : Fin 67) (hz : z ∈ X) : bareContacts G X z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hi hz (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1))
  have hD (z : Fin 67) (hz : z ∈ X) : d z = bareContacts G O z := by
    have he := bareContacts_partition (G := G) (I := U) (H := X) z
    rw [inter_eq_right.mpr hx,hZero z hz,add_zero] at he
    exact he.symm
  have hCross : (∑ z ∈ X,d z) ≤ ∑ z ∈ O,d z := by
    rw [sum_congr rfl hD,sum_bareContacts_comm]
    exact sum_le_sum (fun z _ => card_le_card (filter_subset_filter (Bare G z) hx))
  have hWhole := sum_sdiff (f := d) hx
  change (∑ z ∈ O,d z)+(∑ z ∈ X,d z) = ∑ z ∈ U,d z at hWhole
  have huB := balance U Subset.rfl
  change (U.filter (fun z => d z = 1)).card = 2 at hl
  have hxB := balance X hx
  have hxL := card_le_card (filter_subset_filter (fun z => d z=1) hx)
  have hCost (z : Fin 67) (_ : z ∈ X) : (if d z=2 then 2 else 0) ≤ d z := by split <;> omega
  have hNine := sum_le_sum hCost
  rw [← sum_filter,sum_const,smul_eq_mul] at hNine
  change X.card ≤ 5 ∧ (X.filter (fun z => d z=2)).card ≤ 4
  omega

theorem three_mark_leaf_core_independent_widths {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (hLeaf : let U := H \ (H.filter (fun z => spokes G H z = 8))
      (∀ z ∈ U, 1 ≤ bareContacts G H z) ∧ (U.filter (fun z => bareContacts G H z = 1)).card = 2)
    {J : Finset (Fin 67)} (hI : G.IsIndepSet J) :
    let M := H.filter (fun z => spokes G H z = 8)
    ((J ∩ H) \ M).card ≤ 5 ∧ ((J ∩ H).filter (fun z => bareDegree G z = 9)).card ≤ 4 := by
  intro M
  let U := H \ M
  let X := (J ∩ H) \ M
  have hx : X ⊆ U := fun z hz => mem_sdiff.mpr
    ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hu : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset (filter_subset _ _),hH]
    change 13-(H.filter _).card = 10
    omega
  have hOff (z : Fin 67) (hz : z ∈ U) : spokes G H z ≠ 8 := fun he =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  have heq (z : Fin 67) (hz : z ∈ U) : bareContacts G U z = bareContacts G H z := by
    unfold bareContacts
    congr 1
    ext y
    simp only [U,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hy,_⟩,hb⟩; exact ⟨hy,hb⟩
    · rintro ⟨hy,hb⟩
      exact ⟨⟨hy,fun hyM => (h.1 y hy (mem_filter.mp hyM).2).1 z (mem_sdiff.mp hz).1 hb.1.symm⟩,hb⟩
  have hl : (U.filter (fun z => bareContacts G U z = 1)).card = 2 := by
    rw [filter_congr (fun z hz => show bareContacts G U z = 1 ↔ bareContacts G H z = 1 by rw [heq z hz])]
    exact hLeaf.2
  have hd (z : Fin 67) (hz : z ∈ U) : 1 ≤ bareContacts G U z ∧ bareContacts G U z ≤ 2 := by
    rw [heq z hz]
    exact ⟨hLeaf.1 z hz,hDeg z (mem_sdiff.mp hz).1 (hOff z hz)⟩
  have hi : G.IsIndepSet X := hI.mono (by intro z hz; exact (mem_inter.mp (mem_sdiff.mp hz).1).1)
  obtain ⟨hWidth,hInternal⟩ := ten_core_independent_leaf_widths hu hl hd hx hi
  refine ⟨hWidth,le_trans (card_le_card ?_) hInternal⟩
  intro z hz
  obtain ⟨hzJH,hz9⟩ := mem_filter.mp hz
  have hzH := (mem_inter.mp hzJH).2
  have hz8 : spokes G H z ≠ 8 := fun hv => (by omega : bareDegree G z ≠ 8) (marked_grade h z hzH hv)
  have hzX : z ∈ X := mem_sdiff.mpr ⟨hzJH,fun hM => hz8 (mem_filter.mp hM).2⟩
  apply mem_filter.mpr
  refine ⟨hzX,?_⟩
  rw [heq z (hx hzX)]
  have hs := ctx.spokesCap z hzH
  have hg := hDeg z hzH hz8
  have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  omega

#print axioms ten_core_independent_leaf_widths
#print axioms three_mark_leaf_core_independent_widths
end Erdos151.Order67.AfterIsolation
