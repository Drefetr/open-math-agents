import Order67ThirteenHighTwelveNoPSixTwoIsolatesNoMarkPairsRound4

/-! Two exceptional marks yield four single active centers and three inactive centers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_two_isolates_four_active_three_inactive_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hTwo : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter (fun x => 0 < bareContacts G U x)
    let Z := X.filter (fun x => bareContacts G U x = 0)
    A.card = 4 ∧ Z.card = 3 := by
  intro U X A Z
  let E := U.filter (fun z => bareContacts G H z = 0)
  have hE2 : E.card = 2 := by
    have he : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = E := by ext z; simp [E,U,and_assoc]
    have hh := hTwo
    rw [he] at hh
    exact hh
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 6 from h6]
  have hNo := rank_twelve_no_p_six_two_isolates_no_mark_pairs_round4 ctx hH hAlpha hP h6 hTwo huH hu8 hvH hvNot8 huv
  have hSingle := rank_twelve_no_p_six_two_isolates_centers_single_round4 ctx hH hAlpha hP h6 hTwo
  have hEsub : E ⊆ U := filter_subset _ _
  have hUmark (w : Fin 67) (hwU : w ∈ U) : bareContacts G U w = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzU,hwz⟩ := mem_filter.mp hz
    exact hNo w hwU z hzU hwz
  have hEC : (U \ E).card = 4 := by rw [card_sdiff_of_subset hEsub,show U.card = 6 from h6,hE2]
  have hOne (w : Fin 67) (hw : w ∈ U \ E) : bareContacts G X w = 1 := by
    obtain ⟨hwU,hwNotE⟩ := mem_sdiff.mp hw
    obtain ⟨hwH,hw8⟩ := mem_filter.mp hwU
    have hwCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hwH hw8
    have hwPos : 0 < bareContacts G H w := by
      by_contra hn
      have hw0 : bareContacts G H w = 0 := by omega
      exact hwNotE (mem_filter.mpr ⟨hwU,hw0⟩)
    have hSplit := bareContacts_partition (G := G) (I := H) (H := U) w
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hSplit
    change bareContacts G X w + bareContacts G U w = bareContacts G H w at hSplit
    have hZero := hUmark w hwU
    omega
  have hES : (∑ w ∈ E, bareContacts G X w) = 0 := by
    apply sum_eq_zero
    intro w hw
    have hw0 := (mem_filter.mp hw).2
    have hh : bareContacts G X w ≤ bareContacts G H w := card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have hRest : (∑ w ∈ U \ E, bareContacts G X w) = 4 := by
    calc
      _ = ∑ _w ∈ U \ E, (1 : ℕ) := sum_congr rfl (fun w hw => hOne w hw)
      _ = 4 := by rw [sum_const,smul_eq_mul,hEC]
  have hPart := sum_sdiff (f := fun w => bareContacts G X w) hEsub
  have hSumU : (∑ w ∈ U, bareContacts G X w) = 4 := by omega
  have hSumX : (∑ x ∈ X, bareContacts G U x) = 4 := by rw [sum_bareContacts_comm]; exact hSumU
  have hSumA : (∑ x ∈ A, bareContacts G U x) = 4 := by
    have hh : (∑ x ∈ A, bareContacts G U x) = ∑ x ∈ X, bareContacts G U x := by
      apply sum_subset (show A ⊆ X from filter_subset _ _)
      intro x hxX hxA
      by_contra hn
      exact hxA (mem_filter.mpr ⟨hxX,by omega⟩)
    omega
  have hEachA (x : Fin 67) (hx : x ∈ A) : bareContacts G U x = 1 := by
    obtain ⟨hxX,hxPos⟩ := mem_filter.mp hx
    have hxH := (mem_sdiff.mp hxX).1
    have hxNot : spokes G H x ≠ 8 := by
      intro hh
      exact (mem_sdiff.mp hxX).2 (mem_filter.mpr ⟨hxH,hh⟩)
    have hc := hSingle x hxH hxNot
    change bareContacts G U x ≤ 1 at hc
    omega
  have hA4 : A.card = 4 := by
    have hh : (∑ x ∈ A, bareContacts G U x) = A.card := by
      calc
        _ = ∑ _x ∈ A, (1 : ℕ) := sum_congr rfl hEachA
        _ = A.card := by simp
    omega
  have hZX : Z = X \ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX,hx0⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨hxX,?_⟩
      intro hh; have hp := (mem_filter.mp hh).2; omega
    · intro hx
      obtain ⟨hxX,hxA⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨hxX,?_⟩
      by_contra hn
      exact hxA (mem_filter.mpr ⟨hxX,by omega⟩)
  have hZ3 : Z.card = 3 := by
    rw [hZX,card_sdiff_of_subset (show A ⊆ X from filter_subset _ _),hX7,hA4]
  exact ⟨hA4,hZ3⟩

#print axioms rank_twelve_no_p_six_two_isolates_four_active_three_inactive_round4
end Erdos151.Order67
