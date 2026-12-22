import Order67ThirteenHighTwelveMaximumCore

/-! At width eight the omitted grade-ten vertex must meet the omitted core. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_grade_ten_cut_balance {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hn : I.card = 12) {x : Fin 67} (hxH : x ∈ H) (hb : bareDegree G x = 10) :
    let S := I ∩ H
    let O := H \ I
    2*O.card+3 ≤ S.card+2+(S.filter (fun v => 3 ≤ bareContacts G H v)).card+bareContacts G O x := by
  intro S O
  obtain ⟨_,_,_,hSel,hSum⟩ := rank_twelve_no_mark_maximum_core ctx hH hAlpha hSp hNoA hI hn
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxH,fun hi => by
    have ht := (hSel x (mem_inter.mpr ⟨hi,hxH⟩)).1
    omega⟩
  have point (v : Fin 67) (hv : v ∈ S) : bareContacts G O v ≤
      1+(7-spokes G H v)+(if 3 ≤ bareContacts G H v then 1 else 0) := by
    have h0 : bareContacts G O v ≤ bareContacts G H v := card_le_card (filter_subset_filter _ sdiff_subset)
    have h1 := (hSel v hv).1
    have h2 := hNoA v (mem_inter.mp hv).2
    have h3 := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
    split <;> omega
  have hE := sum_le_sum point
  rw [sum_bareContacts_comm,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hE
  have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S O
  have hX := single_le_sum (s := O) (f := fun y => bareContacts G S y - 2) (fun _ _ => Nat.zero_le _) hxO
  have hSplit := bareContacts_partition (G := G) (I := H) (H := I) x
  rw [inter_comm] at hSplit
  change bareContacts G O x + bareContacts G S x = bareContacts G H x at hSplit
  have hSpX := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH hb
  have hDeg := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  change (∑ v ∈ S, (7-spokes G H v)) + (∑ y ∈ O, (2-bareContacts G S y)) ≤ 2 at hSum
  omega

theorem rank_twelve_width_eight_grade_ten_meets_core {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hn : I.card = 12) (hw : (I ∩ H).card = 8)
    {x : Fin 67} (hxH : x ∈ H) (hb : bareDegree G x = 10) :
    1 ≤ bareContacts G (H \ I) x ∧
      ((∀ v ∈ I ∩ H, bareContacts G H v ≤ 2) → 3 ≤ bareContacts G (H \ I) x) := by
  have h := rank_twelve_grade_ten_cut_balance ctx hH hAlpha hSp hNoA hI hn hxH hb
  have hSize := card_sdiff_add_card_inter H I
  rw [inter_comm,hH,hw] at hSize
  obtain ⟨_,_,hE,_,_⟩ := rank_twelve_no_mark_maximum_core ctx hH hAlpha hSp hNoA hI hn
  let T := (I ∩ H).filter (fun v => 3 ≤ bareContacts G H v)
  have hSub : T ⊆ (I ∩ H).filter (fun v => 2 ≤ bareContacts G H v) := by
    intro v hv
    obtain ⟨hS,h3⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hS,by omega⟩
  have ht : T.card ≤ 2 := (card_le_card hSub).trans hE
  change 2*(H \ I).card+3 ≤ (I ∩ H).card+2+T.card+bareContacts G (H \ I) x at h
  refine ⟨by omega,?_⟩
  intro hRows
  have ht0 : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
    have hh := hRows v (mem_filter.mp hv).1
    have h3 := (mem_filter.mp hv).2
    omega)
  rw [ht0,card_empty] at h
  omega

#print axioms rank_twelve_grade_ten_cut_balance
#print axioms rank_twelve_width_eight_grade_ten_meets_core
end Erdos151.Order67
