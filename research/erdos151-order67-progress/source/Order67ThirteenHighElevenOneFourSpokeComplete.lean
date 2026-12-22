import Order67ThirteenHighElevenOneFourSpokeAllRows

/-! The exceptional star spoke gives excess in the final local ten-set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_four_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) : False := by
  let S := H.filter (Bare G p)
  let W := (H \ insert p (isolates G H)) \ S
  obtain ⟨_,_,hS7,hW,_,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change S.card + spokes G H p = 11 at hS7
  change W.card = spokes G H p at hW
  rw [hp4] at hS7 hW
  have hS : S.card = 7 := by omega
  obtain ⟨hS9,_⟩ := rank_eleven_one_eight_four_spoke_eleven_rows c hH hAlpha hOne hp hp11 hp4
  have hAll := rank_eleven_one_eight_four_spoke_all_residual_rows c hH hAlpha hOne hp hp11 hp4
  have hTotal : (∑ y ∈ S, bareContacts G W y) = 8 := by
    rw [sum_bareContacts_comm]
    calc
      _ = ∑ _y ∈ W, (2 : ℕ) := sum_congr rfl fun y hy => (hAll y hy).2.2.2
      _ = _ := by rw [sum_const,smul_eq_mul,hW]
  have hδ := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  have hSrow : ManyHigh.bareRow G p ∩ H = S := by ext x; simp [S,ManyHigh.bareRow,and_comm]
  unfold sevenDeficit at hδ
  rw [hSrow,hp4] at hδ
  obtain ⟨s,hs,hsW⟩ : ∃ x ∈ S, 2 ≤ bareContacts G W x := by
    by_contra! h
    have hUpper := sum_le_sum (s := S) (g := fun _ => 1) (fun x hx => Nat.lt_succ_iff.mp (h x hx))
    rw [sum_const,smul_eq_mul,mul_one,hS] at hUpper
    omega
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨z,hsz,hzp⟩ => hps.2 ⟨z,hzp,hsz⟩⟩
  have hscut := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hs
  change bareContacts G H s = 1 + bareContacts G W s at hscut
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) s
  rw [he,hS9 s hs] at hc
  change bareContacts G H s + spokes G H s = 9 at hc
  have hsDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hs
  have hs2 : bareContacts G W s = 2 := by omega
  let D := W.filter (Bare G s)
  have hD2 : D.card = 2 := hs2
  obtain ⟨w,hwD⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hw,hsw⟩ := mem_filter.mp hwD
  obtain ⟨u,hu,huw,hu9,hu7⟩ := rank_eleven_one_eight_four_spoke_links
    c hH hAlpha hOne hp hp11 hp4 w hw
  obtain ⟨huH,hpu⟩ := mem_filter.mp hu
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,huz,hzp⟩ => hpu.2 ⟨z,hzp,huz⟩⟩
  have hus : u ≠ s := by
    intro h
    have h' : spokes G H s = 7 := h ▸ hu7
    omega
  obtain ⟨J,hJ,hJ10,hLoc,hpJ,hZ2,_,hKeep,hu8,hB⟩ :=
    rank_eleven_one_eight_four_spoke_local_terminal c hH hAlpha hOne hp hp11 hp4 huH hu9 hu7 hup
  have hwH := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
  have hwJ := hKeep (mem_filter.mpr ⟨hwH,huw⟩)
  let T := W \ W.filter (Bare G w)
  have hT2 : T.card = 2 := by
    change (W \ W.filter (Bare G w)).card = 2
    rw [card_sdiff_of_subset (filter_subset _ _),hW]
    have h2 : (W.filter (Bare G w)).card = 2 := (hAll w hw).2.2.1
    rw [h2]
  have hDT : D ⊆ T := by
    intro x hx
    obtain ⟨hxW,hsx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxW,fun h =>
      hsw.2 ⟨x,hsx.1.symm,(mem_filter.mp h).2.1.symm⟩⟩
  have hJT : J ∩ W ⊆ T := by
    intro x hx
    obtain ⟨hxJ,hxW⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hxW,fun h => ?_⟩
    have hwx := (mem_filter.mp h).2.1
    exact hJ hwJ hxJ hwx.ne hwx
  have hJD : J ∩ W = D :=
    (eq_of_subset_of_card_le hJT (by rw [hT2,hZ2])).trans
      (eq_of_subset_of_card_le hDT (by rw [hT2,hD2])).symm
  have hpsJ : s ∉ J := fun h => hJ hpJ h hps.1.ne hps.1
  have hpuJ : u ∉ J := by
    have hpos : 0 < bareContacts G J u := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact fun h => hJ h (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  have hpD : p ∉ D := fun h =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2 (mem_insert_self _ _)
  have hSub : insert p D ⊆ J.filter (Bare G s) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hpJ,hsp⟩
    · have hxJ : x ∈ J ∩ W := hJD.symm ▸ hx
      exact mem_filter.mpr ⟨(mem_inter.mp hxJ).1,(mem_filter.mp hx).2⟩
  have hs3 := card_le_card hSub
  rw [card_insert_of_notMem hpD,hD2] at hs3
  change 3 ≤ bareContacts G J s at hs3
  have hPair : ({u,s} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpuJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hpsJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hus),sum_singleton] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change _ = effective G J + _ at hRaw
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  omega

#print axioms rank_eleven_one_eight_four_spoke_impossible
end Erdos151.Order67
