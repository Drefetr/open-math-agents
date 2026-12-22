import Order67ThirteenHighElevenZeroTwelveATerminal

/-! An exceptional high with no high contact leaves twelve disjoint retained low rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_zero_eights_twelve_a_no_isolated_exception
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hz : z ∈ H)
    (hA : ∀ x ∈ H.erase z, bareDegree G x = 9 ∧ spokes G H x = 7)
    (hN : bareContacts G H z = 0) : False := by
  let M := H.erase z
  let L := lows H
  have hM12 : M.card = 12 := by rw [card_erase_of_mem hz,hH]
  have hL54 : L.card = 54 := by rw [show L = univ \ H from rfl,card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hzSp : spokes G H z ≤ 7 := by
    have hCap := c.spokesCap z hz
    by_contra! h
    have hMem : z ∈ isolates G H := mem_filter.mpr ⟨hz,by omega⟩
    rw [card_eq_zero.mp hZero] at hMem
    exact notMem_empty _ hMem
  have hzGrade : bareDegree G z ≤ 7 := by
    obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    rw [he,hN] at hh
    omega
  have hzMiss (p : Fin 67) (hp : p ∈ H) : ¬ Bare G p z := by
    intro hpz
    have hzp : Bare G z p := ⟨hpz.1.symm,fun ⟨x,hxz,hxp⟩ => hpz.2 ⟨x,hxp,hxz⟩⟩
    have hh : 0 < bareContacts G H z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hzp⟩⟩
    omega
  have hRows (p : Fin 67) (hp : p ∈ M) :
      ∃ R : Finset (Fin 67), R ⊆ L ∧ R.card = 5 ∧
        ∀ x ∈ R, M.filter (Bare G x) = {p} := by
    have hpH := (mem_erase.mp hp).2
    obtain ⟨J,hJ,hJ11,hpJ,hJ6,hr,_,hRaw,_⟩ :=
      rank_eleven_zero_eights_twelve_a_terminal c hH hAlpha hZero hpH (hA p hp).1 (hA p hp).2 hA
    let S := J ∩ H
    have hzJ : z ∉ J := by
      intro hzJ
      have hzS : z ∈ S := mem_inter.mpr ⟨hzJ,hz⟩
      have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
      have hHi := sum_le_sum (s := S.erase z) (g := fun _ => 9)
        (fun x hx => (hA x (mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).2⟩)).1.le)
      rw [sum_const,smul_eq_mul] at hLo hHi
      change S.card = 6 at hJ6
      rw [card_erase_of_mem hzS,hJ6] at hHi
      have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
      rw [sdiff_inter_self_left] at hPart
      change _ + (∑ x ∈ S, bareDegree G x) = _ at hPart
      have hAdd := sum_erase_add (f := bareDegree G) S hzS
      have hCard := card_sdiff_add_card_inter J H
      change (J \ H).card + S.card = J.card at hCard
      omega
    have hEqLow : J \ M = J \ H := by
      ext x
      simp only [M,mem_sdiff,mem_erase]
      constructor
      · rintro ⟨hxJ,hn⟩
        exact ⟨hxJ,fun hxH => hn ⟨fun h => hzJ (h ▸ hxJ),hxH⟩⟩
      · exact fun ⟨hxJ,hn⟩ => ⟨hxJ,fun h => hn h.2⟩
    have hEqHigh : J ∩ M = S := by
      ext x
      simp only [S,M,mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => hzJ (e ▸ h.1),h.2⟩⟩
    let R := bareRetainedLows G M J p
    have hR5 : R.card = 5 := by unfold R bareRetainedLows; rw [hEqLow]; exact hr
    have hRsub : R ⊆ L := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (hEqLow ▸ (mem_filter.mp hx).1)).2⟩
    have hSp (x : Fin 67) (hx : x ∈ J ∩ M) : bareContacts G (univ \ M) x = 7 := by
      have hxM := (mem_inter.mp hx).2
      have hxH := (mem_erase.mp hxM).2
      have he : (univ \ M).filter (Bare G x) = (univ \ H).filter (Bare G x) := by
        ext y
        simp only [M,mem_sdiff,mem_erase,mem_filter]
        constructor
        · rintro ⟨⟨hyU,hn⟩,hxy⟩
          refine ⟨⟨hyU,fun hyH => hn ⟨?_,hyH⟩⟩,hxy⟩
          exact fun h => hzMiss x hxH (h ▸ hxy)
        · exact fun ⟨⟨hyU,hn⟩,hxy⟩ => ⟨⟨hyU,fun h => hn h.2⟩,hxy⟩
      change ((univ \ M).filter (Bare G x)).card = 7
      rw [he]
      exact (hA x hxM).2
    have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
    have hCap := bare_terminal_remaining_excess_cap hJ hp hpJ
      (fun x hx => c.lowGrade x (mem_sdiff.mp (hEqLow ▸ hx)).2)
      (fun x hx => (hSp x hx).trans_le (by decide)) (floor := 74) hf
    have hJ6' : (J ∩ M).card = 6 := hEqHigh.symm ▸ hJ6
    have hδ : (∑ x ∈ J ∩ M, (8 - bareContacts G (univ \ M) x)) = 6 := by
      calc
        _ = ∑ _x ∈ J ∩ M, (1 : ℕ) := sum_congr rfl fun x hx => by rw [hSp x hx]
        _ = _ := by rw [sum_const,smul_eq_mul,mul_one,hJ6']
    rw [hδ,hJ11,hJ6',hM12,show (bareRetainedLows G M J p).card = 5 from hR5] at hCap
    have hh := sum_bareContacts_retained_le_shortage_add_remaining_excess
      (M := M) (m := p) hJ (Subset.rfl : M ⊆ M)
    rw [sum_bareContacts_comm] at hh
    change (∑ x ∈ R, bareContacts G (M.erase p) x) ≤ _ at hh
    refine ⟨R,hRsub,hR5,?_⟩
    intro x hx
    have hZeroOther : bareContacts G (M.erase p) x = 0 := by
      have he := single_le_sum (s := R) (f := bareContacts G (M.erase p))
        (fun _ _ => Nat.zero_le _) hx
      omega
    have hpx := (mem_filter.mp hx).2
    have hxp : Bare G x p := ⟨hpx.1.symm,fun ⟨y,hyx,hyp⟩ => hpx.2 ⟨y,hyp,hyx⟩⟩
    ext y
    simp only [mem_filter,mem_singleton]
    refine ⟨fun ⟨hyM,hxy⟩ => ?_,fun h => h.symm ▸ ⟨hp,hxp⟩⟩
    by_contra hne
    have hPos : 0 < bareContacts G (M.erase p) x :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hyM⟩,hxy⟩⟩
    omega
  let R := fun p => if hp : p ∈ M then Classical.choose (hRows p hp) else ∅
  have hR (p : Fin 67) (hp : p ∈ M) :
      R p ⊆ L ∧ (R p).card = 5 ∧ ∀ x ∈ R p, M.filter (Bare G x) = {p} := by
    simpa only [R,dif_pos hp] using Classical.choose_spec (hRows p hp)
  have hDis (p : Fin 67) (hp : p ∈ M) (q : Fin 67) (hq : q ∈ M) (hpq : p ≠ q) :
      Disjoint (R p) (R q) := disjoint_left.mpr fun x hx hy => by
    have he := ((hR p hp).2.2 x hx).symm.trans ((hR q hq).2.2 x hy)
    have hm : p ∈ ({q} : Finset (Fin 67)) := he ▸ mem_singleton_self p
    exact hpq (mem_singleton.mp hm)
  have hAll : M.biUnion R ⊆ L := fun x hx => by
    obtain ⟨p,hp,hxR⟩ := mem_biUnion.mp hx
    exact (hR p hp).1 hxR
  have hCard := card_le_card hAll
  rw [card_biUnion hDis,hL54] at hCard
  have hSum : (∑ p ∈ M, (R p).card) = 60 := by
    calc
      _ = ∑ _p ∈ M, (5 : ℕ) := sum_congr rfl fun p hp => (hR p hp).2.1
      _ = _ := by rw [sum_const,smul_eq_mul,hM12]
  omega

#print axioms rank_eleven_zero_eights_twelve_a_no_isolated_exception
end Erdos151.Order67
