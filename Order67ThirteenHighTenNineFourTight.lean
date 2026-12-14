import Order67ThirteenHighTenNineNonbare

/-! Tightness of the four-contact grade-nine profile at a non-bare high neighbour.

Take a grade-nine high `x` with exactly four high bare contacts and a non-bare
adjacent high `y`.  The set `J = bareRow G x ∪ {y}` is an independent ten.  The
retained-cost inequality and the grade-nine ceiling force the five high members
of `J` to have grade exactly nine; the effective floor together with the seven
excess contacts contributed by `x` then forces the five low members to have
bare degree exactly five, effective sum exactly `63`, total bare degree `70`,
and every exterior vertex other than `x` to have at most two bare contacts to
`J`. -/

namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card)
open ElevenHighThirteen (lows spokes effective)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

variable {G : Graph}

theorem rank_ten_original_nine_four_tight {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x∈H, bareDegree G x=9 → bareContacts G H x=4 →
      ∀ y, G.Adj x y → ¬Bare G x y →
        let J := bareRow G x ∪ {y}
        G.IsIndepSet J ∧ J.card=10 ∧ (J∩H).card=5 ∧
        (∑ v∈J∩H, bareDegree G v)=45 ∧
        (∀ v∈J∩H, bareDegree G v=9) ∧
        (∀ v∈J\H, bareDegree G v=5) ∧
        effective G J=63 ∧
        (∀ z, z∉J → z≠x → bareContacts G J z≤2) := by
  intro H x xh gx dx y xy nb
  let J := bareRow G x ∪ {y}
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cap : ∀ v, bareDegree G v ≤ 9 := (rank_ten_original_no_grade_ten hG hc hn ha).2
  -- The non-bare neighbour `y` lies in the high set.
  have hyOrd : y ∈ nonbareOrdinary G x :=
    mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr xy,nb⟩
  have hyH : y ∈ H := (rank_ten_original_nine_four_nonbare hG hc hn ha x xh gx dx).1 hyOrd
  have hxyne : x ≠ y := by
    intro h
    subst h
    exact G.loopless.irrefl x xy
  -- Independence and cardinality of `J`.
  have hyT : G.IsIndepSet ({y} : Finset (Fin 67)) := by
    intro a ha b hb hne _
    have hay : a = y := by simpa using ha
    have hby : b = y := by simpa using hb
    exact hne (hay.trans hby.symm)
  have hSub : ({y} : Finset (Fin 67)) ⊆ nonbareOrdinary G x := by
    intro z hz
    rw [mem_singleton] at hz
    subst hz
    exact hyOrd
  obtain ⟨hJ,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hyT hSub
  change G.IsIndepSet J at hJ
  have hrow : (bareRow G x).card = 9 := (TwelveHighUpper.bare_row_card x).trans gx
  have hyNotB : y ∉ bareRow G x := fun h => nb (mem_filter.mp h).2
  have hJcard : J.card = 10 := by
    change (bareRow G x ∪ {y}).card = 10
    rw [card_union_of_disjoint hDis,hrow,card_singleton]
  -- The high part of `J` consists of `y` and the four high bare contacts of `x`.
  have hrowH : (bareRow G x ∩ H).card = 4 := by
    rw [(bare_row_cut (G:=G) (H:=H) x).2]
    exact dx
  have hJH : J ∩ H = (bareRow G x ∩ H) ∪ {y} := by
    ext z
    simp only [J,mem_inter,mem_union,mem_singleton]
    constructor
    · rintro ⟨hz | hz,hzH⟩
      · exact Or.inl ⟨hz,hzH⟩
      · exact Or.inr hz
    · rintro (⟨hz,hzH⟩ | hz)
      · exact ⟨Or.inl hz,hzH⟩
      · subst hz
        exact ⟨Or.inr rfl,hyH⟩
  have hyNotRowH : y ∉ bareRow G x ∩ H := fun h => hyNotB (mem_inter.mp h).1
  have hunion : (bareRow G x ∩ H) ∪ {y} = insert y (bareRow G x ∩ H) := by
    ext z
    simp only [mem_union,mem_singleton,mem_insert]
    tauto
  have hJHcard : (J∩H).card = 5 := by
    rw [hJH,hunion,card_insert_of_notMem hyNotRowH,hrowH]
  -- `x` is exterior to `J` and has all nine bare contacts inside `J`.
  have hxJ : x ∉ J := by
    intro h
    rcases mem_union.mp h with h | h
    · exact G.loopless.irrefl x (mem_filter.mp h).2.1
    · exact hxyne (mem_singleton.mp h)
  have hbcJx : bareContacts G J x = 9 := by
    have heq : J.filter (Bare G x) = bareRow G x := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzJ,hbz⟩ := mem_filter.mp hz
        change z ∈ bareRow G x ∪ {y} at hzJ
        rcases mem_union.mp hzJ with h | h
        · exact h
        · rw [mem_singleton] at h
          subst h
          exact absurd hbz nb
      · intro hz
        refine mem_filter.mpr ⟨?_,(mem_filter.mp hz).2⟩
        exact mem_union_left _ hz
    unfold bareContacts
    rw [heq,hrow]
  -- Retained-cost inequality and the grade ceiling give the high grade sum.
  have hcost := retained_grade_cost c ha hJ hJcard hxJ
  change 11 + 5*(J∩H).card + bareContacts G J x ≤ ∑ v∈J∩H, bareDegree G v at hcost
  rw [hJHcard,hbcJx] at hcost
  have hcapSum : ∑ v∈J∩H, bareDegree G v ≤ 45 := by
    have := sum_le_sum (s:=J∩H) (fun v _ => cap v)
    rw [sum_const,smul_eq_mul,hJHcard] at this
    omega
  have hsum45 : ∑ v∈J∩H, bareDegree G v = 45 := le_antisymm hcapSum hcost
  have hgradeHigh : ∀ v∈J∩H, bareDegree G v = 9 := by
    intro v hv
    have hle := cap v
    have hcardErase : ((J∩H).erase v).card = 4 := by
      rw [card_erase_of_mem hv,hJHcard]
    have heraseLe : ∑ z∈(J∩H).erase v, bareDegree G z ≤ 4*9 := by
      have := sum_le_sum (s:=(J∩H).erase v) (fun z _ => cap z)
      rw [sum_const,smul_eq_mul,hcardErase] at this
      omega
    have hsplit := sum_erase_add (J∩H) (fun z => bareDegree G z) hv
    omega
  -- The low part of `J` has five members, each of bare degree at most five.
  have hlowcard : (J\H).card = 5 := by
    have := card_sdiff_add_card_inter J H
    rw [hJcard,hJHcard] at this
    omega
  have hlowSum : ∑ v∈J\H, bareDegree G v ≤ 25 := by
    have := sum_le_sum (s:=J\H) (fun v hv => low v (mem_sdiff.mp hv).2)
    rw [sum_const,smul_eq_mul,hlowcard] at this
    omega
  -- Total bare degree and the effective floor force equality throughout.
  have hloc : OrdinaryLocal G J :=
    ordinary_local_of_maximum_independent hJ (hJcard.trans ha.symm)
  have hfloor : 63 ≤ effective G J := effective_floor_at_local_ten hG hn hJ hloc hJcard
  have hraw := bareDegree_sum_eq_effective_add_excess (G:=G) hJ
  change (∑ v∈J, bareDegree G v) =
    effective G J + ∑ z∈univ\J, (bareContacts G J z - 2) at hraw
  have hxmem : x ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ x,hxJ⟩
  have hxEx : 7 ≤ ∑ z∈univ\J, (bareContacts G J z - 2) := by
    have := single_le_sum (s:=univ\J) (f:=fun z => bareContacts G J z - 2)
      (fun _ _ => Nat.zero_le _) hxmem
    simpa [hbcJx] using this
  have hsplitT := sum_sdiff (f:=fun v => bareDegree G v)
    (show J∩H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hsplitT
  have htotalUpper : ∑ v∈J, bareDegree G v ≤ 70 := by omega
  have htotalEq : ∑ v∈J, bareDegree G v = 70 := by omega
  have hEff : effective G J = 63 := by omega
  have hExEq : ∑ z∈univ\J, (bareContacts G J z - 2) = 7 := by omega
  have hlowSumEq : ∑ v∈J\H, bareDegree G v = 25 := by omega
  have hlow5 : ∀ v∈J\H, bareDegree G v = 5 := by
    intro v hv
    have hle := low v (mem_sdiff.mp hv).2
    have hcardErase : ((J\H).erase v).card = 4 := by
      rw [card_erase_of_mem hv,hlowcard]
    have heraseLe : ∑ z∈(J\H).erase v, bareDegree G z ≤ 4*5 := by
      have := sum_le_sum (s:=(J\H).erase v)
        (fun z hz => low z (mem_sdiff.mp (mem_erase.mp hz).2).2)
      rw [sum_const,smul_eq_mul,hcardErase] at this
      omega
    have hsplit := sum_erase_add (J\H) (fun z => bareDegree G z) hv
    omega
  -- Every exterior vertex other than `x` has no excess above two.
  have hexOther : ∀ z, z∉J → z≠x → bareContacts G J z ≤ 2 := by
    intro z hzJ hzx
    have hzmem : z ∈ (univ\J).erase x :=
      mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨mem_univ z,hzJ⟩⟩
    have htermx : bareContacts G J x - 2 = 7 := by rw [hbcJx]
    have hsplitx := sum_erase_add (univ\J) (fun w => bareContacts G J w - 2) hxmem
    have heraseZero : ∑ w∈(univ\J).erase x, (bareContacts G J w - 2) = 0 := by
      omega
    have hzterm := (sum_eq_zero_iff.mp heraseZero) z hzmem
    exact Nat.sub_eq_zero_iff_le.mp hzterm
  exact ⟨hJ,hJcard,hJHcard,hsum45,hgradeHigh,hlow5,hEff,hexOther⟩

/-- At the tight four-contact profile a non-bare high neighbour `y` of `x` forces
the two non-bare neighbours of each of `x` and `y` to coincide in a non-bare
triangle, and both vertices have degree eleven. -/
theorem rank_ten_original_nine_four_triangle {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x∈H, bareDegree G x=9 → bareContacts G H x=4 →
      ∀ y, G.Adj x y → ¬Bare G x y →
        y∈H ∧ G.degree x = 11 ∧ G.degree y = 11 ∧
        ∃ w, w∈H ∧ w≠x ∧ w≠y ∧ G.Adj w x ∧ G.Adj w y ∧
          (nonbareOrdinary G x).card = 2 ∧ (nonbareOrdinary G y).card = 2 := by
  intro H x xh gx dx y xy nb
  obtain ⟨hsubH,_,_,_⟩ := rank_ten_original_nine_four_nonbare hG hc hn ha x xh gx dx
  have hyOrd : y ∈ nonbareOrdinary G x :=
    mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr xy,nb⟩
  have hyH : y ∈ H := hsubH hyOrd
  obtain ⟨_,_,_,_,hgh,_,_,_⟩ :=
    rank_ten_original_nine_four_tight hG hc hn ha x xh gx dx y xy nb
  have hy9 : bareDegree G y = 9 :=
    hgh y (mem_inter.mpr ⟨mem_union_right _ (mem_singleton_self y),hyH⟩)
  have hex : ∃ w, G.Adj w x ∧ G.Adj w y := by
    by_contra h
    exact nb ⟨xy,h⟩
  obtain ⟨w,hwx,hwy⟩ := hex
  have hnbxw : ¬ Bare G x w := fun hb => hb.2 ⟨y,xy.symm,hwy.symm⟩
  have hnbyw : ¬ Bare G y w := fun hb => hb.2 ⟨x,xy,hwx.symm⟩
  have hnbyx : ¬ Bare G y x :=
    fun h => nb ⟨h.1.symm,fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩
  have hwOrdx : w ∈ nonbareOrdinary G x :=
    mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm,hnbxw⟩
  have hwOrdy : w ∈ nonbareOrdinary G y :=
    mem_filter.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm,hnbyw⟩
  have hxOrdy : x ∈ nonbareOrdinary G y :=
    mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr xy.symm,hnbyx⟩
  have hcardx : (nonbareOrdinary G x).card = 2 := by
    have hsub : ({y,w} : Finset (Fin 67)) ⊆ nonbareOrdinary G x := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hyOrd
      · exact hwOrdx
    have hle := (grade_nine_nonbare_clique hG ha gx).2
    have hp : ({y,w} : Finset (Fin 67)).card = 2 := card_pair hwy.ne.symm
    have := card_le_card hsub
    omega
  have hcardy : (nonbareOrdinary G y).card = 2 := by
    have hsub : ({x,w} : Finset (Fin 67)) ⊆ nonbareOrdinary G y := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxOrdy
      · exact hwOrdy
    have hle := (grade_nine_nonbare_clique hG ha hy9).2
    have hp : ({x,w} : Finset (Fin 67)).card = 2 := card_pair hwx.ne.symm
    have := card_le_card hsub
    omega
  have hdx : G.degree x = 11 := by
    have h := nonbare_ord_card (G:=G) x
    change (nonbareOrdinary G x).card + bareDegree G x = G.degree x at h
    omega
  have hdy : G.degree y = 11 := by
    have h := nonbare_ord_card (G:=G) y
    change (nonbareOrdinary G y).card + bareDegree G y = G.degree y at h
    omega
  exact ⟨hyH,hdx,hdy,w,hsubH hwOrdx,hwx.ne,hwy.ne,hwx,hwy,hcardx,hcardy⟩

#print axioms rank_ten_original_nine_four_tight
#print axioms rank_ten_original_nine_four_triangle
end Erdos151.Order67.TenSlack
