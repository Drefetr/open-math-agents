import Order67PEmptyFourActiveElevenTwoShared
import Order67PEmptyFourActiveElevenTwoDistinctRows

/-! A parent with two leaves cannot face selected leaves of distinct parents. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 1000000 in
open Classical in
theorem noP_four_active_eleven_two_leaves_no_distinct_parents
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p q₁ q₂ a b l₁ l₂ : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    J ∩ U = {l₁,l₂} → l₁ ≠ l₂ → J ∩ X = {p,a,b} → p ≠ a → a ≠ b →
    q₁ ∈ X \ J → q₂ ∈ X \ J → q₁ ≠ q₂ →
    Bare G l₁ q₁ → Bare G l₂ q₂ →
    bareDegree G p = 11 → spokes G H p = 5 → bareContacts G U p = 2 →
    bareDegree G a = 10 → spokes G H a = 7 →
    bareDegree G b = 10 → spokes G H b = 7 →
    (∀ z ∈ (H \ J).erase u, bareContacts G (J ∩ H) z = if z ∈ U then 1 else 2) → False := by
  intro U X hT hl hS hpa hab hq₁ hq₂ hqne hl₁ hl₂ hp11 hp5 hp2 ha10 ha7 hb10 hb7 hCut
  let S := J ∩ H
  let T := J ∩ U
  let Y := X \ J
  let Q : Finset (Fin 67) := {q₁,q₂}
  let W := Y \ Q
  let P := W.filter (Bare G p)
  let Z := W \ P
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hU4 : U.card = 4 := hCount
  have hSymm {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
    ⟨h.1.symm,fun ⟨t,htw,htv⟩ => h.2 ⟨t,htv,htw⟩⟩
  have hpT : p ∈ J ∩ X := by rw [hS]; simp
  have haT : a ∈ J ∩ X := by rw [hS]; simp
  have hbT : b ∈ J ∩ X := by rw [hS]; simp
  have hpH := (mem_sdiff.mp (mem_inter.mp hpT).2).1
  have haH := (mem_sdiff.mp (mem_inter.mp haT).2).1
  have hbH := (mem_sdiff.mp (mem_inter.mp hbT).2).1
  have hpb : p ≠ b := by intro h; subst b; omega
  have hl₁T : l₁ ∈ T := by change l₁ ∈ J ∩ U; rw [hT]; simp
  have hl₂T : l₂ ∈ T := by change l₂ ∈ J ∩ U; rw [hT]; simp
  have hSCase (x : Fin 67) (hx : x ∈ S) : x ∈ T ∨ x = p ∨ x = a ∨ x = b := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases hxU : x ∈ U
    · exact Or.inl (mem_inter.mpr ⟨hxJ,hxU⟩)
    · have hxX : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hS] at hxX
      exact Or.inr (by simpa only [mem_insert,mem_singleton] using hxX)
  have hQS : Q ⊆ Y := insert_subset hq₁ (singleton_subset_iff.mpr hq₂)
  have hHead (i : Fin 67) (hi : i ∈ Q) : ∃ l ∈ T, Bare G l i := by
    simp only [Q,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨l₁,hl₁T,hl₁⟩
    · exact ⟨l₂,hl₂T,hl₂⟩
  have hMate (l : Fin 67) (hlT : l ∈ T) (x : Fin 67) (hxH : x ∈ H) (hlx : Bare G l x) :
      (l = l₁ ∧ x = q₁) ∨ (l = l₂ ∧ x = q₂) := by
    obtain ⟨hlH,hl8⟩ := mem_filter.mp (mem_inter.mp hlT).2
    change l ∈ J ∩ U at hlT
    rw [hT] at hlT
    simp only [mem_insert,mem_singleton] at hlT
    rcases hlT with rfl | rfl
    · have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        hlH hl8 (mem_sdiff.mp (mem_sdiff.mp hq₁).1).1 hl₁ x hxH hlx.1
      exact Or.inl ⟨rfl,he⟩
    · have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        hlH hl8 (mem_sdiff.mp (mem_sdiff.mp hq₂).1).1 hl₂ x hxH hlx.1
      exact Or.inr ⟨rfl,he⟩
  have hAvoidA (x : Fin 67) (hx : x ∈ Q) : ¬ Bare G a x := by
    intro h
    obtain ⟨l,hlT,hlx⟩ := hHead x hx
    have hxH := (mem_sdiff.mp (mem_sdiff.mp (hQS hx)).1).1
    exact (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      haH ha7 ha10).2 x hxH h l (mem_inter.mp hlT).2 hlx.1.symm
  have hAvoidB (x : Fin 67) (hx : x ∈ Q) : ¬ Bare G b x := by
    intro h
    obtain ⟨l,hlT,hlx⟩ := hHead x hx
    have hxH := (mem_sdiff.mp (mem_sdiff.mp (hQS hx)).1).1
    exact (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hbH hb7 hb10).2 x hxH h l (mem_inter.mp hlT).2 hlx.1.symm
  have hCutY (x : Fin 67) (hx : x ∈ Y) : bareContacts G S x = 2 := by
    obtain ⟨⟨hxH,hxU⟩,hxJ⟩ := (mem_sdiff.mp hx).imp_left mem_sdiff.mp
    have hxu : x ≠ u := fun he => hxU (he ▸ huU)
    simpa [hxU] using hCut x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
  have hPq (x : Fin 67) (hx : x ∈ Q) : Bare G p x := by
    by_contra h
    have hxH := (mem_sdiff.mp (mem_sdiff.mp (hQS hx)).1).1
    obtain ⟨l,hL⟩ : ∃ l, ∀ z ∈ T, Bare G z x → z = l := by
      simp only [Q,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · refine ⟨l₁,fun z hz he => ?_⟩
        rcases hMate z hz x hxH he with hh | hh
        · exact hh.1
        · exact (hqne hh.2).elim
      · refine ⟨l₂,fun z hz he => ?_⟩
        rcases hMate z hz x hxH he with hh | hh
        · exact (hqne hh.2.symm).elim
        · exact hh.1
    have he : S.filter (Bare G x) ⊆ {l} := by
      intro z hz
      obtain ⟨hzS,hxz⟩ := mem_filter.mp hz
      rcases hSCase z hzS with hT | rfl | rfl | rfl
      · exact mem_singleton.mpr (hL z hT (hSymm hxz))
      · exact (h (hSymm hxz)).elim
      · exact (hAvoidA x hx (hSymm hxz)).elim
      · exact (hAvoidB x hx (hSymm hxz)).elim
    have hh := card_le_card he
    rw [card_singleton] at hh
    change bareContacts G S x ≤ 1 at hh
    have h2 := hCutY x (hQS hx)
    omega
  have hQ2 : Q.card = 2 := card_pair hqne
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU4]
  have hY6 : Y.card = 6 := by
    have hT3 : (J ∩ X).card = 3 := by rw [hS]; simp [hpa,hpb,hab]
    have hh := card_sdiff_add_card_inter X J
    rw [inter_comm X J,hX9,hT3] at hh
    change Y.card + 3 = 9 at hh
    omega
  have hW4 : W.card = 4 := by
    have hh := card_sdiff_add_card_eq_card hQS
    rw [hQ2,hY6] at hh
    change W.card + 2 = 6 at hh
    omega
  let Np := H.filter (Bare G p)
  have hNp6 : Np.card = 6 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    change bareContacts G H p = 6
    omega
  have hNpY : Np \ U = Y.filter (Bare G p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨hxH,hpx⟩,hxU⟩ := (mem_sdiff.mp hx).imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxU⟩,fun hxJ =>
        hJ (mem_inter.mp hpT).1 hxJ hpx.1.ne hpx.1⟩,hpx⟩
    · intro hx
      obtain ⟨hxY,hpx⟩ := mem_filter.mp hx
      obtain ⟨⟨hxH,hxU⟩,_⟩ := (mem_sdiff.mp hxY).imp_left mem_sdiff.mp
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxH,hpx⟩,hxU⟩
  have hP2 : P.card = 2 := by
    have he : Np ∩ U = U.filter (Bare G p) := by ext x; simp only [Np,U,mem_filter,mem_inter]; tauto
    have hh := card_sdiff_add_card_inter Np U
    rw [he,hNp6,hNpY] at hh
    change (Y.filter (Bare G p)).card + bareContacts G U p = 6 at hh
    have hQsub : Q ⊆ Y.filter (Bare G p) := fun x hx => mem_filter.mpr ⟨hQS hx,hPq x hx⟩
    have hc := card_sdiff_add_card_eq_card hQsub
    have he' : Y.filter (Bare G p) \ Q = P := by
      ext x
      simp only [P,W,mem_sdiff,mem_filter]
      tauto
    rw [he',hQ2] at hc
    omega
  have hZ2 : Z.card = 2 := by
    have hh := card_sdiff_add_card_eq_card (filter_subset (Bare G p) W)
    change Z.card + P.card = W.card at hh
    omega
  let L := U.filter (Bare G p)
  have hL2 : L.card = 2 := hp2
  have hLU : L = U \ J := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ (mem_inter.mp hpT).1 hxJ hpx.1.ne hpx.1⟩
    · have hh := card_sdiff_add_card_inter U J
      have ht2 : (J ∩ U).card = 2 := by rw [hT,card_pair hl]
      rw [inter_comm U J,ht2,hU4] at hh
      omega
  have hNW (c : Fin 67) (hc : c ∈ J ∩ X) (hcp : c ≠ p) (hAvoid : ∀ x ∈ Q, ¬ Bare G c x) :
      H.filter (Bare G c) ⊆ W := by
    intro x hx
    obtain ⟨hxH,hcx⟩ := mem_filter.mp hx
    have hxJ : x ∉ J := fun hxJ => hJ (mem_inter.mp hc).1 hxJ hcx.1.ne hcx.1
    have hxU : x ∉ U := by
      intro hxU
      have hxL : x ∈ L := hLU.symm ▸ mem_sdiff.mpr ⟨hxU,hxJ⟩
      have hpx := (mem_filter.mp hxL).2
      exact hcp (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2 hpH (hSymm hpx) c (mem_sdiff.mp (mem_inter.mp hc).2).1 hcx.1.symm)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxU⟩,hxJ⟩,fun he => hAvoid x he hcx⟩
  let Na := H.filter (Bare G a)
  let Nb := H.filter (Bare G b)
  have hNaW : Na ⊆ W := hNW a haT hpa.symm hAvoidA
  have hNbW : Nb ⊆ W := hNW b hbT hpb.symm hAvoidB
  have hZBoth (x : Fin 67) (hx : x ∈ Z) : Bare G a x ∧ Bare G b x := by
    obtain ⟨hxW,hxNP⟩ := mem_sdiff.mp hx
    obtain ⟨hxY,hxNQ⟩ := mem_sdiff.mp hxW
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hxY).1).1
    have hSub : S.filter (Bare G x) ⊆ ({a,b} : Finset (Fin 67)) := by
      intro y hy
      obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
      rcases hSCase y hyS with hT | rfl | rfl | rfl
      · have hh := hMate y hT x hxH (hSymm hxy)
        exact (hxNQ (by rcases hh with h | h <;> simp [Q,h.2])).elim
      · exact (hxNP (mem_filter.mpr ⟨hxW,hSymm hxy⟩)).elim
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    have hEq : S.filter (Bare G x) = {a,b} := by
      apply eq_of_subset_of_card_le hSub
      rw [card_pair hab]
      change 2 ≤ bareContacts G S x
      exact (hCutY x hxY).ge
    have haMem : a ∈ S.filter (Bare G x) := hEq.symm ▸ mem_insert_self _ _
    have hbMem : b ∈ S.filter (Bare G x) := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨hSymm (mem_filter.mp haMem).2,hSymm (mem_filter.mp hbMem).2⟩
  have hWH (x : Fin 67) (hx : x ∈ W) : x ∈ H :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).1
  have hZa : Z ⊆ Na := fun x hx =>
    mem_filter.mpr ⟨hWH x (mem_sdiff.mp hx).1,(hZBoth x hx).1⟩
  have hZb : Z ⊆ Nb := fun x hx =>
    mem_filter.mpr ⟨hWH x (mem_sdiff.mp hx).1,(hZBoth x hx).2⟩
  have hNa3 : Na.card = 3 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    change bareContacts G H a = 3
    omega
  have hNb3 : Nb.card = 3 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) b
    change bareContacts G H b = 3
    omega
  have hThird (N : Finset (Fin 67)) (hN : N ⊆ W) (hZN : Z ⊆ N) (hN3 : N.card = 3) :
      ∃ x ∈ P, x ∈ N := by
    have hh := card_sdiff_add_card_eq_card hZN
    rw [hZ2,hN3] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N \ Z).card by omega)
    obtain ⟨hxN,hxZ⟩ := mem_sdiff.mp hx
    exact ⟨x,by_contra (fun h => hxZ (mem_sdiff.mpr ⟨hN hxN,h⟩)),hxN⟩
  obtain ⟨r,hrP,hrA⟩ := hThird Na hNaW hZa hNa3
  obtain ⟨s,hsP,hsB⟩ := hThird Nb hNbW hZb hNb3
  have hrs : r ≠ s := by
    intro he
    subst s
    have hpS : p ∈ S := mem_inter.mpr ⟨(mem_inter.mp hpT).1,hpH⟩
    have haS : a ∈ S := mem_inter.mpr ⟨(mem_inter.mp haT).1,haH⟩
    have hbS : b ∈ S := mem_inter.mpr ⟨(mem_inter.mp hbT).1,hbH⟩
    have hpR := hSymm (mem_filter.mp hrP).2
    have haR := hSymm (mem_filter.mp hrA).2
    have hbR := hSymm (mem_filter.mp hsB).2
    have hSub : ({p,a,b} : Finset (Fin 67)) ⊆ S.filter (Bare G r) :=
      insert_subset (mem_filter.mpr ⟨hpS,hpR⟩) (insert_subset (mem_filter.mpr ⟨haS,haR⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbS,hbR⟩)))
    have hCard := card_le_card hSub
    have h3 : ({p,a,b} : Finset (Fin 67)).card = 3 := by simp [hpa,hpb,hab]
    rw [h3] at hCard
    change 3 ≤ bareContacts G S r at hCard
    have h2 := hCutY r (mem_sdiff.mp (mem_filter.mp hrP).1).1
    omega
  have hPpair : P = {r,s} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hrP (singleton_subset_iff.mpr hsP))
    rw [card_pair hrs,hP2]
  obtain ⟨z₁,z₂,hz,hZpair⟩ := card_eq_two.mp hZ2
  have hz₁ : z₁ ∈ Z := hZpair.symm ▸ mem_insert_self _ _
  have hz₂ : z₂ ∈ Z := hZpair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hrz : r ≠ z₁ := fun he => (mem_sdiff.mp hz₁).2 (he ▸ hrP)
  have hXall : X = {p,q₁,q₂,a,b,r,s,z₁,z₂} := by
    have hXY : X = (J ∩ X) ∪ Y := by ext x; simp only [Y,mem_union,mem_inter,mem_sdiff]; tauto
    have hYW : Y = Q ∪ W := union_sdiff_of_subset hQS |>.symm
    have hWZ : W = P ∪ Z := union_sdiff_of_subset (filter_subset (Bare G p) W) |>.symm
    rw [hXY,hS,hYW,hWZ,hPpair,hZpair]
    ext x
    simp only [Q,mem_union,mem_insert,mem_singleton]
    tauto
  have hAct (x : Fin 67) (hx : x ∈ ({p,q₁,q₂} : Finset (Fin 67))) : ∃ y ∈ U, G.Adj x y := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by omega)
      exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
    · exact ⟨l₁,(mem_inter.mp hl₁T).2,hl₁.1.symm⟩
    · exact ⟨l₂,(mem_inter.mp hl₂T).2,hl₂.1.symm⟩
  apply noP_four_active_eleven_distinct_parent_rows_impossible hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hXall hpa hrz hp2 hAct ha10 ha7 (mem_filter.mp hrP).2
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_filter.mp hrA).2
    · exact (hZBoth x hz₁).1
    · exact (hZBoth x hz₂).1
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_filter.mp hsB).2
    · exact (hZBoth x hz₁).2
    · exact (hZBoth x hz₂).2

#print axioms noP_four_active_eleven_two_leaves_no_distinct_parents
end Erdos151.Order67.ThirteenHighThirteen
