import Order67ThirteenHighTwelveEightTenTwoP3SameSingleton
import Order67ThirteenHighTwelveEightTenIsolateResidualLink

/-! The two shared path mates and the isolate pair account for four exterior vertices. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

structure SamePairShape (f : EightTenTwoP3Frame G H) (u : Fin 67) where
  side : Fin 2 ↪ Fin 67
  residual : Fin 67
  side_rows : ∀ i, f.pathMates i = {side i}
  residual_outside : residual ∈ H \ eightTenHighs G H
  residual_ne_side : ∀ i, residual ≠ side i
  avoid_pair : ∀ i, side i ∉ exteriorRow (H := H) (G := G) u
  residual_avoids_pair : residual ∉ exteriorRow (H := H) (G := G) u
  covered_exterior : ∀ y ∈ H \ eightTenHighs G H, y ∈ exteriorRow (G := G) (H := H) u ∨ y = side 0 ∨ y = side 1 ∨ y = residual

theorem same_pair_shape_exists (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v : Fin 67}
    (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v) (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    (K : IsolateProbe f u) : Nonempty (SamePairShape f u) := by
  classical
  let P := eightTenHighs G H
  let X := H \ P
  let Q := exteriorRow (G := G) (H := H) u
  have hQX : Q ⊆ X := filter_subset _ _
  have hQ2 : Q.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hu).1 (f.isolates u hu)
  have hX5 : X.card = 5 := by
    change (H \ P).card = _
    rw [card_sdiff_of_subset (show P ⊆ H from filter_subset _ _),hH,h8]
  obtain ⟨a,ha⟩ := card_eq_one.mp (same_pair_path_mates_singleton t ctx hH hAlpha h8 hu hv huv hA hEq K 0)
  obtain ⟨b,hb⟩ := card_eq_one.mp (same_pair_path_mates_singleton t ctx hH hAlpha h8 hu hv huv hA hEq K 1)
  have haM : a ∈ f.pathMates 0 := by rw [ha]; exact mem_singleton_self _
  have hbM : b ∈ f.pathMates 1 := by rw [hb]; exact mem_singleton_self _
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp (f.path_mates_disjoint t ctx hH hAlpha h8 (by decide : (0 : Fin 2) ≠ 1))
    haM (h.symm ▸ hbM)
  let s : Fin 2 ↪ Fin 67 :=
    { toFun := fun i => if i = 0 then a else b
      inj' := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all }
  have hSide (i : Fin 2) : f.pathMates i = {s i} := by fin_cases i; exact ha; exact hb
  have hInter := (f.isolate_family_support ctx hH hAlpha hu hv huv hA K.indep K.omits K.four K.row K.columns).1 hEq
  have hNoQ (i : Fin 2) : s i ∉ Q := by
    have hM : s i ∈ f.pathMates i := by rw [hSide i]; exact mem_singleton_self _
    exact fun h => Finset.disjoint_left.mp (K.same_pair_avoids_path_mates i (hInter.2 i)) h hM
  let Z := X \ (Q ∪ {a,b})
  have hSet : ({a,b} : Finset (Fin 67)) ⊆ X := insert_subset (mem_filter.mp haM).1 (singleton_subset_iff.mpr (mem_filter.mp hbM).1)
  have hDisj : Disjoint Q ({a,b} : Finset (Fin 67)) := Finset.disjoint_left.mpr fun x hx hy => by
    rw [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hNoQ 0 hx
    · exact hNoQ 1 hx
  have hAn : a ∉ ({b} : Finset (Fin 67)) := fun h => hab (mem_singleton.mp h)
  have hZ : Z.card = 1 := by
    change (X \ (Q ∪ {a,b})).card = _
    rw [card_sdiff_of_subset (union_subset hQX hSet),card_union_of_disjoint hDisj,hX5,hQ2,
      card_insert_of_notMem hAn,card_singleton]
  obtain ⟨z,hz⟩ := card_eq_one.mp hZ
  have hzZ : z ∈ Z := by rw [hz]; exact mem_singleton_self _
  obtain ⟨hzX,hzNo⟩ := mem_sdiff.mp hzZ
  have hzQ : z ∉ Q := fun h => hzNo (mem_union_left _ h)
  have hzSide (i : Fin 2) : z ≠ s i := by
    intro h
    have he : s i ∈ ({a,b} : Finset (Fin 67)) := by fin_cases i; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
    exact hzNo (mem_union_right _ (h.symm ▸ he))
  refine ⟨⟨s,z,hSide,hzX,hzSide,hNoQ,hzQ,?_⟩⟩
  intro y hy
  by_cases hY : y ∈ Q ∪ {a,b}
  · rcases mem_union.mp hY with h | h
    · exact Or.inl h
    · have he : y = a ∨ y = b := by simpa using h
      exact Or.inr (he.elim Or.inl (fun hh => Or.inr (Or.inl hh)))
  · have hyZ : y ∈ Z := mem_sdiff.mpr ⟨hy,hY⟩
    rw [hz,mem_singleton] at hyZ
    exact Or.inr (Or.inr (Or.inr hyZ))

#print axioms same_pair_shape_exists

theorem SamePairShape.side_outside {u : Fin 67} (s : SamePairShape f u) (i : Fin 2) :
    s.side i ∈ H \ eightTenHighs G H := by
  classical
  have h : s.side i ∈ f.pathMates i := by rw [s.side_rows]; exact mem_singleton_self _
  exact (mem_filter.mp h).1

theorem SamePairShape.residual_misses_family {u v : Fin 67} (s : SamePairShape f u)
    (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v) :
    ∀ p ∈ eightTenHighs G H, ¬ Bare G s.residual p := by
  classical
  intro p hp h
  have hpEx := f.family_external_in_expose hp s.residual_outside (flipBare h)
  rcases mem_union.mp hpEx with hpL | hpI
  · have hMate (i : Fin 2) (hi : p ∈ f.leaves i) : False := by
      have hR : s.residual ∈ f.pathMates i := mem_filter.mpr ⟨s.residual_outside,p,hi,flipBare h⟩
      rw [s.side_rows,mem_singleton] at hR
      exact s.residual_ne_side i hR
    exact (mem_union.mp hpL).elim (hMate 0) (hMate 1)
  · have hR : s.residual ∈ exteriorRow (G := G) (H := H) p := mem_filter.mpr ⟨s.residual_outside,flipBare h⟩
    rw [hA,mem_insert,mem_singleton] at hpI
    rcases hpI with rfl | rfl
    · exact s.residual_avoids_pair hR
    · exact s.residual_avoids_pair (hEq.symm ▸ hR)

#print axioms SamePairShape.residual_misses_family

theorem SamePairShape.isolate_mate_pure {u v : Fin 67} (s : SamePairShape f u)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v) (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v) :
    ∀ y ∈ exteriorRow (G := G) (H := H) u, Bare G y s.residual ∧ PureAt G y := by
  classical
  have hTwo (y : Fin 67) (hy : y ∈ exteriorRow (G := G) (H := H) u) : 2 ≤ bareContacts G (eightTenHighs G H) y := by
    have hyV : y ∈ exteriorRow (G := G) (H := H) v := hEq ▸ hy
    have hs : ({u,v} : Finset (Fin 67)) ⊆ (eightTenHighs G H).filter (Bare G y) := insert_subset
      (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,flipBare (mem_filter.mp hy).2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,flipBare (mem_filter.mp hyV).2⟩))
    have h := card_le_card hs
    rwa [card_insert_of_notMem (fun h' => huv (mem_singleton.mp h')),card_singleton] at h
  have hNo : ¬ Bare G u s.residual := fun h => s.residual_avoids_pair (mem_filter.mpr ⟨s.residual_outside,h⟩)
  exact rank_twelve_eight_ten_isolate_pure_residual_pair ctx hH hAlpha (mem_sdiff.mp hu).1 (f.isolates u hu)
    s.residual_outside hNo (s.residual_misses_family hA hEq) hTwo

theorem SamePairShape.side_mate_pure {u v : Fin 67} (s : SamePairShape f u) (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v)
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v) (i : Fin 2) :
    Bare G (s.side i) s.residual ∧ PureAt G (s.side i) := by
  classical
  let P := eightTenHighs G H
  let X := H \ P
  let y := s.side i
  obtain ⟨a,ha,hReg⟩ := f.regular_leaf_exists t ctx hH hAlpha h8 i
  let x : P := ⟨f.path i a,f.path_vertex_family i a⟩
  let J := t.anchors x
  have hxL := f.leaves_lookup i a ha
  have hxy := f.path_single_mate_sees_leaves (s.side_rows i) x.val hxL
  have hyX := s.side_outside i
  obtain ⟨hyJ,hIso,hOther,_,hy10,hy7,hOff⟩ := f.regular_support t ctx hH hAlpha h8 i a ha hReg hyX hxy
  have hContacts : bareContacts G P y ≤ 2 := f.exterior_family_cap t ctx hH hAlpha h8 y hyX
  have hPart := bareContacts_partition (G := G) (I := H) (H := P) y
  rw [inter_eq_right.mpr (show P ⊆ H from filter_subset _ _)] at hPart
  obtain ⟨hAdd,hBare⟩ := bare_row_cut (G := G) (H := H) y
  change bareDegree G y = 10 at hy10
  change spokes G H y = 7 at hy7
  have hOut : 0 < bareContacts G X y := by change 0 < bareContacts G (H \ P) y; omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X.filter (Bare G y)).card from hOut)
  obtain ⟨hzX,hyz⟩ := mem_filter.mp hz
  have hNoQ (w : Fin 67) (hw : w ∈ exteriorRow (H := H) (G := G) u) : ¬ Bare G y w := by
    have hwV : w ∈ exteriorRow (H := H) (G := G) v := hEq ▸ hw
    have huJ : u ∈ J := (mem_inter.mp (hIso.symm ▸ hu)).1
    have hvJ : v ∈ J := (mem_inter.mp (hIso.symm ▸ hv)).1
    have hT : ({u,v} : Finset (Fin 67)) ⊆ J := insert_subset huJ (singleton_subset_iff.mpr hvJ)
    have huN : u ∉ ({v} : Finset (Fin 67)) := fun h => huv (mem_singleton.mp h)
    have hT2 : ({u,v} : Finset (Fin 67)).card = 2 := by rw [card_insert_of_notMem huN,card_singleton]
    have hyT : y ∉ ({u,v} : Finset (Fin 67)) := by
      intro h
      rw [mem_insert,mem_singleton] at h
      apply (mem_sdiff.mp hyX).2
      change y ∈ eightTenHighs G H
      exact h.elim (fun he => he.symm ▸ (mem_sdiff.mp hu).1) (fun he => he.symm ▸ (mem_sdiff.mp hv).1)
    have hBT (b : Fin 67) (hb : b ∈ ({u,v} : Finset (Fin 67))) : Bare G b w := by
      rw [mem_insert,mem_singleton] at hb
      exact hb.elim (fun he => he.symm ▸ (mem_filter.mp hw).2) (fun he => he.symm ▸ (mem_filter.mp hwV).2)
    have hwv : w ≠ x.val := fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h.symm ▸ x.property)
    exact no_third_contact hT2 hyJ hyT hT hBT (hOff w hwv)
  have hNoSide (j : Fin 2) : ¬ Bare G y (s.side j) := by
    by_cases h : j = i
    · subst j
      exact fun h => h.1.ne rfl
    · have hT : f.leaves j ⊆ J := fun _ hL => (mem_inter.mp ((hOther j h).symm ▸ hL)).1
      have hyT : y ∉ f.leaves j := fun hL => (mem_sdiff.mp hyX).2 (f.path_subset j (f.leaves_subset j hL))
      have hwv : s.side j ≠ x.val := fun h => (mem_sdiff.mp (s.side_outside j)).2 (h.symm ▸ x.property)
      exact no_third_contact (f.leaves_card j) hyJ hyT hT (f.path_single_mate_sees_leaves (s.side_rows j)) (hOff _ hwv)
  have hzr : z = s.residual := by
    rcases s.covered_exterior z hzX with hzQ | hz0 | hz1 | hzr
    · exact (hNoQ z hzQ hyz).elim
    · exact (hNoSide 0 (hz0 ▸ hyz)).elim
    · exact (hNoSide 1 (hz1 ▸ hyz)).elim
    · exact hzr
  have hzBare : Bare G y s.residual := hzr ▸ hyz
  exact ⟨hzBare,rank_twelve_ten_seven_pure_with_exterior_mate ctx hH hAlpha (mem_sdiff.mp hyX).1 hy10 hy7 s.residual_outside hzBare⟩

#print axioms SamePairShape.side_mate_pure
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
