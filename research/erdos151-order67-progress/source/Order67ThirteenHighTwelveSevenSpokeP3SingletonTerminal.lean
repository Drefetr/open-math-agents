import Order67ThirteenHighTwelveSevenSpokeP3Pairs

/-! The exact omitted-column profile of a singleton-pair terminal forces its
   unique path choice to be the middle of the three-vertex component. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem seven_ten_p3_endpoint_exterior_contact_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (F : SevenTenP3Frame G H k) :
    ∀ i : Fin 3, i.val = 0 ∨ i.val = 2 →
      bareContacts G (H \ eightTenHighs G H) (F.path i) = 1 := by
  intro i hi
  let P := eightTenHighs G H
  have hInside : bareContacts G P (F.path i) = 1 := by
    rcases hi with hi0 | hi2
    · have hiEq : i = 0 := Fin.ext hi0
      subst i
      have hCap : bareContacts G P (F.path 0) ≤ 1 := by simpa using F.path_contacts_cap 0
      have hEdge : Bare G (F.path 0) (F.path 1) :=
        (F.path_adjacency 0 1 (by decide)).mpr (by decide)
      have hPos : 0 < bareContacts G P (F.path 0) := by
        change 0 < (P.filter (Bare G (F.path 0))).card
        exact card_pos.mpr ⟨F.path 1,mem_filter.mpr ⟨
          F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩),hEdge⟩⟩
      omega
    · have hiEq : i = 2 := Fin.ext hi2
      subst i
      have hCap : bareContacts G P (F.path 2) ≤ 1 := by simpa using F.path_contacts_cap 2
      have hEdge : Bare G (F.path 2) (F.path 1) :=
        flipBare ((F.path_adjacency 1 2 (by decide)).mpr (by decide))
      have hPos : 0 < bareContacts G P (F.path 2) := by
        change 0 < (P.filter (Bare G (F.path 2))).card
        exact card_pos.mpr ⟨F.path 1,mem_filter.mpr ⟨
          F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩),hEdge⟩⟩
      omega
  have hMem := F.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨hH,hSp,hDegree⟩ := mem_filter.mp hMem
  change spokes G H (F.path i) = 8 at hSp
  change bareDegree G (F.path i) = 10 at hDegree
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) (F.path i)
  have hTotal : bareContacts G H (F.path i) = 2 := by omega
  have hP : P ⊆ H := filter_subset _ _
  have hPart := bareContacts_partition (G := G) (I := H) (H := P) (F.path i)
  rw [inter_eq_right.mpr hP] at hPart
  change bareContacts G (H \ P) (F.path i) + bareContacts G P (F.path i) =
    bareContacts G H (F.path i) at hPart
  change bareContacts G (H \ P) (F.path i) = 1
  omega

open Classical in
theorem seven_ten_p3_path_contact_singleton_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (F : SevenTenP3Frame G H k) (p : {d : Fin k // d ≠ F.pathComponent})
    (J : Finset (Fin 67)) (t : Fin 3)
    (hJPath : J ∩ eightTenHighs G H =
      ({F.path t} : Finset (Fin 67)) ∪ (univ.map F.isolates).erase (F.isolates p))
    (i : Fin 3) (hi : i.val = 0 ∨ i.val = 2) :
    bareContacts G (J ∩ eightTenHighs G H) (F.path i) =
      if t = i then 0 else if t.val = 1 then 1 else 0 := by
  classical
  let P := eightTenHighs G H
  let I := univ.map F.isolates
  have hIsoFilterZero : I.filter (Bare G (F.path i)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxI,hEdge⟩ := mem_filter.mp hx
    obtain ⟨q,_,rfl⟩ := mem_map.mp hxI
    have hPos : 0 < bareContacts G P (F.isolates q) := by
      apply card_pos.mpr
      refine ⟨F.path i,mem_filter.mpr ⟨F.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩),?_⟩⟩
      exact flipBare hEdge
    have hZero := F.isolates_zero q
    exact (Nat.ne_of_gt hPos) hZero
  have hEraseFilterZero : (I.erase (F.isolates p)).filter (Bare G (F.path i)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSub : (I.erase (F.isolates p)).filter (Bare G (F.path i)) ⊆
        I.filter (Bare G (F.path i)) := filter_subset_filter _ (erase_subset _ _)
    have hx' := hSub hx
    rw [hIsoFilterZero] at hx'
    simp at hx'
  rw [hJPath]
  unfold bareContacts
  rw [Finset.filter_union,hEraseFilterZero,Finset.union_empty]
  simp only [Finset.filter_singleton,Finset.card_singleton,Finset.card_empty]
  have h01 : Bare G (F.path 0) (F.path 1) :=
    (F.path_adjacency 0 1 (by decide)).mpr (by decide)
  have h10 : Bare G (F.path 1) (F.path 0) := flipBare h01
  have h12 : Bare G (F.path 1) (F.path 2) :=
    (F.path_adjacency 1 2 (by decide)).mpr (by decide)
  have h21 : Bare G (F.path 2) (F.path 1) := flipBare h12
  have h02 : ¬ Bare G (F.path 0) (F.path 2) := by
    intro h
    have hh := (F.path_adjacency 0 2 (by decide)).mp h
    norm_num at hh
  have h20 : ¬ Bare G (F.path 2) (F.path 0) := fun h => h02 (flipBare h)
  fin_cases i <;> fin_cases t <;> simp_all [h01,h10,h12,h21,h02,h20,Bare]

open Classical in
theorem seven_ten_p3_singleton_terminal_middle
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (F : SevenTenP3Frame G H k) (p : {d : Fin k // d ≠ F.pathComponent})
    (J : Finset (Fin 67)) (t : Fin 3)
    (hJPath : J ∩ eightTenHighs G H =
      ({F.path t} : Finset (Fin 67)) ∪ (univ.map F.isolates).erase (F.isolates p))
    (hJOutside : J ∩ (H \ eightTenHighs G H) =
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)))
    (hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2)
    (hXEnd : ∀ i : Fin 3, i.val = 0 ∨ i.val = 2 →
      bareContacts G (H \ eightTenHighs G H) (F.path i) = 1)
    (hPathContact : ∀ i : Fin 3, i.val = 0 ∨ i.val = 2 →
      bareContacts G (J ∩ eightTenHighs G H) (F.path i) =
        if t = i then 0 else if t.val = 1 then 1 else 0) :
    t = 1 ∧ ∀ i : Fin 3, (i.val = 0 ∨ i.val = 2) →
      (H \ eightTenHighs G H).filter (Bare G (F.path i)) ⊆
        (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) := by
  let P := eightTenHighs G H
  let X := H \ P
  let I := univ.map F.isolates
  have hPsubset : P ⊆ H := filter_subset _ _
  have hSplit (i : Fin 3) :
      bareContacts G (J ∩ X) (F.path i) + bareContacts G (J ∩ P) (F.path i) =
        bareContacts G (J ∩ H) (F.path i) := by
    have h := bareContacts_partition (G := G) (I := J ∩ H) (H := P) (F.path i)
    have hleft : (J ∩ H) \ P = J ∩ X := by
      ext x
      constructor
      · intro hx
        rcases mem_sdiff.mp hx with ⟨hxJH,hxP⟩
        rcases mem_inter.mp hxJH with ⟨hxJ,hxH⟩
        exact mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxP⟩⟩
      · intro hx
        rcases mem_inter.mp hx with ⟨hxJ,hxX⟩
        rcases mem_sdiff.mp hxX with ⟨hxH,hxP⟩
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxP⟩
    have hright : (J ∩ H) ∩ P = J ∩ P := by
      ext x
      constructor
      · intro hx
        rcases mem_inter.mp hx with ⟨hxJH,hxP⟩
        rcases mem_inter.mp hxJH with ⟨hxJ,hxH⟩
        exact mem_inter.mpr ⟨hxJ,hxP⟩
      · intro hx
        rcases mem_inter.mp hx with ⟨hxJ,hxP⟩
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxJ,hPsubset hxP⟩,hxP⟩
    rw [hleft,hright] at h
    exact h
  have hOmitted (i : Fin 3) (hi : i.val = 0 ∨ i.val = 2) (hti : t ≠ i) :
      F.path i ∉ J := by
    intro hJ
    have hJP : F.path i ∈ J ∩ P := mem_inter.mpr ⟨hJ,F.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)⟩
    have hJPmem : F.path i ∈ ({F.path t} : Finset (Fin 67)) ∪ I.erase (F.isolates p) :=
      hJPath ▸ hJP
    rcases Finset.mem_union.mp hJPmem with hs | hIso
    · exact hti (F.path.injective (mem_singleton.mp hs).symm)
    · have hI : F.path i ∈ I := mem_of_mem_erase hIso
      exact (Finset.disjoint_left.mp F.disjoint
        (mem_map.mpr ⟨i,mem_univ _,rfl⟩) hI)
  have hNoEndChoice (i j : Fin 3) (hi : i.val = 0 ∨ i.val = 2)
      (hj : j.val = 0 ∨ j.val = 2) (hij : i ≠ j) : t ≠ i := by
    intro hti
    have hFar : t ≠ j := by
      intro htj
      apply hij
      exact hti.symm.trans htj
    have hO := hOmitted j hj hFar
    have hCol := hColumns (F.path j)
      (mem_sdiff.mpr ⟨hPsubset (F.path_subset (mem_map.mpr ⟨j,mem_univ _,rfl⟩)),hO⟩)
    have hPart := hSplit j
    have htj : t ≠ j := fun ht => hij (hti.symm.trans ht)
    have hiVal : i.val ≠ 1 := by rcases hi with h0 | h2 <;> omega
    have htVal : t.val ≠ 1 := by
      simpa [hti] using hiVal
    have hpc : bareContacts G (J ∩ P) (F.path j) = 0 := by
      change bareContacts G (J ∩ eightTenHighs G H) (F.path j) = 0
      rw [hPathContact j hj]
      simp [hti,htj,hiVal]
    rw [hpc] at hPart
    have hXle : bareContacts G (J ∩ X) (F.path j) ≤ 1 := by
      have hXeq : bareContacts G X (F.path j) = 1 := by simpa [X] using hXEnd j hj
      exact (card_le_card (filter_subset_filter (Bare G (F.path j)) (show J ∩ X ⊆ X from inter_subset_right))).trans
        (le_of_eq hXeq)
    omega
  have ht0 : t ≠ 0 := by
    intro ht
    exact hNoEndChoice 0 2 (by decide) (by decide) (by decide) ht
  have ht2 : t ≠ 2 := by
    intro ht
    exact hNoEndChoice 2 0 (by decide) (by decide) (by decide) ht
  have htMid : t.val = 1 := by
    have htlt := t.isLt
    omega
  have htEq : t = 1 := Fin.ext htMid
  refine ⟨htEq,?_⟩
  intro i hi
  have hti : t ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    rw [htMid] at hv
    rcases hi with h0 | h2
    · exact Nat.one_ne_zero (hv.trans h0)
    · exact (by decide : (1 : Nat) ≠ 2) (hv.trans h2)
  have hO := hOmitted i hi hti
  have hCol := hColumns (F.path i)
    (mem_sdiff.mpr ⟨hPsubset (F.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)),hO⟩)
  have hPart := hSplit i
  have hPC : bareContacts G (J ∩ P) (F.path i) = 1 := by
    rw [hPathContact i hi]
    have hti : t ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      rw [htMid] at hv
      rcases hi with h0 | h2
      · exact Nat.one_ne_zero (hv.trans h0)
      · exact (by decide : (1 : Nat) ≠ 2) (hv.trans h2)
    have hOneNe : (1 : Fin 3) ≠ i := by
      intro h
      exact hti (htEq.trans h)
    simp [htEq,hOneNe]
  have hXC : bareContacts G (J ∩ X) (F.path i) = 1 := by
    rw [hPC] at hPart
    rw [hCol] at hPart
    omega
  have hSub : (J ∩ X).filter (Bare G (F.path i)) ⊆ X.filter (Bare G (F.path i)) :=
    filter_subset_filter (Bare G (F.path i)) (show J ∩ X ⊆ X from inter_subset_right)
  have hEq : (J ∩ X).filter (Bare G (F.path i)) = X.filter (Bare G (F.path i)) := by
    apply eq_of_subset_of_card_le hSub
    change (X.filter (Bare G (F.path i))).card ≤ ((J ∩ X).filter (Bare G (F.path i))).card
    have hxt : (X.filter (Bare G (F.path i))).card = 1 := by simpa [X,bareContacts] using hXEnd i hi
    have hxs : ((J ∩ X).filter (Bare G (F.path i))).card = 1 := by simpa [bareContacts] using hXC
    omega
  intro x hx
  have hxJ : x ∈ J ∩ X := by
    have hx' := mem_filter.mp hx
    have := mem_filter.mpr ⟨hx'.1,hx'.2⟩
    have : x ∈ (J ∩ X).filter (Bare G (F.path i)) := hEq.symm ▸ this
    exact (mem_filter.mp this).1
  have hxX : x ∈ X := (mem_inter.mp hxJ).2
  have hEdge := (mem_filter.mp hx).2
  have hxJoutside : x ∈ (J ∩ X) := hxJ
  rw [hJOutside] at hxJoutside
  exact mem_filter.mpr ⟨hxX,(mem_filter.mp hxJoutside).2⟩

open Classical in
theorem seven_ten_p3_singleton_pair_class_terminal_middle
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k) (p : {d : Fin k // d ≠ F.pathComponent})
    (hPairDistinct : ∀ q : {d : Fin k // d ≠ F.pathComponent}, q.val ≠ p.val →
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) ≠
        (H \ eightTenHighs G H).filter (Bare G (F.isolates q))) :
    ∃ J : Finset (Fin 67), ∃ t : Fin 3,
      G.IsIndepSet J ∧
      J ∩ eightTenHighs G H =
        ({F.path t} : Finset (Fin 67)) ∪ (univ.map F.isolates).erase (F.isolates p) ∧
      J ∩ (H \ eightTenHighs G H) =
        (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) ∧
      (∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) ∧
      t = 1 ∧
      (∀ i : Fin 3, (i.val = 0 ∨ i.val = 2) →
        (H \ eightTenHighs G H).filter (Bare G (F.path i)) ⊆
          (H \ eightTenHighs G H).filter (Bare G (F.isolates p))) := by
  let P := eightTenHighs G H
  let X := H \ P
  let E := univ.map F.path
  let I := univ.map F.isolates
  obtain ⟨J,hJ,hPcard,hpNot,hAtLeast,hPairDisj,hPairEq,hRow,hCols⟩ :=
    seven_ten_p3_isolate_terminal_pair_profile ctx hH hAlpha F p
  have hAll (q : {d : Fin k // d ≠ F.pathComponent}) (hq : q.val ≠ p.val) :
      F.isolates q ∈ J := by
    by_contra hqNot
    have hEq := hPairEq q hq hqNot
    exact hPairDistinct q hq hEq
  have hpI : F.isolates p ∈ I := mem_map.mpr ⟨p,mem_univ _,rfl⟩
  have hJI : J ∩ I = I.erase (F.isolates p) := by
    ext x
    constructor
    · intro hx
      have hxJ := (mem_inter.mp hx).1
      have hxI := (mem_inter.mp hx).2
      obtain ⟨q,_,hqx⟩ := mem_map.mp hxI
      have hqne : q ≠ p := by
        intro hqp
        have hEq : F.isolates p = x := by simpa [hqp] using hqx
        have hpJ : F.isolates p ∈ J := hEq.symm ▸ hxJ
        exact hpNot hpJ
      have hxne : x ≠ F.isolates p := by
        intro hxp
        apply hqne
        apply F.isolates.injective
        calc
          F.isolates q = x := hqx
          _ = F.isolates p := hxp
      exact mem_erase.mpr ⟨hxne,hxI⟩
    · intro hx
      have hxI := (mem_erase.mp hx).2
      have hxne := (mem_erase.mp hx).1
      obtain ⟨q,_,hqx⟩ := mem_map.mp hxI
      have hqne : q ≠ p := by
        intro hqp
        apply hxne
        simpa [hqp] using hqx.symm
      have hqval : q.val ≠ p.val := by
        intro hv
        exact hqne (Subtype.ext hv)
      have hqJ := hAll q hqval
      exact mem_inter.mpr ⟨hqx ▸ hqJ,hxI⟩
  have hEraseCard : (I.erase (F.isolates p)).card = 3 := by
    rw [card_erase_of_mem hpI,F.isolates_card]
  have hParts : J ∩ P = (J ∩ E) ∪ (J ∩ I) := by
    change J ∩ eightTenHighs G H = (J ∩ E) ∪ (J ∩ I)
    rw [F.exhaustive]
    ext x
    simp [E,I]
    tauto
  have hEI : Disjoint (J ∩ E) (J ∩ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.disjoint (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  have hEcard : (J ∩ E).card = 1 := by
    have h := hPcard
    rw [hParts,card_union_of_disjoint hEI,hJI,hEraseCard] at h
    omega
  obtain ⟨x,hxSet⟩ := card_eq_one.mp hEcard
  have hxJE : x ∈ J ∩ E := by rw [hxSet]; simp
  obtain ⟨t,_,htx⟩ := mem_map.mp (mem_inter.mp hxJE).2
  have hJEinj : J ∩ E = {F.path t} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      have hyx : y ∈ ({x} : Finset (Fin 67)) := hxSet ▸ hy
      simpa [← htx] using hyx
    · rw [hEcard]
      simp
  have hJPath : J ∩ P =
      ({F.path t} : Finset (Fin 67)) ∪ I.erase (F.isolates p) := by
    rw [hParts,hJEinj,hJI]
  have hOutside' : J ∩ X = X.filter (Bare G (F.isolates p)) := by
    have hSet : J ∩ X = (J ∩ H) \ P := by
      ext y
      simp [X,P]
      tauto
    rw [hSet,hRow]
  have hXEnd := seven_ten_p3_endpoint_exterior_contact_count F
  have hPathContact (i : Fin 3) (hi : i.val = 0 ∨ i.val = 2) :
      bareContacts G (J ∩ P) (F.path i) = if t = i then 0 else if t.val = 1 then 1 else 0 := by
    exact seven_ten_p3_path_contact_singleton_support F p J t hJPath i hi
  have hMiddle := seven_ten_p3_singleton_terminal_middle F p J t hJPath hOutside' hCols hXEnd hPathContact
  refine ⟨J,t,hJ,?_,hOutside',hCols,hMiddle.1,hMiddle.2⟩
  simpa [P,I] using hJPath

open Classical in
theorem seven_ten_p3_two_singleton_pair_classes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k)
    (p q : {d : Fin k // d ≠ F.pathComponent}) (hpq : p.val ≠ q.val)
    (hpUnique : ∀ r : {d : Fin k // d ≠ F.pathComponent}, r.val ≠ p.val →
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) ≠
        (H \ eightTenHighs G H).filter (Bare G (F.isolates r)))
    (hqUnique : ∀ r : {d : Fin k // d ≠ F.pathComponent}, r.val ≠ q.val →
      (H \ eightTenHighs G H).filter (Bare G (F.isolates q)) ≠
        (H \ eightTenHighs G H).filter (Bare G (F.isolates r))) : False := by
  obtain ⟨Jp,_,_,_,_,hpDisjoint,hpEq,_,_⟩ :=
    seven_ten_p3_isolate_terminal_pair_profile ctx hH hAlpha F p
  have hqSelected : F.isolates q ∈ Jp := by
    by_contra hqNot
    have hqNe : q.val ≠ p.val := Ne.symm hpq
    have heq := hpEq q hqNe hqNot
    exact hpUnique q hqNe heq
  have hPairsDisjoint : Disjoint
      ((H \ eightTenHighs G H).filter (Bare G (F.isolates p)))
      ((H \ eightTenHighs G H).filter (Bare G (F.isolates q))) :=
    hpDisjoint q (Ne.symm hpq) hqSelected
  obtain ⟨Jp2,tp,_,_,_,_,htp,hEndP⟩ :=
    seven_ten_p3_singleton_pair_class_terminal_middle ctx hH hAlpha F p hpUnique
  obtain ⟨Jq2,tq,_,_,_,_,htq,hEndQ⟩ :=
    seven_ten_p3_singleton_pair_class_terminal_middle ctx hH hAlpha F q hqUnique
  have hXEnd := seven_ten_p3_endpoint_exterior_contact_count F
  have hPos : 0 < bareContacts G (H \ eightTenHighs G H) (F.path 0) := by
    have h0 : (0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 2 := Or.inl rfl
    rw [hXEnd 0 h0]
    decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hPos
  have hxX : x ∈ H \ eightTenHighs G H := (mem_filter.mp hx).1
  have hxp : Bare G (F.path 0) x := (mem_filter.mp hx).2
  have hInP : x ∈ (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) :=
    hEndP 0 (Or.inl rfl) (mem_filter.mpr ⟨hxX,hxp⟩)
  have hInQ : x ∈ (H \ eightTenHighs G H).filter (Bare G (F.isolates q)) :=
    hEndQ 0 (Or.inl rfl) (mem_filter.mpr ⟨hxX,hxp⟩)
  exact (Finset.disjoint_left.mp hPairsDisjoint) hInP hInQ

open Classical in
theorem seven_ten_p3_isolate_pair_equal_or_disjoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k)
    (p q : {d : Fin k // d ≠ F.pathComponent}) (hpq : p.val ≠ q.val) :
    (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) =
        (H \ eightTenHighs G H).filter (Bare G (F.isolates q)) ∨
      Disjoint ((H \ eightTenHighs G H).filter (Bare G (F.isolates p)))
        ((H \ eightTenHighs G H).filter (Bare G (F.isolates q))) := by
  obtain ⟨J,_,_,_,_,hDis,hEq,_,_⟩ :=
    seven_ten_p3_isolate_terminal_pair_profile ctx hH hAlpha F p
  by_cases hqJ : F.isolates q ∈ J
  · exact Or.inr (hDis q (Ne.symm hpq) hqJ)
  · exact Or.inl (hEq q (Ne.symm hpq) hqJ)

open Classical in
theorem seven_ten_p3_isolate_pair_class_card_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k) (p : {d : Fin k // d ≠ F.pathComponent}) :
    ((univ.map F.isolates).filter (fun x =>
      (H \ eightTenHighs G H).filter (Bare G x) =
        (H \ eightTenHighs G H).filter (Bare G (F.isolates p)))).card ≤ 2 := by
  let P := eightTenHighs G H
  let X := H \ P
  let I := univ.map F.isolates
  let R (v : Fin 67) := X.filter (Bare G v)
  let Same := I.filter (fun x => R x = R (F.isolates p))
  obtain ⟨J,_,_,hpNot,hAtLeast,hDis,_,_,_⟩ :=
    seven_ten_p3_isolate_terminal_pair_profile ctx hH hAlpha F p
  have hpIn : F.isolates p ∈ P := F.isolates_subset (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hpZero : bareContacts G P (F.isolates p) = 0 := F.isolates_zero p
  have hPairCard := rank_twelve_eight_ten_isolate_neighbor_pair_card hpIn hpZero
  have hSameSub : Same ⊆ I := filter_subset _ _
  have hDisjointTerm : Disjoint (J ∩ I) Same := by
    apply Finset.disjoint_left.mpr
    intro x hxJ hxSame
    have hxJ' := (mem_inter.mp hxJ).1
    have hxI := (mem_inter.mp hxJ).2
    obtain ⟨q,_,hqx⟩ := mem_map.mp hxI
    have hqNe : q.val ≠ p.val := by
      intro hval
      have hqp : q = p := Subtype.ext hval
      have hpJ : F.isolates p ∈ J := by
        have he : F.isolates p = x := by simpa [hqp] using hqx
        exact he.symm ▸ hxJ'
      exact hpNot hpJ
    have hSelectedDis := hDis q hqNe (hqx.symm ▸ hxJ')
    have hSameEq := (mem_filter.mp hxSame).2
    have hRident : R (F.isolates p) = R (F.isolates q) := by
      simpa [R,X,hqx] using hSameEq.symm
    have hSelectedDis' : Disjoint (R (F.isolates p)) (R (F.isolates q)) := by
      simpa [R,X] using hSelectedDis
    have hSelf : Disjoint (R (F.isolates p)) (R (F.isolates p)) := by
      rw [← hRident] at hSelectedDis'
      exact hSelectedDis'
    have hEmpty := (Finset.disjoint_self_iff_empty _).mp hSelf
    have hBad : (R (F.isolates p)).card = 0 := by rw [hEmpty]; simp
    have hPairCard' : (R (F.isolates p)).card = 2 := by simpa [R,X] using hPairCard
    omega
  have hCompLower : 2 ≤ (I \ Same).card := by
    have hSub : J ∩ I ⊆ I \ Same := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,fun h =>
        (Finset.disjoint_left.mp hDisjointTerm hx h).elim⟩
    exact hAtLeast.trans (card_le_card hSub)
  have hCard := card_sdiff_add_card_inter I Same
  rw [inter_eq_right.mpr hSameSub,F.isolates_card] at hCard
  have hSameBound : Same.card ≤ 2 := by omega
  simpa [Same] using hSameBound

open Classical in
theorem seven_ten_p3_four_distinct_isolate_pairs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k)
    (hDistinct : ∀ p q : {d : Fin k // d ≠ F.pathComponent}, p.val ≠ q.val →
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) ≠
        (H \ eightTenHighs G H).filter (Bare G (F.isolates q))) : False := by
  let P := eightTenHighs G H
  let X := H \ P
  let I := univ.map F.isolates
  let S := I.biUnion (fun x => X.filter (Bare G x))
  have hDis (x : Fin 67) (hx : x ∈ I) (y : Fin 67) (hy : y ∈ I) (hxy : x ≠ y) :
      Disjoint (X.filter (Bare G x)) (X.filter (Bare G y)) := by
    obtain ⟨p,_,hpx⟩ := mem_map.mp hx
    obtain ⟨q,_,hqy⟩ := mem_map.mp hy
    have hpq : p.val ≠ q.val := by
      intro h
      apply hxy
      have heq : p = q := Subtype.ext h
      calc
        x = F.isolates p := hpx.symm
        _ = F.isolates q := by rw [heq]
        _ = y := hqy
    rcases seven_ten_p3_isolate_pair_equal_or_disjoint ctx hH hAlpha F p q hpq with heq | hdis
    · exact (False.elim (hDistinct p q hpq heq))
    · simpa [X,hpx,hqy] using hdis
  have hSub : S ⊆ X := by
    intro x hx
    obtain ⟨v,hvI,hxR⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hxR).1
  have hSCard : S.card = 8 := by
    rw [card_biUnion (fun x hx y hy hxy => hDis x hx y hy hxy)]
    have hEach (x : Fin 67) (hx : x ∈ I) : (X.filter (Bare G x)).card = 2 := by
      obtain ⟨p,_,rfl⟩ := mem_map.mp hx
      have hpP := F.isolates_subset (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
      have hpZero := F.isolates_zero p
      simpa [X] using rank_twelve_eight_ten_isolate_neighbor_pair_card hpP hpZero
    have hIcard : I.card = 4 := by simpa [I] using F.isolates_card
    calc
      (∑ x ∈ I, (X.filter (Bare G x)).card) = ∑ x ∈ I, (2 : ℕ) :=
        sum_congr rfl (fun x hx => hEach x hx)
      _ = 8 := by simp [hIcard]
  have hPcard : P.card = 7 := by
    have hEcard : (univ.map F.path).card = 3 := by simp
    rw [show P = univ.map F.path ∪ I from F.exhaustive]
    rw [card_union_of_disjoint F.disjoint,hEcard,F.isolates_card]
  have hPsub : P ⊆ H := filter_subset _ _
  have hXcard : X.card = 6 := by
    have h := card_sdiff_add_card_inter H P
    rw [inter_eq_right.mpr hPsub] at h
    change X.card + P.card = H.card at h
    rw [hPcard,hH] at h
    omega
  have hle := card_le_card hSub
  omega

end Erdos151.Order67.RankTwelveCrossing
