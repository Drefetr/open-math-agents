import Order67ThirteenHighTwelveSevenSpokeP3P2Terminal
import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! The P3 + P2 + two-isolate seven-spoke profile is incompatible with its isolate
   and endpoint terminals. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

private theorem p3p2_flipBare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w,hwy,hwx⟩ => h.2 ⟨w,hwx,hwy⟩⟩

open Classical in
theorem seven_ten_p3_p2_opposite_edge_contacts
    (F : SevenTenP3P2Frame G H k) (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
    (i : Fin 2) (hi : F.edge i ∈ J) :
    let w := F.edge (if i.val = 0 then 1 else 0)
    w ∉ J ∧ bareContacts G (eightTenHighs G H ∩ J) w = 1 := by
  intro w
  have hNot : w ∉ J := by
    intro hw
    have hne : F.edge i ≠ w := by
      intro he
      have hi' := F.edge.injective he
      fin_cases i <;> norm_num at hi'
    have hedge : Bare G (F.edge i) w := by
      dsimp [w]
      fin_cases i <;> simp [F.edge_adjacency,p3p2_flipBare]
    exact hJ hi hw hne hedge.1
  have hFilter : (eightTenHighs G H).filter (Bare G w) = {F.edge i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hIso
      · rcases mem_union.mp hpe with hPath | hEdge
        · obtain ⟨j,_,hjx⟩ := mem_map.mp hPath
          have hb' : Bare G (F.path j) w := p3p2_flipBare (hjx.symm ▸ hb)
          have hwEdge : w ∈ univ.map F.edge := by
            dsimp [w]
            split_ifs with hi0
            · exact mem_map.mpr ⟨1,mem_univ _,rfl⟩
            · exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
          exact (F.separated (F.path j) w (mem_map.mpr ⟨j,mem_univ _,rfl⟩) hwEdge hb').elim
        · obtain ⟨j,_,hjx⟩ := mem_map.mp hEdge
          have hb' : Bare G w (F.edge j) := hjx.symm ▸ hb
          by_cases hji : j = i
          · subst j
            simpa using hjx.symm
          · have hOther : F.edge j = w := by
              dsimp [w]
              fin_cases i <;> fin_cases j <;> simp_all
            subst x
            rw [hOther] at hb'
            exact (G.irrefl hb'.1).elim
      · obtain ⟨q,_,hqx⟩ := mem_map.mp hIso
        have hwIso : w ∈ univ.map F.edge := by
          dsimp [w]
          split_ifs with hi0
          · exact mem_map.mpr ⟨1,mem_univ _,rfl⟩
          · exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
        have hb' : Bare G w (F.isolates q) := hqx.symm ▸ hb
        exact (F.edge_isolates_separated w (F.isolates q) hwIso
          (mem_map.mpr ⟨q,mem_univ _,rfl⟩) hb').elim
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      refine mem_filter.mpr ⟨F.edge_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩),?_⟩
      dsimp [w]
      fin_cases i
      · exact p3p2_flipBare F.edge_adjacency
      · exact F.edge_adjacency
  have hCard : bareContacts G (eightTenHighs G H) w = 1 := by
    change ((eightTenHighs G H).filter (Bare G w)).card = 1
    rw [hFilter]
    simp
  have hInter : eightTenHighs G H ∩ J = J ∩ eightTenHighs G H := inter_comm _ _
  have hSub : (eightTenHighs G H ∩ J).filter (Bare G w) ⊆
      (eightTenHighs G H).filter (Bare G w) := filter_subset_filter _ inter_subset_left
  have hPos : 0 < bareContacts G (eightTenHighs G H ∩ J) w := by
    apply card_pos.mpr
    refine ⟨F.edge i,mem_filter.mpr ⟨mem_inter.mpr ⟨F.edge_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩),hi⟩,
      ?_⟩⟩
    dsimp [w]
    fin_cases i
    · exact p3p2_flipBare F.edge_adjacency
    · exact F.edge_adjacency
  have hle : bareContacts G (eightTenHighs G H ∩ J) w ≤ 1 := by
    have := card_le_card hSub
    change bareContacts G (eightTenHighs G H ∩ J) w ≤ bareContacts G (eightTenHighs G H) w at this
    rw [hCard] at this
    exact this
  exact ⟨hNot, by omega⟩

open Classical in
theorem seven_ten_p3_p2_isolate_terminal_edge_mate
    (F : SevenTenP3P2Frame G H k) (p : {c : Fin k // c ≠ F.pathComponent ∧ c ≠ F.edgeComponent})
    (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hOmit : F.isolates p ∉ J)
    (i : Fin 2) (hi : F.edge i ∈ J)
    (hRow : (J ∩ H) \ eightTenHighs G H =
      (H \ eightTenHighs G H).filter (Bare G (F.isolates p)))
    (hCols : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) :
    ∃ x ∈ H \ eightTenHighs G H,
      Bare G (F.edge (if i.val = 0 then 1 else 0)) x ∧
      x ∈ (H \ eightTenHighs G H).filter (Bare G (F.isolates p)) := by
  let P := eightTenHighs G H
  let X := H \ P
  let w := F.edge (if i.val = 0 then 1 else 0)
  obtain ⟨hwJ,hPContacts⟩ := seven_ten_p3_p2_opposite_edge_contacts F J hJ i hi
  have hwH : w ∈ H := (filter_subset _ _) (F.edge_subset (mem_map.mpr ⟨if i.val = 0 then 1 else 0,mem_univ _,rfl⟩))
  have hCol := hCols w (mem_sdiff.mpr ⟨hwH,hwJ⟩)
  have hPsubset : P ⊆ H := filter_subset _ _
  have hPart := bareContacts_partition (G := G) (I := J ∩ H) (H := P) w
  have hSP : (J ∩ H) ∩ P = P ∩ J := by
    ext x
    constructor
    · intro hx
      rcases mem_inter.mp hx with ⟨hxJH,hxP⟩
      exact mem_inter.mpr ⟨hxP,(mem_inter.mp hxJH).1⟩
    · intro hx
      rcases mem_inter.mp hx with ⟨hxP,hxJ⟩
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxJ,hPsubset hxP⟩,hxP⟩
  have hPContact' : bareContacts G ((J ∩ H) ∩ P) w = 1 := by
    rw [hSP]
    simpa [w,P] using hPContacts
  rw [hRow,hPContact',hCol] at hPart
  change bareContacts G ((H \ P).filter (Bare G (F.isolates p))) w + 1 = 2 at hPart
  have hRPos' : 0 < bareContacts G ((H \ P).filter (Bare G (F.isolates p))) w := by omega
  have hRPos : 0 < bareContacts G (X.filter (Bare G (F.isolates p))) w := by
    simpa [X] using hRPos'
  obtain ⟨x,hx⟩ := card_pos.mp hRPos
  obtain ⟨hxR,hxw⟩ := mem_filter.mp hx
  obtain ⟨hxX,hxp⟩ := mem_filter.mp hxR
  exact ⟨x,hxX,hxw,mem_filter.mpr ⟨hxX,hxp⟩⟩

open Classical in
theorem seven_ten_p3_p2_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3P2Frame G H k) : False := by
  let IsoIdx := {c : Fin k // c ≠ F.pathComponent ∧ c ≠ F.edgeComponent}
  let P := eightTenHighs G H
  let X := H \ P
  have hIsoCard : (univ : Finset IsoIdx).card = 2 := by
    simpa [IsoIdx] using F.isolate_components_card
  have hNonempty : Nonempty IsoIdx := by
    apply Fintype.card_pos_iff.mp
    have hc : 0 < Fintype.card IsoIdx := by
      change 0 < (univ : Finset IsoIdx).card
      rw [hIsoCard]
      decide
    exact hc
  let p : IsoIdx := Classical.choice hNonempty
  obtain ⟨Jp,q,i,hJp,hpOmit,hqp,hqJp,hp0J,hp2J,hpiJ,hRowP,hColsP⟩ :=
    seven_ten_p3_p2_isolate_terminal_support ctx hH hAlpha F p
  obtain ⟨Jq,r,j,hJq,hqOmit,hrq,hrJq,hq0J,hq2J,hqjJ,hRowQ,hColsQ⟩ :=
    seven_ten_p3_p2_isolate_terminal_support ctx hH hAlpha F q
  have hEraseCard : ((univ : Finset IsoIdx).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_univ q),hIsoCard]
  have hpErase : p ∈ (univ : Finset IsoIdx).erase q :=
    mem_erase.mpr ⟨hqp.symm,mem_univ _⟩
  have hrErase : r ∈ (univ : Finset IsoIdx).erase q :=
    mem_erase.mpr ⟨hrq,mem_univ _⟩
  obtain ⟨s,hs⟩ := card_eq_one.mp hEraseCard
  have hps : p = s := by simpa [hs] using hpErase
  have hrs : r = s := by simpa [hs] using hrErase
  have hrp : r = p := hrs.trans hps.symm
  have hpJq : F.isolates p ∈ Jq := by simpa [hrp] using hrJq
  have hpHigh : F.isolates p ∈ P := by
    change F.isolates p ∈ eightTenHighs G H
    rw [F.exhaustive]
    exact mem_union_right _ (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hqHigh : F.isolates q ∈ P := by
    change F.isolates q ∈ eightTenHighs G H
    rw [F.exhaustive]
    exact mem_union_right _ (mem_map.mpr ⟨q,mem_univ _,rfl⟩)
  have hpZero : bareContacts G P (F.isolates p) = 0 := by
    simpa [P] using seven_ten_p3_p2_isolate_zero F p
  have hqZero : bareContacts G P (F.isolates q) = 0 := by
    simpa [P] using seven_ten_p3_p2_isolate_zero F q
  have hPairs := rank_twelve_eight_ten_isolate_pairs hpHigh hqHigh hpZero hqZero hJp
    hRowP hColsP
  have hDisjoint : Disjoint (X.filter (Bare G (F.isolates p)))
      (X.filter (Bare G (F.isolates q))) := by
    simpa [X] using hPairs.1 hqJp
  obtain ⟨x,xX,xBareP,xInP⟩ :=
    seven_ten_p3_p2_isolate_terminal_edge_mate F p Jp hJp hpOmit i hpiJ hRowP hColsP
  obtain ⟨y,yX,yBareQ,yInQ⟩ :=
    seven_ten_p3_p2_isolate_terminal_edge_mate F q Jq hJq hqOmit j hqjJ hRowQ hColsQ
  have hVertexExt := seven_ten_p3_p2_vertex_exterior_contacts F
  obtain ⟨_,hEdgeExt,_⟩ := hVertexExt
  have hEdgeExtCard (t : Fin 2) : (X.filter (Bare G (F.edge t))).card = 1 := by
    simpa [X,bareContacts] using hEdgeExt t
  have hOppDistinct : i ≠ j := by
    intro hij
    subst j
    have hxBare : Bare G (F.edge (if i.val = 0 then 1 else 0)) x := xBareP
    have hyBare : Bare G (F.edge (if i.val = 0 then 1 else 0)) y := by
      simpa using yBareQ
    have hxMem : x ∈ X.filter (Bare G (F.edge (if i.val = 0 then 1 else 0))) :=
      mem_filter.mpr ⟨xX,hxBare⟩
    have hyMem : y ∈ X.filter (Bare G (F.edge (if i.val = 0 then 1 else 0))) :=
      mem_filter.mpr ⟨yX,hyBare⟩
    have hCard := hEdgeExtCard (if i.val = 0 then 1 else 0)
    obtain ⟨z,hz⟩ := card_eq_one.mp hCard
    have hxz : x = z := by rw [hz] at hxMem; simpa using hxMem
    have hyz : y = z := by rw [hz] at hyMem; simpa using hyMem
    have hxy : x = y := hxz.trans hyz.symm
    have hxQ : x ∈ X.filter (Bare G (F.isolates q)) := by simpa [hxy,X] using yInQ
    exact (Finset.disjoint_left.mp hDisjoint) xInP hxQ
  have hMateFor (t : Fin 2) :
      ∃ z ∈ X, Bare G (F.edge t) z ∧
        (z ∈ X.filter (Bare G (F.isolates p)) ∨ z ∈ X.filter (Bare G (F.isolates q))) := by
    fin_cases t <;> fin_cases i <;> fin_cases j
    · exact (hOppDistinct rfl).elim
    · exact ⟨y,yX,by simpa using yBareQ,Or.inr yInQ⟩
    · exact ⟨x,xX,by simpa using xBareP,Or.inl xInP⟩
    · exact (hOppDistinct rfl).elim
    · exact (hOppDistinct rfl).elim
    · exact ⟨x,xX,by simpa using xBareP,Or.inl xInP⟩
    · exact ⟨y,yX,by simpa using yBareQ,Or.inr yInQ⟩
    · exact (hOppDistinct rfl).elim
  obtain ⟨Jl,hJl,hJ4,hIsoAll,⟨ell,hEll⟩,hCenter,hAnchors2,hColsL⟩ :=
    seven_ten_p3_p2_path_endpoint_terminal_center ctx hH hAlpha F
  have hAnchorRow : (Jl ∩ H) \ P ⊆ Jl := fun z hz =>
    (mem_inter.mp (mem_sdiff.mp hz).1).1
  have hpJl : F.isolates p ∈ Jl := hIsoAll
    (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hqJl : F.isolates q ∈ Jl := hIsoAll
    (mem_map.mpr ⟨q,mem_univ _,rfl⟩)
  have hmAnchorJ : ∀ z, z ∈ (Jl ∩ H) \ P → z ∈ Jl := by
    intro z hz
    exact (mem_inter.mp (mem_sdiff.mp hz).1).1
  have hW : let w := F.edge (if ell.val = 0 then 1 else 0)
      w ∉ Jl ∧ bareContacts G (P ∩ Jl) w = 1 := by
    simpa [P] using seven_ten_p3_p2_opposite_edge_contacts F Jl hJl ell hEll
  dsimp at hW
  obtain ⟨hwNot,hPContact⟩ := hW
  have hExteriorZero : bareContacts G ((Jl ∩ H) \ P)
      (F.edge (if ell.val = 0 then 1 else 0)) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    obtain ⟨hzAnchor,hzw⟩ := mem_filter.mp hz
    have hzH : z ∈ H := (mem_inter.mp (mem_sdiff.mp hzAnchor).1).2
    have hzJ : z ∈ Jl := hAnchorRow hzAnchor
    have hIndexMate := hMateFor (if ell.val = 0 then 1 else 0)
    obtain ⟨m,hmX,hmBare,hmPair⟩ := hIndexMate
    have hzM : z = m := by
      have hzMem : z ∈ X.filter (Bare G (F.edge (if ell.val = 0 then 1 else 0))) :=
        mem_filter.mpr ⟨by
          change z ∈ H \ P
          exact mem_sdiff.mpr ⟨hzH,(mem_sdiff.mp hzAnchor).2⟩, hzw⟩
      have hmMem : m ∈ X.filter (Bare G (F.edge (if ell.val = 0 then 1 else 0))) :=
        mem_filter.mpr ⟨hmX,hmBare⟩
      have hCard := hEdgeExtCard (if ell.val = 0 then 1 else 0)
      obtain ⟨u,hu⟩ := card_eq_one.mp hCard
      have hzu : z = u := by rw [hu] at hzMem; simpa using hzMem
      have hmu : m = u := by rw [hu] at hmMem; simpa using hmMem
      exact hzu.trans hmu.symm
    subst z
    rcases hmPair with hmP | hmQ
    · have hmBareP : Bare G (F.isolates p) m := (mem_filter.mp hmP).2
      have hmJ : m ∈ Jl := hmAnchorJ m hzAnchor
      have hmne : F.isolates p ≠ m := by
        intro he
        subst m
        exact G.irrefl hmBareP.1
      exact hJl hpJl hmJ hmne hmBareP.1
    · have hmBareQ : Bare G (F.isolates q) m := (mem_filter.mp hmQ).2
      have hmJ : m ∈ Jl := hmAnchorJ m hzAnchor
      have hmne : F.isolates q ≠ m := by
        intro he
        subst m
        exact G.irrefl hmBareQ.1
      exact hJl hqJl hmJ hmne hmBareQ.1
  have hPart := bareContacts_partition (G := G) (I := Jl ∩ H) (H := P)
    (F.edge (if ell.val = 0 then 1 else 0))
  have hPsubset : P ⊆ H := filter_subset _ _
  have hSplit : (Jl ∩ H) ∩ P = P ∩ Jl := by
    ext z
    constructor
    · intro hz
      rcases mem_inter.mp hz with ⟨hzJH,hzP⟩
      exact mem_inter.mpr ⟨hzP,(mem_inter.mp hzJH).1⟩
    · intro hz
      rcases mem_inter.mp hz with ⟨hzP,hzJ⟩
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hzJ,hPsubset hzP⟩,hzP⟩
  rw [hSplit,hPContact,hColsL _ (mem_sdiff.mpr ⟨
    (filter_subset _ _) (F.edge_subset (mem_map.mpr ⟨if ell.val = 0 then 1 else 0,mem_univ _,rfl⟩)),hwNot⟩)] at hPart
  rw [hExteriorZero] at hPart
  omega

end Erdos151.Order67.RankTwelveCrossing
