import Order67G11ThreeOrient

/-! The selected vertices cover the active edges at an outsider.
A single active edge uses a leaf or its designated owner. -/
namespace Erdos151.Order67.G11.Three.Four
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v i j x y : Fin 67} {W : Fin 67 → Fin 67 → Prop}

noncomputable def seen (G : SimpleGraph (Fin 67)) (v i x : Fin 67) := (fan G v i).filter (G.Adj x)

def Picks (G : SimpleGraph (Fin 67)) (v : Fin 67) (W : Fin 67 → Fin 67 → Prop)
    (x i : Fin 67) : Prop :=
  i ∈ nonisolatedCommon G v x ∧ ((fan G v i).card ≤ 1 ∨
    2 ≤ (seen G v i x).card ∨ ∃ j ∈ seen G v i x, W i j)

theorem active_sub (G : SimpleGraph (Fin 67)) (v x : Fin 67) :
    nonisolatedCommon G v x ⊆ region G v := by
  intro i hi
  obtain ⟨a,j,b,ij⟩ := mem_nonisolatedCommon.mp hi
  exact mem_region (commonNeighbours_subset_neighbor a) (commonNeighbours_subset_neighbor b) ij

theorem active_step (hi : i ∈ nonisolatedCommon G v x) :
    ∃ j ∈ nonisolatedCommon G v x, G.Adj i j := by
  obtain ⟨a,j,b,ij⟩ := mem_nonisolatedCommon.mp hi
  exact ⟨j,(nonisolated_of_adj_common a b ij).2,ij⟩

theorem active_seen (hj : j ∈ nonisolatedCommon G v x) (ij : G.Adj i j) :
    j ∈ seen G v i x := by
  have h := (mem_nonisolatedCommon.mp hj).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨commonNeighbours_subset_neighbor h,ij⟩,(mem_filter.mp h).2.2⟩

theorem active_neighbor (hi : i ∈ nonisolatedCommon G v x) : i ∈ G.neighborFinset v :=
  commonNeighbours_subset_neighbor (mem_nonisolatedCommon.mp hi).1

theorem active_adj (hi : i ∈ nonisolatedCommon G v x) : G.Adj x i :=
  (mem_filter.mp (mem_nonisolatedCommon.mp hi).1).2.2

theorem Picks.meet (ori : Orientation G v W) (s : (region G v).card ≤ 4)
    (p : Picks G v W x i) (q : Picks G v W y i) :
    (seen G v i x ∩ seen G v i y).Nonempty := by
  have pos {z} (hz : Picks G v W z i) : 1 ≤ (seen G v i z).card := by
    obtain ⟨j,hj,ij⟩ := active_step hz.1
    exact card_pos.mpr ⟨_,active_seen hj ij⟩
  have sx := pos p
  have sy := pos q
  have le := fan_le s (active_neighbor p.1)
  by_contra no
  have dis := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
  have bound := card_le_card (union_subset (show seen G v i x ⊆ fan G v i from filter_subset _ _)
    (show seen G v i y ⊆ fan G v i from filter_subset _ _))
  rw [card_union_of_disjoint dis] at bound
  rcases p.2 with h|h|⟨j,hj,o⟩
  · omega
  · rcases q.2 with k|k|⟨_,_,u⟩
    · omega
    · omega
    · have := ori.small u; omega
  have := ori.small o
  rcases q.2 with k|k|⟨l,hl,o'⟩
  · omega
  · omega
  have := ori.uniq o o'
  subst l
  exact no ⟨_,mem_inter.mpr ⟨hj,hl⟩⟩

theorem Picks.apart (h4 : G.CliqueFree 4) (ori : Orientation G v W) (s : (region G v).card ≤ 4)
    (p : Picks G v W x i) (q : Picks G v W y i) : ¬ G.Adj x y := by
  intro xy
  obtain ⟨j,hj⟩ := p.meet ori s q
  obtain ⟨a,b⟩ := mem_inter.mp hj
  apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨xy,active_adj p.1,active_adj q.1⟩).insert (a:=j) ?_)
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · exact (mem_filter.mp a).2.symm
  · exact (mem_filter.mp b).2.symm
  · exact (mem_filter.mp (mem_filter.mp a).1).2.symm

theorem filled (s : (region G v).card ≤ 4) (all : (nonisolatedCommon G v x).card = 4)
    (hi : i ∈ nonisolatedCommon G v x) : Picks G v W x i := by
  have eq := eq_of_subset_of_card_le (active_sub G v x) (s.trans all.ge)
  have sub : fan G v i ⊆ seen G v i x := by
    intro j hj
    obtain ⟨jv,ij⟩ := mem_filter.mp hj
    exact active_seen (eq.symm ▸ mem_region jv (active_neighbor hi) ij.symm) ij
  have := card_le_card sub
  exact ⟨hi,by by_cases a : (fan G v i).card ≤ 1; exact .inl a; exact .inr (.inl (by omega))⟩

def Plan (G : SimpleGraph (Fin 67)) (v : Fin 67) (W : Fin 67 → Fin 67 → Prop)
    (x : Fin 67) (T : Finset (Fin 67)) : Prop :=
  (∀ i ∈ T, Picks G v W x i) ∧
  (∀ a ∈ nonisolatedCommon G v x, ∀ b ∈ nonisolatedCommon G v x,
    G.Adj a b → a ∈ T ∨ b ∈ T) ∧ 2*T.card ≤ contactU G v x

private theorem three_case {a b c : Fin 67} (h4 : G.CliqueFree 4) (bc : b ≠ c)
    (eq : nonisolatedCommon G v x = {a,b,c}) (ab : G.Adj a b) (ac : G.Adj a c) :
    Plan G v W x {a} := by
  have ha : a ∈ nonisolatedCommon G v x := by simp [eq]
  have hb : b ∈ nonisolatedCommon G v x := by simp [eq]
  have hc : c ∈ nonisolatedCommon G v x := by simp [eq]
  have big : 2 ≤ (seen G v a x).card :=
    one_lt_card.mpr ⟨b,active_seen hb ab,c,active_seen hc ac,bc⟩
  have no : ¬ G.Adj b c := fun e => no_triangle_in_neighborSet G v h4
    (active_neighbor ha) (active_neighbor hb) (active_neighbor hc) ⟨ab,ac,e⟩
  refine ⟨fun i hi => (mem_singleton.mp hi).symm ▸ (show Picks G v W x a from ⟨ha,.inr (.inl big)⟩),?_,?_⟩
  · intro i hi j hj ij
    simp only [eq,mem_insert,mem_singleton] at hi hj
    rw [mem_singleton,mem_singleton]
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact .inl rfl | exact .inr rfl | exact (ij.ne rfl).elim |
        exact (no ij).elim | exact (no ij.symm).elim
  rw [card_singleton,contactU_eq_card_nonisolated]
  exact one_lt_card.mpr ⟨b,hb,c,hc,bc⟩

theorem plan_exists (h4 : G.CliqueFree 4) (s : (region G v).card ≤ 4)
    (ori : Orientation G v W) (x : Fin 67) : ∃ T, Plan G v W x T := by
  let L := nonisolatedCommon G v x
  have bound : L.card ≤ 4 := (card_le_card (active_sub G v x)).trans s
  have one : L.card ≠ 1 := contactU_ne_one G v x
  have eq : contactU G v x = L.card := rfl
  by_cases zero : L.card = 0
  · refine ⟨∅,by simp,?_,by simp⟩
    intro a ha
    exact ((card_eq_zero.mp zero ▸ ha : a ∈ (∅ : Finset (Fin 67))) |> notMem_empty a).elim
  by_cases two : L.card = 2
  · obtain ⟨a,b,ne,e⟩ := card_eq_two.mp two
    have ha : a ∈ L := by simp [e]
    have hb : b ∈ L := by simp [e]
    have ab : G.Adj a b := by
      obtain ⟨j,hj,aj⟩ := active_step ha
      have jj : j ∈ L := hj
      rw [e,mem_insert,mem_singleton] at jj
      exact (jj.resolve_left aj.ne.symm) ▸ aj
    have sel : Picks G v W x a ∨ Picks G v W x b := by
      by_cases la : (fan G v a).card ≤ 1
      · exact .inl ⟨ha,.inl la⟩
      by_cases lb : (fan G v b).card ≤ 1
      · exact .inr ⟨hb,.inl lb⟩
      rcases ori.covers (active_neighbor ha) (active_neighbor hb) ab (by omega) (by omega)
        with h|h
      · exact .inl ⟨ha,.inr (.inr ⟨_,active_seen hb ab,h⟩)⟩
      exact .inr ⟨hb,.inr (.inr ⟨_,active_seen ha ab.symm,h⟩)⟩
    have cover {i j} (p : Picks G v W x i) (e' : L = {i,j}) : Plan G v W x {i} := by
      refine ⟨fun k hk => (mem_singleton.mp hk).symm ▸ p,?_,by rw [eq,two,card_singleton]⟩
      intro u hu w hw uw
      change u ∈ L at hu
      change w ∈ L at hw
      simp only [e',mem_insert,mem_singleton] at hu hw
      simp only [mem_singleton]
      exact hu.imp_right (fun h => hw.resolve_right (fun k => uw.ne (h.trans k.symm)))
    exact sel.elim (fun p => ⟨_,cover p e⟩) (fun p => ⟨_,cover p (e.trans (pair_comm _ _))⟩)
  by_cases three : L.card = 3
  · obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp three
    have ha : a ∈ L := by simp [e]
    have hb : b ∈ L := by simp [e]
    have hc : c ∈ L := by simp [e]
    have touch {i} (hi : i ∈ L) : G.Adj i a ∨ G.Adj i b ∨ G.Adj i c := by
      obtain ⟨j,hj,ij⟩ := active_step hi
      have jj : j ∈ L := hj
      simp only [e,mem_insert,mem_singleton] at jj
      rcases jj with rfl|rfl|rfl <;> tauto
    have la := (touch ha).resolve_left (fun h => h.ne rfl)
    have lb := (touch hb).imp_right (fun h => h.resolve_left (fun g => g.ne rfl))
    have lc := (touch hc).imp_right (fun h => h.resolve_right (fun g => g.ne rfl))
    by_cases edge : G.Adj a b
    · rcases lc with ca|cb
      · exact ⟨_,three_case h4 bc e edge ca.symm⟩
      exact ⟨_,three_case h4 ac (e.trans (insert_comm _ _ _)) edge.symm cb.symm⟩
    have rev : L = {c,a,b} := by
      rw [e]
      ext i
      simp only [mem_insert,mem_singleton]
      tauto
    exact ⟨_,three_case h4 ab rev
      (la.resolve_left edge).symm (lb.resolve_left (fun h => edge h.symm)).symm⟩
  have four : L.card = 4 := by omega
  have miss : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! cl
    exact h4 _ ⟨fun _ hi _ hj n => cl _ hi _ hj n,four⟩
  obtain ⟨a,ha,b,hb,ne,no⟩ := miss
  have sub : ({a,b} : Finset (Fin 67)) ⊆ L :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  refine ⟨L \ {a,b},fun i hi => filled s four (mem_sdiff.mp hi).1,?_,?_⟩
  · intro i hi j hj ij
    simp only [mem_sdiff,mem_insert,mem_singleton]
    by_contra! bad
    rcases bad.1 hi with rfl|rfl <;> rcases bad.2 hj with rfl|rfl <;>
      first | exact (ij.ne rfl).elim | exact (no ij).elim | exact (no ij.symm).elim
  rw [card_sdiff_of_subset sub,card_eq_two.mpr ⟨a,b,ne,rfl⟩,eq,four]

end Erdos151.Order67.G11.Three.Four
