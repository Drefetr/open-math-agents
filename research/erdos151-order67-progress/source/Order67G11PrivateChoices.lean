import Order67G11CoreCharge

/-! A non-private outsider of cost four has a repair of size two.
When no bare contact is present, there are at least two different
repairs, obtained by leaving different independent pairs uncovered. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v x y z i j : V} {P : Finset V}

structure OptionPair (G : SimpleGraph V) (v x : V) (P : Finset V) : Prop where
  two : P.card = 2
  required : (G.neighborFinset v).filter (Bare G x) ⊆ P
  touch : ∀ i ∈ P, Bare G x i ∧ i ∈ G.neighborFinset v ∨ i ∈ contactUTarget G v x
  safe : Safe G (insert x (G.neighborFinset v \ P))

noncomputable def options (G : SimpleGraph V) (v x : V) :=
  univ.filter (OptionPair G v x)

theorem option_mem : P ∈ options G v x ↔ OptionPair G v x P := by simp [options]

theorem OptionPair.sub (H : OptionPair G v x P) : P ⊆ G.neighborFinset v := by
  intro i hi
  rcases H.touch i hi with b|m
  · exact b.2
  exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp m).1).2.1

theorem OptionPair.adj (H : OptionPair G v x P) (hi : i ∈ P) : G.Adj x i := by
  rcases H.touch i hi with b|m
  · exact b.1.1
  exact (mem_filter.mp (mem_filter.mp m).1).2.2

private theorem build (h4 : G.CliqueFree 4) (two : P.card = 2)
    (req : (G.neighborFinset v).filter (Bare G x) ⊆ P)
    (sub : P ⊆ (G.neighborFinset v).filter (Bare G x) ∪ contactUTarget G v x)
    (none : ∀ i ∈ contactUTarget G v x \ P, ∀ j ∈ contactUTarget G v x \ P, ¬G.Adj i j) :
    P ∈ options G v x := by
  refine option_mem.mpr ⟨two,req,?_,?_⟩
  · intro i hi
    rcases mem_union.mp (sub hi) with bare|mark
    · exact Or.inl (mem_filter.mp bare).symm
    exact Or.inr mark
  apply safe_insert (safe_subset (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v) sdiff_subset)
  · exact fun i hi b => (mem_sdiff.mp hi).2 (req (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,b⟩))
  rintro a ha b hb ⟨xa,xb,ab⟩
  have left : a ∈ commonNeighbours G v x :=
    mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp ha).1,xa⟩
  have right : b ∈ commonNeighbours G v x :=
    mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1,xb⟩
  exact none a (mem_sdiff.mpr ⟨mem_filter.mpr ⟨left,b,right,ab⟩,(mem_sdiff.mp ha).2⟩)
    b (mem_sdiff.mpr ⟨mem_filter.mpr ⟨right,a,left,ab.symm⟩,(mem_sdiff.mp hb).2⟩) ab

private theorem nonedge_in (h4 : G.CliqueFree 4) (T : Finset V) (sub : T ⊆ G.neighborFinset v)
    (big : 2 < T.card) : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ¬G.Adj i j := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp big
  by_cases a : G.Adj i j
  · by_cases b : G.Adj i k
    · exact ⟨j,hj,k,hk,jk,fun c => no_triangle_in_neighborSet G v h4
        (sub hi) (sub hj) (sub hk) ⟨a,b,c⟩⟩
    exact ⟨i,hi,k,hk,ik,b⟩
  exact ⟨i,hi,j,hj,ij,a⟩

theorem two_choices (h4 : G.CliqueFree 4) (b : contactB G v x = 0)
    (u : (contactUTarget G v x).card = 4) :
    2 ≤ (options G v x).card := by
  let U := contactUTarget G v x
  have sub : U ⊆ G.neighborFinset v := fun _ h =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp h).1).2.1
  have size : U.card = 4 := u
  have pair (a) (ha : a ∈ U) (c) (hc : c ∈ U) (ac : a ≠ c) (no : ¬G.Adj a c) :
      U \ {a,c} ∈ options G v x := by
    have both := insert_subset ha (singleton_subset_iff.mpr hc)
    apply build h4
    · rw [card_sdiff_of_subset both,card_pair ac,size]
    · rw [card_eq_zero.mp b]
      exact empty_subset _
    · exact sdiff_subset.trans subset_union_right
    · change ∀ i ∈ U \ (U \ {a,c}), ∀ j ∈ U \ (U \ {a,c}), ¬G.Adj i j
      have diff : U \ (U \ {a,c}) = {a,c} := by
        ext y
        simp only [mem_sdiff]
        exact ⟨fun h => Classical.byContradiction fun bad => h.2 ⟨h.1,bad⟩,fun h => ⟨both h,fun r => r.2 h⟩⟩
      rw [diff]
      have sym : ¬G.Adj c a := fun h => no h.symm
      simp [no,sym]
  obtain ⟨a,ha,c,hc,ac,no⟩ := nonedge_in h4 U sub (by omega)
  obtain ⟨i,hi,j,hj,ij,ne⟩ := nonedge_in h4 (U.erase a) ((erase_subset _ _).trans sub)
    (by rw [card_erase_of_mem ha,size]; decide)
  obtain ⟨ia,hui⟩ := mem_erase.mp hi
  obtain ⟨ja,huj⟩ := mem_erase.mp hj
  refine one_lt_card.mpr ⟨_,pair a ha c hc ac no,_,pair i hui j huj ij ne,?_⟩
  intro eq
  have : a ∈ U \ {i,j} := mem_sdiff.mpr ⟨ha,by simp [ia.symm,ja.symm]⟩
  rw [← eq] at this
  simp at this

theorem has_option (h4 : G.CliqueFree 4)
    (eq : 2*contactB G v x + contactU G v x = 4) :
    (options G v x).Nonempty := by
  let B := (G.neighborFinset v).filter (Bare G x)
  let U := contactUTarget G v x
  have num : B.card = contactB G v x := rfl
  rw [contactU_eq_target_card] at eq
  change 2*contactB G v x + U.card = 4 at eq
  by_cases zero : contactB G v x = 0
  · exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_choices h4 zero (show U.card = 4 by omega)))
  by_cases full : B.card = 2
  · refine ⟨B,build h4 full Subset.rfl subset_union_left ?_⟩
    rw [show contactUTarget G v x = ∅ from card_eq_zero.mp (show U.card = 0 by omega)]
    simp
  have small : U.card = 2 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have notB : a ∉ B := by
    obtain ⟨_,j,hj,aj⟩ := mem_filter.mp ha
    exact fun h => (mem_filter.mp h).2.2 ⟨j,(mem_filter.mp hj).2.2.symm,aj.symm⟩
  refine ⟨insert a B,build h4 (by rw [card_insert_of_notMem notB]; omega)
    (subset_insert _ _) (insert_subset (mem_union_right _ ha) subset_union_left) ?_⟩
  have one : (U.erase a).card ≤ 1 := by rw [card_erase_of_mem ha,small]
  have sub : U \ insert a B ⊆ U.erase a := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e ▸ mem_insert_self _ _),(mem_sdiff.mp hy).1⟩
  exact fun i hi j hj e => e.ne (card_le_one.mp one i (sub hi) j (sub hj))

#print axioms has_option
#print axioms two_choices
end Erdos151.Order67.G11.PrivatePath
