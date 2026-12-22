import Order67G11ElevenRootFiniteRun

namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {s : State n} {P : Finset V}


theorem forcedZero (good : D.Valid g) {y : V} (hy : y ∈ D.S) (z : Fin n)
    (zero : D.cost y = 0) : Forced D g y z := by
  refine ⟨[],by simp,by simp,zero.symm,by simp [within],?_,by simp⟩
  by_contra! no
  have pos := pos_node good hy (show D.belongs y z = true by simpa using no)
  have := (mem_filter.mp pos).2
  omega

theorem filter_count (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (univ.filter fun i => p i).card := by
  have nd := List.filter_sublist (p:=p) |>.nodup (List.nodup_finRange n)
  have eq : ((List.finRange n).filter p).toFinset = univ.filter fun i => p i := by
    ext i; simp
  rw [←eq,List.toFinset_card_of_nodup nd]

theorem degreeSum_eq (g : Link n) :
    degreeSum g = ∑ i, (univ.filter fun j => g i j).card := by
  simp only [degreeSum,filter_count]
  rw [←List.sum_toFinset _ (List.nodup_finRange n)]
  simp

theorem leftover (D : Data n) :
    D.S \ positive D = D.S.filter fun y => D.cost y = 0 := by
  ext y
  by_cases hy : y ∈ D.S <;> simp [positive,hy]

theorem Run.no_missing (good : D.Valid g) (h : Run D g s (positive D))
    (cover : ∀ i, ∃ y ∈ D.S, D.belongs y i = true) :
    (List.finRange n).any (fun z => s.picked.all fun r => !(r.J.contains z)) = false := by
  apply Bool.eq_false_iff.mpr
  intro fail
  obtain ⟨z,_,miss⟩ := List.any_eq_true.mp fail
  obtain ⟨a,sa,az⟩ := cover z
  have bad := List.all_eq_true.mp miss _ (h.listed a (pos_node good sa az))
  simp [anchor,row,D.nodes_iff,az] at bad

theorem Run.force (good : D.Valid g) (h : Run D g s (positive D)) (y : V) :
    ((List.finRange n).filter (forcedAt g s.twice (anchor D g y))).length ≤
      (univ.filter (Forced D g y)).card := by
  rw [filter_count]
  apply card_le_card
  intro z hz
  have force := (mem_filter.mp hz).2
  simp only [forcedAt,anchor,row,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    Bool.not_eq_true',Bool.eq_false_iff] at force
  obtain ⟨miss,U,hu,⟨len,zero⟩,non⟩ := force
  have nd : U.Nodup := (subset_row hu).nodup (List.filter_sublist.nodup (List.nodup_finRange n))
  refine mem_filter.mpr ⟨mem_univ _,U,nd,(subset_row hu).subset,len,?_,?_,?_⟩
  · intro e he hit
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have pos {a} (mem : a ∈ D.supports e) : a ∈ positive D := by
      obtain ⟨sa,ai,_⟩ := (D.supports_iff _ _).mp mem
      exact pos_node good sa ai
    exact bit_hit (setbit (List.mem_filter.mpr ⟨he,hit⟩))
      (h.twice e he a ha (pos ha) b hb (pos hb) ne) zero
  · simpa [D.nodes_iff] using miss
  · intro i hi
    simpa using List.all_eq_true.mp non i hi

theorem Run.inclusion (good : D.Valid g) (h : Run D g s (positive D)) {i j : Fin n}
    (test : s.picked.all (fun r => !(r.J.contains i) || r.J.contains j) = true) :
    ∀ a ∈ D.S, D.belongs a i = true → D.belongs a j = true := by
  intro a ha ai
  have rowOK := List.all_eq_true.mp test _ (h.listed a (pos_node good ha ai))
  simpa [anchor,row,D.nodes_iff,ai] using rowOK

theorem Run.count (h : Run D g s (positive D)) (size : D.S.card = 11) :
    (D.S \ positive D).card = 11 - s.picked.length := by
  rw [card_sdiff_of_subset (show positive D ⊆ D.S from filter_subset _ _),h.size,size]

theorem Run.unmatched {D : Data 6} {g : Link 6} {s : State 6}
    (good : D.Valid g) (h : Run D g s (positive D)) {W : List (Fin 6)} (nd : W.Nodup)
    (test : unmatchedAt g s.picked W = true) : Unmatched D g := by
  obtain ⟨num,t⟩ := Bool.and_eq_true_iff.mp test
  refine ⟨W.toFinset,by simpa [List.toFinset_card_of_nodup nd] using num,?_⟩
  intro i hi j hj edge
  have b := List.all_eq_true.mp (List.all_eq_true.mp t i (List.mem_finRange i)) j (List.mem_finRange j)
  have a : W.contains i = true := by simpa using hi
  have c : W.contains j = false := by simpa using hj
  simp only [a,c,edge,Bool.not_true,Bool.false_or,Bool.or_eq_true] at b
  exact b.imp (h.inclusion good) (h.inclusion good)

end Erdos151.Order67.G11.PureAnchor.Eleven
