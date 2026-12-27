import EffectiveClients

/-! A direct exclusion in the link of an eight. After the other eight
    is removed, a stable set cannot have any exit. Splitting the at most
    three non-neighbours this way contradicts firmness. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H B A : Finset (Fin n)} {y : Fin n}

private theorem same_pair {i j u v : Fin n} (few : B.card ≤ 2)
    (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) (hu : u ∈ B) (hv : v ∈ B) (uv : u ≠ v) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  have eq : ({i,j} : Finset _) = B := eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simpa [ne] using few)
  rw [← eq] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  grind

/-- A nontrivial separation of at most three positions leaves at most
    one unordered pair on the same side. -/
private theorem one_side (few : B.card ≤ 3) (yes : (B ∩ A).Nonempty)
    (no : (B \ A).Nonempty) :
    ∃ C : Finset (Fin n), C.card ≤ 2 ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      (i ∈ A ↔ j ∈ A) → i ∈ C ∧ j ∈ C := by
  have size := card_sdiff_add_card_inter B A
  have := card_pos.mpr yes
  have := card_pos.mpr no
  by_cases lo : (B ∩ A).card ≤ 1
  · refine ⟨B \ A,by omega,?_⟩
    intro i hi j hj ne eq
    have out : i ∉ A := fun h => ne (card_le_one.mp lo _ (mem_inter.mpr ⟨hi,h⟩)
      _ (mem_inter.mpr ⟨hj,eq.mp h⟩))
    exact ⟨mem_sdiff.mpr ⟨hi,out⟩,mem_sdiff.mpr ⟨hj,mt eq.mpr out⟩⟩
  · refine ⟨B ∩ A,by omega,?_⟩
    intro i hi j hj ne eq
    have inside : i ∈ A := by
      by_contra out
      exact ne (card_le_one.mp (by omega : (B \ A).card ≤ 1) _
        (mem_sdiff.mpr ⟨hi,out⟩) _ (mem_sdiff.mpr ⟨hj,mt eq.mpr out⟩))
    exact ⟨mem_inter.mpr ⟨hi,inside⟩,mem_inter.mpr ⟨hj,eq.mp inside⟩⟩

theorem link_exclusion (free : Erdos151.Order67.WitnessCore.TriangleFreeOn
      (toOrderGraph Q) (· ∈ H)) (two : TwoIn Q H) (hard : Firm Q H)
    (hy : y ∈ H) (dy : Q.degree y = 8) (size : H.card = 8)
    (top : ∀ i ∈ H, Q.degree i ≤ 10) (many : 4 ≤ degIn Q H y)
    (sees : ∀ i ∈ H, Q.degree i = 10 → Q.Adj y i) : ¬ Survives Q H := by
  let S := H.filter (Q.Adj y)
  let B := (H \ S).erase y
  have few : B.card ≤ 3 := by
    have mem : y ∈ H \ S := mem_sdiff.mpr ⟨hy,fun h => Q.irrefl (mem_filter.mp h).2⟩
    have := card_sdiff_add_card_eq_card (show S ⊆ H from filter_subset _ _)
    change 4 ≤ S.card at many
    unfold B
    rw [card_erase_of_mem mem]
    omega
  have other (i) (hi : i ∈ S) : ∃ j ∈ B, Q.Adj i j := by
    obtain ⟨mem,e⟩ := mem_filter.mp hi
    obtain ⟨u,hu,v,hv,ne,iu,iv⟩ := two_iff.mp (two i mem)
    obtain ⟨j,hj,ij,off⟩ : ∃ j ∈ H, Q.Adj i j ∧ j ≠ y := by
      by_cases h : u = y
      · exact ⟨v,hv,iv,h ▸ ne.symm⟩
      · exact ⟨u,hu,iu,h⟩
    exact ⟨j,mem_erase.mpr ⟨off,mem_sdiff.mpr ⟨hj,fun h => free y i j hy mem hj
      ⟨e,ij,(mem_filter.mp h).2.symm⟩⟩⟩,ij⟩
  intro surv
  have pos : 0 < S.card := lt_of_lt_of_le (by decide : 0 < 4) many
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨v,hv,_⟩ := other i hi
  obtain ⟨A,s,⟨a,ha⟩,miss⟩ := surv v (mem_sdiff.mp (mem_erase.mp hv).2).1
  have outside : y ∉ A := by
    intro h
    have := s.pay y h
    unfold wt at this
    omega
  have closed (i) (hi : i ∈ A) (j) (hj : j ∈ B) (ij : Q.Adj i j) : j ∈ A := by
    by_contra out
    have pay := s.pay i hi
    unfold wt at pay
    have mem := mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_erase.mp hj).2).1,out⟩
    have one : 0 < degIn Q (H \ A) i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem,ij⟩⟩
    have := top i (s.sub hi)
    have adj := sees i (s.sub hi) (by omega)
    have := two_iff.mpr ⟨j,mem,y,mem_sdiff.mpr ⟨hy,outside⟩,
      (mem_erase.mp hj).1,ij,adj.symm⟩
    omega
  have hit : (B ∩ A).Nonempty := by
    by_cases h : a ∈ S
    · obtain ⟨j,hj,e⟩ := other a h
      exact ⟨j,mem_inter.mpr ⟨hj,closed a ha j hj e⟩⟩
    · exact ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨fun eq => outside (eq ▸ ha),
        mem_sdiff.mpr ⟨s.sub ha,h⟩⟩,ha⟩⟩
  obtain ⟨C,cap,pair⟩ := one_side few hit ⟨v,mem_sdiff.mpr ⟨hv,miss⟩⟩
  let paint (i : Fin n) := decide (Q.Adj y i)
  have mono (i j) (hi : i ∈ H) (hj : j ∈ H) (e : Q.Adj i j) (eq : paint i = paint j) :
      i ∈ C ∧ j ∈ C := by
    have same : Q.Adj y i ↔ Q.Adj y j := decide_eq_decide.mp eq
    have ni : ¬ Q.Adj y i := fun h => free y i j hy hi hj ⟨h,e,(same.mp h).symm⟩
    have nj := mt same.mpr ni
    have bi : i ∈ B := mem_erase.mpr ⟨fun h => nj (h ▸ e),
      mem_sdiff.mpr ⟨hi,fun h => ni (mem_filter.mp h).2⟩⟩
    have bj : j ∈ B := mem_erase.mpr ⟨fun h => ni (h ▸ e.symm),
      mem_sdiff.mpr ⟨hj,fun h => nj (mem_filter.mp h).2⟩⟩
    exact pair i bi j bj e.ne ⟨fun h => closed i h j bj e,fun h => closed j h i bi e.symm⟩
  apply hard
  refine ⟨paint,?_⟩
  intro i j u w hi hj e eq hu hw f eq'
  obtain ⟨a,b⟩ := mono i j hi hj e eq
  obtain ⟨c,d⟩ := mono u w hu hw f eq'
  exact same_pair cap a b (show Q.Adj i j from e).ne c d (show Q.Adj u w from f).ne

variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

private theorem ten_neighbours (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R) (da : R.degree a = 8) :
    4 ≤ (large R (R.neighborFinset a)).card ∧
      large R (R.neighborFinset a) ⊆ allTens R := by
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide)) a
  refine ⟨four_tens k m da top (eight_survives k m thin da ok),?_⟩
  intro i hi
  obtain ⟨mem,lo⟩ := mem_filter.mp hi
  have pos := neighbors_in R a mem
  exact mem_filter.mpr ⟨pos,le_antisymm (top i pos) lo⟩

/-- With exactly four tens, every eight sees them all. Two adjacent
    eights would force the forbidden configuration in the first link. -/
theorem four_no_eight (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R)
    (da : R.degree a = 8) (count : (allTens R).card = 4) :
    lights R (R.neighborFinset a) = ∅ := by
  have all (x) (dx : R.degree x = 8) : allTens R ⊆ R.neighborFinset x := by
    obtain ⟨many,sub⟩ := ten_neighbours k m top thin dx
    rw [← eq_of_subset_of_card_le sub (count.le.trans many)]
    exact filter_subset _ _
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨here,db⟩ := mem_filter.mp hb
  have ha := member ((mem_neighborFinset _ _ _).mp here)
  have sees (i) (hi : i ∈ R.neighborFinset a) (d : R.degree i = 10) : R.Adj b i :=
    (mem_neighborFinset _ _ _).mp (all b db (mem_filter.mpr ⟨neighbors_in R a hi,d⟩))
  have many : 4 ≤ degIn R (R.neighborFinset a) b := by
    rw [← count]
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨all a da hi,(mem_neighborFinset _ _ _).mp (all b db hi)⟩
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide)) a
  exact link_exclusion (tf_link k (Subset.refl _)) (two_link m a) (hard_link m ha)
    here db ((card_neighborFinset_eq_degree ..).trans da)
    (fun i hi => top _ (neighbors_in R a hi)) many sees (eight_survives k m thin da ok)

theorem link_bound (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R)
    (small : R.edgeFinset.card ≤ 107) (da : R.degree a = 8) :
    (lights R (R.neighborFinset a)).card + 8 ≤ 2*(allTens R).card := by
  obtain ⟨lo,sub⟩ := ten_neighbours k m top thin da
  have := lo.trans (card_le_card sub)
  by_cases four : (allTens R).card = 4
  · rw [four_no_eight k m top thin da four,card_empty,four]
  · have := client_bound k m top thin small da
    omega

#print axioms link_exclusion
#print axioms four_no_eight
#print axioms link_bound
end
end Erdos151.Adaptive.Intrinsic
