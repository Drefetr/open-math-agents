import Order67ElevenAnchorUniqueCaps
import Order67TenAnchorTightLinks

/-! One size-one and two size-two links cannot dominate a five-vertex residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem one_two_two_large_link {α : Type*} [DecidableEq α] (R A B C : Finset α)
    (hSize : R.card = 5) (hCover : R ⊆ (A ∪ B) ∪ C)
    (hUnique : (R \ (B ∪ C)).card ≤ 2) (hB : B.card ≤ 2) (hC : C.card ≤ 2)
    (hRepeatB : B.card = 2 → B ⊆ A ∨ B ⊆ C)
    (hRepeatC : C.card = 2 → C ⊆ A ∨ C ⊆ B) : 4 ≤ A.card := by
  have subUnion (x : Finset α) : R ⊆ (R \ x) ∪ x := fun v hv => by
    by_cases hx : v ∈ x
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hx⟩)
  have three : 3 ≤ (B ∪ C).card := by
    have h := (card_le_card (subUnion (B ∪ C))).trans (card_union_le _ _)
    omega
  have inA (P Q : Finset α) (hQ : Q.card ≤ 2) (hu : 3 ≤ (P ∪ Q).card)
      (hR : P ⊆ A ∨ P ⊆ Q) : P ⊆ A := by
    apply hR.resolve_right
    intro h
    rw [union_eq_right.mpr h] at hu
    omega
  have casePair (P Q : Finset α) (hP : P ⊆ A) (hQ : Q.card ≤ 2)
      (hOther : Q.card = 2 → Q ⊆ A) (hSub : R ⊆ (A ∪ P) ∪ Q) : 4 ≤ A.card := by
    rw [union_eq_left.mpr hP] at hSub
    by_cases hh : Q.card = 2
    · rw [union_eq_left.mpr (hOther hh)] at hSub
      have := card_le_card hSub
      omega
    · have := (card_le_card hSub).trans (card_union_le _ _)
      omega
  have hbA (h : B.card = 2) := inA B C hC three (hRepeatB h)
  have hcA (h : C.card = 2) := inA C B hB (union_comm B C ▸ three) (hRepeatC h)
  by_cases b : B.card = 2
  · exact casePair B C (hbA b) hC hcA hCover
  · have h := card_union_le B C
    have c : C.card = 2 := by omega
    apply casePair C B (hcA c) hB hbA
    simpa only [union_right_comm] using hCover

open Classical in
private theorem one_link_with_unique_lt_four {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {a : Fin 67} (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I)
    (hp : (privateGroup (G := G) I a).card = 1)
    (hu : (ordinaryUnique (G := G) I (residue (G := G) I) a).Nonempty) :
    (tenAnchorLink (G := G) I a).card < 4 := by
  classical
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let A := tenAnchorLink (G := G) I a
  let T := A \ U
  have hU : U ⊆ A := by
    intro x hx
    obtain ⟨hr, hn⟩ := mem_filter.mp hx
    have h : a ∈ ordinaryNeighbors (G := G) I x := by rw [hn]; simp
    exact mem_filter.mpr ⟨hr, (mem_ordinaryNeighbors.mp h).2.symm⟩
  have hCard : T.card + U.card = A.card := card_sdiff_add_card_eq_card hU
  have hPos : 0 < U.card := card_pos.mpr hu
  have hCap : U.card ≤ 2 := eleven_anchor_unique_le_two hG hLocal ha
  by_contra! hLarge
  change 4 ≤ A.card at hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
  have budget (J : Finset (Fin 67)) (sub : J ⊆ T) (ind : G.IsIndepSet J) :
      J.card + 1 + U.card ≤ 3 := by
    have h := eleven_anchor_link_unique_budget hG hNo hI hSize ha sub ind
    rwa [hp] at h
  have hOne := budget {v} (singleton_subset_iff.mpr hv) (by simp)
  simp only [card_singleton] at hOne
  have hThree : 3 ≤ T.card := by omega
  have notPairwise : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! all
    obtain ⟨S,hST,hS⟩ := exists_subset_card_eq hThree
    have clique : G.IsNClique 3 S := ⟨fun x hx y hy hne => all x (hST hx) y (hST hy) hne, hS⟩
    exact ten_anchor_link_triangle_free (I := I) (a := a) hG
      (coe_subset.mpr (hST.trans sdiff_subset)) clique
  obtain ⟨x,hx,y,hy,hne,hMiss⟩ := notPairwise
  have ind : G.IsIndepSet ({x,y} : Finset (Fin 67)) := by
    intro u hu w hw _ hEdge
    simp only [mem_coe, mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact G.irrefl hEdge
    · exact hMiss hEdge
    · exact hMiss hEdge.symm
    · exact G.irrefl hEdge
  have h := budget {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) ind
  rw [card_pair hne] at h
  omega

open Classical in
theorem eleven_anchor_one_two_two_links_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a b c : Fin 67}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hab : a ≠ b) (hac : a ≠ c)
    (hpA : (privateGroup (G := G) I a).card = 1)
    (hpB : (privateGroup (G := G) I b).card = 2) (hpC : (privateGroup (G := G) I c).card = 2)
    (only : ∀ x ∈ residue (G := G) I, ∀ t ∈ I, G.Adj x t → t = a ∨ t = b ∨ t = c) : False := by
  classical
  let R := residue (G := G) I
  let L := tenAnchorLink (G := G) I
  let U := ordinaryUnique (G := G) I R a
  have cover : R ⊆ (L a ∪ L b) ∪ L c := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hm : x ∈ L t := mem_filter.mpr ⟨hx,hxt.symm⟩
    rcases only x hx t ht hxt with rfl | rfl | rfl <;> simp [hm]
  have uniqueEq : U = R \ (L b ∪ L c) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR,heq⟩ := mem_filter.mp hx
      apply mem_sdiff.mpr ⟨hxR,?_⟩
      intro hm
      have alone (t : Fin 67) (ht : t ∈ I) (h : x ∈ L t) : t = a := by
        have hn := mem_ordinaryNeighbors.mpr ⟨ht,(mem_filter.mp h).2.symm⟩
        simpa only [heq,mem_singleton] using hn
      exact (mem_union.mp hm).elim (fun h => hab (alone b hb h).symm) (fun h => hac (alone c hc h).symm)
    · intro hx
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
      have alone (t : Fin 67) (ht : t ∈ I) (hadj : G.Adj x t) : t = a := by
        have hm : x ∈ L t := mem_filter.mpr ⟨hr,hadj.symm⟩
        rcases only x hr t ht hadj with h | rfl | rfl
        · exact h
        · exact False.elim (hn (mem_union_left _ hm))
        · exact False.elim (hn (mem_union_right _ hm))
      obtain ⟨t,ht,hxt⟩ := hLocal.1 x (mem_residue.mp hr).1
      have ha' := alone t ht hxt
      subst t
      refine mem_filter.mpr ⟨hr,?_⟩
      ext q
      simp only [mem_ordinaryNeighbors,mem_singleton]
      exact ⟨fun ⟨hq,hxq⟩ => alone q hq hxq, fun eq => eq.symm ▸ ⟨ha,hxt⟩⟩
  have capB : (L b).card ≤ 2 := (eleven_anchor_link_caps hG hNo hI hSize hb).2.2.1 hpB
  have capC : (L c).card ≤ 2 := (eleven_anchor_link_caps hG hNo hI hSize hc).2.2.1 hpC
  have hSum : (R \ (L b ∪ L c)).card + (L b ∪ L c).card = R.card :=
    card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hUnion := (card_union_le (L b) (L c)).trans (Nat.add_le_add capB capC)
  have hNon : U.Nonempty := by
    rw [uniqueEq, ← card_pos]
    change R.card = 5 at hFive
    omega
  have hLess := one_link_with_unique_lt_four hG hNo hI hLocal hSize ha hpA hNon
  have hUnique : (R \ (L b ∪ L c)).card ≤ 2 := uniqueEq ▸ eleven_anchor_unique_le_two hG hLocal ha
  have repeatedLink (t : Fin 67) (ht : t ∈ I) (hp : (privateGroup (G := G) I t).card = 2)
      (hy : (L t).card = 2) : ∃ d ∈ I.erase t, L t ⊆ L d ∧ (d = a ∨ d = b ∨ d = c) := by
    obtain ⟨x,y,hxy,hPair⟩ := card_eq_two.mp hy
    have hx : x ∈ L t := hPair ▸ (by simp)
    have hy : y ∈ L t := hPair ▸ (by simp)
    have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) t hx
    have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) t hy
    have split := local_anchor_near_saturated_untouched_pair hNo hI ht (by omega) hxT hyT hxy
    obtain ⟨d,hd,hxd,hyd⟩ := split.resolve_left
      (fun bare => bare.2 ⟨t,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩)
    refine ⟨d,hd,?_,only x (mem_filter.mp hx).1 d (mem_of_mem_erase hd) hxd⟩
    rw [hPair]
    exact insert_subset (mem_filter.mpr ⟨(mem_filter.mp hx).1,hxd.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hy).1,hyd.symm⟩))
  have hLarge := one_two_two_large_link R (L a) (L b) (L c) hFive cover hUnique capB capC
    (fun hp => by
      obtain ⟨d,hd,hSub,h⟩ := repeatedLink b hb hpB hp
      rcases h with rfl | rfl | rfl
      · exact Or.inl hSub
      · exact False.elim ((mem_erase.mp hd).1 rfl)
      · exact Or.inr hSub)
    (fun hp => by
      obtain ⟨d,hd,hSub,h⟩ := repeatedLink c hc hpC hp
      rcases h with rfl | rfl | rfl
      · exact Or.inl hSub
      · exact Or.inr hSub
      · exact False.elim ((mem_erase.mp hd).1 rfl))
  exact (Nat.not_lt_of_ge hLarge) hLess

open Classical in
theorem eleven_anchor_five_one_two_two_profile_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5)
    (hOnes : (I.filter fun a => (privateGroup (G := G) I a).card = 1).card = 1)
    (hTwos : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 2)
    (hThrees : (I.filter fun a => (privateGroup (G := G) I a).card = 3).card = 8) : False := by
  classical
  let p := fun a => (privateGroup (G := G) I a).card
  let N := I.filter fun a => p a ≠ 3
  let O := I.filter fun a => p a = 1
  let T := I.filter fun a => p a = 2
  change O.card = 1 at hOnes
  change T.card = 2 at hTwos
  have hN : N.card = 3 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 3)
    change (I.filter fun a => p a = 3).card + N.card = I.card at h
    change (I.filter fun a => p a = 3).card = 8 at hThrees
    omega
  have sub : O ∪ T ⊆ N := by
    intro x hx
    rcases mem_union.mp hx with ho | ht
    · obtain ⟨h,hp⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨h, by change p x = 1 at hp; omega⟩
    · obtain ⟨h,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨h, by change p x = 2 at hp; omega⟩
  have dis : Disjoint O T := Finset.disjoint_left.mpr fun x ho ht => by
    have h1 : p x = 1 := (mem_filter.mp ho).2
    have h2 : p x = 2 := (mem_filter.mp ht).2
    omega
  have fill : O ∪ T = N := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis]; omega)
  obtain ⟨a,hOA⟩ := card_eq_one.mp hOnes
  obtain ⟨b,c,hbc,hT⟩ := card_eq_two.mp hTwos
  have ha : a ∈ O := hOA.symm ▸ (by simp)
  have hb : b ∈ T := hT.symm ▸ (by simp)
  have hc : c ∈ T := hT.symm ▸ (by simp)
  apply eleven_anchor_one_two_two_links_impossible hG hNo hI hLocal hSize hFive
    (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hc).1
    (fun eq => Finset.disjoint_left.mp dis ha (eq.symm ▸ hb))
    (fun eq => Finset.disjoint_left.mp dis ha (eq.symm ▸ hc))
    (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2
  intro x hx t ht hxt
  by_cases h3 : p t = 3
  · have empty := (eleven_anchor_link_caps hG hNo hI hSize ht).2.2.2 h3
    have hl : x ∈ tenAnchorLink (G := G) I t := mem_filter.mpr ⟨hx,hxt.symm⟩
    have := card_pos.mpr ⟨x,hl⟩
    omega
  · have hm : t ∈ N := mem_filter.mpr ⟨ht,h3⟩
    rw [← fill, hOA, hT, mem_union, mem_singleton, mem_insert, mem_singleton] at hm
    exact hm

end Erdos151.Order67
