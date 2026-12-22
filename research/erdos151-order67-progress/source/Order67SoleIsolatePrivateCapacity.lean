import Order67DominatingEightPrivate

/-! Capacity of low ordinary-private fibers at a dominating independent eight. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Each anchor in a low independent eight has at most two low ordinary-private
holders. Summing the fibers and using the order-67 private-holder bound leaves
at least four high ordinary-private holders. -/
theorem sole_isolate_private_capacity
    {G : SimpleGraph (Fin 67)} {I H : Finset (Fin 67)} {x : Fin 67}
    (hK4 : G.CliqueFree 4) (hIcard : I.card = 8)
    (hIInd : G.IsIndepSet I) (hIHigh : I ∩ H = ∅)
    (hDom : ∀ y ∉ I, ∃ a ∈ I, G.Adj y a)
    (hCenter : ∀ a ∈ I, G.Adj x a) (hx : x ∉ I)
    (hDegree : ∀ a ∈ I, G.degree a ≤ 13)
    (hLowInd : ∀ S : Finset (Fin 67), S ⊆ univ \ H →
      G.IsIndepSet S → S.card ≤ 8) :
    4 ≤ (((univ \ I).filter (fun y => (I.filter (G.Adj y)).card = 1)).filter
      (fun y => y ∈ H)).card := by
  classical
  let F := (univ \ I).filter (fun y => (I.filter (G.Adj y)).card = 1)
  let L := F.filter (fun y => y ∉ H)
  let Q := F.filter (fun y => y ∈ H)
  let R (a y : Fin 67) := OrdinaryPrivateAt G I a y
  let slot (a : Fin 67) := L.bipartiteAbove R a
  have hHolder (a y : Fin 67) (hy : y ∈ L) (ha : a ∈ I)
      (hay : G.Adj y a) : R a y := by
    refine ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).2, hay, ?_⟩
    intro z hzI hza hAdj
    have hOne := (mem_filter.mp (mem_filter.mp hy).1).2
    have hContact : a ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨ha, hay⟩
    obtain ⟨b, hEq⟩ := card_eq_one.mp hOne
    rw [hEq] at hContact
    have hba : a = b := mem_singleton.mp hContact
    have hzContact : z ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hzI, hAdj⟩
    rw [hEq] at hzContact
    have hzb : z = b := mem_singleton.mp hzContact
    exact hza (hzb.trans hba.symm)
  have hPairAdjacent (a : Fin 67) (ha : a ∈ I) (u v : Fin 67)
      (hu : u ∈ slot a) (hv : v ∈ slot a)
      (hne : u ≠ v) : G.Adj u v := by
    have huR : R a u := (mem_bipartiteAbove R).mp hu |>.2
    have hvR : R a v := (mem_bipartiteAbove R).mp hv |>.2
    by_contra hNot
    have huLow : u ∉ H := (mem_filter.mp (mem_filter.mp hu).1).2
    have hvLow : v ∉ H := (mem_filter.mp (mem_filter.mp hv).1).2
    let S := insert u (insert v (I.erase a))
    have huNotBase : u ∉ I.erase a := by
      intro h
      exact huR.1 (mem_of_mem_erase h)
    have hvNotBase : v ∉ I.erase a := by
      intro h
      exact hvR.1 (mem_of_mem_erase h)
    have hvNotI : v ∉ I := hvR.1
    have huNotInner : u ∉ insert v (I.erase a) := by
      intro h
      rcases mem_insert.mp h with heq | hbase
      · exact hne heq
      · exact huNotBase hbase
    have hSCard : S.card = 9 := by
      dsimp [S]
      rw [card_insert_of_notMem huNotInner, card_insert_of_notMem hvNotBase,
        card_erase_of_mem ha]
      rw [hIcard]
    have hSInd : G.IsIndepSet S := by
      intro s hs t ht hst hAdj
      change s ∈ insert u (insert v (I.erase a)) at hs
      change t ∈ insert u (insert v (I.erase a)) at ht
      rcases mem_insert.mp hs with hsU | hsRest
      · subst s
        rcases mem_insert.mp ht with htU | htRest
        · subst t
          exact hst rfl
        · rcases mem_insert.mp htRest with htV | htBase
          · subst t
            exact hNot hAdj
          · exact huR.2.2 t (mem_of_mem_erase htBase)
              (by intro he; subst t; exact (mem_erase.mp htBase).1 rfl) hAdj
      · rcases mem_insert.mp hsRest with hsV | hsBase
        · subst s
          rcases mem_insert.mp ht with htU | htRest
          · subst t
            exact hNot hAdj.symm
          · rcases mem_insert.mp htRest with htV | htBase
            · subst t
              exact hst rfl
            · exact hvR.2.2 t (mem_of_mem_erase htBase)
                (by intro he; subst t; exact (mem_erase.mp htBase).1 rfl) hAdj
        · rcases mem_insert.mp ht with htU | htRest
          · subst t
            exact huR.2.2 s (mem_of_mem_erase hsBase)
              (by intro he; subst s; exact (mem_erase.mp hsBase).1 rfl) hAdj.symm
          · rcases mem_insert.mp htRest with htV | htBase
            · subst t
              exact hvR.2.2 s (mem_of_mem_erase hsBase)
                (by intro he; subst s; exact (mem_erase.mp hsBase).1 rfl) hAdj.symm
            · have hsI := mem_of_mem_erase hsBase
              have htI := mem_of_mem_erase htBase
              exact hIInd hsI htI hst hAdj
    have hSSub : S ⊆ univ \ H := by
      intro z hz
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, ?_⟩
      change z ∈ insert u (insert v (I.erase a)) at hz
      rcases mem_insert.mp hz with hzU | hzRest
      · subst z
        exact huLow
      · rcases mem_insert.mp hzRest with hzV | hzBase
        · subst z
          exact hvLow
        · have hzI : z ∈ I := mem_of_mem_erase hzBase
          intro hzH
          have hmem : z ∈ I ∩ H := mem_inter.mpr ⟨hzI, hzH⟩
          rw [hIHigh] at hmem
          simp at hmem
    have := hLowInd S hSSub hSInd
    omega
  have hSlotCap (a : Fin 67) (ha : a ∈ I) : (slot a).card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTSub, hTCard⟩ := exists_subset_card_eq (show 3 ≤ (slot a).card by omega)
    have hAdj (y : Fin 67) (hy : y ∈ T) : R a y :=
      ((mem_bipartiteAbove R).mp (hTSub hy)).2
    have hClique : G.IsNClique 3 T := by
      refine ⟨?_, hTCard⟩
      intro u hu v hv hne
      exact hPairAdjacent a ha u v (hTSub hu) (hTSub hv) hne
    exact hK4 _ (hClique.insert (a := a) (fun y hy => (hAdj y hy).2.1.symm))
  have hCount : (∑ a ∈ I, (slot a).card) = L.card := by
    have hOne (y : Fin 67) (hy : y ∈ L) : (I.bipartiteBelow R y).card = 1 := by
      have hyOut : y ∉ I := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      have hyOne := (mem_filter.mp (mem_filter.mp hy).1).2
      obtain ⟨a, ha⟩ := card_eq_one.mp hyOne
      apply card_eq_one.mpr
      refine ⟨a, ?_⟩
      ext b
      simp only [mem_bipartiteBelow, mem_singleton]
      constructor
      · rintro ⟨hbI, _, hby, _⟩
        have hb : b ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hbI, hby⟩
        rw [ha] at hb
        exact mem_singleton.mp hb
      · intro hb
        subst b
        have ha' : a ∈ I.filter (G.Adj y) := by rw [ha]; simp
        refine ⟨(mem_filter.mp ha').1, hyOut, (mem_filter.mp ha').2, ?_⟩
        intro z hz hne hAdj
        have hz' : z ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hz, hAdj⟩
        rw [ha] at hz'
        exact hne (mem_singleton.mp hz')
    calc
      _ = ∑ y ∈ L, (I.bipartiteBelow R y).card := by
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
      _ = ∑ _y ∈ L, (1 : Nat) := by apply sum_congr rfl; intro y hy; exact hOne y hy
      _ = L.card := by simp
  have hLowTotal : L.card ≤ 16 := by
    calc
      L.card = ∑ a ∈ I, (slot a).card := hCount.symm
      _ ≤ ∑ _a ∈ I, (2 : Nat) := sum_le_sum (fun a ha => hSlotCap a ha)
      _ = 16 := by simp [hIcard]
  have hTotal := dominating_eight_private_holders hIcard hIInd hx hDom hCenter hDegree
  have hPartition : L ∪ Q = F := by
    ext y
    simp [L, Q, F]
    tauto
  have hDisjoint : Disjoint L Q := by
    apply Finset.disjoint_left.mpr
    intro y hyL hyQ
    exact (mem_filter.mp hyL).2 ((mem_filter.mp hyQ).2)
  have hCards : F.card = L.card + Q.card := by
    rw [← hPartition, card_union_of_disjoint hDisjoint]
  have hTotal : 20 ≤ F.card := by simpa [F] using hTotal
  have hQ : Q.card ≥ 4 := by omega
  simpa [Q, F] using hQ

end Erdos151.Order67
