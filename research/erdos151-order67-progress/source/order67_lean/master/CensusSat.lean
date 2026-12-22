import order67_lean.master.CensusChild

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

def addEdgeGraph {m : Nat} (X : Graph (Fin m)) (i j : Fin m) (hij : i ≠ j) : Graph (Fin m) where
  adj x y := X.adj x y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i)
  symm := by
    intro x y h
    rcases h with h | ⟨e1,e2⟩ | ⟨e1,e2⟩
    · exact Or.inl (X.symm h)
    · exact Or.inr (Or.inr ⟨e2,e1⟩)
    · exact Or.inr (Or.inl ⟨e2,e1⟩)
  loopless := by
    intro x h
    rcases h with h | ⟨e1,e2⟩ | ⟨e1,e2⟩
    · exact X.loopless x h
    · exact hij (e1.symm.trans e2)
    · exact hij (e2.symm.trans e1)

theorem addAdj_not_refl {m} {X : Graph (Fin m)} {i j : Fin m} {hij : i ≠ j}
    {x y : Fin m} (h : (addEdgeGraph X i j hij).adj x y) : x ≠ y := by
  intro e; subst y
  exact (addEdgeGraph X i j hij).loopless x h

theorem addAdj_of_not_new {m} {X : Graph (Fin m)} {i j : Fin m} {hij : i ≠ j}
    {x y : Fin m} (h : (addEdgeGraph X i j hij).adj x y)
    (h1 : ¬(x = i ∧ y = j)) (h2 : ¬(x = j ∧ y = i)) : X.adj x y := by
  rcases h with e | e | e
  · exact e
  · exact (h1 e).elim
  · exact (h2 e).elim

theorem common_of_clique_Y {m} {X : Graph (Fin m)} {i j : Fin m} {hij : i ≠ j}
    {x y r s : Fin m}
    (hxy : (addEdgeGraph X i j hij).adj x y) (hnotxy : ¬X.adj x y)
    (hxr : (addEdgeGraph X i j hij).adj x r)
    (hyr : (addEdgeGraph X i j hij).adj y r)
    (hxs : (addEdgeGraph X i j hij).adj x s)
    (hys : (addEdgeGraph X i j hij).adj y s)
    (hrs : (addEdgeGraph X i j hij).adj r s)
    (hxr_ne : x ≠ r) (hyr_ne : y ≠ r) (hxs_ne : x ≠ s) (hys_ne : y ≠ s)
    (hrs_ne : r ≠ s) :
    ∃ p q, X.adj i p ∧ X.adj j p ∧ X.adj i q ∧ X.adj j q ∧ X.adj p q := by
  have hnew : (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
    rcases hxy with h | h | h
    · exact (hnotxy h).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hnew with ⟨hxi, hyj⟩ | ⟨hxj, hyi⟩
  · subst x; subst y
    have hxrX : X.adj i r := by
      apply addAdj_of_not_new hxr
      · rintro ⟨_,e⟩; exact hyr_ne e.symm
      · rintro ⟨e,_⟩; exact hij e
    have hyrX : X.adj j r := by
      apply addAdj_of_not_new hyr
      · rintro ⟨e,_⟩; exact hij e.symm
      · rintro ⟨_,e⟩; exact hxr_ne e.symm
    have hxsX : X.adj i s := by
      apply addAdj_of_not_new hxs
      · rintro ⟨_,e⟩; exact hys_ne e.symm
      · rintro ⟨e,_⟩; exact hij e
    have hysX : X.adj j s := by
      apply addAdj_of_not_new hys
      · rintro ⟨e,_⟩; exact hij e.symm
      · rintro ⟨_,e⟩; exact hxs_ne e.symm
    have hrsX : X.adj r s := by
      apply addAdj_of_not_new hrs
      · rintro ⟨e,_⟩; exact hxr_ne e.symm
      · rintro ⟨e,_⟩; exact hyr_ne e.symm
    exact ⟨r, s, hxrX, hyrX, hxsX, hysX, hrsX⟩
  · subst x; subst y
    -- now x has been replaced by j and y by i
    have hirX : X.adj i r := by
      apply addAdj_of_not_new hyr
      · rintro ⟨_,e⟩; exact hxr_ne e.symm
      · rintro ⟨e,_⟩; exact hij e
    have hjrX : X.adj j r := by
      apply addAdj_of_not_new hxr
      · rintro ⟨e,_⟩; exact hij e.symm
      · rintro ⟨_,e⟩; exact hyr_ne e.symm
    have hisX : X.adj i s := by
      apply addAdj_of_not_new hys
      · rintro ⟨_,e⟩; exact hxs_ne e.symm
      · rintro ⟨e,_⟩; exact hij e
    have hjsX : X.adj j s := by
      apply addAdj_of_not_new hxs
      · rintro ⟨e,_⟩; exact hij e.symm
      · rintro ⟨_,e⟩; exact hys_ne e.symm
    have hrsX : X.adj r s := by
      apply addAdj_of_not_new hrs
      · rintro ⟨e,_⟩; exact hyr_ne e.symm
      · rintro ⟨e,_⟩; exact hxr_ne e.symm
    exact ⟨r, s, hirX, hjrX, hisX, hjsX, hrsX⟩

theorem addEdge_k4free {m} {X : Graph (Fin m)} {i j : Fin m} (hij : i ≠ j)
    (hk : K4Free X)
    (hno : ¬ ∃ p q, X.adj i p ∧ X.adj j p ∧ X.adj i q ∧ X.adj j q ∧ X.adj p q) :
    K4Free (addEdgeGraph X i j hij) := by
  let Y := addEdgeGraph X i j hij
  intro v a b c hva hvb hvc tri
  have hab : Y.adj a b := tri.1
  have hbc : Y.adj b c := tri.2.1
  have hca : Y.adj c a := tri.2.2
  have hYloop : ∀ x y, Y.adj x y → x ≠ y := fun _ _ h => addAdj_not_refl h
  have vna : v ≠ a := hYloop v a hva
  have vnb : v ≠ b := hYloop v b hvb
  have vnc : v ≠ c := hYloop v c hvc
  have anb : a ≠ b := hYloop a b hab
  have anc : a ≠ c := hYloop a c (Y.symm hca)
  have bnc : b ≠ c := hYloop b c hbc
  by_cases h1 : X.adj v a
  · by_cases h2 : X.adj v b
    · by_cases h3 : X.adj v c
      · by_cases h4 : X.adj a b
        · by_cases h5 : X.adj b c
          · by_cases h6 : X.adj c a
            · exact hk v a b c h1 h2 h3 ⟨h4,h5,h6⟩
            · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
                (x:=c) (y:=a) (r:=v) (s:=b) hca h6
                (Y.symm hvc) (Y.symm hva) (Y.symm hbc) hab hvb
                vnc.symm vna.symm bnc.symm anb vnb)
          · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
              (x:=b) (y:=c) (r:=v) (s:=a) hbc h5
              (Y.symm hvb) (Y.symm hvc) (Y.symm hab) hca hva
              vnb.symm vnc.symm anb.symm anc.symm vna)
        · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
            (x:=a) (y:=b) (r:=v) (s:=c) hab h4
            (Y.symm hva) (Y.symm hvb) (Y.symm hca) hbc hvc
            vna.symm vnb.symm anc bnc vnc)
      · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
          (x:=v) (y:=c) (r:=a) (s:=b) hvc h3
          hva hca hvb (Y.symm hbc) hab
          vna anc.symm vnb bnc.symm anb)
    · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
        (x:=v) (y:=b) (r:=a) (s:=c) hvb h2
        hva (Y.symm hab) hvc hbc (Y.symm hca)
        vna anb.symm vnc bnc anc)
  · exact hno (common_of_clique_Y (X:=X) (i:=i) (j:=j) (hij:=hij)
      (x:=v) (y:=a) (r:=b) (s:=c) hva h1
      hvb hab hvc (Y.symm hca) hbc
      vnb anb vnc anc bnc)

theorem saturated_common {m : Nat} {X : Graph (Fin m)} (sat : Saturated X)
    {i j : Fin m} (hij : i ≠ j) (hnot : ¬ X.adj i j) :
    ∃ p q, X.adj i p ∧ X.adj j p ∧ X.adj i q ∧ X.adj j q ∧ X.adj p q := by
  apply Classical.byContradiction
  intro hno
  have hk4 := addEdge_k4free hij sat.1 hno
  have sub := sat.2 (addEdgeGraph X i j hij) hk4 (fun _ _ h => Or.inl h)
  have e : (addEdgeGraph X i j hij).adj i j := Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact hnot (sub e)

theorem satCheck_false {n S bitn g : Nat} (hn : n ≤ 14)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i)
    (Z : Graph (Fin (n + 1))) (hsat : Saturated Z)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    {i j : Nat} (hi : i < n + 1) (hj : j < n + 1)
    (hsc : satCheck n S bitn g i j = true) : False := by
  unfold satCheck at hsc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
  obtain ⟨⟨⟨hij,hjle⟩,hcadj⟩,hhedge⟩ := hsc
  have hcadj_false : cadj n S bitn g i j = false := by
    cases h : cadj n S bitn g i j <;> simp_all
  have hhedge_false : hasEdgeC n S bitn g (crow n S bitn g i &&& crow n S bitn g j) = false := by
    cases h : hasEdgeC n S bitn g (crow n S bitn g i &&& crow n S bitn g j) <;> simp_all
  let fi : Fin (n + 1) := ⟨i, hi⟩
  let fj : Fin (n + 1) := ⟨j, hj⟩
  have hnot : ¬ Z.adj fi fj := by
    intro e
    have := hsub fi fj e
    rw [hcadj_false] at this
    exact Bool.false_ne_true this
  have hfine : fi ≠ fj := by
    intro e
    have := congrArg Fin.val e
    simp [fi, fj] at this
    omega
  obtain ⟨p, q, hip, hjp, hiq, hjq, hpq⟩ := saturated_common hsat hfine hnot
  have ci_p := hsub fi p hip
  have cj_p := hsub fj p hjp
  have ci_q := hsub fi q hiq
  have cj_q := hsub fj q hjq
  have cpq := hsub p q hpq
  have hcrow_i : (crow n S bitn g i).testBit p.val = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact ci_p
  have hcrow_j_p : (crow n S bitn g j).testBit p.val = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact cj_p
  have hcrow_i_q : (crow n S bitn g i).testBit q.val = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact ci_q
  have hcrow_j_q : (crow n S bitn g j).testBit q.val = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact cj_q
  have hmaskp : (crow n S bitn g i &&& crow n S bitn g j).testBit p.val = true := by
    rw [Nat.testBit_and]; simp [hcrow_i, hcrow_j_p]
  have hmaskq : (crow n S bitn g i &&& crow n S bitn g j).testBit q.val = true := by
    rw [Nat.testBit_and]; simp [hcrow_i_q, hcrow_j_q]
  have hcrow_lt_i := crow_lt (n:=n) (S:=S) (bitn:=bitn) (g:=g) (i:=i) (by omega) hSlt hbitn hrow
  have hmask_lt : (crow n S bitn g i &&& crow n S bitn g j) < 2 ^ (n + 1) :=
    Nat.lt_of_le_of_lt Nat.and_le_left hcrow_lt_i
  have htrue : hasEdgeC n S bitn g (crow n S bitn g i &&& crow n S bitn g j) = true := by
    apply (hasEdgeC_spec n S bitn g _ hn hSlt hbitn hrow hmask_lt).mpr
    exact ⟨p.val, p.isLt, hmaskp, q.val, q.isLt, hmaskq, cpq⟩
  rw [htrue] at hhedge_false
  exact Bool.false_ne_true hhedge_false.symm

theorem count_maskSet_eq_range (N m : Nat) :
    count (fun i : Fin N => m.testBit i.val = true) =
      ((List.range N).filter (fun j => m.testBit j)).length := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    unfold count at ih ⊢
    rw [List.finRange_succ_last, List.range_succ]
    simp only [List.filter_append, List.filter_map, List.length_append,
      List.length_map]
    have hcomp : ((fun x : Fin (N + 1) => m.testBit x.val) ∘ Fin.castSucc) =
        (fun x : Fin N => m.testBit x.val) := by
      funext x; rfl
    have ih' : (List.filter (fun x : Fin N => m.testBit x.val) (List.finRange N)).length =
        (List.filter (fun j : Nat => m.testBit j) (List.range N)).length := by
      simpa using ih
    have hlast : (List.filter (fun x : Fin (N + 1) => m.testBit x.val) [Fin.last N]).length =
        (List.filter (fun j : Nat => m.testBit j) [N]).length := by
      cases h : m.testBit N <;> simp [h, Fin.val_last]
    simp
    rw [hcomp, ih', hlast]

theorem count_maskSet_eq_popOf {N m : Nat} (hN : N ≤ 14) (hm : m < 2 ^ N) :
    count (fun i : Fin N => m.testBit i.val = true) = popOf m := by
  rw [count_maskSet_eq_range]
  have hpop14 : popOf m = ((List.range 14).filter (fun j => m.testBit j)).length := by
    have hm14 : m < 16384 := by
      have hpow : 2 ^ N ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hN
      have h2 : 2 ^ 14 = 16384 := by decide
      rw [h2] at hpow
      exact Nat.lt_of_lt_of_le hm hpow
    rw [popOf_eq_pop hm14]
    unfold pop
    have h := count_maskSet_eq_range 14 m
    unfold count at h
    simpa using h
  rw [hpop14]
  have hdecomp : List.range 14 =
      List.range N ++ List.map (fun x => N + x) (List.range (14 - N)) := by
    have h := List.range_add (n := N) (m := 14 - N)
    have hsum : N + (14 - N) = 14 := by omega
    simpa [hsum] using h
  have hnil : (List.map (fun x => N + x) (List.range (14 - N))).filter
      (fun j => m.testBit j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj hbit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    have hxlt := List.mem_range.mp hx
    have hle : N ≤ N + x := Nat.le_add_right N x
    have hpow : 2 ^ N ≤ 2 ^ (N + x) := Nat.pow_le_pow_right (by decide) hle
    have hlt : m < 2 ^ (N + x) := Nat.lt_of_lt_of_le hm hpow
    have hfalse : m.testBit (N + x) = false := Nat.testBit_lt_two_pow hlt
    rw [hbit] at hfalse
    exact Bool.false_ne_true hfalse.symm
  rw [hdecomp, List.filter_append, hnil, List.append_nil]

theorem capCheck_false {n S bitn g : Nat} (hn : n ≤ 13)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i)
    (Z : Graph (Fin (n + 1))) (hcap : OrdinaryCap Z)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    {m : Nat} (hcc : capCheck n S bitn g m = true) : False := by
  unfold capCheck at hcc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
  obtain ⟨⟨hpop, hm⟩, htf⟩ := hcc
  let P : Fin (n + 1) → Prop := fun i => m.testBit i.val = true
  have hcount : count P = 8 := by
    change count (fun i : Fin (n + 1) => m.testBit i.val = true) = 8
    rw [count_maskSet_eq_popOf (by omega) hm, hpop]
  have htfZ : ∀ i j k, P i → P j → P k → ¬ Tri Z i j k := by
    intro i j k hi hj hk tri
    exact triFreeC_noTri (n:=n) (S:=S) (bitn:=bitn) (g:=g) (m:=m)
      (t:=i.val) (u:=j.val) (v:=k.val) (by omega) hSlt hbitn hrow hsymm hm htf
      i.isLt j.isLt k.isLt hi hj hk
      (hsub i j tri.1) (hsub j k tri.2.1) (hsub k i tri.2.2)
  have hle := hcap P htfZ
  omega

end Erdos151.Order67.Master.Region14
