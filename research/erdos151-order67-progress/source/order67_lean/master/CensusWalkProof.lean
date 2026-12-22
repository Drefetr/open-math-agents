import order67_lean.master.CensusWalk

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem goodCheck_r_lt {n S bitn g r p0 p1 p2 : Nat} {children : List Nat}
    (h : goodCheck n S bitn children g r p0 p1 p2 = true) :
    r < children.length := by
  unfold goodCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem walk_sound (n : Nat) (hn : n ≤ 13) (S bitn d : Nat)
    (children : List Nat) (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (Z : Graph (Fin (n + 1))) (hsat : Saturated Z) (hcap : OrdinaryCap Z)
    (hmin : ∀ i (hi : i < n), d ≤ count (Z.adj ⟨i, by omega⟩))
    (hSneigh : ∀ u : Fin (n + 1), u.val < n →
      (S.testBit u.val = true ↔ Z.adj u ⟨n, Nat.lt_succ_self n⟩)) :
    ∀ fuel st g keep pe,
      (∀ i, i < n → rw g i < 2 ^ n) →
      (∀ i j, i < n → j < n → ad g i j = ad g j i) →
      (∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true) →
      (∀ i j (hi : i < n) (hj : j < n),
        keepHas keep i j = true → Z.adj ⟨i, by omega⟩ ⟨j, by omega⟩) →
      (pe = 0 ∨ ∃ u, u < n ∧ ∃ w, w < n ∧
        pe = u * 16 + w + 1 ∧ ad g u w = false) →
      (walk n S bitn d children fuel st g keep pe).1 = true →
      ∃ r, r < children.length ∧ Nonempty (Label Z (toRows (children.getD r 0))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st g keep pe hrow hsymm hsub hkeep hpe hret
    simp [walk] at hret
  | succ fuel ih =>
    intro st g keep pe hrow hsymm hsub hkeep hpe hret
    unfold walk at hret
    cases htok : nextTok st with
    | mk t st1 =>
      rw [htok] at hret
      by_cases ht0 : t = 0
      · simp only [ht0, if_true] at hret
        by_cases hpe0 : pe = 0
        · simp only [hpe0, if_true, Prod.fst] at hret
          exact (Bool.false_ne_true hret).elim
        · simp only [hpe0, if_false, Prod.fst] at hret
          rcases hpe with hzero | ⟨u,hu,w,hw,hpe_eq,hadfalse⟩
          · exact (hpe0 hzero).elim
          · have hmul : pe - 1 = u * 16 + w := by omega
            have hdm := div16_mul_add u w (by omega)
            have hu_eq : (pe - 1) / 16 = u := by rw [hmul]; exact hdm.1
            have hw_eq : (pe - 1) % 16 = w := by rw [hmul]; exact hdm.2
            rw [hu_eq, hw_eq] at hret
            have hsk := skipOK_false Z hn hSlt hbitn hrow hsub hSneigh hmin hkeep hu hw hadfalse
            rw [hsk] at hret
            exact (Bool.false_ne_true hret).elim
      · simp only [ht0, if_false] at hret
        by_cases hm1 : t % 16 = 1
        · simp only [hm1, if_true, Prod.fst] at hret
          let i := (t / 16) / 16
          let j := (t / 16) % 16
          have hsc := hret
          unfold satCheck at hsc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
          obtain ⟨⟨⟨hij,hjle⟩,hcad⟩,hhedge⟩ := hsc
          have hi : i < n + 1 := by dsimp [i,j] at *; omega
          have hj : j < n + 1 := by dsimp [i,j] at *; omega
          exact (satCheck_false (by omega) hSlt hbitn hrow hsymm Z hsat hsub hi hj hret).elim
        · simp only [hm1, if_false] at hret
          by_cases hm2 : t % 16 = 2
          · simp only [hm2, if_true, Prod.fst] at hret
            exact (capCheck_false hn hSlt hbitn hrow hsymm Z hcap hsub hret).elim
          · simp only [hm2, if_false] at hret
            by_cases hm3 : t % 16 = 3
            · simp only [hm3, if_true, Prod.fst] at hret
              cases h1 : nextTok st1 with
              | mk p0 st2 =>
                rw [h1] at hret
                dsimp only at hret
                cases h2 : nextTok st2 with
                | mk p1 st3 =>
                  rw [h2] at hret
                  dsimp only at hret
                  cases h3 : nextTok st3 with
                  | mk p2 st4 =>
                    rw [h3] at hret
                    dsimp only at hret
                    have hr : (t / 16) < children.length := goodCheck_r_lt hret
                    have hlab := goodCheck_label (n:=n) (S:=S) (bitn:=bitn)
                      (r:=t/16) (p0:=p0) (p1:=p1) (p2:=p2) (g:=g)
                      (children:=children) Z hn hSlt hbitn hrow hsub hret
                    exact ⟨t / 16, hr, hlab⟩
            · simp only [hm3, if_false] at hret
              by_cases hm4 : t % 16 = 4
              · simp only [hm4, if_true] at hret
                generalize ha : t / 4096 = a at hret
                generalize hb : t / 256 % 16 = b at hret
                generalize hc : t / 16 % 16 = c at hret
                by_cases htri : triCheck n S g a b c = true
                · simp only [htri, if_true] at hret
                  cases hw1 : walk n S bitn d children fuel st1
                      (delEdge g a b) keep (a * 16 + b + 1) with
                  | mk b0 st0 =>
                    rw [hw1] at hret
                    dsimp only at hret
                    by_cases hb0 : b0 = true
                    · simp only [hb0, if_true] at hret
                      cases hw2 : walk n S bitn d children fuel st0
                          (delEdge g b c) (addKeep keep a b) (b * 16 + c + 1) with
                      | mk b1 st1' =>
                        rw [hw2] at hret
                        dsimp only at hret
                        by_cases hb1 : b1 = true
                        · simp only [hb1, if_true] at hret
                          have h3 : (walk n S bitn d children fuel st1'
                              (delEdge g c a) (addKeep (addKeep keep a b) b c)
                              (c * 16 + a + 1)).1 = true := hret
                          have htr := htri
                          unfold triCheck at htr
                          simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at htr
                          obtain ⟨hab_lt,hbc_lt,hcn,hSa_raw,hSb_raw,hSc_raw,
                            had_ab,had_bc,had_ca⟩ := htr
                          have hSa : S.testBit a = true := by
                            rw [← shift_and_one_eq_testBit]; exact hSa_raw
                          have hSb : S.testBit b = true := by
                            rw [← shift_and_one_eq_testBit]; exact hSb_raw
                          have hSc : S.testBit c = true := by
                            rw [← shift_and_one_eq_testBit]; exact hSc_raw
                          have hab_ne : a ≠ b := by omega
                          have hbc_ne : b ≠ c := by omega
                          have hca_ne : c ≠ a := by omega
                          have ha_n : a < n := by omega
                          have hb_n : b < n := by omega
                          have hc_n : c < n := by omega
                          have haN : a < n + 1 := by omega
                          have hbN : b < n + 1 := by omega
                          have hcN : c < n + 1 := by omega
                          let A : Fin (n + 1) := ⟨a, haN⟩
                          let B : Fin (n + 1) := ⟨b, hbN⟩
                          let C : Fin (n + 1) := ⟨c, hcN⟩
                          let L : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
                          have hZa : Z.adj L A :=
                            Z.symm ((hSneigh A (by dsimp [A]; omega)).mp (by simpa [A] using hSa))
                          have hZb : Z.adj L B :=
                            Z.symm ((hSneigh B (by dsimp [B]; omega)).mp (by simpa [B] using hSb))
                          have hZc : Z.adj L C :=
                            Z.symm ((hSneigh C (by dsimp [C]; omega)).mp (by simpa [C] using hSc))
                          have hnotTri : ¬ Tri Z A B C := hsat.1 L A B C hZa hZb hZc
                          have hw1t : (walk n S bitn d children fuel st1
                              (delEdge g a b) keep (a * 16 + b + 1)).1 = true := by
                            rw [hw1]; simpa using hb0
                          have hw2t : (walk n S bitn d children fuel st0
                              (delEdge g b c) (addKeep keep a b) (b * 16 + c + 1)).1 = true := by
                            rw [hw2]; simpa using hb1
                          by_cases hAB : Z.adj A B
                          · by_cases hBC : Z.adj B C
                            · have hCA : ¬ Z.adj C A := fun hca => hnotTri ⟨hAB,hBC,hca⟩
                              have hsub3 := hsub_delEdge Z hn hSlt hbitn hrow c a hca_ne hc_n ha_n hsub
                                (by simpa [C,A] using hCA)
                              have hrow3 := row_delEdge_all hn hc_n ha_n hca_ne hrow
                              have hsymm3 := symm_delEdge_all hn hc_n ha_n hca_ne hsymm
                              have hkeepAB := hkeep_add (n:=n) (Z:=Z) (keep:=keep)
                                (x:=a) (y:=b) hn ha_n hb_n hab_ne hkeep (by simpa [A,B] using hAB)
                              have hkeep3 := hkeep_add (n:=n) (Z:=Z) (keep:=addKeep keep a b)
                                (x:=b) (y:=c) hn hb_n hc_n hbc_ne hkeepAB (by simpa [B,C] using hBC)
                              have hpe3 : (c * 16 + a + 1 = 0 ∨ ∃ u, u < n ∧ ∃ w, w < n ∧
                                  c * 16 + a + 1 = u * 16 + w + 1 ∧
                                  ad (delEdge g c a) u w = false) := by
                                right
                                refine ⟨c, hc_n, a, ha_n, rfl, ?_⟩
                                rw [ad_delEdge_pair (by omega) (by omega) hca_ne, had_ca]
                                rfl
                              exact ih st1' (delEdge g c a) (addKeep (addKeep keep a b) b c)
                                (c * 16 + a + 1) hrow3 hsymm3 hsub3 hkeep3 hpe3 h3
                            · have hsub2 := hsub_delEdge Z hn hSlt hbitn hrow b c hbc_ne hb_n hc_n hsub
                                (by simpa [B,C] using hBC)
                              have hrow2 := row_delEdge_all hn hb_n hc_n hbc_ne hrow
                              have hsymm2 := symm_delEdge_all hn hb_n hc_n hbc_ne hsymm
                              have hkeep2 := hkeep_add (n:=n) (Z:=Z) (keep:=keep)
                                (x:=a) (y:=b) hn ha_n hb_n hab_ne hkeep (by simpa [A,B] using hAB)
                              have hpe2 : (b * 16 + c + 1 = 0 ∨ ∃ u, u < n ∧ ∃ w, w < n ∧
                                  b * 16 + c + 1 = u * 16 + w + 1 ∧
                                  ad (delEdge g b c) u w = false) := by
                                right
                                refine ⟨b, hb_n, c, hc_n, rfl, ?_⟩
                                rw [ad_delEdge_pair (by omega) (by omega) hbc_ne, had_bc]
                                rfl
                              exact ih st0 (delEdge g b c) (addKeep keep a b)
                                (b * 16 + c + 1) hrow2 hsymm2 hsub2 hkeep2 hpe2 hw2t
                          · have hsub1 := hsub_delEdge Z hn hSlt hbitn hrow a b hab_ne ha_n hb_n hsub
                              (by simpa [A,B] using hAB)
                            have hrow1 := row_delEdge_all hn ha_n hb_n hab_ne hrow
                            have hsymm1 := symm_delEdge_all hn ha_n hb_n hab_ne hsymm
                            have hpe1 : (a * 16 + b + 1 = 0 ∨ ∃ u, u < n ∧ ∃ w, w < n ∧
                                a * 16 + b + 1 = u * 16 + w + 1 ∧
                                ad (delEdge g a b) u w = false) := by
                              right
                              refine ⟨a, ha_n, b, hb_n, rfl, ?_⟩
                              rw [ad_delEdge_pair (by omega) (by omega) hab_ne, had_ab]
                              rfl
                            exact ih st1 (delEdge g a b) keep (a * 16 + b + 1)
                              hrow1 hsymm1 hsub1 hkeep hpe1 hw1t
                        · simp [hb1] at hret
                    · simp [hb0] at hret
                · simp [htri] at hret
              · simp [hm4] at hret

end Erdos151.Order67.Master.Region14
