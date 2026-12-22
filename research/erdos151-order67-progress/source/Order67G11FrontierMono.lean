import Order67G11FrontierRankScan
import Order67G11FrontierRankColourScan

/-! At fixed local data, increasing the high count can only increase
the charge. The clipped allowance grows and the rebate for the
remaining low outsiders shrinks. This permits a single scan at the
right endpoint of an interval of high counts. -/
namespace Erdos151.Order67.G11.TwentyFive
open G12 Generalisation12.Luna Erdos151.Order67.G11.Pure

private theorem quote_mono (q : Quote) {a b : Nat} (ab : a ≤ b) (d c t ell : Nat) :
    rootQuote q a d c t ell ≤ rootQuote q b d c t ell := by
  unfold rootQuote
  apply Int.add_le_add_right
  apply Int.add_le_add_left
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q.clipped)
  apply Int.sub_le_sub_right
  exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by decide)

theorem charge_mono (L : Band.System) (R : Rebate) (f : Bool)
    {a b : Nat} (ab : a ≤ b) (d c t u : Nat) (full : Bool) :
    charge L R f d c t ⟨a,u,full⟩ ≤ charge L R f d c t ⟨b,u,full⟩ := by
  dsimp only [charge,Budget.raw,Budget.clip]
  apply Int.sub_le_sub
  · apply Int.sub_le_sub_right
    exact Int.add_le_add_right (quote_mono _ ab _ _ _ _) _
  · exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (show 67-b-(c-t) ≤ 67-a-(c-t) by omega)))

theorem Valid.fewer {T : Offer} {r : Requirement} {i j u : Nat} {full : Bool}
    (ok : Valid T r ⟨j,u,full⟩) (h : i ≤ j) : Valid T r ⟨i,u,full⟩ := by
  refine ⟨ok.pairsOk,ok.marksOk,ok.steps,?_,ok.priced,ok.paidCore,ok.spareOk,ok.useTri,
    ok.useOdd,ok.useMiss⟩
  have cover := ok.casesOk
  simp only [scan,List.all_eq_true] at cover ⊢
  intro d hd b hb k hk t ht
  specialize cover d hd b hb k hk t ht
  simp only [checkProfile] at cover ⊢
  by_cases legal : ((11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∨ u ≤ 21) ∧
      d+b ≤ u ∧ Budget.raw ⟨i,u,full⟩ d b t ≤ stageUpper 13 d b t
  case neg => erw [if_neg legal]
  erw [if_pos legal] at cover ⊢
  cases e : linkProfile (d-b) k with
  | none => rfl
  | some mw =>
    obtain ⟨m,w⟩ := mw
    simp only [e,List.all_eq_true,checkCase,decide_eq_true_eq] at cover ⊢
    intro y hy
    have bound (f : Bool) : score T r f d b k t m y ⟨i,u,full⟩ ≤ score T r f d b k t m y ⟨j,u,full⟩ := by
      have p := charge_mono T.base.L T.rebate f h d b t u full
      dsimp only [score]
      omega
    exact ⟨Int.le_trans (bound false) (cover y hy).1,fun q => Int.le_trans (bound true) ((cover y hy).2 q)⟩

theorem Colour.Valid.fewer {T : Colour.Offer} {i j u : Nat} {full : Bool}
    (ok : Colour.Valid T ⟨j,u,full⟩) (h : i ≤ j) : Colour.Valid T ⟨i,u,full⟩ := by
  refine ⟨ok.pairsOk,ok.marksOk,ok.steps,?_,ok.priced⟩
  have cover := ok.casesOk
  simp only [Colour.scan,List.all_eq_true] at cover ⊢
  intro d hd b hb k hk t ht
  specialize cover d hd b hb k hk t ht
  simp only [Colour.checkProfile] at cover ⊢
  by_cases legal : ((11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∨ u ≤ 21) ∧
      d+b ≤ u ∧ Budget.raw ⟨i,u,full⟩ d b t ≤ stageUpper 13 d b t
  case neg => erw [if_neg legal]
  erw [if_pos legal] at cover ⊢
  cases e : linkProfile (d-b) k with
  | none => rfl
  | some mw =>
    obtain ⟨m,w⟩ := mw
    simp only [e,decide_eq_true_eq] at cover ⊢
    have p := charge_mono T.base.L T.rebate false h d b t u full
    dsimp only [Colour.score] at cover ⊢
    omega

#print axioms Valid.fewer
#print axioms Colour.Valid.fewer
end Erdos151.Order67.G11.TwentyFive
