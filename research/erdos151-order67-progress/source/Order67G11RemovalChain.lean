import Order67G11RemovalStep

/-! Follow the same original labelled graph through successive vertex
deletions. The final comparison and all accumulated losses thus refer
to one path ending in an actual colourable restriction. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph G11
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

/-- Both the number of available vertices and the chosen potential limit
the length of the chain. The cost sum uses the actual number of previous
deletions at every step. -/
def RemovalLower (k m loss rate last start : Nat) : Prop :=
  ∃ j t : Nat, 1 ≤ j ∧ m + (j-1)*loss + initialExcess G ≤ initialEnergy G ∧
    m + 2 + (j-1) * (if loss ≥ 3 then 19 else 9) ≤ initialEnergy G ∧
    last + (j-1) * rate ≤ start ∧ (liftedTriangleRow 13)[n-j]? = some t ∧
    4 * t + ∑ i ∈ range j, removalPrice k (bareShortfall G) (initialExcess G) i ≤ residualW G univ

variable {G} {k m loss rate last start : Nat} {P : Finset (Fin n) → Nat}

private theorem follow_removals (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (rule : Selection G P k m loss rate last)
    (fuel : Nat) (R : Finset (Fin n)) (len : R.card ≤ fuel)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ne : (live G R).Nonempty)
    (stock : (live G R).card + Rᶜ.card * loss + initialExcess G ≤ initialEnergy G)
    (steps : liveEnergy G R + Rᶜ.card * (if loss ≥ 3 then 19 else 9) ≤ initialEnergy G)
    (energy : P R + Rᶜ.card * rate ≤ start)
    (paidSoFar : residualW G R + ∑ i ∈ range Rᶜ.card, removalPrice k (bareShortfall G) (initialExcess G) i ≤
      residualW G univ) : RemovalLower G k m loss rate last start := by
  induction fuel generalizing R with
  | zero =>
    obtain ⟨v,hv⟩ := ne
    have := card_pos.mpr (show R.Nonempty from ⟨v,live_subset _ _ hv⟩)
    omega
  | succ fuel ih =>
    have hd (v : Fin n) : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    obtain ⟨x,hx,shrink,drop,step⟩ := rule.select_removal hd low ne
    have xr := live_subset G R hx
    let S := R.erase x
    have size : S.card + 1 = R.card := card_erase_add_one xr
    have count : Sᶜ.card = Rᶜ.card + 1 := by
      have := card_le_univ R
      rw [card_compl,card_compl]
      omega
    have paid : residualW G S + ∑ i ∈ range Sᶜ.card, removalPrice k (bareShortfall G) (initialExcess G) i ≤
        residualW G univ := by
      rw [count,sum_range_succ]
      unfold S
      omega
    by_cases done : live G S = ∅
    · obtain ⟨t,row,comp⟩ := residualW_lower G S cap (good_of_live_empty h4 done)
      obtain ⟨nb,bound⟩ := rule.minimum R ne
      have card : n - Sᶜ.card = S.card := by
        have h := card_le_univ S
        rw [Fintype.card_fin] at h
        rw [card_compl,Fintype.card_fin]
        omega
      have ex := (live_minimum ne).2.1
      have enough : m + 2 ≤ liveEnergy G R := by unfold liveEnergy; omega
      refine ⟨Sᶜ.card,t,by omega,?_,?_,?_,by rwa [card],by omega⟩ <;>
        rw [count,Nat.add_sub_cancel] <;> omega
    · refine ih S (by omega) ?_ (nonempty_iff_ne_empty.mpr done) ?_ ?_ ?_ paid
      · intro y hy
        by_cases e : y = x
        · subst y
          exact live_low hd hx
        exact low y (mem_compl.mpr fun h => mem_compl.mp hy (mem_erase.mpr ⟨e,h⟩))
      · rw [count,Nat.add_mul,one_mul]
        rw [card_sdiff_of_subset (live_mono G (erase_subset x R))] at shrink
        have := card_le_card (live_mono G (erase_subset x R))
        unfold S
        omega
      · rw [count,Nat.add_mul,one_mul]
        have no : x ∉ live G S := fun h => notMem_erase x R (live_subset _ _ h)
        have h := liveEnergy_drop h4 (erase_subset x R) ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩
        dsimp only at h
        unfold S
        split_ifs at h steps ⊢ <;> omega
      · rw [count,Nat.add_mul,one_mul]
        unfold S
        omega

theorem removal_lower (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (rule : Selection G P k m loss rate last)
    (budget : P univ ≤ start)
    (present : ∃ Q, Critical G Q) : RemovalLower G k m loss rate last start := by
  obtain ⟨Q,c⟩ := present
  obtain ⟨x,hx,_⟩ := c.large
  exact follow_removals h4 cap rule n univ (by simp) (by simp)
    ⟨x,c.live (subset_univ _) hx⟩ (by simpa using live_card_add_le G univ)
    (by simpa using initialEnergy_ge G univ) (by simpa using budget) (by simp)

/-- Two different choices of deletion path. Both inequalities use the same
original W, initial degree sums and high marked incidence count. -/
theorem exists_removal (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hm : 1 ≤ m) (size : ∀ J, Critical G J → m ≤ (active J).card)
    (present : ∃ Q, Critical G Q) :
    ∃ Q, Critical G Q ∧ 9 ≤ markedMass G Q ∧
      RemovalLower G m m 1 76 (4*m+18) (4 * initialEnergy G + 5 * initialExcess G) ∧
      (markedMass G Q < 7*m →
        RemovalLower G (m-markedMass G Q/7) m 3 87 (5*m+8) (5*initialEnergy G - initialExcess G)) := by
  obtain ⟨Q,c,best⟩ := maximal_mass present
  refine ⟨Q,c,c.mass_positive,
    removal_lower h4 cap (all_selection h4 hm size) (liveWeight_le G _) present,?_⟩
  intro small
  exact removal_lower h4 cap (eligible_selection h4 size best small) (choiceWeight_le G _) present

#print axioms removal_lower
#print axioms exists_removal
end Erdos151.Order67.G11Core
