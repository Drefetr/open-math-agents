import order67_lean.master.MiddleCut
import order67_lean.master.RootBalance
import order67_lean.master.ForceWalk

/-! The opposing bounds at 30 highs use the same links and loss.
The two smaller excess ranges additionally charge every high root. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat} {c : Book} {a : RootRates}

theorem legal_occurs (h4 : K4Free G) (stop : NoSigning G) (p : LocalProfile G r) (v : V) :
    occurs (key G v) (degree G v) (r v) := by
  change degree G v = bareDegree G v ∨ (bareDegree G v + 5 ≤ degree G v ∧ r v + 2 ≤ degree G v - bareDegree G v)
  by_cases sm : degree (marked G) v ≤ 4
  · exact .inl (heavy_pure h4 stop sm)
  have star := no_star stop (p.retention v)
  obtain ⟨I,size,sub,ind⟩ := p.retention v
  have lt : count I < degree (marked G) v := by
    apply Nat.lt_of_not_ge
    intro ge
    have all : ∀ i, (marked G).adj v i → I i :=
      fun i hi => Classical.byContradiction fun n => (Nat.not_lt_of_ge ge) (count_lt sub hi n)
    have nonempty : ∃ i, (marked G).adj v i := by
      apply Classical.byContradiction
      intro none
      have z : degree (marked G) v = 0 := count_empty fun i e => none ⟨i,e⟩
      omega
    exact sign_link stop nonempty (fun _ => true)
      (fun i j hi hj ij => (ind (all i hi) (all j hj) ij).elim)
  have := degree_split G v
  right
  omega

theorem middle_price (h4 : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : highCount G = c.H) (L : Links G r) (h : Inputs L) (b : MiddleChecked c a)
    (roots : 0 ≤ Exterior41.total (fun v => rootBill c a (key G v) (degree G v) (r v) (Selection.r G v)))
    (ok : PrivOK c) {loss : Int} (cut : WeightedCut c G loss) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  refine priced_bound (c := c) (n := 10^16) h4 cap H L h b.checks _ ?_ roots ok cut
  intro v
  have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
  obtain ⟨group,variant⟩ := listed h4 cap p v
  have cond := legal_occurs h4 stop p v
  exact b.vertex _ group _ variant cond _ (root_active_bound h4 cap v)

theorem exclude30 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 30)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : 27 ≤ supportSize G) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) : False := by
  have := support_bound k cap
  have top : supportSize G ≤ 37 := by omega
  have paid := force_payment k cap stop bad top fl ex hi nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  have elim {book : Book} {a : RootRates} (H : highCount G = book.H)
      (b : MiddleChecked book a) (ok : PrivOK book)
      (lim : (a.high = 0 ∧ a.active = 0) ∨ (exc (J G) ≤ a.top ∧ a.top ≤ 32))
      (cut : WeightedCut book G (loss30 (exc (J G)) (debt G))) (neg : weightedUpper book < 0) :
      False :=
    exclude (middle_price k cap stop H L h b
      (root_nonneg k cap done tables fl ex top L fees H a lim) ok cut) neg paid
  by_cases h18 : exc (J G) ≤ 24
  · exact elim eq p30_e18_checked p30_e18_private
      (.inr ⟨h18,by decide +kernel⟩)
      (priceGrid_sound grid18 size (by omega) (by omega) (by omega) d (by omega))
      (by rw [p30_e18_upper]; decide)
  by_cases h26 : exc (J G) ≤ 32
  · exact elim eq p30_e26_checked p30_e26_private
      (.inr ⟨h26,by decide +kernel⟩)
      (priceGrid_sound grid26 size (by omega) (by omega) (by omega) d (by omega))
      (by rw [p30_e26_upper]; decide)
  exact elim eq p30_e34_checked p30_e34_private
    (.inl ⟨rfl,rfl⟩)
    (priceGrid_sound grid34 size (by omega) (by omega) (by omega) d (by omega))
    (by rw [p30_e34_upper]; decide)

end Erdos151.Order67.Master
