import Order67ThirteenHighTenNineWeakRowEndpoint
import Order67ThirteenHighTenNineScoreTable
import Order67ThirteenHighTenImpureNeighbourTriangle
import Order67ThirteenHighTenOneHighNonbareLowBudget

/-! Transfer the numeric score at each spoke to its actual ordinary and bare neighbourhoods. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem nine_neighbour_physical_grade_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9)
    (hX : G.IsIndepSet ((H \ H.filter (Bare G x) : Finset (Fin 67)) : Set (Fin 67)))
    (hy : y ∈ H.filter (Bare G x)) {C X : Nat}
    (hC : (∑ z ∈ H \ insert x (H.filter (Bare G x)), bareDegree G z) ≤ C)
    (hXn : (∑ z ∈ H.filter (Bare G x), (bareContacts G H z-2)) = X) (w : Nat) :
    w*(bareDegree G y-5) + ordinaryContacts G (lows H) y ≤
      nineRowScore C X w (bareContacts G H y) + purity G y := by
  let P := H.filter (Bare G x)
  let a := bareContacts G H y
  let b := bareDegree G y
  let k := nineLowBudget C X a b
  have hyH := (mem_filter.mp hy).1
  have hxy := (mem_filter.mp hy).2
  obtain ⟨hxH,_,_,hPJ,_,hInd,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = ManyHigh.bareRow G x ∩ H at hPJ
  have hPI : G.IsIndepSet P := hInd.mono (coe_subset.mpr (hPJ ▸ inter_subset_left : P ⊆ ManyHigh.bareRow G x))
  obtain ⟨hb6,h4,_,h7,hb9⟩ := hRows y hy
  have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
  have hPos : 1 ≤ a := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨hxH,⟨hxy.1.symm,fun ⟨z,h₁,h₂⟩ => hxy.2 ⟨z,h₂,h₁⟩⟩⟩⟩
  have hbA : b ≤ 7+a := by dsimp [a,b]; omega
  have hBudget {T : Finset (Fin 67)} (hi : G.IsIndepSet T) (hT : T ⊆ nonbareOrdinary G y ∩ lows H) : b+T.card ≤ k := by
    dsimp only [k,nineLowBudget]
    split
    next h =>
      rcases h with h1 | ⟨h2,hSmall⟩
      · exact one_high_nonbare_low_extra_budget ctx ha hyH hb6 h1.le hi hT
      · by_contra! hBig
        have hh := nine_neighbours_two_contact_extra_payment ctx hH ha hxH hx10 hx9 hxy hyH hb6 h2 hi hT hBig
        change 20 + bareDegree G y + (∑ z ∈ H.filter (Bare G x), (bareContacts G H z-2)) ≤
          ∑ z ∈ H \ insert x (H.filter (Bare G x)), bareDegree G z at hh
        rw [hXn] at hh
        change C < 20+bareDegree G y+X at hSmall
        omega
    next =>
      split
      next h3 => exact thin_nonbare_low_extra_budget ctx ha hb6 h3 hi hT
      next => exact independent_extras_grade_budget ha hi (hT.trans inter_subset_left)
  have hkCap : k ≤ 10 := by unfold k nineLowBudget; split_ifs <;> decide
  have hbK : b ≤ k := by simpa using hBudget (T := ∅) (by simp) (empty_subset _)
  change 6 ≤ b at hb6
  change b ≤ 9 at hb9
  have hD := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) y
  have hAll (T : Finset (Fin 67)) (hs : T ⊆ nonbareOrdinary G y) (hi : G.IsIndepSet T) : T.card ≤ 10-b := by
    have := independent_extras_grade_budget ha hi hs
    dsimp [b]
    omega
  have hLo (T : Finset (Fin 67)) (hs : T ⊆ nonbareOrdinary G y ∩ lows H) (hi : G.IsIndepSet T) : T.card ≤ k-b := by
    have := hBudget hi hs
    omega
  have hSc := (degree_refinement ctx.fourFree hD (by omega : 10-b ≤ 4) (by omega : k-b ≤ 4) hAll hLo).2
  have hLow : ordinaryContacts G (lows H) y - purity G y ≤ nineAdjustedLow k a b := by
    unfold nineAdjustedLow
    split
    next hp =>
      have hpure : PureAt G y := by
        rcases hp with ⟨h9,h3⟩|hbEq
        · exact grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
            (fun z hz => (by decide : 5 ≤ 6).trans (hHigh z hz)) h9 h3
        · by_contra hImp
          have hLP (z : Fin 67) (hz : z ∉ H) (hyz : G.Adj y z) : Bare G y z := by
            by_contra hNB
            have hzN : z ∈ nonbareOrdinary G y ∩ lows H := mem_inter.mpr
              ⟨mem_filter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,hNB⟩,mem_sdiff.mpr ⟨mem_univ _,hz⟩⟩
            have hh := hBudget (T := {z}) (by simp) (singleton_subset_iff.mpr hzN)
            simp [hbEq] at hh
          obtain ⟨i,hi,j,hj,hij,_,_⟩ := impure_low_pure_neighbour_triangle hy hxy hPI hLP hImp
          have hSub : H \ insert x P ⊆ H \ P := fun i hi =>
            mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hp => (mem_sdiff.mp hi).2 (mem_insert_of_mem hp)⟩
          exact hX (hSub hi) (hSub hj) hij.ne hij
      rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hpure,show purity G y = 1 by simp [purity,hpure]]
      dsimp only [a,b]
      omega
    next =>
      change _ ≤ min (min 13 (b+nonbareRamseyCap (10-b))-(if 10-b=0 then 1 else 0)) (b+nonbareRamseyCap (k-b)) - a at hSc
      have hNe : 10-b ≠ 0 := by omega
      simpa [hNe] using hSc
  have hMax := nine_row_score_ge (C := C) (X := X) (w := w) (h := a) hb6 hb9
  simp only [nineGradeScore,show nineLowBudget C X a b = k from rfl,if_pos (And.intro hbK hbA)] at hMax
  change w*(b-5)+ordinaryContacts G (lows H) y ≤ nineRowScore C X w a + purity G y
  omega

#print axioms nine_neighbour_physical_grade_score
end Erdos151.Order67.RankTenJoint
