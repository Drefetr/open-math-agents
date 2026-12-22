import Order67ThirteenHighElevenLastShapeSpoke
import Order67ThirteenHighElevenBatchFiveGradeTenLastShape
import Order67ThirteenHighElevenLocalTenPureNineCap

/-! Graph-level width and grade propagation for a grade-nine high whose old
bare high row has two vertices. -/
namespace Erdos151.Order67.RankElevenLastShape

open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence (actual_grade_nine_probe)
open ElevenHighThirteen (lows)
open scoped Classical

theorem grade_nine_two_high_terminal_propagates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11)
    {p x : Fin 67} (hpH : p ∈ H) (hxH : x ∈ H)
    (hp10 : bareDegree G p = 10) (hx9 : bareDegree G x = 9)
    (hCap : ∀ y ∈ H, y ≠ p → bareDegree G y ≤ 9)
    (hOld : (bareRow G x ∩ H).card = 2)
    (hOldP : ∀ y ∈ bareRow G x ∩ H, Bare G p y) :
    ∃ e : Endpoint G H (bareRow G x),
      e.J.card = 11 ∧ (e.J ∩ H).card = 6 ∧
      (bareRow G x ∩ H) ⊆ e.J ∧ p ∉ e.J ∧
      (∀ y ∈ e.J ∩ H, bareDegree G y = 9) := by
  obtain ⟨e, hOrders, hFloor, hxOut, _, _, _, _⟩ := actual_grade_nine_probe ctx ha hx9
  let A := bareRow G x ∩ H
  let S := e.J ∩ H
  let n := e.J.card
  let t := S.card
  have hA : A.card = 2 := hOld
  have hSize : n = 9 + e.steps := by
    have h := e.bare_row_bounds.1
    simpa [n, hx9] using h
  have hSpoke : ElevenHighThirteen.spokes G H x = 7 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    change A.card + ElevenHighThirteen.spokes G H x = bareDegree G x at hCut
    omega
  have hWidth : t + 18 ≤ 2 + 2*n := by
    have hGrowth := e.bare_row_bounds.2.1
    change t + (A \ e.J).card + ElevenHighThirteen.spokes G H x ≤
      bareDegree G x + 2*e.steps at hGrowth
    dsimp [n, t] at *
    omega
  have hRawCap : e.raw ≤ 5*n + 4*t + 1 := by
    have hRaw := ctx.raw_partition_bound e.J
    change e.raw ≤ 5*(e.J \ H).card + (∑ y ∈ S, bareDegree G y) at hRaw
    have hHigh : (∑ y ∈ S, bareDegree G y) ≤ 9*S.card + 1 := by
      have hTerm : ∀ y ∈ S, bareDegree G y ≤ 9 + if y = p then 1 else 0 := by
        intro y hy
        by_cases heq : y = p
        · subst y
          simp [hp10]
        · exact (hCap y (mem_inter.mp hy).2 heq).trans (by omega)
      have h := sum_le_sum hTerm
      have hCount : (S.filter fun y => y = p).card ≤ 1 := by
        calc
          _ ≤ ({p} : Finset (Fin 67)).card := card_le_card (by
            intro y hy
            exact mem_singleton.mpr (mem_filter.mp hy).2)
          _ = 1 := by simp
      have hEq : (∑ y ∈ S, (9 + if y = p then 1 else 0)) = 9*S.card +
          (S.filter fun y => y = p).card := by
        have hFiltCard : (S.filter fun y => y = p).card =
            if p ∈ S then 1 else 0 := by
          by_cases hpS : p ∈ S
          · have hFilt : S.filter (fun y => y = p) = {p} := by
              apply Finset.ext
              intro z
              constructor
              · intro hz
                exact mem_singleton.mpr (mem_filter.mp hz).2
              · intro hz
                have hz' : z = p := mem_singleton.mp hz
                subst z
                exact mem_filter.mpr ⟨hpS,rfl⟩
            simp [hFilt,hpS]
          · have hFilt : S.filter (fun y => y = p) = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro z hz
              have hz' : z ∈ S ∧ z = p := by
                exact (Finset.mem_filter.mp hz)
              rcases hz' with ⟨hzS,hzp⟩
              exact hpS (hzp ▸ hzS)
            simp [hFilt,hpS]
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq']
        rw [hFiltCard]
        simp [Nat.mul_comm]
      rw [hEq] at h
      omega
    have hSplit := card_sdiff_add_card_inter e.J H
    change (e.J \ H).card + S.card = e.J.card at hSplit
    omega
  have hRootFloor := e.raw_root_floor ctx hxH hxOut
  have hRootContacts := e.bare_row_bounds.2.2.2
  change bareDegree G x ≤ e.totalContacts x + e.steps at hRootContacts
  have hFloorIneq : 11*n + 16 ≤ e.raw + 47 + n := by
    have hFloorEq : e.floor + 47 = 11*n := by simpa [n] using hFloor
    omega
  have hNT : n = 11 ∧ t = 6 :=
    nine_x_needs_width_six (n := n) (t := t) (B := e.raw)
      (by omega) (by omega) hWidth hRawCap hFloorIneq
  rcases hNT with ⟨hn, ht⟩
  have hSteps : e.steps = 2 := by
    omega
  have hGrow : t + (A \ e.J).card + ElevenHighThirteen.spokes G H x ≤
      9 + 2*e.steps := by
    have h := e.bare_row_bounds.2.1
    change t + (A \ e.J).card + ElevenHighThirteen.spokes G H x ≤
      bareDegree G x + 2*e.steps at h
    simpa [hx9] using h
  have hLost : (A \ e.J).card = 0 := by omega
  have hAin : A ⊆ e.J := by
    intro y hy
    by_contra hnot
    have hpos : 0 < (A \ e.J).card := card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hy,hnot⟩⟩
    omega
  have hRetainLow : e.retainedLow x ≥ 5 := by
    have h := e.bare_row_bounds.2.2.1
    rw [hSpoke, hSteps] at h
    omega
  have hHighContacts : 2 ≤ bareContacts G S x := by
    have hSub : A ⊆ S.filter (Bare G x) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hAin hy,(mem_inter.mp hy).2⟩,
        (mem_filter.mp (mem_inter.mp hy).1).2⟩
    have hCard := card_le_card hSub
    change A.card ≤ bareContacts G S x at hCard
    omega
  have hContacts : 7 ≤ e.totalContacts x := by
    have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) x
    change bareContacts G (e.J \ H) x + bareContacts G S x = e.totalContacts x at hPart
    have hRetainedEq : bareContacts G (e.J \ H) x = e.retainedLow x := rfl
    omega
  have hECard : e.J.card = 11 := hn
  have hSCard : S.card = 6 := ht
  have hFloorEq : e.floor = 74 := by simp [LocalEndpoint.Endpoint.floor, hECard]
  have hRawFloor : 79 ≤ e.raw := by
    have h := e.raw_root_floor ctx hxH hxOut
    rw [hFloorEq] at h
    omega
  have hpOut : p ∉ e.J := by
    intro hpJ
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hyJ := hAin hy
    have hAdj := (hOldP y hy).1
    exact e.independent hpJ hyJ hAdj.ne hAdj
  have hRawTight : e.raw = 79 := by
    have hRaw' := ctx.raw_partition_bound e.J
    change e.raw ≤ 5*(e.J \ H).card + (∑ y ∈ S, bareDegree G y) at hRaw'
    have hHigh : (∑ y ∈ S, bareDegree G y) ≤ 9*S.card := by
      calc
        _ ≤ ∑ y ∈ S, 9 := sum_le_sum (fun y hy => hCap y (mem_inter.mp hy).2 (by
          intro heq
          subst y
          exact hpOut (mem_inter.mp hy).1))
        _ = 9*S.card := by simp [Nat.mul_comm]
    have hSplit := card_sdiff_add_card_inter e.J H
    change (e.J \ H).card + S.card = e.J.card at hSplit
    rw [hECard, hSCard] at hSplit
    omega
  have hAllNine : ∀ y ∈ S, bareDegree G y = 9 := by
    intro y hy
    have hSumNine : (∑ z ∈ S, bareDegree G z) = 9*S.card := by
      have hRaw' := ctx.raw_partition_bound e.J
      change e.raw ≤ 5*(e.J \ H).card + (∑ z ∈ S, bareDegree G z) at hRaw'
      have hSplit := card_sdiff_add_card_inter e.J H
      change (e.J \ H).card + S.card = e.J.card at hSplit
      rw [hECard, hSCard] at hSplit
      have hBound : (∑ z ∈ S, bareDegree G z) ≤ 9*S.card := by
        calc
          _ ≤ ∑ z ∈ S, 9 := sum_le_sum (fun z hz => hCap z (mem_inter.mp hz).2 (by
            intro heq
            subst z
            exact hpOut (mem_inter.mp hz).1))
          _ = 9*S.card := by simp [Nat.mul_comm]
      omega
    have hDefEq : (∑ z ∈ S, (9 - bareDegree G z)) = 0 := by
      have hAdd : (∑ z ∈ S, (9 - bareDegree G z)) +
          (∑ z ∈ S, bareDegree G z) = 9*S.card := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ z ∈ S, 9 := by
            apply sum_congr rfl
            intro z hz
            have hz9 := hCap z (mem_inter.mp hz).2 (by
              intro heq
              subst z
              exact hpOut (mem_inter.mp hz).1)
            omega
          _ = 9*S.card := by simp [Nat.mul_comm]
      omega
    have hNonneg : ∀ z ∈ S, 0 ≤ 9 - bareDegree G z := by
      intro z hz
      have hz9 := hCap z (mem_inter.mp hz).2 (by
        intro heq
        subst z
        exact hpOut (mem_inter.mp hz).1)
      omega
    have hPoint := Finset.single_le_sum (s := S) hNonneg hy
    have hPointZero : 9 - bareDegree G y ≤ 0 := by
      simpa [hDefEq] using hPoint
    have hYcap := hCap y (mem_inter.mp hy).2 (by
      intro heq
      subst y
      exact hpOut (mem_inter.mp hy).1)
    have : 9 - bareDegree G y = 0 := by omega
    omega
  exact ⟨e,hn,ht,hAin,hpOut,hAllNine⟩

/-- In the unique-centre triple-pair case, the Section 2 spoke witness has two
old high contacts and both are bare neighbours of the centre. This yields the
actual width-six equality terminal, with no abstract witness substituted. -/
theorem grade_ten_spoke_has_grade_nine_width_six_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11)
    {p z : Fin 67} (hpH : p ∈ H) (hzH : z ∈ H)
    (hp10 : bareDegree G p = 10) (hz9 : bareDegree G z = 9)
    (hpz : p ∈ bareRow G z ∩ H)
    (hZrow : (bareRow G z ∩ H).card = 3)
    (hCap : ∀ y ∈ H, y ≠ p → bareDegree G y ≤ 9)
    (hTwoShape : ∀ x ∈ H, x ≠ p → ¬G.Adj p x →
      (bareRow G x ∩ H).card = 2 ∧
      (∀ y ∈ bareRow G x ∩ H, Bare G p y)) :
    ∃ x ∈ H, ∃ e : Endpoint G H (bareRow G x),
      x ≠ p ∧ ¬G.Adj p x ∧ bareDegree G x = 9 ∧
      e.J.card = 11 ∧ (e.J ∩ H).card = 6 ∧
      (bareRow G x ∩ H) ⊆ e.J ∧ p ∉ e.J ∧
      (∀ y ∈ e.J ∩ H, bareDegree G y = 9) := by
  obtain ⟨x,hxH,hxp,hpx,hx9⟩ :=
    spoke_forces_nine_nonneighbour ctx ha hzH hz9 hp10 hpz hZrow hCap
  obtain ⟨hOld,hOldP⟩ := hTwoShape x hxH hxp hpx
  obtain ⟨e,heSize,heWidth,heOld,heCentre,heNine⟩ :=
    grade_nine_two_high_terminal_propagates ctx ha hpH hxH hp10 hx9 hCap hOld hOldP
  exact ⟨x,hxH,e,hxp,hpx,hx9,heSize,heWidth,heOld,heCentre,heNine⟩

/-- A concrete two-row calculation used by the catalogue 20,793,605 shape:
the X-pair vertex has exactly its two corresponding D-pair vertices as its
bare high neighbours, and p is bare-adjacent to both. -/
theorem two_shape_from_exact_bare_high_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {p x d₀ d₁ : Fin 67}
    (hD01 : d₀ ≠ d₁)
    (hRow : bareRow G x ∩ H = {d₀,d₁})
    (hp0 : Bare G p d₀) (hp1 : Bare G p d₁) :
    (bareRow G x ∩ H).card = 2 ∧
      (∀ y ∈ bareRow G x ∩ H, Bare G p y) := by
  constructor
  · rw [hRow]
    simp [hD01]
  · intro y hy
    rw [hRow] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hp0
    · exact hp1

/-! The labelled 20,793,605 high shape is represented by its centre `p`, six
spokes `D`, and six opposite vertices `X`. The required row condition says
each X vertex sees exactly its paired D vertices in the bare high graph. -/
structure TriplePair20793605Shape (G : SimpleGraph (Fin 67))
    (H : Finset (Fin 67)) where
  p : Fin 67
  D : Finset (Fin 67)
  X : Finset (Fin 67)
  p_mem : p ∈ H
  partition : H = insert p (D ∪ X)
  d_card : D.card = 6
  x_card : X.card = 6
  p_not_D : p ∉ D
  p_not_X : p ∉ X
  disjoint_DX : Disjoint D X
  p_bare_D : ∀ d ∈ D, Bare G p d
  X_pair_rows : ∀ x ∈ X, ∃ d₀ d₁, d₀ ≠ d₁ ∧ d₀ ∈ D ∧ d₁ ∈ D ∧
    Bare G p d₀ ∧ Bare G p d₁ ∧ bareRow G x ∩ H = {d₀,d₁}

theorem hTwoShape_of_triple_pair_20793605
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (shape : TriplePair20793605Shape G H)
    {x : Fin 67} (hxH : x ∈ H) (hxp : x ≠ shape.p) (hpx : ¬G.Adj shape.p x) :
    (bareRow G x ∩ H).card = 2 ∧
      (∀ y ∈ bareRow G x ∩ H, Bare G shape.p y) := by
  rw [shape.partition] at hxH
  rcases Finset.mem_insert.mp hxH with h | hx
  · exact False.elim (hxp h)
  · rcases Finset.mem_union.mp hx with hd | hx
    · exact False.elim (hpx (shape.p_bare_D x hd).1)
    · obtain ⟨d₀,d₁,h01,hd₀,hd₁,hp0,hp1,hRow⟩ := shape.X_pair_rows x hx
      exact two_shape_from_exact_bare_high_row h01 hRow hp0 hp1

/-- The local ten at a grade-ten centre cannot have six pure grade-nine spokes.
This is the actual graph-level closing caller for the propagation output. -/
theorem grade_ten_six_pure_nines_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) {p : Fin 67}
    (hp10 : bareDegree G p = 10)
    (hLocal : OrdinaryLocal G (bareRow G p))
    (D : Finset (Fin 67)) (hDsize : D.card = 6)
    (hDrow : D ⊆ bareRow G p)
    (hDpure : ∀ z ∈ D, PureAt G z ∧ bareDegree G z = 9) : False := by
  have hCap := local_bare_ten_pure_nines_at_most_five ctx.fourFree ctx.no14 hp10 hLocal
  have hSub : D ⊆ (bareRow G p).filter
      (fun z => PureAt G z ∧ bareDegree G z = 9) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hDrow hz,hDpure z hz⟩
  have hCard := Finset.card_le_card hSub
  omega

#print axioms grade_nine_two_high_terminal_propagates
#print axioms actual_grade_nine_probe
#print axioms Endpoint.raw_root_floor
#print axioms nine_x_needs_width_six
#print axioms ManyHigh.Context.raw_partition_bound
#print axioms ManyHigh.bare_row_cut
#print axioms bareContacts_partition
#print axioms grade_ten_spoke_has_grade_nine_width_six_terminal
#print axioms two_shape_from_exact_bare_high_row
#print axioms grade_ten_six_pure_nines_impossible
end Erdos151.Order67.RankElevenLastShape
