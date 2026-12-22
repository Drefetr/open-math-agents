import Order67Generalisation13RootContacts
import Mathlib.Tactic

/-! The order-67, degree-13 lower contact bound for a dominating root.

The key local observation is that an outsider with exactly one eligible
contact has a bare edge to its unique contact and is safely addable after that
contact is deleted. Two such outsiders cannot be assigned to the same root
neighbour. -/

namespace Erdos151.Order67.G13

open Finset SimpleGraph
open scoped Classical

noncomputable def eligibleCount (G : Graph) (v x : Fin 67) : ℕ :=
  ((G.neighborFinset v).filter fun y => Eligible G v y x).card

theorem bare_symm {G : Graph} {a b : Fin 67}
    (h : Bare G a b) : Bare G b a := by
  rcases h with ⟨hab, hNo⟩
  refine ⟨hab.symm, ?_⟩
  rintro ⟨z, hzb, hza⟩
  exact hNo ⟨z, hza, hzb⟩

theorem safe_insert_compatible {G : Graph} {S : Finset (Fin 67)}
    {x : Fin 67} (hS : Erdos151.Order67.Safe G S) (hx : x ∉ S)
    (hNoBare : ∀ y ∈ S, ¬ Bare G x y)
    (hNoTriangle : ∀ y ∈ S, ∀ z ∈ S,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) :
    Erdos151.Order67.Safe G (insert x S) := by
  constructor
  · intro a ha b hb c hc hTri
    simp only [Finset.mem_insert] at ha hb hc
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl hTri.1
      · rcases hc with rfl | hc
        · exact G.irrefl hTri.2.1
        · exact hNoTriangle b hb c hc hTri
    · rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact G.irrefl hTri.2.2
        · apply hNoTriangle a ha c hc
          exact ⟨hTri.1.symm, hTri.2.2, hTri.2.1⟩
      · rcases hc with rfl | hc
        · apply hNoTriangle a ha b hb
          exact ⟨hTri.2.1.symm, hTri.2.2.symm, hTri.1⟩
        · exact hS.1 a ha b hb c hc hTri
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (G.irrefl hab.1).elim
      · exact hNoBare b hb hab
    · rcases hb with rfl | hb
      · exact hNoBare a ha (bare_symm hab)
      · exact hS.2 a ha b hb hab

theorem triangle_forces_two_eligible
    {G : Graph} {v x y z : Fin 67}
    (hy : y ∈ G.neighborFinset v) (hz : z ∈ G.neighborFinset v)
    (hyz : y ≠ z)
    (hTri : G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :
    2 ≤ eligibleCount G v x := by
  have hyBare : ¬ Bare G v y := by
    intro h
    exact h.2 ⟨z, ((G.mem_neighborFinset v z).mp hz).symm, hTri.2.2.symm⟩
  have hzBare : ¬ Bare G v z := by
    intro h
    exact h.2 ⟨y, ((G.mem_neighborFinset v y).mp hy).symm, hTri.2.2⟩
  have hyE : y ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
    apply Finset.mem_filter.mpr
    refine ⟨hy, ?_⟩
    exact ⟨hTri.1.symm, fun h => (hyBare h).elim⟩
  have hzE : z ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
    apply Finset.mem_filter.mpr
    refine ⟨hz, ?_⟩
    exact ⟨hTri.2.1.symm, fun h => (hzBare h).elim⟩
  have hp : ({y, z} : Finset (Fin 67)) ⊆
      (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hyE
    · exact hzE
  have hpair : ({y, z} : Finset (Fin 67)).card = 2 := by simp [hyz]
  unfold eligibleCount
  rw [← hpair]
  exact Finset.card_le_card hp

theorem bare_contact_eligible
    {G : Graph} {v x y : Fin 67}
    (hxy : Bare G x y) :
    Eligible G v y x := by
  have hsymm := bare_symm hxy
  exact ⟨hsymm.1, fun _ => hsymm⟩

theorem eligible_unique_of_card_one
    {G : Graph} {v x y z : Fin 67}
    (hCount : eligibleCount G v x = 1)
    (hy : y ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x))
    (hz : z ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x)) :
    z = y := by
  by_contra hne
  have hp : ({y, z} : Finset (Fin 67)) ⊆
      (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hy
    · exact hz
  have hyz : y ≠ z := by intro h; exact hne h.symm
  have hpair : ({y, z} : Finset (Fin 67)).card = 2 := by simp [hyz]
  have htwo : 2 ≤ eligibleCount G v x := by
    unfold eligibleCount
    rw [← hpair]
    exact Finset.card_le_card hp
  omega

theorem eligible_mem_of_card_one
    {G : Graph} {v x : Fin 67}
    (hCount : eligibleCount G v x = 1) :
    ∃ y ∈ G.neighborFinset v, Eligible G v y x := by
  have hCard : ((G.neighborFinset v).filter (fun y => Eligible G v y x)).card = 1 := by
    exact hCount
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hCard
  have hMem : y ∈ (G.neighborFinset v).filter (fun z => Eligible G v z x) := by
    rw [hy]
    simp
  exact ⟨y, (Finset.mem_filter.mp hMem).1, (Finset.mem_filter.mp hMem).2⟩

private theorem eligible_count_pos_of_dominates
    {G : Graph} {v x : Fin 67} {S : Finset (Fin 67)}
    (hSafe : Erdos151.Order67.Safe G S) (hSCard : S.card = 13)
    (hNoSafe : ∀ T : Finset (Fin 67), Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hDom : Dominates G v)
    (hx : x ∈ outside G v)
    (hS : S = G.neighborFinset v) :
    1 ≤ eligibleCount G v x := by
  by_contra hPos
  have hCount : eligibleCount G v x = 0 := Nat.eq_zero_of_not_pos (by omega)
  have hxProps : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have hxNotS : x ∉ S := by
    rw [hS]
    intro hmem
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hmem)
  have hAdjSome := hDom x hx
  obtain ⟨y, hyAdj, hxy⟩ := hAdjSome
  have hyS : y ∈ S := by rw [hS]; exact (G.mem_neighborFinset v y).mpr hyAdj
  have hNoBare : ∀ z ∈ S, ¬ Bare G x z := by
    intro z hzS hBare
    have hzBareMem : z ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
      rw [hS] at hzS
      exact Finset.mem_filter.mpr ⟨hzS, bare_contact_eligible hBare⟩
    have : 1 ≤ eligibleCount G v x := by
      unfold eligibleCount
      exact Finset.card_pos.mpr ⟨z, hzBareMem⟩
    omega
  have hNoTri : ∀ z ∈ S, ∀ w ∈ S,
      ¬ (G.Adj x z ∧ G.Adj x w ∧ G.Adj z w) := by
    intro z hz w hw hTri
    have hne : z ≠ w := by
      intro heq
      subst w
      exact G.irrefl hTri.2.2
    have hzN : z ∈ G.neighborFinset v := by rw [hS] at hz; exact hz
    have hwN : w ∈ G.neighborFinset v := by rw [hS] at hw; exact hw
    have hTwo := triangle_forces_two_eligible hzN hwN hne hTri
    omega
  have hSafeAdd := safe_insert_compatible hSafe hxNotS hNoBare hNoTri
  have hCardAdd : (insert x S).card = 14 := by simp [hxNotS, hSCard]
  have := hNoSafe (insert x S) hSafeAdd
  omega

theorem single_eligible_contact_repairable_of_not_addable
    {G : Graph} {v x : Fin 67} {S : Finset (Fin 67)}
    (hSafe : Erdos151.Order67.Safe G S)
    (hNotAdd : ¬ Erdos151.Order67.Safe G (insert x S))
    (hx : x ∈ outside G v)
    (hS : S = G.neighborFinset v)
    (hCount : eligibleCount G v x = 1) :
    ∃ y ∈ S, Bare G y x ∧ Erdos151.Order67.Safe G (insert x (S.erase y)) := by
  obtain ⟨y, hyN, hyElig⟩ := eligible_mem_of_card_one hCount
  have hyS : y ∈ S := by rw [hS]; exact hyN
  have hyFilter : y ∈ (G.neighborFinset v).filter (fun z => Eligible G v z x) :=
    Finset.mem_filter.mpr ⟨hyN, hyElig⟩
  have hxProps : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have hxNotS : x ∉ S := by
    rw [hS]
    intro hmem
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hmem)
  have hUnique : ∀ z ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x), z = y := by
    intro z hz
    exact eligible_unique_of_card_one hCount hyFilter hz
  have hNoTri : ∀ z ∈ S, ∀ w ∈ S,
      ¬ (G.Adj x z ∧ G.Adj x w ∧ G.Adj z w) := by
    intro z hz w hw hTri
    have hne : z ≠ w := by
      intro heq
      subst w
      exact G.irrefl hTri.2.2
    have hzN : z ∈ G.neighborFinset v := by rw [hS] at hz; exact hz
    have hwN : w ∈ G.neighborFinset v := by rw [hS] at hw; exact hw
    have hTwo := triangle_forces_two_eligible hzN hwN hne hTri
    omega
  have hNoBareOther : ∀ z ∈ S, z ≠ y → ¬ Bare G x z := by
    intro z hz hzy hBare
    have hzMem : z ∈ (G.neighborFinset v).filter (fun w => Eligible G v w x) := by
      rw [hS] at hz
      exact Finset.mem_filter.mpr ⟨hz, bare_contact_eligible hBare⟩
    exact hzy (hUnique z hzMem)
  have hBareY : Bare G x y := by
    by_contra hNotBare
    have hNoBare : ∀ z ∈ S, ¬ Bare G x z := by
      intro z hz
      by_cases hzy : z = y
      · subst z
        exact hNotBare
      · exact hNoBareOther z hz hzy
    have hSafeAdd := safe_insert_compatible hSafe hxNotS hNoBare hNoTri
    exact hNotAdd hSafeAdd
  have hNoBareErase : ∀ z ∈ S.erase y, ¬ Bare G x z := by
    intro z hz
    exact hNoBareOther z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
  have hNoTriErase : ∀ z ∈ S.erase y, ∀ w ∈ S.erase y,
      ¬ (G.Adj x z ∧ G.Adj x w ∧ G.Adj z w) := by
    intro z hz w hw hTri
    exact hNoTri z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw) hTri
  have hSafeErase : Erdos151.Order67.Safe G (S.erase y) := by
    constructor
    · intro a ha b hb c hc hTri
      exact hSafe.1 a (Finset.mem_of_mem_erase ha)
        b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc) hTri
    · intro a ha b hb hab
      exact hSafe.2 a (Finset.mem_of_mem_erase ha)
        b (Finset.mem_of_mem_erase hb) hab
  have hxNotErase : x ∉ S.erase y := by
    intro h
    exact hxNotS (Finset.mem_of_mem_erase h)
  have hSafeRepair := safe_insert_compatible hSafeErase hxNotErase hNoBareErase hNoTriErase
  exact ⟨y, hyS, bare_symm hBareY, hSafeRepair⟩

/-- If a degree-thirteen neighbourhood dominates all its outsiders, at least
93 eligible contacts enter it. The exceptional one-contact outsiders inject
into the thirteen root neighbours. -/
theorem degree_thirteen_dominating_contacts_lower
    (G : Graph) (v : Fin 67)
    (hSafe : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hNoSafe : ∀ T : Finset (Fin 67), Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hDom : Dominates G v)
    (hN : (G.neighborFinset v).card = 13)
    (hX : (outside G v).card = 53) :
    93 ≤ contacts G v := by
  let X := outside G v
  let S := G.neighborFinset v
  let D := X.filter (fun x => eligibleCount G v x = 1)
  have hxNotS : ∀ x ∈ X, x ∉ S := by
    intro x hx hxS
    have hxProps : x ≠ v ∧ ¬ G.Adj v x := by simpa [X, outside] using hx
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hPos : ∀ x ∈ X, 1 ≤ eligibleCount G v x := by
    intro x hx
    exact eligible_count_pos_of_dominates hSafe hN hNoSafe hDom hx rfl
  have hxNotAdd : ∀ x ∈ X, ¬ Erdos151.Order67.Safe G (insert x S) := by
    intro x hx hAdd
    have hxN := hxNotS x hx
    have hCardAdd : (insert x S).card = 14 := by
      rw [card_insert_of_notMem hxN, hN]
    have hBound := hNoSafe (insert x S) hAdd
    omega
  let repair (x : {x // x ∈ D}) :=
    single_eligible_contact_repairable_of_not_addable hSafe
      (hxNotAdd x.val (Finset.mem_filter.mp x.2).1)
      (Finset.mem_filter.mp x.2).1 rfl (Finset.mem_filter.mp x.2).2
  let pivot (x : {x // x ∈ D}) : {y // y ∈ S} :=
    ⟨Classical.choose (repair x), (Classical.choose_spec (repair x)).1⟩
  have hPivotInj : Function.Injective pivot := by
    intro xx zz hp
    by_contra hne
    have hxD := xx.property
    have hzD := zz.property
    have hxOutside : xx.val ∈ X := (Finset.mem_filter.mp hxD).1
    have hzOutside : zz.val ∈ X := (Finset.mem_filter.mp hzD).1
    have hSpecX := Classical.choose_spec (repair xx)
    have hSpecZ := Classical.choose_spec (repair zz)
    have hY : (pivot xx).val ∈ S := (pivot xx).property
    have hBareX : Bare G (pivot xx).val xx.val := hSpecX.2.1
    have hBareZ : Bare G (pivot zz).val zz.val := hSpecZ.2.1
    have hxzNe : xx.val ≠ zz.val := by
      intro heq
      apply hne
      exact Subtype.ext heq
    have hNoAdj : ¬ G.Adj xx.val zz.val := by
      intro hxz
      apply hBareX.2
      have hPivotVals : (pivot xx).val = (pivot zz).val := congrArg Subtype.val hp
      have hBareZ' : Bare G (pivot xx).val zz.val := by rw [hPivotVals]; exact hBareZ
      exact ⟨zz.val, hBareZ'.1.symm, hxz.symm⟩
    let T := S.erase (pivot xx).val
    have hSafeX : Erdos151.Order67.Safe G (insert xx.val T) := by
      change Erdos151.Order67.Safe G
        (insert xx.val (S.erase (Classical.choose (repair xx))))
      exact hSpecX.2.2
    have hSafeZ : Erdos151.Order67.Safe G (insert zz.val T) := by
      have hpv : (pivot xx).val = (pivot zz).val := congrArg Subtype.val hp
      change Erdos151.Order67.Safe G
        (insert zz.val (S.erase (pivot xx).val))
      rw [hpv]
      change Erdos151.Order67.Safe G
        (insert zz.val (S.erase (Classical.choose (repair zz))))
      exact hSpecZ.2.2
    have hzNotS : zz.val ∉ S := hxNotS zz.val hzOutside
    have hzNotCombined : zz.val ∉ insert xx.val T := by
      intro hzmem
      rcases Finset.mem_insert.mp hzmem with hzx | hzT
      · exact hxzNe hzx.symm
      · exact hzNotS (Finset.mem_erase.mp hzT).2
    have hxNotT : xx.val ∉ T := by
      intro h
      exact hxNotS xx.val hxOutside (Finset.mem_of_mem_erase h)
    have hNoBare : ∀ t ∈ insert xx.val T, ¬ Bare G zz.val t := by
      intro t ht hBare
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact hNoAdj hBare.1.symm
      · have htS : t ∈ S := (Finset.mem_erase.mp htT).2
        exact hSafeZ.2 zz.val (Finset.mem_insert_self zz.val T) t
          (Finset.mem_insert_of_mem htT) hBare
    have hNoTri : ∀ t ∈ insert xx.val T, ∀ u ∈ insert xx.val T,
        ¬ (G.Adj zz.val t ∧ G.Adj zz.val u ∧ G.Adj t u) := by
      intro t ht u hu hTri
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact hNoAdj hTri.1.symm
      · rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hNoAdj hTri.2.1.symm
        · exact hSafeZ.1 zz.val (Finset.mem_insert_self zz.val T) t
            (Finset.mem_insert_of_mem htT) u (Finset.mem_insert_of_mem huT) hTri
    have hSafePair := safe_insert_compatible hSafeX hzNotCombined hNoBare hNoTri
    have hTCard : T.card = 12 := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hY, hN]
    have hPairCard : (insert zz.val (insert xx.val T)).card = 14 := by
      rw [card_insert_of_notMem hzNotCombined,
        card_insert_of_notMem hxNotT, hTCard]
    have hBound := hNoSafe (insert zz.val (insert xx.val T)) hSafePair
    omega
  have hDcard : D.card ≤ 13 := by
    have hCard := Fintype.card_le_of_injective pivot hPivotInj
    simpa only [Fintype.card_coe, S, hN] using hCard
  have hPoint : ∀ x ∈ X,
      2 ≤ eligibleCount G v x + if x ∈ D then 1 else 0 := by
    intro x hx
    by_cases hd : x ∈ D
    · have hCount := (Finset.mem_filter.mp hd).2
      simp [hd, hCount]
    · have hCountNe : eligibleCount G v x ≠ 1 := by
        intro hCount
        exact hd (Finset.mem_filter.mpr ⟨hx, hCount⟩)
      have hp := hPos x hx
      simp [hd]
      omega
  have hSummed : 2 * X.card ≤
      (∑ x ∈ X, eligibleCount G v x) + D.card := by
    have h := Finset.sum_le_sum fun x hx => hPoint x hx
    have hLeft : (∑ x ∈ X, 2) = 2 * X.card := by simp [Nat.mul_comm]
    have hRight : (∑ x ∈ X, (eligibleCount G v x + if x ∈ D then 1 else 0)) =
        (∑ x ∈ X, eligibleCount G v x) + D.card := by
      rw [Finset.sum_add_distrib]
      congr 1
      have hDX : D ⊆ X := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have hFilter : X.filter (fun x => x ∈ D) = D := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hxD⟩
          exact hxD
        · intro hxD
          exact ⟨hDX hxD, hxD⟩
      have hFilterCard : (X.filter (fun x => x ∈ D)).card = D.card :=
        congrArg Finset.card hFilter
      calc
        (∑ x ∈ X, if x ∈ D then 1 else 0) =
            (∑ x ∈ X.filter (fun x => x ∈ D), 1) := by
          rw [← Finset.sum_filter]
        _ = (X.filter (fun x => x ∈ D)).card := by simp
        _ = D.card := hFilterCard
    rw [hLeft, hRight] at h
    exact h
  have hContactEq : contacts G v = ∑ x ∈ X, eligibleCount G v x := by
    rfl
  rw [hContactEq]
  have hFinal : 93 ≤ ∑ x ∈ X, eligibleCount G v x := by
    have hTmp := hSummed
    rw [hX] at hTmp
    omega
  exact hFinal

#print axioms degree_thirteen_dominating_contacts_lower

end Erdos151.Order67.G13
