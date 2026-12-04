import Order67EightMarkFiniteBridge
import Order67BarePacking
import Order67LowContactBudget

/-!
An ambient-graph interface to the certified eight-mark terminal obstruction.
The fourteen labelled highs have the concrete profile documented in
Order67EightMarkCoverageCertificate. Terminal hypotheses are stated using
independent sets, ambient bare contacts, and the established exchange budgets.
-/

namespace Erdos151.Order67.EightMarkBridge

open Finset SimpleGraph
open scoped BigOperators

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def highSet (label : Fin 14 ↪ Fin n) : Finset (Fin n) := univ.map label

noncomputable def support (label : Fin 14 ↪ Fin n) (I : Finset (Fin n)) :
    Finset (Fin 14) := by
  classical
  exact univ.filter fun x => label x ∈ I

noncomputable def lowNeighborhood (label : Fin 14 ↪ Fin n)
    (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin 14) := by
  classical
  exact univ.filter fun x => Bare G v (label x)

@[simp] theorem mem_support (label : Fin 14 ↪ Fin n) (I : Finset (Fin n)) (x : Fin 14) :
    x ∈ support label I ↔ label x ∈ I := by
  classical
  simp [support]

@[simp] theorem mem_lowNeighborhood (label : Fin 14 ↪ Fin n) (v : Fin n) (x : Fin 14) :
    x ∈ lowNeighborhood label G v ↔ Bare G v (label x) := by
  classical
  simp [lowNeighborhood]

@[simp] theorem highSet_card (label : Fin 14 ↪ Fin n) : (highSet label).card = 14 := by
  simp [highSet]

theorem label_mem_highSet (label : Fin 14 ↪ Fin n) (x : Fin 14) :
    label x ∈ highSet label :=
  mem_map.mpr ⟨x, mem_univ _, rfl⟩

theorem support_map (label : Fin 14 ↪ Fin n) (I : Finset (Fin n)) :
    (support label I).map label = I ∩ highSet label := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    exact mem_inter.mpr ⟨(mem_support label I x).mp hx, label_mem_highSet label x⟩
  · intro hv
    obtain ⟨hi, hh⟩ := mem_inter.mp hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hh
    exact mem_map.mpr ⟨x, (mem_support label I x).mpr hi, rfl⟩

theorem omitted_map (label : Fin 14 ↪ Fin n) (I : Finset (Fin n)) (mark : Fin 14) :
    ((univ \ support label I).erase mark).map label =
      (highSet label \ I).erase (label mark) := by
  classical
  rw [map_erase, map_sdiff, support_map]
  congr 1
  ext x
  simp only [highSet, mem_sdiff, mem_inter]
  tauto

theorem bareContacts_map (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, Bare G (label i) (label j) ↔ j ∈ highNeighbors i)
    (S : Finset (Fin 14)) (i : Fin 14) :
    bareContacts G (S.map label) (label i) = cross S i := by
  classical
  unfold bareContacts cross
  rw [filter_map, card_map]
  congr 1
  ext j
  simp only [mem_filter, mem_inter, Function.comp_apply, hEdges]

theorem bareContacts_support (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, Bare G (label i) (label j) ↔ j ∈ highNeighbors i)
    (I : Finset (Fin n)) (i : Fin 14) :
    bareContacts G (I ∩ highSet label) (label i) = cross (support label I) i := by
  rw [← support_map]
  exact bareContacts_map label hEdges _ i

theorem bareContacts_low_support (label : Fin 14 ↪ Fin n)
    (I : Finset (Fin n)) (v : Fin n) :
    bareContacts G (I ∩ highSet label) v =
      (support label I ∩ lowNeighborhood label G v).card := by
  classical
  rw [← support_map]
  unfold bareContacts
  rw [filter_map, card_map]
  congr 1
  ext j
  simp only [mem_filter, mem_inter, Function.comp_apply, mem_lowNeighborhood]

theorem support_independent (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, Bare G (label i) (label j) ↔ j ∈ highNeighbors i)
    {I : Finset (Fin n)} (hI : G.IsIndepSet I) : independent (support label I) := by
  intro i hi
  apply Finset.disjoint_left.mpr
  intro j hj hjN
  have hb := (hEdges i j).mpr hjN
  exact hI ((mem_support label I i).mp hi) ((mem_support label I j).mp hj) hb.1.ne hb.1

theorem lowNeighborhood_independent (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, Bare G (label i) (label j) ↔ j ∈ highNeighbors i)
    (v : Fin n) : independent (lowNeighborhood label G v) := by
  intro i hi
  apply Finset.disjoint_left.mpr
  intro j hj hjN
  have hb := (hEdges i j).mpr hjN
  exact hb.2 ⟨v, ((mem_lowNeighborhood label v i).mp hi).1,
    ((mem_lowNeighborhood label v j).mp hj).1⟩

theorem lowNeighborhood_card_le (label : Fin 14 ↪ Fin n) (v : Fin n) :
    (lowNeighborhood label G v).card ≤ bareDegree G v := by
  classical
  rw [← card_map label]
  apply card_le_card
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  exact mem_filter.mpr ⟨mem_univ _, (mem_lowNeighborhood label v i).mp hi⟩

private theorem contacts_mono {S T : Finset (Fin n)} (h : S ⊆ T) (v : Fin n) :
    bareContacts G S v ≤ bareContacts G T v := by
  classical
  exact card_le_card (filter_subset_filter _ h)

/-- Separate the center, unavoidable high crossings, and the remaining excess
without discarding any physical vertex. -/
theorem raw_remaining_budget {I H : Finset (Fin n)} {m : Fin n}
    (hI : G.IsIndepSet I) (hm : m ∉ I) {floor bound center : ℕ}
    (hFloor : floor ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hRaw : (∑ x ∈ I, bareDegree G x) ≤ bound)
    (hCenter : center ≤ bareContacts G I m - 2) :
    floor + center + (∑ y ∈ (H \ I).erase m, (bareContacts G (I ∩ H) y - 2)) +
      bareRemainingExcess G H I m ≤ bound := by
  classical
  let O := (univ \ I).erase m
  let U := (H \ I).erase m
  have hSub : U ⊆ O := by
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩⟩
  have hBase : (∑ y ∈ U, (bareContacts G (I ∩ H) y - 2)) ≤
      ∑ y ∈ O, (bareContacts G I y - 2) := by
    calc
      _ ≤ ∑ y ∈ U, (bareContacts G I y - 2) :=
        sum_le_sum fun y _ => Nat.sub_le_sub_right (contacts_mono inter_subset_left y) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hOut : m ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, hm⟩
  have hSplit := sum_erase_add (univ \ I) (fun y => bareContacts G I y - 2) hOut
  have hDegree := bareDegree_sum_eq_effective_add_excess hI
  unfold bareRemainingExcess
  change floor + center + (∑ y ∈ U, (bareContacts G (I ∩ H) y - 2)) +
      ((∑ y ∈ O, (bareContacts G I y - 2)) -
        ∑ y ∈ U, (bareContacts G (I ∩ H) y - 2)) ≤ bound
  change (∑ y ∈ O, (bareContacts G I y - 2)) + (bareContacts G I m - 2) =
    ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hSplit
  omega

theorem support_raw_bound (label : Fin 14 ↪ Fin n)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    {I : Finset (Fin n)} (i : Fin 8)
    (hCard : I.card = 12) (hWidth : (support label I).card = width i)
    (hLow : ∀ v ∈ I \ highSet label, bareDegree G v ≤ 5) :
    (∑ x ∈ I, bareDegree G x) ≤ rawBound i (support label I) := by
  classical
  have hCardSplit := card_sdiff_add_card_inter I (highSet label)
  have hHighCard : (I ∩ highSet label).card = width i := by
    rw [← support_map, card_map, hWidth]
  have hLowCard : (I \ highSet label).card = 12 - width i := by omega
  have hLowSum : (∑ x ∈ I \ highSet label, bareDegree G x) ≤ 5 * (12 - width i) := by
    have h := sum_le_sum (s := I \ highSet label) hLow
    simpa only [sum_const, smul_eq_mul, hLowCard, Nat.mul_comm] using h
  have hDiff : I \ (I ∩ highSet label) = I \ highSet label := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hSplit := sum_sdiff (f := bareDegree G)
    (show I ∩ highSet label ⊆ I from inter_subset_left)
  rw [hDiff, ← support_map, sum_map] at hSplit
  have hHighSum : (∑ x ∈ support label I, bareDegree G (label x)) =
      ∑ x ∈ support label I, ((highNeighbors x).card + lowSpokes x) :=
    sum_congr rfl fun x _ => hGrade x
  rw [hHighSum] at hSplit
  unfold rawBound
  omega

theorem terminal_center_contacts (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    {I : Finset (Fin n)} (i : Fin 8)
    (hCard : I.card = 12) (hWidth : (support label I).card = width i)
    (hHigh : ∀ x ∈ highNeighbors (source i), label x ∈ I)
    (hOld : ∀ l ∈ I \ highSet label, Bare G (label (source i)) l) :
    bareContacts G I (label (source i)) =
      (highNeighbors (source i)).card + (12 - width i) := by
  classical
  have hCardSplit := card_sdiff_add_card_inter I (highSet label)
  have hHighCard : (I ∩ highSet label).card = width i := by
    rw [← support_map, card_map, hWidth]
  have hLowCard : (I \ highSet label).card = 12 - width i := by omega
  have hLowContacts : bareContacts G (I \ highSet label) (label (source i)) =
      12 - width i := by
    unfold bareContacts
    rw [filter_eq_self.mpr hOld, hLowCard]
  have hHighSub : highNeighbors (source i) ⊆ support label I :=
    fun x hx => (mem_support label I x).mpr (hHigh x hx)
  have hHighContacts : bareContacts G (I ∩ highSet label) (label (source i)) =
      (highNeighbors (source i)).card := by
    rw [bareContacts_support label hEdges]
    unfold cross
    rw [inter_eq_right.mpr hHighSub]
  have hPart := bareContacts_partition (G := G) (I := I) (H := highSet label) (label (source i))
  omega

theorem terminal_remaining_bound (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    {I : Finset (Fin n)} (i : Fin 8) (hI : G.IsIndepSet I)
    (hCard : I.card = 12) (hWidth : (support label I).card = width i)
    (hOut : label (source i) ∉ I)
    (hHigh : ∀ x ∈ highNeighbors (source i), label x ∈ I)
    (hOld : ∀ l ∈ I \ highSet label, Bare G (label (source i)) l)
    (hLow : ∀ v ∈ I \ highSet label, bareDegree G v ≤ 5)
    (hFloor : 84 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    84 + centerExcess i + highExcess i (support label I) +
        bareRemainingExcess G (highSet label) I (label (source i)) ≤
      rawBound i (support label I) := by
  classical
  have hRaw := support_raw_bound label hGrade i hCard hWidth hLow
  have hCenter := terminal_center_contacts label hEdges i hCard hWidth hHigh hOld
  have hBudget := raw_remaining_budget (H := highSet label) hI hOut hFloor hRaw
    (show centerExcess i ≤ bareContacts G I (label (source i)) - 2 by rw [hCenter]; rfl)
  have hHighExcess :
      (∑ y ∈ (highSet label \ I).erase (label (source i)),
        (bareContacts G (I ∩ highSet label) y - 2)) =
        highExcess i (support label I) := by
    rw [← omitted_map, sum_map]
    exact sum_congr rfl fun x _ => congrArg (fun k => k - 2)
      (bareContacts_support label hEdges I x)
  rwa [hHighExcess] at hBudget

theorem terminal_of_graph (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    (hSpokes : ∀ x, bareContacts G (univ \ highSet label) (label x) = lowSpokes x)
    {I : Finset (Fin n)} (i : Fin 8) (hI : G.IsIndepSet I)
    (hCard : I.card = 12) (hWidth : (support label I).card = width i)
    (hOut : label (source i) ∉ I)
    (hHigh : ∀ x ∈ highNeighbors (source i), label x ∈ I)
    (hOld : ∀ l ∈ I \ highSet label, Bare G (label (source i)) l)
    (hLow : ∀ v ∈ I \ highSet label, bareDegree G v ≤ 5)
    (hFloor : 84 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    Terminal i (support label I) := by
  classical
  have hRaw := terminal_remaining_bound label hEdges hGrade i hI hCard hWidth
    hOut hHigh hOld hLow hFloor
  refine ⟨hWidth, fun h => hOut ((mem_support label I (source i)).mp h),
    fun x hx => (mem_support label I x).mpr (hHigh x hx),
    support_independent label hEdges hI, by omega, ?_⟩
  have hSpokeBound : ∀ x ∈ I ∩ highSet label,
      bareContacts G (univ \ highSet label) x ≤ 8 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_inter.mp hx).2
    rw [hSpokes]
    exact (by decide : ∀ j : Fin 14, lowSpokes j ≤ 8) j
  have hBudget := bare_terminal_remaining_excess_cap hI
    (label_mem_highSet label (source i)) hOut hLow hSpokeBound hFloor
  have hHighCard : (I ∩ highSet label).card = width i := by
    rw [← support_map, card_map, hWidth]
  have hCardSplit := card_sdiff_add_card_inter I (highSet label)
  have hLowCard : (I \ highSet label).card = 12 - width i := by omega
  have hRetained : bareRetainedLows G (highSet label) I (label (source i)) =
      I \ highSet label := filter_eq_self.mpr hOld
  have hDeficit : (∑ x ∈ I ∩ highSet label,
      (8 - bareContacts G (univ \ highSet label) x)) =
      ∑ x ∈ support label I, (8 - lowSpokes x) := by
    rw [← support_map, sum_map]
    exact sum_congr rfl fun x _ => congrArg (fun k => 8 - k) (hSpokes x)
  have hShortage : (∑ x ∈ (highSet label \ I).erase (label (source i)),
      (2 - bareContacts G (I ∩ highSet label) x)) =
      ∑ x ∈ (univ \ support label I).erase (source i),
        (2 - cross (support label I) x) := by
    rw [← omitted_map, sum_map]
    exact sum_congr rfl fun x _ => congrArg (fun k => 2 - k)
      (bareContacts_support label hEdges I x)
  rw [hRetained, hLowCard, hDeficit, hShortage, hCard, hHighCard, highSet_card] at hBudget
  omega

/-- Every old low in a full high-pair-swap terminal is retained, or has two
distinct bare contacts to the newly selected highs. This structural condition
implies the single-contact prohibition used by the incidence clauses. -/
theorem no_singleton_of_full_low_swaps {I H : Finset (Fin n)} {v : Fin n}
    (hI : G.IsIndepSet I)
    (hSwap : v ∈ I ∨ ∃ a ∈ I ∩ H, ∃ b ∈ I ∩ H,
      a ≠ b ∧ Bare G v a ∧ Bare G v b) :
    bareContacts G (I ∩ H) v ≠ 1 := by
  classical
  rcases hSwap with hIn | ⟨a, ha, b, hb, hne, hva, hvb⟩
  · have hZero : bareContacts G (I ∩ H) v = 0 := by
      unfold bareContacts
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hBare
      exact hI hIn (mem_inter.mp hx).1 hBare.1.ne hBare.1
    omega
  · have hSub : ({a, b} : Finset (Fin n)) ⊆ (I ∩ H).filter (Bare G v) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨ha, hva⟩
      · exact mem_filter.mpr ⟨hb, hvb⟩
    have hCard := card_le_card hSub
    have hTwo : ({a, b} : Finset (Fin n)).card = 2 := by simp [hne]
    change ({a, b} : Finset (Fin n)).card ≤ bareContacts G (I ∩ H) v at hCard
    omega

/-- The explicit predecessor hypotheses for the closed typed profile.
No SAT variable, formula, enumerated-option membership, or contradiction is
assumed here. Overlap is the graph-level exchange bound; fullLowSwaps supplies
physical discarded-low witnesses rather than a Boolean compatibility premise. -/
structure TerminalSystem (G : SimpleGraph (Fin n)) (label : Fin 14 ↪ Fin n) where
  sets : Fin 8 → Finset (Fin n)
  independent : ∀ i, G.IsIndepSet (sets i)
  order : ∀ i, (sets i).card = 12
  highWidth : ∀ i, (support label (sets i)).card = width i
  omitsSource : ∀ i, label (source i) ∉ sets i
  retainsHighs : ∀ i x, x ∈ highNeighbors (source i) → label x ∈ sets i
  retainsLows : ∀ i l, l ∈ sets i \ highSet label → Bare G (label (source i)) l
  effectiveFloor : ∀ i, 84 ≤ ∑ y ∈ univ \ sets i, min (bareContacts G (sets i) y) 2
  fullLowSwaps : ∀ i v, v ∉ highSet label → Bare G (label (source i)) v →
    v ∈ sets i ∨ ∃ a ∈ sets i ∩ highSet label, ∃ b ∈ sets i ∩ highSet label,
      a ≠ b ∧ Bare G v a ∧ Bare G v b
  overlap : ∀ i j, label (source j) ∈ sets i →
    ((sets i ∩ highSet label) ∩ (sets j ∩ highSet label)).card ≤
      slots j + bareRemainingExcess G (highSet label) (sets i) (label (source i))

theorem support_inter_card (label : Fin 14 ↪ Fin n) (I J : Finset (Fin n)) :
    (support label I ∩ support label J).card =
      ((I ∩ highSet label) ∩ (J ∩ highSet label)).card := by
  classical
  rw [← support_map, ← support_map, ← map_inter, card_map]

private theorem bare_symm {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨v, hva, hvb⟩ => h.2 ⟨v, hvb, hva⟩⟩

/-- From actual ambient graph vertices and eight independent terminal sets,
construct an assignment satisfying every clause of the certified finite core.
The support lists and common-low lists are proved exhaustive in the kernel. -/
theorem graph_terminal_assignment (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    (hSpokes : ∀ x, bareContacts G (univ \ highSet label) (label x) = lowSpokes x)
    (hLow : ∀ v, v ∉ highSet label → bareDegree G v ≤ 5)
    (system : TerminalSystem G label) (v : Fin n) (hv : v ∉ highSet label)
    (hFour : Bare G (label 4) v) (hEight : Bare G (label 8) v) :
    eightMarkCoverageCore.covered
      (assignment (fun i => support label (system.sets i)) (lowNeighborhood label G v)) := by
  classical
  let selected := fun i => support label (system.sets i)
  let low := lowNeighborhood label G v
  have hLocalLow (i : Fin 8) : ∀ l ∈ system.sets i \ highSet label, bareDegree G l ≤ 5 :=
    fun l hl => hLow l (mem_sdiff.mp hl).2
  have hTerminal (i : Fin 8) : Terminal i (selected i) :=
    terminal_of_graph label hEdges hGrade hSpokes i (system.independent i)
      (system.order i) (system.highWidth i) (system.omitsSource i)
      (system.retainsHighs i) (system.retainsLows i) (hLocalLow i) (system.effectiveFloor i)
  have hRemaining (i : Fin 8) :
      bareRemainingExcess G (highSet label) (system.sets i) (label (source i)) ≤
        allowance i (selected i) := by
    have h := terminal_remaining_bound label hEdges hGrade i (system.independent i)
      (system.order i) (system.highWidth i) (system.omitsSource i)
      (system.retainsHighs i) (system.retainsLows i) (hLocalLow i) (system.effectiveFloor i)
    unfold allowance
    change 84 + centerExcess i + highExcess i (selected i) +
      bareRemainingExcess G (highSet label) (system.sets i) (label (source i)) ≤
      rawBound i (selected i) at h
    omega
  have hMask : LowMask low := by
    refine ⟨lowNeighborhood_independent label hEdges v,
      (lowNeighborhood_card_le label v).trans (hLow v hv), ?_, ?_⟩
    · exact (mem_lowNeighborhood label v 4).mpr (bare_symm hFour)
    · exact (mem_lowNeighborhood label v 8).mpr (bare_symm hEight)
  apply assignment_satisfies selected low hTerminal hMask
  · intro i j hChosen
    have h := system.overlap i j ((mem_support label (system.sets i) (source j)).mp hChosen)
    change (support label (system.sets i) ∩ support label (system.sets j)).card ≤ _
    rw [support_inter_card]
    exact h.trans (Nat.add_le_add_left (hRemaining i) _)
  · intro i
    have h := bareContacts_low_le_remainingExcess_add_two (system.independent i)
      (label_mem_highSet label (source i)) hv
    rw [bareContacts_low_support] at h
    exact h.trans (Nat.add_le_add_right (hRemaining i) 2)
  · intro i hSource
    have hBare : Bare G (label (source i)) v :=
      bare_symm ((mem_lowNeighborhood label v (source i)).mp hSource)
    have hNo := no_singleton_of_full_low_swaps (system.independent i)
      (system.fullLowSwaps i v hv hBare)
    rwa [bareContacts_low_support] at hNo

/-- The explicit typed graph profile has no terminal system satisfying its
stated predecessor conditions and its compulsory common bare low. This is the
graph-to-formula-to-resolution contradiction, with no CNF assumption. -/
theorem no_eight_mark_terminal_configuration (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    (hSpokes : ∀ x, bareContacts G (univ \ highSet label) (label x) = lowSpokes x)
    (hLow : ∀ v, v ∉ highSet label → bareDegree G v ≤ 5)
    (system : TerminalSystem G label)
    (hCommon : ∃ v, v ∉ highSet label ∧ Bare G (label 4) v ∧ Bare G (label 8) v) :
    False := by
  obtain ⟨v, hv, hFour, hEight⟩ := hCommon
  exact eight_mark_coverage_core_excluded ⟨_, graph_terminal_assignment label
    hEdges hGrade hSpokes hLow system v hv hFour hEight⟩

/-- Diameter two and purity at the two relevant highs supply the physical
common-low witness, so even that witness need not be assumed in the final
normal-form version. All terminal and profile hypotheses remain explicit. -/
theorem no_eight_mark_diameter_two_configuration (label : Fin 14 ↪ Fin n)
    (hEdges : ∀ x y, Bare G (label x) (label y) ↔ y ∈ highNeighbors x)
    (hGrade : ∀ x, bareDegree G (label x) = (highNeighbors x).card + lowSpokes x)
    (hSpokes : ∀ x, bareContacts G (univ \ highSet label) (label x) = lowSpokes x)
    (hLow : ∀ v, v ∉ highSet label → bareDegree G v ≤ 5)
    (system : TerminalSystem G label)
    (hDiameter : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ v, G.Adj a v ∧ G.Adj b v)
    (hPureFour : ∀ v, G.Adj (label 4) v → Bare G (label 4) v)
    (hPureEight : ∀ v, G.Adj (label 8) v → Bare G (label 8) v) : False := by
  have hNe : label 4 ≠ label 8 := fun h => (by decide : (4 : Fin 14) ≠ 8) (label.injective h)
  have hNonadj : ¬ G.Adj (label 4) (label 8) := by
    intro h
    exact (by decide : (8 : Fin 14) ∉ highNeighbors 4) ((hEdges 4 8).mp (hPureFour _ h))
  obtain ⟨v, hFour, hEight⟩ := hDiameter (label 4) (label 8) hNe hNonadj
  have hv : v ∉ highSet label := by
    intro h
    obtain ⟨x, _, rfl⟩ := mem_map.mp h
    have hx4 := (hEdges 4 x).mp (hPureFour _ hFour)
    have hx8 := (hEdges 8 x).mp (hPureEight _ hEight)
    exact Finset.disjoint_left.mp
      (by decide : Disjoint (highNeighbors 4) (highNeighbors 8)) hx4 hx8
  exact no_eight_mark_terminal_configuration label hEdges hGrade hSpokes hLow system
    ⟨v, hv, hPureFour _ hFour, hPureEight _ hEight⟩

end Erdos151.Order67.EightMarkBridge
