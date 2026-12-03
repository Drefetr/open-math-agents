import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-! Shared-choice and discarded-low obstructions for the order-67 terminals. -/

namespace Erdos151.Order67

open Finset
open scoped BigOperators

/-- Each marked high supplies one unit of excess at a discarded low when that
low also contacts two chosen highs outside the marked set. Witnesses may share
the same low. -/
theorem card_marks_le_discarded_low_excess {H L : Type*} [DecidableEq H] [DecidableEq L]
    (marks chosen : Finset H) (lows : Finset L) (witness : H → L)
    (contacts : L → Finset H) (hchosen : marks ⊆ chosen)
    (hwitness : ∀ m ∈ marks, witness m ∈ lows ∧ m ∈ contacts (witness m))
    (htwo : ∀ l ∈ lows, (marks.filter fun m => witness m = l).Nonempty →
      2 ≤ ((contacts l ∩ chosen) \ marks).card) :
    marks.card ≤ ∑ l ∈ lows, ((contacts l ∩ chosen).card - 2) := by
  have hmaps : ∀ m ∈ marks, witness m ∈ lows := fun m hm => (hwitness m hm).1
  calc
    marks.card = ∑ l ∈ lows, (marks.filter fun m => witness m = l).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l hl
      let fiber := marks.filter fun m => witness m = l
      change fiber.card ≤ (contacts l ∩ chosen).card - 2
      by_cases hnonempty : fiber.Nonempty
      · let extra := (contacts l ∩ chosen) \ marks
        have hdisjoint : Disjoint fiber extra := by
          rw [Finset.disjoint_left]
          exact fun m hm he => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mp hm).1
        have hsubset : fiber ∪ extra ⊆ contacts l ∩ chosen := by
          intro m hm
          rcases Finset.mem_union.mp hm with hf | he
          · obtain ⟨hm, hml⟩ := Finset.mem_filter.mp hf
            have hcontact := (hwitness m hm).2
            rw [hml] at hcontact
            exact Finset.mem_inter.mpr ⟨hcontact, hchosen hm⟩
          · exact (Finset.mem_sdiff.mp he).1
        have hcard := Finset.card_le_card hsubset
        rw [Finset.card_union_of_disjoint hdisjoint] at hcard
        have htwo' : 2 ≤ extra.card := htwo l hl hnonempty
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hnonempty]

/-- If every marked high uses a low with at least three chosen contacts,
the marked highs number at most three times the discarded-low excess. -/
theorem card_marks_le_three_mul_discarded_low_excess {H L : Type*}
    [DecidableEq H] [DecidableEq L]
    (marks chosen : Finset H) (lows : Finset L) (witness : H → L)
    (contacts : L → Finset H) (hchosen : marks ⊆ chosen)
    (hwitness : ∀ m ∈ marks, witness m ∈ lows ∧ m ∈ contacts (witness m) ∧
      3 ≤ (contacts (witness m) ∩ chosen).card) :
    marks.card ≤ 3 * ∑ l ∈ lows, ((contacts l ∩ chosen).card - 2) := by
  have hmaps : ∀ m ∈ marks, witness m ∈ lows := fun m hm => (hwitness m hm).1
  calc
    marks.card = ∑ l ∈ lows, (marks.filter fun m => witness m = l).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ l ∈ lows, 3 * ((contacts l ∩ chosen).card - 2) := by
      apply Finset.sum_le_sum
      intro l _
      let fiber := marks.filter fun m => witness m = l
      change fiber.card ≤ 3 * ((contacts l ∩ chosen).card - 2)
      by_cases hnonempty : fiber.Nonempty
      · have hsubset : fiber ⊆ contacts l ∩ chosen := by
          intro m hm
          obtain ⟨hm, hml⟩ := Finset.mem_filter.mp hm
          have hcontact := (hwitness m hm).2.1
          rw [hml] at hcontact
          exact Finset.mem_inter.mpr ⟨hcontact, hchosen hm⟩
        obtain ⟨m, hm⟩ := hnonempty
        obtain ⟨hm, hml⟩ := Finset.mem_filter.mp hm
        have hthree := (hwitness m hm).2.2
        rw [hml] at hthree
        have hcard := Finset.card_le_card hsubset
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Each marked row contributes several distinct discarded-low witnesses.
The cap on marked contacts of one low bounds how many rows can use it. -/
theorem card_mul_le_capacity_mul_discarded_low_excess {H L : Type*}
    [DecidableEq H] [DecidableEq L]
    (marks chosen : Finset H) (lows : Finset L) (witness : H → Finset L)
    (contacts : L → Finset H) (perMark capacity : ℕ)
    (hWitness : ∀ m ∈ marks, witness m ⊆ lows)
    (hPerMark : ∀ m ∈ marks, perMark ≤ (witness m).card)
    (hContact : ∀ m ∈ marks, ∀ l ∈ witness m,
      m ∈ contacts l ∧ 3 ≤ (contacts l ∩ chosen).card)
    (hCapacity : ∀ l ∈ lows, (contacts l ∩ marks).card ≤ capacity) :
    marks.card * perMark ≤ capacity * ∑ l ∈ lows, ((contacts l ∩ chosen).card - 2) := by
  let owners (l : L) := marks.filter fun m => l ∈ witness m
  have hRow (m : H) (hm : m ∈ marks) :
      (witness m).card = ∑ l ∈ lows, if l ∈ witness m then 1 else 0 := by
    have heq : lows.filter (fun l => l ∈ witness m) = witness m := by
      ext l
      simp only [mem_filter]
      exact ⟨And.right, fun hl => ⟨hWitness m hm hl, hl⟩⟩
    calc
      _ = (lows.filter (fun l => l ∈ witness m)).card := congrArg Finset.card heq.symm
      _ = _ := by simp only [card_eq_sum_ones, sum_filter]
  have hOwners (l : L) (hl : l ∈ lows) :
      (owners l).card ≤ capacity * ((contacts l ∩ chosen).card - 2) := by
    by_cases hAny : (owners l).Nonempty
    · have hSub : owners l ⊆ contacts l ∩ marks := by
        intro m hm
        obtain ⟨hm, hw⟩ := mem_filter.mp hm
        exact mem_inter.mpr ⟨(hContact m hm l hw).1, hm⟩
      obtain ⟨m, hm⟩ := hAny
      obtain ⟨hm, hw⟩ := mem_filter.mp hm
      have hMore := (hContact m hm l hw).2
      calc
        _ ≤ capacity := (card_le_card hSub).trans (hCapacity l hl)
        _ = capacity * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    · simp [not_nonempty_iff_eq_empty.mp hAny]
  calc
    marks.card * perMark = ∑ _m ∈ marks, perMark := by simp [Nat.mul_comm]
    _ ≤ ∑ m ∈ marks, (witness m).card := sum_le_sum hPerMark
    _ = ∑ m ∈ marks, ∑ l ∈ lows, if l ∈ witness m then 1 else 0 := sum_congr rfl hRow
    _ = ∑ l ∈ lows, ∑ m ∈ marks, if l ∈ witness m then 1 else 0 := sum_comm
    _ = ∑ l ∈ lows, (owners l).card := by
      apply sum_congr rfl
      intro l _
      simp only [owners, card_eq_sum_ones, sum_filter]
    _ ≤ ∑ l ∈ lows, capacity * ((contacts l ∩ chosen).card - 2) := sum_le_sum hOwners
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The crossing count from each retained low covers twice its additional
retention memberships and once its contacts to marks that do not retain it. -/
theorem retained_spoke_overlap_bound {L : Type*} (retained : Finset L)
    (memberships contacts : L → ℕ)
    (hpositive : ∀ l ∈ retained, 1 ≤ memberships l)
    (hsubset : ∀ l ∈ retained, memberships l ≤ contacts l) :
    2 * (∑ l ∈ retained, (memberships l - 1)) + (∑ l ∈ retained, (contacts l - memberships l)) ≤
      ∑ l ∈ retained, memberships l * (contacts l - 1) := by
  rw [Nat.two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  have hp := hpositive l hl
  have hc := hsubset l hl
  by_cases hone : memberships l = 1
  · simp [hone]
  have hfactor : 1 ≤ contacts l - 1 := by omega
  have hmul : memberships l - 1 ≤ (memberships l - 1) * (contacts l - 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (memberships l - 1) hfactor
  have hsplit : (memberships l - 1) + 1 = memberships l := by omega
  calc
    _ = (memberships l - 1) + (contacts l - 1) := by omega
    _ ≤ (memberships l - 1) * (contacts l - 1) + (contacts l - 1) :=
      Nat.add_le_add_right hmul _
    _ = ((memberships l - 1) + 1) * (contacts l - 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ = _ := congrArg (fun n => n * (contacts l - 1)) hsplit

/-- Repeated retention memberships are bounded by the sum of common-retained
counts over unordered pairs of marks. A low outside every retained set adds zero. -/
theorem retained_duplicates_le_pairwise_card {M L : Type*} [LinearOrder M] [DecidableEq L]
    (marks : Finset M) (lows : Finset L) (retained : M → Finset L) :
    (∑ l ∈ lows, ((marks.filter fun i => l ∈ retained i).card - 1)) ≤
      ∑ i ∈ marks, ∑ j ∈ marks.filter (fun j => i < j), (retained i ∩ retained j).card := by
  let common (l : L) (i j : M) : ℕ := if l ∈ retained i ∧ l ∈ retained j then 1 else 0
  have pointwise (l : L) : (marks.filter fun i => l ∈ retained i).card - 1 ≤
      ∑ i ∈ marks, ∑ j ∈ marks.filter (fun j => i < j), common l i j := by
    let owners := marks.filter fun i => l ∈ retained i
    change owners.card - 1 ≤ _
    by_cases howners : owners.Nonempty
    · let first := owners.min' howners
      have hfirst : first ∈ owners := min'_mem owners howners
      obtain ⟨hmark, hretained⟩ := mem_filter.mp hfirst
      have herase : owners.erase first =
          (marks.filter (fun j => first < j)).filter (fun j => l ∈ retained j) := by
        ext j
        constructor
        · intro hj
          obtain ⟨hjmark, hjretained⟩ := mem_filter.mp (mem_of_mem_erase hj)
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨hjmark, min'_lt_of_mem_erase_min' owners howners hj⟩, hjretained⟩
        · intro hj
          obtain ⟨hjlt, hjretained⟩ := mem_filter.mp hj
          obtain ⟨hjmark, hjlt⟩ := mem_filter.mp hjlt
          exact mem_erase.mpr ⟨hjlt.ne.symm, mem_filter.mpr ⟨hjmark, hjretained⟩⟩
      calc
        _ = (owners.erase first).card := (card_erase_of_mem hfirst).symm
        _ = ∑ j ∈ marks.filter (fun j => first < j), common l first j := by
          simp only [herase, card_eq_sum_ones, sum_filter, common, hretained, true_and]
        _ ≤ _ := single_le_sum
          (f := fun i => ∑ j ∈ marks.filter (fun j => i < j), common l i j)
          (fun _ _ => Nat.zero_le _) hmark
    · simp [not_nonempty_iff_eq_empty.mp howners]
  calc
    _ ≤ ∑ l ∈ lows, ∑ i ∈ marks, ∑ j ∈ marks.filter (fun j => i < j), common l i j :=
      sum_le_sum fun l _ => pointwise l
    _ = ∑ i ∈ marks, ∑ l ∈ lows, ∑ j ∈ marks.filter (fun j => i < j), common l i j :=
      sum_comm
    _ = ∑ i ∈ marks, ∑ j ∈ marks.filter (fun j => i < j), ∑ l ∈ lows, common l i j :=
      sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      calc
        _ = (lows.filter (fun l => l ∈ retained i ∧ l ∈ retained j)).card := by
          simp only [common, card_eq_sum_ones, sum_filter]
        _ ≤ _ := card_le_card fun _ hl => mem_inter.mpr (mem_filter.mp hl).2

/-- In two independent supports, the crossing degree sums both count the
edges between the two set differences. -/
theorem sum_crossing_degrees_eq_of_symmetric {V : Type*} [DecidableEq V]
    (r : V → V → Prop) [DecidableRel r] (hsym : ∀ ⦃v w⦄, r v w → r w v)
    (S T : Finset V)
    (hS : (↑S : Set V).Pairwise fun v w => ¬ r v w)
    (hT : (↑T : Set V).Pairwise fun v w => ¬ r v w) :
    (∑ v ∈ S \ T, (T.filter (r v)).card) =
      ∑ w ∈ T \ S, (S.filter (r w)).card := by
  have restrict {A B : Finset V} {v : V} (hv : v ∈ B \ A)
      (hB : (↑B : Set V).Pairwise fun x y => ¬ r x y) :
      A.filter (r v) = (A \ B).filter (r v) := by
    obtain ⟨hvB, hvA⟩ := mem_sdiff.mp hv
    ext w
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hwA, hrel⟩
      have hvw : v ≠ w := fun heq => hvA (heq.symm ▸ hwA)
      exact ⟨⟨hwA, fun hwB => hB hvB hwB hvw hrel⟩, hrel⟩
    · rintro ⟨⟨hwA, _⟩, hrel⟩
      exact ⟨hwA, hrel⟩
  calc
    _ = ∑ v ∈ S \ T, ((T \ S).filter (r v)).card :=
      sum_congr rfl fun _ hv => congrArg Finset.card (restrict hv hS)
    _ = ∑ v ∈ S \ T, ∑ w ∈ T \ S, if r v w then (1 : ℕ) else 0 := by
      simp only [card_eq_sum_ones, sum_filter]
    _ = ∑ w ∈ T \ S, ∑ v ∈ S \ T, if r v w then (1 : ℕ) else 0 := sum_comm
    _ = ∑ w ∈ T \ S, ∑ v ∈ S \ T, if r w v then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro v _
      by_cases h : r v w
      · have h' : r w v := hsym h
        simp [h, h']
      · have h' : ¬ r w v := fun hrev => h (hsym hrev)
        simp [h, h']
    _ = ∑ w ∈ T \ S, ((S \ T).filter (r w)).card := by
      simp only [card_eq_sum_ones, sum_filter]
    _ = _ := sum_congr rfl fun _ hw => congrArg Finset.card (restrict hw hT).symm

private theorem three_dvd_of_closed_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (neighbors : α → Finset α) (hself : ∀ a, a ∉ neighbors a)
    (hcard : ∀ a, (neighbors a).card = 2)
    (hsymm : ∀ {a b}, b ∈ neighbors a → a ∈ neighbors b)
    (hclosed : ∀ {a b c}, b ∈ neighbors a → c ∈ neighbors a → b ≠ c → b ∈ neighbors c) :
    3 ∣ Fintype.card α := by
  let closed (a : α) := insert a (neighbors a)
  have hclosedCard (a : α) : (closed a).card = 3 := by
    simp [closed, card_insert_of_notMem (hself a), hcard a]
  have same {a b : α} (hb : b ∈ closed a) : closed b = closed a := by
    by_cases hba : b = a
    · subst b
      rfl
    have hbn : b ∈ neighbors a := (mem_insert.mp hb).resolve_left hba
    have hsub : closed a ⊆ closed b := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hcn
      · exact mem_insert_of_mem (hsymm hbn)
      · by_cases hcb : c = b
        · subst c
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (hclosed hcn hbn hcb)
    exact (eq_of_subset_of_card_le hsub (by simp [hclosedCard])).symm
  let parts := (univ : Finset α).image closed
  have cover : parts.biUnion id = univ := by
    apply eq_univ_iff_forall.mpr
    intro a
    exact mem_biUnion.mpr ⟨closed a, mem_image_of_mem _ (mem_univ _), mem_insert_self _ _⟩
  have hdisjoint : (↑parts : Set (Finset α)).PairwiseDisjoint id := by
    intro p hp q hq hpq
    change Disjoint p q
    rw [disjoint_left]
    intro a hap haq
    obtain ⟨x, _, rfl⟩ := mem_image.mp (show p ∈ parts from hp)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (show q ∈ parts from hq)
    exact hpq ((same hap).symm.trans (same haq))
  have hparts (p : Finset α) (hp : p ∈ parts) : p.card = 3 := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    exact hclosedCard a
  refine ⟨parts.card, ?_⟩
  rw [← card_univ, ← cover, card_biUnion hdisjoint]
  change (∑ p ∈ parts, p.card) = 3 * parts.card
  rw [sum_const_nat hparts, Nat.mul_comm]

/-- Seven marks cannot each choose four others if a chosen pair has at most one
common choice. In the terminal argument one shared lower eight uses the other
available entrant slot, leaving room for only one common mark. -/
theorem no_seven_four_choice_overlap {α : Type*} [Fintype α] [DecidableEq α]
    (horder : Fintype.card α = 7) (chosen : α → Finset α)
    (hself : ∀ a, a ∉ chosen a) (hcard : ∀ a, (chosen a).card = 4)
    (hoverlap : ∀ {a b}, b ∈ chosen a → ((chosen a) ∩ (chosen b)).card ≤ 1) : False := by
  have union_full {a b : α} (hb : b ∈ chosen a) : chosen a ∪ chosen b = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have hsum := card_union_add_card_inter (chosen a) (chosen b)
    rw [hcard a, hcard b] at hsum
    rw [card_univ, horder]
    have hi := hoverlap hb
    omega
  have symm {a b : α} (hb : b ∈ chosen a) : a ∈ chosen b := by
    have ha : a ∈ chosen a ∪ chosen b := by rw [union_full hb]; exact mem_univ _
    exact (mem_union.mp ha).resolve_left (hself a)
  let omitted (a : α) := (univ.erase a) \ chosen a
  have homit (a b : α) : b ∈ omitted a ↔ b ≠ a ∧ b ∉ chosen a := by
    simp [omitted]
  have hselfOmitted (a : α) : a ∉ omitted a := by simp [homit]
  have hcardOmitted (a : α) : (omitted a).card = 2 := by
    have hsub : chosen a ⊆ univ.erase a := by
      intro b hb
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro heq
      rw [heq] at hb
      exact hself a hb
    change ((univ.erase a) \ chosen a).card = 2
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), card_univ,
      horder, hcard a]
  have hsymmOmitted {a b : α} (hb : b ∈ omitted a) : a ∈ omitted b := by
    obtain ⟨hne, hnot⟩ := (homit a b).mp hb
    exact (homit b a).mpr ⟨hne.symm, fun h => hnot (symm h)⟩
  have hclosed {a b c : α} (hb : b ∈ omitted a) (hc : c ∈ omitted a) (hne : b ≠ c) :
      b ∈ omitted c := by
    refine (homit c b).mpr ⟨hne, ?_⟩
    intro hbc
    have ha : a ∈ chosen c ∪ chosen b := by rw [union_full hbc]; exact mem_univ _
    rcases mem_union.mp ha with hac | hab
    · exact ((homit c a).mp (hsymmOmitted hc)).2 hac
    · exact ((homit b a).mp (hsymmOmitted hb)).2 hab
  have hdiv := three_dvd_of_closed_pairs omitted hselfOmitted hcardOmitted
    hsymmOmitted hclosed
  rw [horder] at hdiv
  omega

/-- If a directed choice makes the two choice sets cover all marks, the
omission set of a mark is its whole mutual-omission class. -/
theorem mutual_omission_blocks {A : Type*} [Fintype A] [DecidableEq A]
    (chosen : A → Finset A) (hSelf : ∀ a, a ∉ chosen a)
    (hCover : ∀ {a b}, b ∈ chosen a → chosen a ∪ chosen b = univ)
    (a b : A) : b ∈ univ \ chosen a ↔ univ \ chosen a = univ \ chosen b := by
  let omitted (u : A) := univ \ chosen u
  have hMem {u v : A} : v ∈ omitted u ↔ v ∉ chosen u := by simp [omitted]
  have hReciprocal {u v : A} (hv : v ∈ chosen u) : u ∈ chosen v := by
    have hu : u ∈ chosen u ∪ chosen v := by rw [hCover hv]; exact mem_univ _
    exact (mem_union.mp hu).resolve_left (hSelf u)
  have hSymm {u v : A} (hv : v ∈ omitted u) : u ∈ omitted v :=
    hMem.mpr fun hu => hMem.mp hv (hReciprocal hu)
  have hTrans {u v w : A} (hv : v ∈ omitted u) (hw : w ∈ omitted u) :
      w ∈ omitted v := by
    refine hMem.mpr fun hChoice => ?_
    have hu : u ∈ chosen v ∪ chosen w := by rw [hCover hChoice]; exact mem_univ _
    rcases mem_union.mp hu with hu | hu
    · exact hMem.mp (hSymm hv) hu
    · exact hMem.mp (hSymm hw) hu
  change b ∈ omitted a ↔ omitted a = omitted b
  constructor
  · intro hb
    ext u
    exact ⟨hTrans hb, hTrans (hSymm hb)⟩
  · intro h
    rw [h]
    exact hMem.mpr (hSelf b)

private theorem three_contacts {H : Type*} [DecidableEq H] {T : Finset H}
    {x y z : H} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ T.card := by
  have hsub : ({x, y, z} : Finset H) ⊆ T := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  simpa [hxy, hxz, hyz] using card_le_card hsub

/-- At a saturated thirteen, two core-pair discarded lows consume two of the
three swaps. The remaining low must serve both outside marks. If it also
serves the pure pair at the first outside mark, there are three chosen
contacts at that mark. -/
theorem no_saturated_third_discard {H L : Type*} [DecidableEq H] [DecidableEq L]
    (contacts : L → Finset H) (discarded : Finset L) (right : Finset H)
    (u₁ u₂ b c entrant partner : H) (hu : u₁ ≠ u₂)
    (hright : ∀ v ∈ right, u₁ ≠ v ∧ u₂ ≠ v)
    (hcard : discarded.card = 3)
    (hcore : ∀ l, ((contacts l) ∩ (insert u₁ (insert u₂ right))).card ≤ 2)
    (hpairs : ∀ u ∈ ({u₁, u₂} : Finset H),
      ∃ l ∈ discarded, u ∈ contacts l ∧ ∃ v ∈ right, v ∈ contacts l)
    (hleft : ∀ l, b ∈ contacts l → u₁ ∉ contacts l ∧ u₂ ∉ contacts l)
    (hcRight : ∀ l v, v ∈ right → c ∈ contacts l → v ∉ contacts l)
    (hcUses : ∃ l ∈ discarded, c ∈ contacts l)
    (hbUses : ∃ l ∈ discarded,
      b ∈ contacts l ∧ entrant ∈ contacts l ∧ partner ∈ contacts l)
    (hdistinct : entrant ≠ partner ∧ entrant ≠ c ∧ partner ≠ c)
    (houtside : ∀ l, ((contacts l) ∩ ({entrant, partner, c} : Finset H)).card ≤ 2) :
    False := by
  obtain ⟨p, hp, hu₁, v, hv, hvp⟩ := hpairs u₁ (by simp)
  obtain ⟨q, hq, hu₂, w, hw, hwq⟩ := hpairs u₂ (by simp)
  have hpq : p ≠ q := by
    intro heq
    subst q
    have h := three_contacts (T := contacts p ∩ (insert u₁ (insert u₂ right)))
      (mem_inter.mpr ⟨hu₁, by simp⟩)
      (mem_inter.mpr ⟨hu₂, by simp⟩)
      (mem_inter.mpr ⟨hvp, by exact mem_insert_of_mem (mem_insert_of_mem hv)⟩)
      hu (hright v hv).1 (hright v hv).2
    have hcap := hcore p
    omega
  obtain ⟨l, hl, hbl, hel, hpl⟩ := hbUses
  obtain ⟨k, hk, hck⟩ := hcUses
  have hlp : l ≠ p := fun h => (hleft p (h ▸ hbl)).1 hu₁
  have hlq : l ≠ q := fun h => (hleft q (h ▸ hbl)).2 hu₂
  have hkp : k ≠ p := fun h => (hcRight p v hv (h ▸ hck)) hvp
  have hkq : k ≠ q := fun h => (hcRight q w hw (h ▸ hck)) hwq
  have hkl : k = l := by
    by_contra hne
    have hsub : ({k, l, p, q} : Finset L) ⊆ discarded := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := card_le_card hsub
    simp [hne, hkp, hkq, hlp, hlq, hpq, hcard] at h
  subst k
  obtain ⟨hep, hec, hpc⟩ := hdistinct
  have h := three_contacts (T := contacts l ∩ ({entrant, partner, c} : Finset H))
    (mem_inter.mpr ⟨hel, by simp⟩)
    (mem_inter.mpr ⟨hpl, by simp⟩) (mem_inter.mpr ⟨hck, by simp⟩) hep hec hpc
  have hcap := houtside l
  omega

/-- A move can supply two shared choices. A move discarding an original low
uses one slot by default, and consumes one unit of the allowance if it
supplies two shared choices. -/
theorem directed_terminal_overlap_bound {M H : Type*} [DecidableEq M]
    (moves oldLowMoves : Finset M) (hOld : oldLowMoves ⊆ moves)
    (shared : Finset H) (introducedAt : H → M)
    (hAt : ∀ x ∈ shared, introducedAt x ∈ moves)
    (hWidth : ∀ m ∈ moves, (shared.filter (fun x => introducedAt x = m)).card ≤ 2)
    (allowance : ℕ)
    (hDouble : (oldLowMoves.filter (fun m =>
      2 ≤ (shared.filter (fun x => introducedAt x = m)).card)).card ≤ allowance) :
    shared.card + oldLowMoves.card ≤ 2 * moves.card + allowance := by
  let slots m := (shared.filter (fun x => introducedAt x = m)).card
  let doubleUse := oldLowMoves.filter (fun m => 2 ≤ slots m)
  have doubleSub : doubleUse ⊆ moves := fun _ hm => hOld (mem_filter.mp hm).1
  have sumSlots : shared.card = ∑ m ∈ moves, slots m :=
    card_eq_sum_card_fiberwise (fun x hx => hAt x hx)
  have sumIndicator (s : Finset M) (h : s ⊆ moves) :
      (∑ m ∈ moves, if m ∈ s then (1 : ℕ) else 0) = s.card := by
    rw [← sum_filter]
    have hfilter : moves.filter (· ∈ s) = s := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun hx => ⟨h hx, hx⟩⟩
    simp [hfilter]
  have pointwise (m : M) (hm : m ∈ moves) :
      slots m + (if m ∈ oldLowMoves then 1 else 0) ≤
        2 + (if m ∈ doubleUse then 1 else 0) := by
    have hslots : slots m ≤ 2 := hWidth m hm
    by_cases hlow : m ∈ oldLowMoves
    · by_cases hfull : 2 ≤ slots m
      · have hdouble : m ∈ doubleUse := mem_filter.mpr ⟨hlow, hfull⟩
        simp [hlow, hdouble, hslots]
      · have hdouble : m ∉ doubleUse := fun h => hfull (mem_filter.mp h).2
        simp only [if_pos hlow, if_neg hdouble, Nat.add_zero]
        omega
    · have hdouble : m ∉ doubleUse := fun h => hlow (mem_filter.mp h).1
      simp [hlow, hdouble, hslots]
  have hsum := sum_le_sum pointwise
  rw [sum_add_distrib, sum_add_distrib, ← sumSlots, sumIndicator _ hOld,
    sumIndicator _ doubleSub, sum_const_nat (fun _ _ => rfl)] at hsum
  change doubleUse.card ≤ allowance at hDouble
  omega

/-- The common bare low required by vertices 4 and 12 cannot fit the forced
terminal supports of the last five-mark double-mate geometry. `hit` records
membership in its high neighborhood. -/
theorem five_mark_double_mate_common_low_obstruction (hit : Fin 14 → ℕ)
    (hBinary : ∀ i, hit i ≤ 1)
    (hPair : hit 4 = 1 ∧ hit 12 = 1)
    (hExcluded : hit 1 + hit 5 + hit 7 + hit 11 = 0)
    (hSpokeSix : hit 6 = 1 → hit 2 + hit 3 + hit 13 = 0)
    (hDoubleMate : 0 < hit 9 + hit 10 → hit 0 = 0)
    (hTerminalFour : hit 1 + hit 6 + hit 7 + hit 9 + hit 10 + hit 11 + hit 12 = 2)
    (hTerminalEight : hit 2 + hit 3 + hit 4 + hit 5 + hit 9 + hit 10 + hit 13 = 2)
    (hTerminalNineOrTen : 0 < hit 9 + hit 10 →
      hit 0 + hit 1 + hit 2 + hit 3 + hit 11 + hit 12 + hit 13 ≠ 1) : False := by
  obtain ⟨hFour, hTwelve⟩ := hPair
  have hNoSix : hit 6 = 0 := by
    by_contra hNonzero
    have hSix : hit 6 = 1 := by have := hBinary 6; omega
    have := hSpokeSix hSix
    omega
  have hLeaf : 0 < hit 9 + hit 10 := by omega
  have hNoMate := hDoubleMate hLeaf
  have hNoSingle := hTerminalNineOrTen hLeaf
  omega

/-- Three neighborhoods with at least two vertices each, pairwise union size at
most three, and empty triple intersection have the same pairwise union. -/
theorem three_neighborhood_pair_unions_eq {V : Type*} [DecidableEq V]
    {A B C : Finset V} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card)
    (hAB : (A ∪ B).card ≤ 3) (hAC : (A ∪ C).card ≤ 3) (hBC : (B ∪ C).card ≤ 3)
    (hNo : ∀ v ∈ A, v ∈ B → v ∈ C → False) :
    A ∪ B = A ∪ C ∧ A ∪ B = B ∪ C := by
  have card_le_two {X Y Z : Finset V} (hy : 2 ≤ Y.card) (hz : 2 ≤ Z.card)
      (hxy : (X ∪ Y).card ≤ 3) (hxz : (X ∪ Z).card ≤ 3)
      (hxyz : ∀ v ∈ X, v ∈ Y → v ∈ Z → False) : X.card ≤ 2 := by
    by_contra hLarge
    have hXY : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
    have hXZ : X = X ∪ Z := eq_of_subset_of_card_le subset_union_left (by omega)
    have hY : Y ⊆ X := hXY.symm ▸ subset_union_right
    have hZ : Z ⊆ X := hXZ.symm ▸ subset_union_right
    have hDisjoint : Disjoint Y Z := disjoint_left.2 fun v hvY hvZ => hxyz v (hY hvY) hvY hvZ
    have hBound := card_le_card (union_subset hY hZ)
    have hXCard := card_le_card (show X ⊆ X ∪ Y from subset_union_left)
    rw [card_union_of_disjoint hDisjoint] at hBound
    omega
  have hCardA : A.card = 2 := by have := card_le_two hB hC hAB hAC hNo; omega
  have hCardB : B.card = 2 := by
    have hBA : (B ∪ A).card ≤ 3 := by simpa [union_comm] using hAB
    have := card_le_two hA hC hBA hBC (fun v hvB hvA hvC => hNo v hvA hvB hvC)
    omega
  have hCardC : C.card = 2 := by
    have hCA : (C ∪ A).card ≤ 3 := by simpa [union_comm] using hAC
    have hCB : (C ∪ B).card ≤ 3 := by simpa [union_comm] using hBC
    have := card_le_two hA hB hCA hCB (fun v hvC hvA hvB => hNo v hvA hvB hvC)
    omega
  have meet {X Y : Finset V} (hx : X.card = 2) (hy : Y.card = 2)
      (hxy : (X ∪ Y).card ≤ 3) : 1 ≤ (X ∩ Y).card := by
    have := card_union_add_card_inter X Y
    omega
  have cover {X Y Z : Finset V} (hz : Z.card = 2)
      (hzx : 1 ≤ (Z ∩ X).card) (hzy : 1 ≤ (Z ∩ Y).card)
      (hxyz : ∀ v ∈ Z, v ∈ X → v ∈ Y → False) : Z ⊆ X ∪ Y := by
    have hDisjoint : Disjoint (Z ∩ X) (Z ∩ Y) := by
      apply disjoint_left.2
      intro v hvX hvY
      exact hxyz v (mem_inter.mp hvX).1 (mem_inter.mp hvX).2 (mem_inter.mp hvY).2
    have hSub : (Z ∩ X) ∪ (Z ∩ Y) ⊆ Z := union_subset inter_subset_left inter_subset_left
    have hEq : (Z ∩ X) ∪ (Z ∩ Y) = Z := eq_of_subset_of_card_le hSub (by
      rw [card_union_of_disjoint hDisjoint]
      omega)
    rw [← hEq]
    exact union_subset (inter_subset_right.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)
  have hMeetAB := meet hCardA hCardB hAB
  have hMeetAC := meet hCardA hCardC hAC
  have hMeetBC := meet hCardB hCardC hBC
  have hCoverA := cover hCardA hMeetAB hMeetAC hNo
  have hCoverB := cover hCardB (by simpa [inter_comm] using hMeetAB) hMeetBC
    (fun v hvB hvA hvC => hNo v hvA hvB hvC)
  have hCoverC := cover hCardC (by simpa [inter_comm] using hMeetAC) (by simpa [inter_comm] using hMeetBC)
    (fun v hvC hvA hvB => hNo v hvA hvB hvC)
  exact ⟨Subset.antisymm (union_subset subset_union_left hCoverB)
      (union_subset subset_union_left hCoverC),
    Subset.antisymm (union_subset hCoverA subset_union_left)
      (union_subset subset_union_right hCoverC)⟩

/-- If every required cross pair has a unique witness among low neighborhoods
with two contacts on each side, the number of cross pairs is a multiple of four. -/
theorem four_dvd_cross_pairs {H L : Type*} [DecidableEq H] [DecidableEq L]
    (lows : Finset L) (required : Finset (H × H)) (left right : L → Finset H)
    (hLeft : ∀ l ∈ lows, (left l).card = 2)
    (hRight : ∀ l ∈ lows, (right l).card = 2)
    (hSubset : ∀ l ∈ lows, (left l).product (right l) ⊆ required)
    (hCover : ∀ p ∈ required, ∃! l, l ∈ lows ∧ p ∈ (left l).product (right l)) :
    4 ∣ required.card := by
  let covered : L → Finset (H × H) := fun l => (left l).product (right l)
  have hUnion : lows.biUnion covered = required := by
    ext p
    constructor
    · intro hp
      obtain ⟨l, hl, hin⟩ := mem_biUnion.mp hp
      exact hSubset l hl hin
    · intro hp
      obtain ⟨l, ⟨hl, hin⟩, _⟩ := hCover p hp
      exact mem_biUnion.mpr ⟨l, hl, hin⟩
  have hDisjoint : (↑lows : Set L).PairwiseDisjoint covered := by
    intro l hl k hk hne
    apply disjoint_left.mpr
    intro p hp hp'
    have hRequired := hSubset l hl hp
    obtain ⟨_, _, hUnique⟩ := hCover p hRequired
    exact hne ((hUnique l ⟨hl, hp⟩).trans (hUnique k ⟨hk, hp'⟩).symm)
  refine ⟨lows.card, ?_⟩
  rw [← hUnion, card_biUnion hDisjoint]
  have hCard (l : L) (hl : l ∈ lows) : (covered l).card = 4 := by
    simp [covered, card_product, hLeft l hl, hRight l hl]
  rw [sum_const_nat hCard, Nat.mul_comm]

end Erdos151.Order67
