import Assembly

/-! From the cap on the actual sum graph to the four possible site sizes. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Repair (hits_iff)

inductive Port where
  | a | b | c
  deriving DecidableEq
open Port

def ports : Enumeration Port where
  labels := [a, b, c]
  nodup := by decide
  covers := by intro i; cases i <;> decide

variable {α β : Type} {K : α → α → Prop} {d : Enumeration α} {C : Nat}

theorem region_card (d : Enumeration α) :
    (d.sum ports).card allV = d.card allV + 3 := by
  rw [Enumeration.card_sum]
  have h : ports.card allV = 3 := by simp [ports, Enumeration.card, allV]
  exact congrArg (d.card allV + ·) h

def covered (R : β → α → Prop) (S : β → Prop) (x : α) : Prop :=
  ∃ i, S i ∧ R i x

/-- Subtraction saturates. If a site set alone is too large, the
    impossible demand to hit the empty old set rejects it. -/
theorem cap_rank_iff {e : Enumeration β} {L : β → β → Prop} {R : β → α → Prop} :
    Capped (graph K L R) (d.sum e).card C allV ↔
      ∀ S, Independent L S →
        Hits K d.card (C + 1 - e.card S) allV (covered R S) := by
  rw [cap_iff]
  constructor
  · intro test S ind
    apply hits_iff.mpr
    intro I _ ii away
    have h := test S I ind ii (fun i si x ix rx => away x ix ⟨i, si, rx⟩)
    omega
  · intro test S I ind ii away
    have h := hits_iff.mp (test S ind) I (fun _ _ => trivial) ii
      (fun x ix ⟨i, si, rx⟩ => away i si x ix rx)
    omega

abbrev one (i : Port) := fun j => j = i
abbrev two (i j : Port) := fun k => k = i ∨ k = j

private theorem card_one (i : Port) : ports.card (one i) = 1 := by
  cases i <;> simp [ports, Enumeration.card, one]

private theorem card_two {i j : Port} (h : i ≠ j) : ports.card (two i j) = 2 := by
  cases i <;> cases j <;> simp_all [ports, Enumeration.card, two]

private theorem shapes (S : Port → Prop) :
    S = (fun _ => False) ∨ (∃ i, S = one i) ∨
    (∃ i j, i ≠ j ∧ S = two i j) ∨ S = allV := by
  by_cases ha : S a <;> by_cases hb : S b <;> by_cases hc : S c
  · refine .inr (.inr (.inr ?_)); funext i; cases i <;> simp_all [allV]
  · refine .inr (.inr (.inl ⟨a, b, by decide, ?_⟩)); funext i; cases i <;> simp_all [two]
  · refine .inr (.inr (.inl ⟨a, c, by decide, ?_⟩)); funext i; cases i <;> simp_all [two]
  · refine .inr (.inl ⟨a, ?_⟩); funext i; cases i <;> simp_all [one]
  · refine .inr (.inr (.inl ⟨b, c, by decide, ?_⟩)); funext i; cases i <;> simp_all [two]
  · refine .inr (.inl ⟨b, ?_⟩); funext i; cases i <;> simp_all [one]
  · refine .inr (.inl ⟨c, ?_⟩); funext i; cases i <;> simp_all [one]
  · refine .inl ?_; funext i; cases i <;> simp_all

variable {L : Port → Port → Prop} {R : Port → α → Prop}

def Near (d : Enumeration α) (K : α → α → Prop) (C : Nat)
    (R : Port → α → Prop) (i j : Port) : Prop :=
  Hits K d.card (C - 1) allV (fun x => R i x ∨ R j x)

def Lower (d : Enumeration α) (K : α → α → Prop) (C : Nat)
    (R : Port → α → Prop) : Prop :=
  Hits K d.card (C - 2) allV (fun x => ∃ i, R i x)

def HasEdge (L : Port → Port → Prop) : Prop := ∃ i j, L i j

structure Ranks (d : Enumeration α) (K : α → α → Prop) (C : Nat)
    (R : Port → α → Prop) (L : Port → Port → Prop) : Prop where
  old : Capped K d.card C allV
  single : ∀ i, Hits K d.card C allV (R i)
  pair : ∀ i j, i ≠ j → ¬ L i j → Near d K C R i j
  triple : ¬ HasEdge L → Lower d K C R

private theorem cover_one (R : Port → α → Prop) (i : Port) :
    covered R (one i) = R i := by
  funext x
  simp [covered, one]

private theorem cover_two (R : Port → α → Prop) (i j : Port) :
    covered R (two i j) = (fun x => R i x ∨ R j x) := by
  funext x
  simp [covered, two, or_and_right, exists_or]

private theorem cover_all (R : Port → α → Prop) :
    covered R allV = (fun x => ∃ i, R i x) := by
  funext x
  simp [covered, allV]

theorem ranks_iff (hl : Host L) :
    Capped (graph K L R) (d.sum ports).card C allV ↔ Ranks d K C R L := by
  have all3 : ports.card allV = 3 := by simp [ports, Enumeration.card, allV]
  have n2 : C + 1 - 2 = C - 1 := by omega
  have n3 : C + 1 - 3 = C - 2 := by omega
  constructor
  · intro cap
    have hit := cap_rank_iff.mp cap
    constructor
    · intro I _ ii
      have h := cap_iff.mp cap (fun _ => False) I (fun _ _ h => h.elim)
        ii (fun _ h => h.elim)
      exact Nat.le_trans (Nat.le_add_right _ _) h
    · intro i
      have h := hit (one i) (by rintro _ _ rfl rfl; exact hl.irr _)
      rwa [card_one, Nat.add_sub_cancel, cover_one] at h
    · intro i j ne off
      have h := hit (two i j) (by
        rintro _ _ (rfl|rfl) (rfl|rfl)
        · exact hl.irr _
        · exact off
        · exact fun e => off (hl.symm _ _ e)
        · exact hl.irr _)
      rw [card_two ne, n2, cover_two] at h
      exact h
    · intro none
      have h := hit allV (fun i j _ _ e => none ⟨i, j, e⟩)
      rw [all3, n3, cover_all] at h
      exact h
  · intro test
    apply cap_rank_iff.mpr
    intro S ind
    rcases shapes S with rfl | ⟨i, rfl⟩ | ⟨i, j, ne, rfl⟩ | rfl
    · intro I sub ii size
      have b := test.old I sub ii
      have z : ports.card (fun _ => False) = 0 := by simp [ports, Enumeration.card]
      omega
    · rw [card_one, Nat.add_sub_cancel, cover_one]
      exact test.single i
    · rw [card_two ne, n2, cover_two]
      exact test.pair i j ne (ind i j (.inl rfl) (.inr rfl))
    · rw [all3, n3, cover_all]
      exact test.triple (fun ⟨i, j, e⟩ => ind i j trivial trivial e)

/-- No preconditions on the old or new relations. In particular an edit
    invalidating old simplicity, triangle freedom or cap is rejected. -/
theorem triple_works_iff :
    Good (d.sum ports) C (graph K L R) ↔
      Host K ∧ Host L ∧ TriangleFreeOn K allV ∧ TriangleFreeOn L allV ∧
      (∀ i, Independent K (R i)) ∧ (∀ i j, L i j → Apart (R i) (R j)) ∧
      Ranks d K C R L := by
  unfold Good
  rw [graph_host_iff, triangle_iff]
  constructor
  · rintro ⟨⟨k,l⟩, ⟨t,u,f,s⟩, c⟩
    exact ⟨k,l,t,u,f,s,(ranks_iff l).mp c⟩
  · rintro ⟨k,l,t,u,f,s,c⟩
    exact ⟨⟨k,l⟩, ⟨t,u,f,s⟩, (ranks_iff l).mpr c⟩

end Erdos151.RamseyRelative.Triple
