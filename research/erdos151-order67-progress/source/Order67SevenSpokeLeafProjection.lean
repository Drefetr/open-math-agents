import Order67BarePacking

/-!
# Projection of seven-spoke leaf supports

A centered terminal chooses an outside high set and all the other leaves
whose mates are omitted. The lemmas give the attachment counts and the exact
outside crossing equation used by the seven-spoke replay.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Each marked high has a unique bare high neighbor, outside the marks. -/
structure BareLeafFamily (G : SimpleGraph (Fin n)) (marks outside : Finset (Fin n))
    (mate : Fin n → Fin n) : Prop where
  disjoint : Disjoint marks outside
  mate_mem : ∀ m ∈ marks, mate m ∈ outside
  bare_iff : ∀ m ∈ marks, ∀ x ∈ marks ∪ outside, Bare G m x ↔ x = mate m

/-- Marked leaves attached to an outside high. -/
def leafAttachments (marks : Finset (Fin n)) (mate : Fin n → Fin n) (w : Fin n) :
    Finset (Fin n) :=
  marks.filter (fun m => mate m = w)

private theorem bare_comm {u v : Fin n} : Bare G u v ↔ Bare G v u := by
  constructor
  · rintro ⟨hadj, hnone⟩
    exact ⟨hadj.symm, fun ⟨x, hxv, hxu⟩ => hnone ⟨x, hxu, hxv⟩⟩
  · rintro ⟨hadj, hnone⟩
    exact ⟨hadj.symm, fun ⟨x, hxu, hxv⟩ => hnone ⟨x, hxv, hxu⟩⟩

private theorem bareContacts_union_of_disjoint {A B : Finset (Fin n)}
    (hd : Disjoint A B) (w : Fin n) :
    bareContacts G (A ∪ B) w = bareContacts G A w + bareContacts G B w := by
  classical
  unfold bareContacts
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

variable {marks outside : Finset (Fin n)} {mate : Fin n → Fin n}

/-- The total number of attachments is the number of marked leaves. -/
theorem BareLeafFamily.sum_attachments (family : BareLeafFamily G marks outside mate) :
    (∑ w ∈ outside, (leafAttachments marks mate w).card) = marks.card :=
  (card_eq_sum_card_fiberwise family.mate_mem).symm

/-- Counting bare contacts to a subset of the marks counts its attached leaves. -/
theorem BareLeafFamily.contacts_to_leaves (family : BareLeafFamily G marks outside mate)
    {P : Finset (Fin n)} (hP : P ⊆ marks) {w : Fin n} (hw : w ∈ outside) :
    bareContacts G P w = (leafAttachments P mate w).card := by
  classical
  unfold bareContacts leafAttachments
  congr 1
  ext m
  simp only [mem_filter]
  refine and_congr_right fun hm => bare_comm.trans ?_
  exact (family.bare_iff m (hP hm) w (mem_union_right _ hw)).trans eq_comm

/-- A selected outside high has high degree equal to its outside degree plus
the number of its marked leaf attachments. -/
theorem BareLeafFamily.high_degree (family : BareLeafFamily G marks outside mate)
    {w : Fin n} (hw : w ∈ outside) :
    bareContacts G (marks ∪ outside) w =
      (leafAttachments marks mate w).card + bareContacts G outside w := by
  rw [bareContacts_union_of_disjoint family.disjoint, family.contacts_to_leaves Subset.rfl hw]

variable {S P : Finset (Fin n)} {center : Fin n}

/-- The selected leaves are precisely the noncentral leaves whose mate is
omitted. An omitted noncentral leaf needs a bare crossing, and a chosen leaf
has no bare edge to another chosen high. -/
theorem BareLeafFamily.chosen_leaves (family : BareLeafFamily G marks outside mate)
    (hS : S ⊆ outside) (hP : P ⊆ marks) (hCenter : center ∉ P)
    (hIndependent : ∀ m ∈ P, ∀ w ∈ S, ¬ Bare G m w)
    (hCrossing : ∀ m ∈ marks, m ≠ center → m ∉ P →
      ∃ w ∈ S ∪ P, Bare G m w) :
    P = (marks.erase center).filter (fun m => mate m ∉ S) := by
  ext m
  simp only [mem_filter, mem_erase]
  constructor
  · intro hm
    refine ⟨⟨fun h => hCenter (h ▸ hm), hP hm⟩, fun hMate => ?_⟩
    have hPure := family.bare_iff m (hP hm) (mate m) (mem_union_right _ (hS hMate))
    exact hIndependent m hm (mate m) hMate (hPure.mpr rfl)
  · rintro ⟨⟨hne, hm⟩, hMate⟩
    by_contra hOmitted
    obtain ⟨w, hw, hBare⟩ := hCrossing m hm hne hOmitted
    rcases mem_union.mp hw with hw | hw
    · have heq := (family.bare_iff m hm w (mem_union_right _ (hS hw))).mp hBare
      exact hMate (heq ▸ hw)
    · have heq := (family.bare_iff m hm w (mem_union_left _ (hP hw))).mp hBare
      exact (disjoint_left.mp family.disjoint) (heq ▸ hP hw) (family.mate_mem m hm)

/-- The center and selected leaves are the complement, among the marks, of
the attachments of the chosen outside set. -/
theorem chosen_attachment_balance (hCenter : center ∈ marks) (hMate : mate center ∉ S)
    (hP : P = (marks.erase center).filter (fun m => mate m ∉ S)) :
    (∑ w ∈ S, (leafAttachments marks mate w).card) + P.card + 1 = marks.card := by
  let attached := marks.filter (fun m => mate m ∈ S)
  have hSum :
      (∑ w ∈ S, (leafAttachments marks mate w).card) = attached.card := by
    rw [card_eq_sum_card_fiberwise (s := attached) (t := S) (f := mate)
      (fun m hm => (mem_filter.mp hm).2)]
    refine sum_congr rfl fun w hw => ?_
    congr 1
    ext m
    simp only [leafAttachments, attached, mem_filter]
    exact ⟨fun ⟨hm, heq⟩ => ⟨⟨hm, heq.symm ▸ hw⟩, heq⟩,
      fun ⟨⟨hm, _⟩, heq⟩ => ⟨hm, heq⟩⟩
  let omitted := marks.filter (fun m => mate m ∉ S)
  have hP' : P = omitted.erase center := by
    rw [hP]
    ext m
    simp only [omitted, mem_erase, mem_filter]
    tauto
  have hIn : center ∈ omitted := mem_filter.mpr ⟨hCenter, hMate⟩
  have hPart : attached.card + omitted.card = marks.card :=
    card_filter_add_card_filter_not (s := marks) (fun m => mate m ∈ S)
  rw [hSum, hP', Nat.add_assoc, card_erase_add_one hIn]
  exact hPart

/-- For an omitted outside high, its chosen high contacts are its crossings
from the outside support plus all its attached leaves except the center.
In the seven-spoke replay the left-hand contact count is exactly two. -/
theorem BareLeafFamily.omitted_crossing (family : BareLeafFamily G marks outside mate)
    (hS : S ⊆ outside) (hCenter : center ∈ marks)
    (hChosen : P = (marks.erase center).filter (fun m => mate m ∉ S))
    {w : Fin n} (hw : w ∈ outside) (hOmitted : w ∉ S) :
    bareContacts G (S ∪ P) w + (if w = mate center then 1 else 0) =
      bareContacts G S w + (leafAttachments marks mate w).card := by
  have hP : P ⊆ marks := by
    rw [hChosen]
    exact (filter_subset _ _).trans (erase_subset _ _)
  have hDisj : Disjoint S P := family.disjoint.symm.mono hS hP
  have hFiber : leafAttachments P mate w = (leafAttachments marks mate w).erase center := by
    rw [hChosen]
    ext m
    simp only [leafAttachments, mem_filter, mem_erase]
    exact ⟨fun ⟨⟨⟨hne, hm⟩, _⟩, heq⟩ => ⟨hne, hm, heq⟩,
      fun ⟨hne, hm, heq⟩ => ⟨⟨⟨hne, hm⟩, heq.symm ▸ hOmitted⟩, heq⟩⟩
  rw [bareContacts_union_of_disjoint hDisj, family.contacts_to_leaves hP hw, hFiber, Nat.add_assoc]
  by_cases heq : w = mate center
  · have hMem : center ∈ leafAttachments marks mate w := mem_filter.mpr ⟨hCenter, heq.symm⟩
    rw [if_pos heq, card_erase_add_one hMem]
  · have hNotMem : center ∉ leafAttachments marks mate w := fun h => heq (mem_filter.mp h).2.symm
    rw [if_neg heq, Nat.add_zero, erase_eq_of_notMem hNotMem]

end Erdos151.Order67
