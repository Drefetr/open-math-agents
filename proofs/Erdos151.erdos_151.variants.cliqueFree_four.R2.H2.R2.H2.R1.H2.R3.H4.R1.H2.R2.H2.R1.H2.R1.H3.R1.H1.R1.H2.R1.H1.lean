import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Nine saturated anchors and a size-two private group bound the covered residue by four. -/

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset

theorem two_active_links_card_le_four {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (R : Finset β) (p : α → Nat) (L U : α → Finset β)
    (hSize : I.card = 11) (hNine : (I.filter fun a => p a = 3).card = 9)
    (hTwo : ∃ b ∈ I, p b = 2)
    (hUnique : ∀ a ∈ I, (U a).card ≤ 2)
    (hOnly : ∀ x ∈ R, ∀ a ∈ I, (∀ t ∈ I, x ∈ L t → t = a) → x ∈ U a)
    (hCap : ∀ a ∈ I, p a = 2 → (L a).card ≤ 2)
    (hEmpty : ∀ a ∈ I, p a = 3 → (L a).card = 0) : R.card ≤ 4 := by
  classical
  let N := I.filter fun a => ¬ p a = 3
  have hSplit := card_filter_add_card_filter_not (s := I) (fun a => p a = 3)
  change (I.filter fun a => p a = 3).card + N.card = I.card at hSplit
  have hN : N.card = 2 := by omega
  obtain ⟨b, hb, hbTwo⟩ := hTwo
  have hbN : b ∈ N := mem_filter.mpr ⟨hb, by omega⟩
  have he : (N.erase b).card = 1 := by rw [card_erase_of_mem hbN, hN]
  obtain ⟨a, ha⟩ := card_eq_one.mp he
  have haN : a ∈ N := by
    apply mem_of_mem_erase (a := b)
    rw [ha]
    exact mem_singleton_self _
  have haI : a ∈ I := (mem_filter.mp haN).1
  have hCover : R ⊆ U a ∪ L b := by
    intro x hx
    by_cases hxb : x ∈ L b
    · exact mem_union_right _ hxb
    apply mem_union_left
    apply hOnly x hx a haI
    intro t ht hxt
    have htb : t ≠ b := fun e => hxb (e ▸ hxt)
    have htp : p t ≠ 3 := by
      intro h3
      have := hEmpty t ht h3
      have hp := card_pos.mpr ⟨x, hxt⟩
      omega
    have htN : t ∈ N := mem_filter.mpr ⟨ht, htp⟩
    have htE : t ∈ N.erase b := mem_erase.mpr ⟨htb, htN⟩
    rwa [ha, mem_singleton] at htE
  have hU := hUnique a haI
  have hB := hCap b hb hbTwo
  exact (card_le_card hCover).trans ((card_union_le _ _).trans (by omega))

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

theorem safe_union_of_independent {A P : Finset (Fin n)}
    (hA : G.IsIndepSet (A : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

theorem safe_union_of_no_cross_triangle {A B : Finset (Fin n)}
    (hA : Safe G A) (hB : Safe G B)
    (hbare : ∀ a ∈ A, ∀ b ∈ B, ¬ Bare G a b)
    (hAAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ¬ (G.Adj a a' ∧ G.Adj a b ∧ G.Adj a' b))
    (hBBA : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ¬ (G.Adj b b' ∧ G.Adj b a ∧ G.Adj b' a)) :
    Safe G (A ∪ B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB <;>
      rcases mem_union.mp hc with hcA | hcB
    · exact hA.1 a haA b hbA c hcA ⟨hab, hac, hbc⟩
    · exact hAAB a haA b hbA c hcB ⟨hab, hac, hbc⟩
    · exact hAAB a haA c hcA b hbB ⟨hac, hab, hbc.symm⟩
    · exact hBBA b hbB c hcB a haA ⟨hbc, hab.symm, hac.symm⟩
    · exact hAAB b hbA c hcA a haB ⟨hbc, hab.symm, hac.symm⟩
    · exact hBBA a haB c hcB b hbA ⟨hac, hab, hbc.symm⟩
    · exact hBBA a haB b hbB c hcA ⟨hab, hac, hbc⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
    · exact hA.2 a haA b hbA hab
    · exact hbare a haA b hbB hab
    · exact hbare b hbA a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

private theorem safe_of_triangle_free_with_common_neighbor {R : Finset (Fin n)} {u : Fin n}
    (htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3) (hlink : ∀ r ∈ R, G.Adj u r) :
    Safe G R := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine htriangle ?_ hclique
    intro d hd
    change d ∈ ({a, b, c} : Finset (Fin n)) at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    exact hab.2 ⟨u, hlink a ha, hlink b hb⟩

theorem safe_link_union_private {I P U J : Finset (Fin n)} {i : Fin n}
    (hG : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n)))
    (hP : G.IsIndepSet (P : Set (Fin n))) (hJ : G.IsIndepSet (J : Set (Fin n)))
    (hspoke : ∀ p ∈ P, Bare G i p)
    (hprivate : ∀ a ∈ I.erase i, ∀ p ∈ P, ¬ Bare G a p)
    (hlink : ∀ r ∈ U ∪ J, G.Adj i r)
    (hcompat : ∀ a ∈ I.erase i, ∀ r ∈ U ∪ J, ¬ Bare G a r)
    (hunique : ∀ x ∈ U, ∀ a ∈ I.erase i, ¬ G.Adj x a) :
    Safe G ((I.erase i ∪ P) ∪ (U ∪ J)) := by
  let A := I.erase i
  let B := A ∪ P
  let T := U ∪ J
  have hA : G.IsIndepSet (A : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have htriangle : G.CliqueFreeOn (T : Set (Fin n)) 3 := by
    intro S hS hclique
    exact hG _ (hclique.insert (a := i) (fun r hr => hlink r (hS hr)))
  have hmiss {p r : Fin n} (hp : p ∈ P) (hr : r ∈ T) : ¬ G.Adj p r :=
    fun hadj => (hspoke p hp).2 ⟨r, (hlink r hr).symm, hadj.symm⟩
  have hanchor {a r : Fin n} (ha : a ∈ B) (hr : r ∈ T) (har : G.Adj a r) : a ∈ A :=
    (mem_union.mp ha).resolve_right (fun hp => hmiss hp hr har)
  apply safe_union_of_no_cross_triangle hB
    (safe_of_triangle_free_with_common_neighbor htriangle hlink)
  · intro a ha r hr har
    exact hcompat a (hanchor ha hr har.1) r hr har
  · rintro a ha b hb r hr ⟨hab, har, hbr⟩
    exact hA (hanchor ha hr har) (hanchor hb hr hbr) hab.ne hab
  · rintro r hr s hs a ha ⟨hrs, hra, hsa⟩
    rcases mem_union.mp hr with hrU | hrJ
    · exact hunique r hrU a (hanchor ha hr hra.symm) hra
    rcases mem_union.mp hs with hsU | hsJ
    · exact hunique s hsU a (hanchor ha hs hsa.symm) hsa
    · exact hJ hrJ hsJ hrs.ne hrs

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def bareSupport (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact I.filter (Bare G x)

@[simp] theorem mem_bareSupport {I : Finset (Fin n)} {a x : Fin n} :
    a ∈ bareSupport G I x ↔ a ∈ I ∧ Bare G x a := by
  classical
  simp [bareSupport]

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph

namespace TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem bare_reverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

noncomputable def residue (I : Finset (Fin 67)) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = ∅

noncomputable def privateGroup (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = {a}

noncomputable def ordinaryNeighbors (I : Finset (Fin 67)) (x : Fin 67) : Finset (Fin 67) := by
  classical
  exact univ.filter fun a => a ∈ I ∧ G.Adj x a

noncomputable def ordinaryUnique (I R : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  R.filter fun x => ordinaryNeighbors (G := G) I x = {a}

theorem mem_privateGroup {I : Finset (Fin 67)} {a p : Fin 67} :
    p ∈ privateGroup (G := G) I a ↔ p ∉ I ∧ bareSupport G I p = {a} := by
  simp [privateGroup]

theorem mem_residue {I : Finset (Fin 67)} {x : Fin 67} :
    x ∈ residue (G := G) I ↔ x ∉ I ∧ bareSupport G I x = ∅ := by
  simp [residue]

theorem mem_ordinaryNeighbors {I : Finset (Fin 67)} {a x : Fin 67} :
    a ∈ ordinaryNeighbors (G := G) I x ↔ a ∈ I ∧ G.Adj x a := by
  simp [ordinaryNeighbors]

theorem privateGroup_disjoint_anchors (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint I (privateGroup (G := G) I a) :=
  Finset.disjoint_left.mpr fun _ hx hp => (mem_privateGroup.mp hp).1 hx

theorem residue_disjoint_privateGroup (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint (residue (G := G) I) (privateGroup (G := G) I a) := by
  apply Finset.disjoint_left.mpr
  intro p hr hp
  have h := (mem_residue.mp hr).2.symm.trans (mem_privateGroup.mp hp).2
  simp at h

theorem privateGroup_bare {I : Finset (Fin 67)} {a p : Fin 67}
    (hp : p ∈ privateGroup (G := G) I a) : Bare G a p := by
  have hm : a ∈ bareSupport G I p := by rw [(mem_privateGroup.mp hp).2]; simp
  exact bare_reverse (mem_bareSupport.mp hm).2

theorem privateGroup_independent (I : Finset (Fin 67)) (a : Fin 67) :
    G.IsIndepSet (privateGroup (G := G) I a) := by
  intro p hp q hq _ hAdj
  exact (privateGroup_bare hp).2 ⟨q, (privateGroup_bare hq).1.symm, hAdj.symm⟩

theorem privateGroup_pair_compatible {I : Finset (Fin 67)} {a : Fin 67} :
    ∀ j ∈ I.erase a, ∀ p ∈ privateGroup (G := G) I a, ¬ Bare G j p := by
  intro j hj p hp hb
  have hm := mem_bareSupport.mpr ⟨mem_of_mem_erase hj, bare_reverse hb⟩
  exact (mem_erase.mp hj).1 (by simpa only [(mem_privateGroup.mp hp).2, mem_singleton] using hm)

theorem residue_misses_anchors {I : Finset (Fin 67)} {x : Fin 67}
    (hx : x ∈ residue (G := G) I) (a : Fin 67) (ha : a ∈ I) : ¬ Bare G x a := by
  intro hb
  have hm := mem_bareSupport.mpr ⟨ha, hb⟩
  simp [(mem_residue.mp hx).2] at hm

end TwelveAnchorFloor

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

noncomputable def tenAnchorLink (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter (G.Adj a)

private theorem tenAnchorUniquePrivate {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

theorem ten_anchor_unique_le_two {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq
    (show 3 ≤ (ordinaryUnique (G := G) I (residue (G := G) I) a).card by omega)
  have hTriangle : G.IsNClique 3 T :=
    ⟨fun x hx y hy hne => hLocal.2 a ha x y (tenAnchorUniquePrivate (hT hx))
      (tenAnchorUniquePrivate (hT hy)) hne, hCard⟩
  exact hClique _ (hTriangle.insert (a := a) (fun x hx => (tenAnchorUniquePrivate (hT hx)).2.1.symm))

theorem ten_anchor_link_triangle_free {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) :
    G.CliqueFreeOn (tenAnchorLink (G := G) I a : Set (Fin 67)) 3 := by
  classical
  intro S hS hTriangle
  apply hClique _
  apply hTriangle.insert (a := a)
  intro x hx
  exact (mem_filter.mp (hS hx)).2

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_link_independent_budget {G : SimpleGraph (Fin 67)}
    {I J : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJ : G.IsIndepSet J)
    (hJSub : J ⊆ (residue (G := G) I).filter (G.Adj a)) :
    J.card + (privateGroup (G := G) I a).card ≤ 3 := by
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  have hJR : J ⊆ R := hJSub.trans (filter_subset _ _)
  have hSafe : Safe G ((I.erase a ∪ P) ∪ (∅ ∪ J)) := by
    apply safe_link_union_private hG hI (privateGroup_independent I a) hJ
      (fun p hp => privateGroup_bare hp) (privateGroup_pair_compatible)
    · intro x hx
      simp only [empty_union] at hx
      exact (mem_filter.mp (hJSub hx)).2
    · intro b hb x hx hbare
      simp only [empty_union] at hx
      apply residue_misses_anchors (hJR hx) b (mem_of_mem_erase hb)
      exact ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
    · simp
  have hIP : Disjoint (I.erase a) P := (privateGroup_disjoint_anchors I a).mono_left (erase_subset _ _)
  have hAll : Disjoint (I.erase a ∪ P) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hJx
    have hxR := hJR hJx
    rcases mem_union.mp hx with hxI | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxI)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR hxP
  have hBound := hNo14 _ hSafe
  simp only [empty_union] at hBound
  rw [card_union_of_disjoint hAll, card_union_of_disjoint hIP,
    card_erase_of_mem ha, hSize] at hBound
  change J.card + P.card ≤ 3
  omega

theorem eleven_anchor_unique_le_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) {a : Fin 67} (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 :=
  ten_anchor_unique_le_two hG hLocal ha

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem eleven_two_active_link_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let A := tenAnchorLink (G := G) I a
    (p = 2 → A.card ≤ 2) ∧ (p = 3 → A.card = 0) := by
  classical
  let P := privateGroup (G := G) I a
  let A := tenAnchorLink (G := G) I a
  have hTriangle : G.CliqueFreeOn (A : Set (Fin 67)) 3 := ten_anchor_link_triangle_free hG
  have hSmall (J : Finset (Fin 67)) (hJA : J ⊆ A) (hInd : G.IsIndepSet J) :
      J.card + P.card ≤ 3 := by
    exact eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hInd hJA
  constructor
  · intro hp
    change P.card = 2 at hp
    have hClique : G.IsClique (A : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hxy
      have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro b hb c hc _ hbc
        simp only [mem_coe, mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact G.irrefl hbc
        · exact hxy hbc
        · exact hxy hbc.symm
        · exact G.irrefl hbc
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ A := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h := hSmall _ hSub hPair
      have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
      omega
    by_contra! hBig
    change 2 < A.card at hBig
    obtain ⟨T, hTA, hTCard⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
    exact hTriangle (coe_subset.mpr hTA) ⟨hClique.subset (coe_subset.mpr hTA), hTCard⟩
  · intro hp
    change P.card = 3 at hp
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSingleton : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro y hy z hz hne _
      simp only [mem_coe, mem_singleton] at hy hz
      exact hne (hy.trans hz.symm)
    have hSub : ({x} : Finset (Fin 67)) ⊆ A := singleton_subset_iff.mpr hx
    have h := hSmall _ hSub hSingleton
    simp only [card_singleton] at h
    omega

end Erdos151.FiveFiveTwoActivePort

end

section
namespace Erdos151.FiveFiveTwoActivePort

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_nine_saturated_residue_le_four
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hNine : (I.filter fun t => (privateGroup (G := G) I t).card = 3).card = 9)
    (hTwo : ∃ b ∈ I, (privateGroup (G := G) I b).card = 2) :
    (residue (G := G) I).card ≤ 4 := by
  classical
  let R := residue (G := G) I
  apply two_active_links_card_le_four I R (fun a => (privateGroup (G := G) I a).card)
    (tenAnchorLink (G := G) I) (ordinaryUnique (G := G) I R) hSize hNine hTwo
  · exact fun a ha => eleven_anchor_unique_le_two hG hLocal ha
  · intro x hx a ha hOnly
    obtain ⟨b, hb, hxb⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hba := hOnly b hb (mem_filter.mpr ⟨hx, hxb.symm⟩)
    subst b
    apply mem_filter.mpr
    refine ⟨hx, ?_⟩
    ext b
    simp only [mem_ordinaryNeighbors, mem_singleton]
    exact ⟨fun ⟨hb, hxb⟩ => hOnly b hb (mem_filter.mpr ⟨hx, hxb.symm⟩),
      fun h => h.symm ▸ ⟨ha, hxb⟩⟩
  · exact fun a ha => (eleven_two_active_link_caps hG hNo14 hI hSize ha).1
  · exact fun a ha => (eleven_two_active_link_caps hG hNo14 hI hSize ha).2

end Erdos151.FiveFiveTwoActivePort

end

open Finset SimpleGraph
open Erdos151.FiveFiveTwoActivePort
open Erdos151.FiveFiveTwoActivePort.TwelveAnchorFloor

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro G hG hNo
  dsimp only
  intro I hI hLocal hSize _ hProfile
  have bound (K : Finset (Fin 67)) (hSafe : Safe G K) : K.card ≤ 13 := by
    by_contra! hLarge
    exact hNo ⟨K, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hG K).mp hSafe⟩
  have hNine : (I.filter fun t => (privateGroup (G := G) I t).card = 3).card = 9 := by
    convert hProfile.1 using 1
    unfold privateGroup bareSupport Bare
    congr
    funext a
    congr
    funext x
    congr
  obtain ⟨b, hb, hbTwo⟩ := hProfile.2
  have hTwo : (privateGroup (G := G) I b).card = 2 := by
    convert hbTwo using 1
    unfold privateGroup bareSupport Bare
    congr
    funext x
    congr
  have hPhysical := eleven_anchor_nine_saturated_residue_le_four hG bound hI hLocal hSize
    hNine ⟨b, hb, hTwo⟩
  convert hPhysical using 1
  unfold Erdos151.FiveFiveTwoActivePort.TwelveAnchorFloor.residue bareSupport Bare
  congr
  funext x
  congr
