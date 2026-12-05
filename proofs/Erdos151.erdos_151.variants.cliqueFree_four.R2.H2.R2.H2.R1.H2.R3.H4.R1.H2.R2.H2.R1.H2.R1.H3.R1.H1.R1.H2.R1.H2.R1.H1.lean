import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! The two ordinary links cover the five residue vertices. The unique-link bound forces a common anchor throughout, allowing the two-anchor exchange. -/

section
namespace Erdos151.FiveTwoOnesPort

open Finset SimpleGraph

def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

open Finset SimpleGraph

def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end

section
namespace Erdos151.FiveTwoOnesPort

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

end Erdos151.FiveTwoOnesPort

end


namespace Erdos151.FiveTwoOnesPort

open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}

private theorem elevenAnchorBareReverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem elevenAnchorUniqueLink {I : Finset (Fin 67)} {a : Fin 67} (_ha : a ∈ I) :
    ordinaryUnique (G := G) I (residue (G := G) I) a ⊆ tenAnchorLink (G := G) I a := by
  classical
  intro x hx
  obtain ⟨hxR, hxEq⟩ := mem_filter.mp hx
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hxEq]; simp
  exact mem_filter.mpr ⟨hxR, (mem_ordinaryNeighbors.mp haN).2.symm⟩

private theorem elevenAnchorUniquePrivate {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

theorem eleven_anchor_link_unique_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 3 := by
  classical
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let A := tenAnchorLink (G := G) I a
  have hUsub : U ⊆ A := elevenAnchorUniqueLink ha
  have hJlink : J ⊆ A := hJSub.trans sdiff_subset
  have hUR : U ⊆ R := filter_subset _ _
  have hJR : J ⊆ R := hJlink.trans (filter_subset _ _)
  have hSafe : Safe G ((I.erase a ∪ P) ∪ (U ∪ J)) := by
    apply safe_link_union_private hClique hI (privateGroup_independent I a) hJ
      (fun p hp => privateGroup_bare hp) (privateGroup_pair_compatible)
    · intro x hx
      have hxA : x ∈ A := (mem_union.mp hx).elim (hUsub ·) (hJlink ·)
      exact (mem_filter.mp hxA).2
    · intro b hb x hx hBare
      have hxR : x ∈ R := (mem_union.mp hx).elim (hUR ·) (hJR ·)
      exact residue_misses_anchors hxR b (mem_of_mem_erase hb) (elevenAnchorBareReverse hBare)
    · intro x hx b hb hxb
      have hEq := (mem_filter.mp hx).2
      have hbN : b ∈ ordinaryNeighbors (G := G) I x :=
        mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hb, hxb⟩
      have hbEq : b = a := by simpa only [hEq, mem_singleton] using hbN
      exact (mem_erase.mp hb).1 hbEq
  have hIP : Disjoint (I.erase a) P := (privateGroup_disjoint_anchors I a).mono_left (erase_subset _ _)
  have hAll : Disjoint (I.erase a ∪ P) (U ∪ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxR : x ∈ R := (mem_union.mp hy).elim (hUR ·) (hJR ·)
    rcases mem_union.mp hx with hxI | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxI)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR hxP
  have hUJ : Disjoint U J := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxJ
    exact (mem_sdiff.mp (hJSub hxJ)).2 hxU
  have hBound := hNo14 _ hSafe
  rw [card_union_of_disjoint hAll, card_union_of_disjoint hIP,
    card_union_of_disjoint hUJ, card_erase_of_mem ha, hSize] at hBound
  change J.card + P.card + U.card ≤ 3
  omega



end Erdos151.FiveTwoOnesPort

namespace Erdos151.FiveTwoOnesPort.Submission

open Finset SimpleGraph

/-- Remove the two anchor neighbours of the residue and retain its five vertices.
An anchor adjacent to every residual vertex witnesses that no residual edge
is bare in the ambient graph. -/
theorem eleven_anchor_five_residual_exchange
    {G : SimpleGraph (Fin 67)} {I R : Finset (Fin 67)} {a b : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hDis : Disjoint I R) (hFive : R.card = 5)
    (hLinks : ∀ r ∈ R, ∀ x ∈ I, G.Adj r x → x = a ∨ x = b)
    (hCommon : ∀ r ∈ R, G.Adj a r)
    (hTri : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) :
    ∃ S : Finset (Fin 67), S.card = 14 ∧ Safe G S := by
  classical
  let J := (I.erase a).erase b
  have hJ (x : Fin 67) (hx : x ∈ J) : x ∈ I ∧ x ≠ a ∧ x ≠ b := by
    obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    obtain ⟨hxa, hxI⟩ := mem_erase.mp hx'
    exact ⟨hxI, hxa, hxb⟩
  have hMiss {x y : Fin 67} (hx : x ∈ J) (hy : y ∈ J ∪ R) : ¬ G.Adj x y := by
    intro hxy
    obtain hyJ | hyR := mem_union.mp hy
    · exact hI (hJ x hx).1 (hJ y hyJ).1 hxy.ne hxy
    · exact (hLinks y hyR x (hJ x hx).1 hxy.symm).elim (hJ x hx).2.1 (hJ x hx).2.2
  refine ⟨J ∪ R, ?_, ?_⟩
  · have hJR : Disjoint J R := hDis.mono_left (fun x hx => (hJ x hx).1)
    have hb' : b ∈ I.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [card_union_of_disjoint hJR, hFive]
    change ((I.erase a).erase b).card + 5 = 14
    rw [card_erase_of_mem hb', card_erase_of_mem ha, hSize]
  · constructor
    · intro x hx y hy z hz
      rintro ⟨hxy, hxz, hyz⟩
      obtain hxJ | hxR := mem_union.mp hx
      · exact hMiss hxJ hy hxy
      obtain hyJ | hyR := mem_union.mp hy
      · exact hMiss hyJ hz hyz
      obtain hzJ | hzR := mem_union.mp hz
      · exact hMiss hzJ hx hxz.symm
      exact hTri x hxR y hyR z hzR ⟨hxy, hxz, hyz⟩
    · intro x hx y hy
      rintro ⟨hxy, hBare⟩
      obtain hxJ | hxR := mem_union.mp hx
      · exact hMiss hxJ hy hxy
      obtain hyJ | hyR := mem_union.mp hy
      · exact hMiss hyJ hx hxy.symm
      exact hBare ⟨a, hCommon x hxR, hCommon y hyR⟩

end Erdos151.FiveTwoOnesPort.Submission


namespace Erdos151.FiveTwoOnesPort

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem unique_complement_at_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {a b : Fin 67} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hLocal : OrdinaryLocal G I)
    (hOnly : ∀ x ∈ residue (G := G) I, ∀ t ∈ I, G.Adj x t → t = a ∨ t = b) :
    ordinaryUnique (G := G) I (residue (G := G) I) a =
      residue (G := G) I \ tenAnchorLink (G := G) I b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hEq⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxR, ?_⟩
    intro hxb
    have hbn : b ∈ ordinaryNeighbors (G := G) I x :=
      mem_ordinaryNeighbors.mpr ⟨hb, (mem_filter.mp hxb).2.symm⟩
    exact hab.symm (by simpa only [hEq, mem_singleton] using hbn)
  · intro hx
    obtain ⟨hxR, hxB⟩ := mem_sdiff.mp hx
    have hAlone (t : Fin 67) (ht : t ∈ I) (hxt : G.Adj x t) : t = a := by
      refine (hOnly x hxR t ht hxt).resolve_right ?_
      rintro rfl
      exact hxB (mem_filter.mpr ⟨hxR, hxt.symm⟩)
    obtain ⟨t, ht, hxt⟩ := hLocal.1 x (mem_residue.mp hxR).1
    have hta := hAlone t ht hxt
    subst t
    refine mem_filter.mpr ⟨hxR, ?_⟩
    ext t
    simp only [mem_ordinaryNeighbors, mem_singleton]
    exact ⟨fun ⟨ht, hxt⟩ => hAlone t ht hxt, fun h => h.symm ▸ ⟨ha, hxt⟩⟩

open Classical in
theorem eleven_anchor_two_active_ones_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hi : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hOneA : (privateGroup (G := G) I a).card = 1)
    (hOneB : (privateGroup (G := G) I b).card = 1)
    (hOnly : ∀ x ∈ residue (G := G) I, ∀ t ∈ I, G.Adj x t → t = a ∨ t = b) : False := by
  classical
  let R := residue (G := G) I
  let L := tenAnchorLink (G := G) I
  let U := ordinaryUnique (G := G) I R
  let C := L a ∩ L b
  have hUa : U a = R \ L b := unique_complement_at_two ha hb hab hLocal hOnly
  have hUb : U b = R \ L a := unique_complement_at_two hb ha hab.symm hLocal
    (fun x hx t ht hxt => (hOnly x hx t ht hxt).symm)
  have hcA : C ⊆ L a \ U a := by
    intro x hx
    rw [hUa]
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).2⟩
  have hcB : C ⊆ L b \ U b := by
    intro x hx
    rw [hUb]
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).1⟩
  have hCover : R ⊆ (U a ∪ U b) ∪ C := by
    intro x hx
    by_cases hxa : x ∈ L a
    · by_cases hxb : x ∈ L b
      · exact mem_union_right _ (mem_inter.mpr ⟨hxa, hxb⟩)
      · apply mem_union_left
        apply mem_union_left
        rw [hUa]
        exact mem_sdiff.mpr ⟨hx, hxb⟩
    · apply mem_union_left
      apply mem_union_right
      rw [hUb]
      exact mem_sdiff.mpr ⟨hx, hxa⟩
  have hTotal : 5 ≤ (U a).card + (U b).card + C.card := calc
    5 = R.card := hFive.symm
    _ ≤ ((U a ∪ U b) ∪ C).card := card_le_card hCover
    _ ≤ (U a ∪ U b).card + C.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have hCa : (U a).card ≤ 2 := eleven_anchor_unique_le_two hG hLocal ha
  have hCb : (U b).card ≤ 2 := eleven_anchor_unique_le_two hG hLocal hb
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have budget (t : Fin 67) (ht : t ∈ I) (hp : (privateGroup (G := G) I t).card = 1)
      (hC : C ⊆ L t \ U t) (J : Finset (Fin 67)) (hJ : J ⊆ C) (hInd : G.IsIndepSet J) :
      J.card + 1 + (U t).card ≤ 3 := by
    have h := eleven_anchor_link_unique_budget hG hNo hi hSize ht (hJ.trans hC) hInd
    rwa [hp] at h
  have hSingle : G.IsIndepSet ({v} : Finset (Fin 67)) := by simp
  have hJv : ({v} : Finset (Fin 67)) ⊆ C := singleton_subset_iff.mpr hv
  have ha' := budget a ha hOneA hcA {v} hJv hSingle
  have hb' := budget b hb hOneB hcB {v} hJv hSingle
  simp only [card_singleton] at ha' hb'
  have hLarge : 3 ≤ C.card := by omega
  have hPair : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨T, hTC, hCard⟩ := exists_subset_card_eq hLarge
    have hTri : G.IsNClique 3 T := ⟨by
      intro x hx y hy hne
      exact h x (hTC hx) y (hTC hy) hne, hCard⟩
    exact (ten_anchor_link_triangle_free (G := G) (I := I) (a := a) hG)
      (coe_subset.mpr (hTC.trans (hcA.trans sdiff_subset))) hTri
  obtain ⟨x, hx, y, hy, hxy, hMiss⟩ := hPair
  have hJxy : ({x,y} : Finset (Fin 67)) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have hInd : G.IsIndepSet ({x,y} : Finset (Fin 67)) := by
    intro u hu w hw _ hEdge
    simp only [mem_coe, mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact G.irrefl hEdge
    · exact hMiss hEdge
    · exact hMiss hEdge.symm
    · exact G.irrefl hEdge
  have hb0 := budget b hb hOneB hcB {x,y} hJxy hInd
  simp only [card_pair hxy] at hb0
  have hEmpty : U b = ∅ := card_eq_zero.mp (by omega)
  have hCommon (w : Fin 67) (hw : w ∈ R) : G.Adj a w := by
    have hIn : w ∈ L a := by
      by_contra hNot
      have hu : w ∈ U b := hUb.symm ▸ mem_sdiff.mpr ⟨hw, hNot⟩
      simp [hEmpty] at hu
    exact (mem_filter.mp hIn).2
  have hTriFree (u : Fin 67) (hu : u ∈ R) (w : Fin 67) (hw : w ∈ R)
      (z : Fin 67) (hz : z ∈ R) : ¬ (G.Adj u w ∧ G.Adj u z ∧ G.Adj w z) := by
    rintro ⟨huw, huz, hwz⟩
    have tri : G.IsNClique 3 ({u,w,z} : Finset (Fin 67)) := is3Clique_iff.mpr ⟨u,w,z,huw,huz,hwz,rfl⟩
    apply (ten_anchor_link_triangle_free (G := G) (I := I) (a := a) hG) ?_ tri
    intro t ht
    simp only [mem_coe, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, hCommon _ (by assumption)⟩
  have hDis : Disjoint I R := Finset.disjoint_left.mpr fun w hw hR => (mem_residue.mp hR).1 hw
  obtain ⟨S, hFourteen, hSafe⟩ := Submission.eleven_anchor_five_residual_exchange
    hi hSize ha hb hab hDis hFive hOnly hCommon hTriFree
  have hCard := hNo S hSafe
  omega

open Classical in
theorem eleven_anchor_five_two_ones_profile_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hi : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5)
    (hOnes : (I.filter fun a => (privateGroup (G := G) I a).card = 1).card = 2)
    (hThrees : (I.filter fun a => (privateGroup (G := G) I a).card = 3).card = 9) : False := by
  classical
  let p := fun a => (privateGroup (G := G) I a).card
  let N := I.filter fun a => ¬ p a = 3
  let O := I.filter fun a => p a = 1
  have hN : N.card = 2 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 3)
    change (I.filter fun a => p a = 3).card + N.card = I.card at h
    change (I.filter fun a => p a = 3).card = 9 at hThrees
    omega
  have hON : O ⊆ N := by
    intro t ht
    have h := mem_filter.mp ht
    have htOne : p t = 1 := h.2
    exact mem_filter.mpr ⟨h.1, by omega⟩
  change O.card = 2 at hOnes
  have hBoth : O = N := eq_of_subset_of_card_le hON (by omega)
  obtain ⟨a,b,hab,hO⟩ := card_eq_two.mp (show O.card = 2 from hOnes)
  have ha : a ∈ O := hO.symm ▸ (by simp)
  have hb : b ∈ O := hO.symm ▸ (by simp)
  apply eleven_anchor_two_active_ones_impossible hG hNo hi hLocal hSize hFive
    (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  intro x hx t ht hxt
  by_cases h3 : p t = 3
  · have hempty := (eleven_two_active_link_caps hG hNo hi hSize ht).2 h3
    have hm : x ∈ tenAnchorLink (G := G) I t := mem_filter.mpr ⟨hx, hxt.symm⟩
    have := card_pos.mpr ⟨x, hm⟩
    omega
  · have hm : t ∈ N := mem_filter.mpr ⟨ht, h3⟩
    rwa [← hBoth, hO, mem_insert, mem_singleton] at hm

end Erdos151.FiveTwoOnesPort


open Finset SimpleGraph
open Erdos151.FiveTwoOnesPort
open Erdos151.FiveTwoOnesPort.TwelveAnchorFloor

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro G hG hNo
  dsimp only
  intro I hi hLocal hSize _ hFive hProfile
  have bound (K : Finset (Fin 67)) (hSafe : Safe G K) : K.card ≤ 13 := by
    by_contra! hLarge
    exact hNo ⟨K, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hG K).mp hSafe⟩
  apply eleven_anchor_five_two_ones_profile_excluded hG bound hi hLocal hSize
  · convert hFive using 1
    unfold Erdos151.FiveTwoOnesPort.TwelveAnchorFloor.residue bareSupport Bare
    congr
    funext x
    congr
  · convert hProfile.1 using 1
    unfold privateGroup bareSupport Bare
    congr
    funext a
    congr
    funext x
    congr
  · convert hProfile.2 using 1
    unfold privateGroup bareSupport Bare
    congr
    funext a
    congr
    funext x
    congr
