import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Eleven anchors and a six-vertex residue with nine edges

Assume that the ambient 67-vertex graph is K₄-free, has no safe set of size
14, and admits an ordinarily locally maximal independent eleven-set with
effective score at most 73. The residue consists of the outside vertices
with no bare contact to the eleven-set.

The atlas and its relabelling certificates reduce a six-vertex, nine-edge
residue to labels 18, 20, 28, and 33. Label 20 is the triangular prism.
Label 28 is ruled out by its forced triangles and anchor classes. For labels
18 and 33 the single-triangle argument counts unique contacts and uses a
safe replacement or a violation of local maximality.

The finite checks use Lean's kernel. The final theorem translates the
parent reduction's support, score, and residue into the definitions below.
-/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
def RamseyThreeFourOnNine : Prop :=
  ∀ J : SimpleGraph (Fin 9), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree 4

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
private theorem clique_card_le {k : ℕ} {A : Set (Fin n)} {S : Finset (Fin n)}
    (hG : G.CliqueFreeOn A (k + 1)) (hS : G.IsClique (S : Set (Fin n)))
    (hsubset : (S : Set (Fin n)) ⊆ A) : S.card ≤ k := by
  by_contra! h
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  exact hG ((coe_subset.mpr hTS).trans hsubset) ⟨hS.subset hTS, hT⟩

theorem ramseyThreeFourOnNine : RamseyThreeFourOnNine := by
  intro J hJ hJc
  classical
  have hmax (v : Fin 9) : J.degree v ≤ 3 := by
    rw [← J.card_neighborFinset_eq_degree]
    apply clique_card_le hJc.cliqueFreeOn ?_ (Set.subset_univ _)
    simpa using J.isIndepSet_neighborSet_of_triangleFree hJ v
  have hdegree (v : Fin 9) : J.degree v = 3 := by
    let S := Jᶜ.neighborFinset v
    have hWithin : Jᶜ.CliqueFreeOn (S : Set (Fin 9)) 3 := by
      intro T hTS hT
      exact hJc _ (hT.insert (a := v) (fun w hw => (Jᶜ.mem_neighborFinset _ _).mp (hTS hw)))
    have hSsmall : S.card ≤ 5 := by
      by_contra! hbig
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < S.card by omega)
      let A := J.neighborFinset w ∩ S
      let B := Jᶜ.neighborFinset w ∩ S
      have hA : A.card ≤ 2 := by
        apply clique_card_le hWithin ?_ (coe_subset.mpr inter_subset_right)
        rw [isClique_compl]
        intro x hx y hy hne
        exact (J.isIndepSet_neighborSet_of_triangleFree hJ w)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) hne
      have hB : B.card ≤ 2 := by
        apply clique_card_le hJ.cliqueFreeOn ?_ (Set.subset_univ _)
        intro x hx y hy hxy
        obtain ⟨hwx, hxS⟩ := mem_inter.mp hx
        obtain ⟨hwy, hyS⟩ := mem_inter.mp hy
        by_contra hnot
        have htri : Jᶜ.IsNClique 3 ({w, x, y} : Finset (Fin 9)) :=
          is3Clique_iff.mpr ⟨w, x, y, (Jᶜ.mem_neighborFinset _ _).mp hwx,
            (Jᶜ.mem_neighborFinset _ _).mp hwy, (J.compl_adj _ _).mpr ⟨hxy, hnot⟩, rfl⟩
        apply hWithin ?_ htri
        intro z hz
        change z ∈ ({w, x, y} : Finset (Fin 9)) at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcover : S ⊆ insert w (A ∪ B) := by
        intro x hx
        by_cases heq : x = w
        · subst x
          exact mem_insert_self _ _
        apply mem_insert_of_mem
        by_cases hadj : J.Adj w x
        · exact mem_union_left _ (mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr hadj, hx⟩)
        · exact mem_union_right _ (mem_inter.mpr
            ⟨(Jᶜ.mem_neighborFinset _ _).mpr ((J.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hx⟩)
      have hcard := card_mono hcover
      have hins := card_insert_le w (A ∪ B)
      have hun := card_union_le A B
      omega
    change (Jᶜ.neighborFinset v).card ≤ 5 at hSsmall
    rw [Jᶜ.card_neighborFinset_eq_degree, J.degree_compl, Fintype.card_fin] at hSsmall
    have := hmax v
    omega
  have hsum := J.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

omit [DecidableRel G.Adj] in
theorem card_le_eight_of_triangle_free_on (hRamsey : RamseyThreeFourOnNine)
    (hGc : Gᶜ.CliqueFree 4) {W : Finset (Fin n)}
    (hW : G.CliqueFreeOn (W : Set (Fin n)) 3) : W.card ≤ 8 := by
  by_contra! hcard
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq
    (show 9 ≤ W.card by omega)
  let f₀ : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hScard)
  let f : Fin 9 ↪ Fin n := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hW ?_ hTG
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact hS (f₀.symm i).property
  have hcomp : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
  apply hRamsey (G.comap f) hJ
  rw [hcomp]
  exact hGc.comap (SimpleGraph.Embedding.comap f Gᶜ).isContained

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
def elevenAnchorResidualEdgeFloor : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 6
  | 7 => 11
  | 8 => 16
  | _ => 0

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

theorem indep_insert_of_misses {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hMiss : ∀ a ∈ I, ¬ G.Adj x a) :
    G.IsIndepSet (↑(insert x I) : Set V) := by
  intro u hu v hv hne hAdj
  change u ∈ insert x I at hu
  change v ∈ insert x I at hv
  rcases mem_insert.mp hu with rfl | huI
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hne rfl
    · exact hMiss v hvI hAdj
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hMiss u huI hAdj.symm
    · exact hI huI hvI hne hAdj

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

theorem safe_insert {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B, ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) :
    Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · exact hbare a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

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

theorem near_saturated_pair_absurd {I P : Finset (Fin n)} {i x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hxout : x ∉ I ∪ P) (hyout : y ∉ I ∪ P) (hne : x ≠ y)
    (hxP : ∀ p ∈ P, ¬ G.Adj x p) (hyP : ∀ p ∈ P, ¬ G.Adj y p)
    (hxI : ∀ j ∈ I.erase i, ¬ Bare G x j) (hyI : ∀ j ∈ I.erase i, ¬ Bare G y j)
    (hxy : ¬ Bare G x y)
    (hguard : G.Adj x y → ∀ j ∈ I.erase i, ¬ (G.Adj x j ∧ G.Adj y j)) : False := by
  let B := I.erase i ∪ P
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have hbare {v : Fin n} (hvI : ∀ j ∈ I.erase i, ¬ Bare G v j)
      (hvP : ∀ p ∈ P, ¬ G.Adj v p) : ∀ z ∈ B, ¬ Bare G v z := by
    intro z hz hbz
    rcases mem_union.mp hz with hz | hz
    · exact hvI z hz hbz
    · exact hvP z hz hbz.1
  have hanchor {v z : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p)
      (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ I.erase i :=
    (mem_union.mp hz).resolve_right (fun hzP => hvP z hzP hadj)
  have htriangle {v : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p) :
      ∀ a ∈ B, ∀ b ∈ B, ¬ (G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) := by
    rintro a ha b hb ⟨hva, hvb, hab⟩
    exact hA (hanchor hvP ha hva) (hanchor hvP hb hvb) hab.ne hab
  have hsafe : Safe G (insert x (insert y B)) := by
    apply safe_insert (safe_insert hB (hbare hyI hyP) (htriangle hyP))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hbare hxI hxP z hz
    · rintro a ha b hb ⟨hxa, hxb, hab⟩
      rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
      · exact G.irrefl hab
      · exact hguard hxa b (hanchor hxP hbB hxb) ⟨hxb, hab⟩
      · exact hguard hxb a (hanchor hxP haB hxa) ⟨hxa, hab.symm⟩
      · exact htriangle hxP a haB b hbB ⟨hxa, hxb, hab⟩
  have hsub : B ⊆ I ∪ P := union_subset_union_left (erase_subset i I)
  have hxB : x ∉ B := fun hx => hxout (hsub hx)
  have hyB : y ∉ B := fun hy => hyout (hsub hy)
  have hxnew : x ∉ insert y B := by simp [hne, hxB]
  have hlen := hNo14 _ hsafe
  have hBsize : B.card = I.card - 1 + P.card := by
    dsimp [B]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hxnew, card_insert_of_notMem hyB, hBsize] at hlen
  omega

theorem safe_of_independent {S : Finset (Fin n)}
    (hS : G.IsIndepSet (S : Set (Fin n))) : Safe G S := by
  constructor
  · rintro a ha b hb _ _ ⟨hab, _, _⟩
    exact hS ha hb hab.ne hab
  · intro a ha b hb hab
    exact hS ha hb hab.1.ne hab.1

theorem bare_private_card_le {I P : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hi : i ∈ I)
    (hIP : Disjoint I P)
    (hprivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p) :
    P.card ≤ 14 - I.card := by
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hP : G.IsIndepSet (P : Set (Fin n)) := by
    intro p hp q hq _ hpq
    exact (hprivate p hp).1.2 ⟨q, (hprivate q hq).1.1.symm, hpq.symm⟩
  have hsafe : Safe G (I.erase i ∪ P) :=
    safe_union_of_independent hA hP (fun j hj p hp => (hprivate p hp).2 j hj)
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi] at hbound
  omega

theorem bare_residual_card_le_eight_of_independent_eleven {I R : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 11) (hIR : Disjoint I R)
    (hbare : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r) : R.card ≤ 8 := by
  classical
  apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
  intro S hSR hS
  have hSub : S ⊆ R := by simpa only [Finset.coe_subset] using hSR
  have hInd : G.IsIndepSet (S : Set (Fin n)) := by simpa only [isClique_compl] using hS.1
  have hsafe := safe_union_of_independent hI hInd (fun i hi x hx => hbare i hi x (hSub hx))
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIR.mono_right hSub), hcard, hS.2] at hbound
  omega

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

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

theorem effective_sum_add_bare_private_count (I : Finset (Fin n)) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ((univ \ I).filter fun y => bareContacts G I y = 1).card =
      2 * ((univ \ I).filter fun y => bareContacts G I y ≠ 0).card := by
  classical
  let O := univ \ I
  have hOne : ((O.filter fun y => bareContacts G I y = 1).card) =
      ∑ y ∈ O, if bareContacts G I y = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hTwo : 2 * ((O.filter fun y => bareContacts G I y ≠ 0).card) =
      ∑ y ∈ O, if bareContacts G I y ≠ 0 then 2 else 0 := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  change (∑ y ∈ O, min (bareContacts G I y) 2) + _ = _
  rw [hOne, hTwo, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hZero : bareContacts G I y = 0
  · simp [hZero]
  · by_cases hOne : bareContacts G I y = 1
    · simp [hOne]
    · rw [if_neg hOne, if_pos hZero]
      omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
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

theorem card_bareSupport (I : Finset (Fin n)) (x : Fin n) :
    (bareSupport G I x).card = bareContacts G I x := by
  classical
  rfl

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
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

theorem privateGroup_disjoint {I : Finset (Fin 67)} {a b : Fin 67} (h : a ≠ b) :
    Disjoint (privateGroup (G := G) I a) (privateGroup (G := G) I b) := by
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  exact h (singleton_inj.mp ((mem_privateGroup.mp hpa).2.symm.trans (mem_privateGroup.mp hpb).2))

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

theorem privateGroup_card_sum (I : Finset (Fin 67)) :
    (∑ a ∈ I, (privateGroup (G := G) I a).card) =
      ((univ \ I).filter fun p => bareContacts G I p = 1).card := by
  classical
  rw [← card_biUnion (fun _ _ _ _ h => privateGroup_disjoint h)]
  congr 1
  ext p
  simp only [mem_biUnion, mem_privateGroup, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨a, _, hout, hs⟩
    simpa [← card_bareSupport, hs] using hout
  · intro ⟨hout, hp⟩
    have hOne : (bareSupport G I p).card = 1 := (card_bareSupport I p).trans hp
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ bareSupport G I p := by rw [ha]; simp
    exact ⟨a, (mem_bareSupport.mp hm).1, hout, ha⟩

theorem ordinaryUnique_card_sum (I R : Finset (Fin 67)) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) =
      (R.filter fun p => (ordinaryNeighbors (G := G) I p).card = 1).card := by
  classical
  have hDis : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      Disjoint (ordinaryUnique (G := G) I R a) (ordinaryUnique (G := G) I R b) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact hab (singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  rw [← card_biUnion hDis]
  congr 1
  ext p
  simp only [mem_biUnion, ordinaryUnique, mem_filter]
  constructor
  · rintro ⟨a, _, hp, hs⟩
    exact ⟨hp, by rw [hs]; simp⟩
  · intro ⟨hp, hOne⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ ordinaryNeighbors (G := G) I p := by rw [ha]; simp
    exact ⟨a, (mem_ordinaryNeighbors.mp hm).1, hp, ha⟩

noncomputable def crossContacts (I R : Finset (Fin 67)) (a : Fin 67) : Nat := by
  classical
  exact ∑ x ∈ R, ((privateGroup (G := G) I a).filter (G.Adj x)).card

open Classical in
theorem residue_degree_budget_counting {I : Finset (Fin 67)}
    (hDegree : ∀ x, G.degree x ≤ 13) :
    let R := residue (G := G) I
    (∑ x ∈ R, (R.filter (G.Adj x)).card) + (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := I.biUnion P
  have hIR : Disjoint I R := Finset.disjoint_left.mpr fun _ hi hr => (mem_residue.mp hr).1 hi
  have hIQ : Disjoint I Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (privateGroup_disjoint_anchors (G := G) I a) hx ha
  have hRQ : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (residue_disjoint_privateGroup (G := G) I a) hx ha
  have hStep (x : Fin 67) (hx : x ∈ R) :
      (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) ≤ G.degree x := by
    have hI : I.filter (G.Adj x) = ordinaryNeighbors (G := G) I x := by
      ext y
      simp [mem_ordinaryNeighbors]
    have hQ : (Q.filter (G.Adj x)).card = ∑ a ∈ I, ((P a).filter (G.Adj x)).card := by
      rw [show Q = I.biUnion P by rfl, filter_biUnion]
      exact card_biUnion fun a _ b _ hab =>
        (privateGroup_disjoint (G := G) hab).mono (filter_subset _ _) (filter_subset _ _)
    let T := ((R ∪ I) ∪ Q).filter (G.Adj x)
    have hSub : T ⊆ G.neighborFinset x :=
      fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hCard : T.card = (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) := by
      have hBothQ : Disjoint (R ∪ I) Q := Finset.disjoint_union_left.mpr ⟨hRQ, hIQ⟩
      rw [show T = ((R ∪ I) ∪ Q).filter (G.Adj x) by rfl, filter_union,
        card_union_of_disjoint (hBothQ.mono (filter_subset _ _) (filter_subset _ _)),
        filter_union, card_union_of_disjoint (hIR.symm.mono (filter_subset _ _) (filter_subset _ _)),
        hI, hQ]
    rw [← hCard, ← G.card_neighborFinset_eq_degree]
    exact card_le_card hSub
  have hLow := sum_le_sum hStep
  simp only [sum_add_distrib] at hLow
  have hCross :
      (∑ x ∈ R, ∑ a ∈ I, ((P a).filter (G.Adj x)).card) =
        ∑ a ∈ I, crossContacts (G := G) I R a := sum_comm
  rw [hCross] at hLow
  exact hLow.trans (by simpa [Nat.mul_comm] using sum_le_sum (s := R) (fun x _ => hDegree x))

theorem ordinary_residue_contacts {I : Finset (Fin 67)} (hLocal : OrdinaryLocal G I) :
    let R := residue (G := G) I
    R.card ≤ ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card ∧
      2 * R.card ≤ (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
        ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card := by
  classical
  let R := residue (G := G) I
  let N := ordinaryNeighbors (G := G) I
  have hPos (x : Fin 67) (hx : x ∈ R) : 0 < (N x).card := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    exact card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
  constructor
  · have hLe (x : Fin 67) (hx : x ∈ R) : (1 : Nat) ≤ (N x).card := hPos x hx
    simpa using sum_le_sum (s := R) hLe
  · have hUnique : (R.filter fun x => (N x).card = 1).card =
        ∑ x ∈ R, if (N x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp
    rw [ordinaryUnique_card_sum]
    change 2 * R.card ≤ (∑ x ∈ R, (N x).card) + (R.filter fun x => (N x).card = 1).card
    rw [hUnique, ← sum_add_distrib]
    have hSum : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← hSum]
    apply sum_le_sum
    intro x hx
    have := hPos x hx
    split <;> omega

end TwelveAnchorFloor
end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem induced_degree_eq_card_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (x : R) :
    (G.induce (R : Set V)).degree x = (R.filter (G.Adj x.val)).card := by
  classical
  let B := G.induce (R : Set V)
  have hMap : (B.neighborFinset x).map (Function.Embedding.subtype (fun y => y ∈ R)) = R.filter (G.Adj x.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨a.property, (B.mem_neighborFinset _ _).mp ha⟩
    · intro hy
      obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y, hyR⟩, (B.mem_neighborFinset _ _).mpr hxy, rfl⟩
  change B.degree x = _
  rw [← B.card_neighborFinset_eq_degree, ← hMap, card_map]

open Classical in
theorem residue_internal_degree_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) :
    (∑ x ∈ R, (R.filter (G.Adj x)).card) = 2 * (G.induce (R : Set V)).edgeFinset.card := by
  classical
  let B := G.induce (R : Set V)
  calc
    _ = ∑ x : R, (R.filter (G.Adj x.val)).card := (Finset.sum_coe_sort R _).symm
    _ = ∑ x : R, B.degree x := sum_congr rfl fun x _ => (induced_degree_eq_card_filter G R x).symm
    _ = _ := B.sum_degrees_eq_twice_card_edges

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
noncomputable def tenAnchorUntouched (G : SimpleGraph (Fin 67)) (I P : Finset (Fin 67)) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter fun x => ∀ p ∈ P, ¬ G.Adj x p

theorem mem_tenAnchorUntouched {I P : Finset (Fin 67)} {x : Fin 67} :
    x ∈ tenAnchorUntouched G I P ↔ x ∈ residue (G := G) I ∧ ∀ p ∈ P, ¬ G.Adj x p := by
  classical
  exact mem_filter

open Classical in
theorem bareNeighbors_independent (G : SimpleGraph (Fin 67)) (T : Finset (Fin 67)) (x : Fin 67) :
    G.IsIndepSet (T.filter (Bare G x) : Finset (Fin 67)) := by
  classical
  intro y hy z hz _ hyz
  exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩

theorem ordinary_unique_misses_retained {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (i : Fin 67) (hi : i ∈ I.erase a) :
    ¬ G.Adj x i := by
  intro h
  have hiN := mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hi, h⟩
  have hiEq : i = a := by simpa only [(mem_filter.mp hx).2, mem_singleton] using hiN
  exact (mem_erase.mp hi).1 hiEq

theorem ten_anchor_unique_is_untouched {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  refine mem_tenAnchorUntouched.mpr ⟨(mem_filter.mp hx).1, ?_⟩
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  intro p hp hxP
  exact (privateGroup_bare hp).2 ⟨x, (mem_ordinaryNeighbors.mp haN).2, hxP⟩

theorem ten_anchor_untouched_add_cross {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    R.card ≤ T.card + crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  have hSub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hCard := card_sdiff_add_card_eq_card hSub
  have hCount : (R \ T).card ≤ ∑ x ∈ R \ T, (P.filter (G.Adj x)).card := by
    have hPoint (x : Fin 67) (hx : x ∈ R \ T) : 1 ≤ (P.filter (G.Adj x)).card := by
      obtain ⟨hxR, hxT⟩ := mem_sdiff.mp hx
      have hTouch : ¬ ∀ p ∈ P, ¬ G.Adj x p := fun h => hxT (mem_tenAnchorUntouched.mpr ⟨hxR, h⟩)
      push Not at hTouch
      obtain ⟨p, hp, hxp⟩ := hTouch
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
    simpa using sum_le_sum hPoint
  have hCross := hCount.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
  change (R \ T).card ≤ crossContacts (G := G) I R a at hCross
  change R.card ≤ T.card + crossContacts (G := G) I R a
  omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
theorem local_anchor_near_saturated_untouched_pair {I : Finset (Fin 67)} {a x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hSize : (privateGroup (G := G) I a).card + I.card = 13)
    (hx : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hy : y ∈ tenAnchorUntouched G I (privateGroup (G := G) I a)) (hne : x ≠ y) :
    Bare G x y ∨ ∃ i ∈ I.erase a, G.Adj x i ∧ G.Adj y i := by
  classical
  by_cases hBare : Bare G x y
  · exact Or.inl hBare
  right
  by_contra hCommon
  obtain ⟨hxR, hxP⟩ := mem_tenAnchorUntouched.mp hx
  obtain ⟨hyR, hyP⟩ := mem_tenAnchorUntouched.mp hy
  have hOut (v : Fin 67) (hv : v ∈ residue (G := G) I) :
      v ∉ I ∪ privateGroup (G := G) I a := by
    intro h
    exact (mem_union.mp h).elim (mem_residue.mp hv).1
      (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hv)
  exact near_saturated_pair_absurd hNo14 ha (by omega : (privateGroup (G := G) I a).card = 13 - I.card)
    (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a) privateGroup_pair_compatible
    (hOut x hxR) (hOut y hyR) hne hxP hyP
    (fun j hj => residue_misses_anchors hxR j (mem_of_mem_erase hj))
    (fun j hj => residue_misses_anchors hyR j (mem_of_mem_erase hj)) hBare
    (fun _ j hj h => hCommon ⟨j, hj, h⟩)

open Classical in
theorem ten_anchor_size_three_link_subset_untouched {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    R.filter (G.Adj a) ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  dsimp only
  intro x hx
  obtain ⟨hxR, hax⟩ := mem_filter.mp hx
  refine mem_tenAnchorUntouched.mpr ⟨hxR, fun p hp hxp => ?_⟩
  exact (privateGroup_bare hp).2 ⟨x, hax.symm, hxp⟩

theorem ten_anchor_exact_ordinary_contacts_le_two {I : Finset (Fin 67)}
    (hLocal : OrdinaryLocal G I)
    (hExact : let R := residue (G := G) I
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card) :
    ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2 := by
  classical
  let R := residue (G := G) I
  let degree := fun x => (ordinaryNeighbors (G := G) I x).card
  let count := fun x => degree x + if degree x = 1 then 1 else 0
  have hUnique : (R.filter fun x => degree x = 1).card = ∑ x ∈ R, if degree x = 1 then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  have hSum : (∑ x ∈ R, count x) = ∑ _x ∈ R, (2 : Nat) := by
    change (∑ x ∈ R, degree x) + (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card at hExact
    rw [ordinaryUnique_card_sum] at hExact
    change (∑ x ∈ R, degree x) + (R.filter fun x => degree x = 1).card = 2 * R.card at hExact
    rw [hUnique] at hExact
    simpa [count, sum_add_distrib, Nat.mul_comm] using hExact
  have hLow (x : Fin 67) (hx : x ∈ R) : 2 ≤ count x := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hPos : 0 < degree x := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    dsimp [count]
    split <;> omega
  intro x hx
  have hc := (sum_eq_sum_iff_of_le hLow).mp hSum.symm x hx
  change degree x ≤ 2
  exact (Nat.le_add_right _ _).trans_eq hc.symm

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
theorem card_le_three_of_independent_one {n : Nat} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hT : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 1) : T.card ≤ 3 := by
  classical
  have hClique : G.IsClique (T : Set (Fin n)) := by
    intro x hx y hy hne
    by_contra hMissing
    let S : Finset (Fin n) := {x, y}
    have hInd : G.IsIndepSet S := by
      intro u hu v hv hUV hadj
      simp only [mem_coe, S, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hUV rfl
      · exact hMissing hadj
      · exact hMissing hadj.symm
      · exact hUV rfl
    have hCard : S.card = 2 := by simp [S, hne]
    have hCap := hT S (insert_subset hx (singleton_subset_iff.mpr hy)) hInd
    omega
  by_contra! hBig
  obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  exact hG S ⟨hClique.subset hS, hFour⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_private_size_le_three {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I) :
    (privateGroup (G := G) I a).card ≤ 3 := by
  have h := bare_private_card_le hNo14 hI ha (privateGroup_disjoint_anchors I a)
    (fun p hp => ⟨privateGroup_bare hp, fun j hj => privateGroup_pair_compatible j hj p hp⟩)
  rw [hSize] at h
  exact h

open Classical in
theorem eleven_anchor_residue_size_le_eight {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) : (residue (G := G) I).card ≤ 8 := by
  apply bare_residual_card_le_eight_of_independent_eleven hG hNo14 hI hSize
  · exact disjoint_left.mpr (fun _ hi hr => (mem_residue.mp hr).1 hi)
  · intro a ha x hx hbare
    apply residue_misses_anchors hx a ha
    exact ⟨hbare.1.symm, fun ⟨w, hwx, hwa⟩ => hbare.2 ⟨w, hwa, hwx⟩⟩

theorem eleven_anchor_residue_independent_bound {G : SimpleGraph (Fin 67)}
    {I J : Finset (Fin 67)} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : J.card ≤ 2 := by
  have hSafe := safe_union_of_independent hI hInd (G := G) (fun a ha x hx h =>
    residue_misses_anchors (hJ hx) a ha ⟨h.1.symm, fun ⟨z, hzx, hza⟩ => h.2 ⟨z, hza, hzx⟩⟩)
  have hDis : Disjoint I J := disjoint_left.mpr fun _ hx hy => (mem_residue.mp (hJ hy)).1 hx
  have h := hNo14 _ hSafe
  rw [card_union_of_disjoint hDis, hSize] at h
  omega

open Classical in
theorem eleven_anchor_effective_profile_identity {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hSize : I.card = 11) :
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) +
      (∑ a ∈ I, (privateGroup (G := G) I a).card) =
        2 * (56 - (residue (G := G) I).card) := by
  let R := residue (G := G) I
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 56 := by simp [card_sdiff, hSize]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCovered
  change R.card + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 56 at hCovered
  have hPacking := effective_sum_add_bare_private_count (G := G) I
  rw [← privateGroup_card_sum, show ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card =
    56 - R.card by omega] at hPacking
  exact hPacking

open Classical in
theorem eleven_anchor_physical_degree_and_ordinary_budget {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hLocal : OrdinaryLocal G I) :
    let R := residue (G := G) I
    let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
    R.card ≤ ord ∧
      2 * R.card ≤ ord + ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card ∧
      2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + ord +
        (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hOrd := ordinary_residue_contacts hLocal
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  dsimp only at hOrd hBudget ⊢
  rw [residue_internal_degree_sum] at hBudget
  exact ⟨hOrd.1, hOrd.2, hBudget⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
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

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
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

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
set_option maxHeartbeats 0 in
theorem eleven_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card ≤ 3 := by
  classical
  let A := I.erase a
  have hA : G.IsIndepSet A := hI.mono (Finset.coe_subset.mpr (erase_subset _ _))
  have hBase : Safe G (A ∪ P) := safe_union_of_independent hA
    ((privateGroup_independent I a).mono (Finset.coe_subset.mpr hP))
    (fun j hj p hp => privateGroup_pair_compatible j hj p (hP hp))
  have hAnchor (j x : Fin 67) (hj : j ∈ A ∪ P) (hx : x ∈ S) (h : G.Adj j x) : j ∈ A :=
    (mem_union.mp hj).resolve_right (fun hp => (mem_tenAnchorUntouched.mp (hS hx)).2 j hp h.symm)
  have hCombined : Safe G ((A ∪ P) ∪ S) := by
    refine safe_union_of_no_cross_triangle hBase hSafe ?_ ?_ ?_
    · intro j hj x hx hb
      exact residue_misses_anchors (mem_tenAnchorUntouched.mp (hS hx)).1 j
        (mem_of_mem_erase (hAnchor j x hj hx hb.1)) ⟨hb.1.symm, fun ⟨v, hvx, hvj⟩ => hb.2 ⟨v, hvj, hvx⟩⟩
    · rintro i hi j hj x hx ⟨hij, hix, hjx⟩
      exact hA (hAnchor i x hi hx hix) (hAnchor j x hj hx hjx) hij.ne hij
    · rintro x hx y hy j hj ⟨hxy, hxj, hyj⟩
      exact hPair x hx y hy j (hAnchor j x hj hx hxj.symm) ⟨hxy, hxj, hyj⟩
  have hAP : Disjoint A P := (privateGroup_disjoint_anchors I a).mono (erase_subset _ _) hP
  have hDisjoint : Disjoint (A ∪ P) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    have hxR := (mem_tenAnchorUntouched.mp (hS hxS)).1
    rcases mem_union.mp hx with hxA | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxA)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR (hP hxP)
  have hCap := hNo14 _ hCombined
  rw [card_union_of_disjoint hDisjoint, card_union_of_disjoint hAP, show A.card = 10 by
    simp [A, card_erase_of_mem ha, hSize]] at hCap
  omega

set_option maxHeartbeats 0 in
theorem eleven_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card ≤ 3 :=
  eleven_anchor_untouched_safe_budget hNo14 hI hSize ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

set_option maxHeartbeats 0 in
open Classical in
theorem eleven_anchor_size_three_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) ∧
      R.card ≤ crossContacts (G := G) I R a ∧
      2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let neighbors := fun x => P.filter (G.Adj x)
  let fiber := fun p : Fin 67 => R.filter (fun x => neighbors x = {p})
  have hP : P.card = 3 := hThree
  have hPos (x : Fin 67) (hx : x ∈ R) : 1 ≤ (neighbors x).card := by
    by_contra! hNone
    have hEmpty : neighbors x = ∅ := card_eq_zero.mp (by omega)
    have hxT : x ∈ tenAnchorUntouched G I P := mem_tenAnchorUntouched.mpr ⟨hx, fun p hp hxp => by
      have h := mem_filter.mpr ⟨hp, hxp⟩
      change p ∈ neighbors x at h
      simp [hEmpty] at h⟩
    have hInd : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha (P := P) Subset.rfl
      (singleton_subset_iff.mpr hxT) hInd
    rw [hP, card_singleton] at h
    omega
  have hFiber (p : Fin 67) (hp : p ∈ P) : G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2 := by
    have hCl : G.IsClique (fiber p : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMissing
      have hT (u : Fin 67) (hu : u ∈ fiber p) : u ∈ tenAnchorUntouched G I (P.erase p) := by
        obtain ⟨huR, huEq⟩ := mem_filter.mp hu
        refine mem_tenAnchorUntouched.mpr ⟨huR, fun v hv huv => ?_⟩
        have hmem : v ∈ neighbors u := mem_filter.mpr ⟨mem_of_mem_erase hv, huv⟩
        exact (mem_erase.mp hv).1 (by simpa only [huEq, mem_singleton] using hmem)
      have hInd : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro u hu v hv hNe huv
        simp only [mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hNe rfl
        · exact hMissing huv
        · exact hMissing huv.symm
        · exact hNe rfl
      have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha (erase_subset _ _)
        (insert_subset (hT x hx) (singleton_subset_iff.mpr (hT y hy))) hInd
      rw [card_erase_of_mem hp, hP, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at h
      omega
    refine ⟨hCl, ?_⟩
    by_contra! hBig
    obtain ⟨K, hK, hc⟩ := exists_subset_card_eq (show 3 ≤ (fiber p).card by omega)
    have hTri : G.IsNClique 3 K := ⟨hCl.subset hK, hc⟩
    apply hG _ (hTri.insert (a := p) ?_)
    intro x hx
    have hm : p ∈ neighbors x := by rw [(mem_filter.mp (hK hx)).2]; simp
    exact (mem_filter.mp hm).2.symm
  let S := R.filter fun x => (neighbors x).card = 1
  have hCover : P.biUnion fiber = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hxp⟩ := mem_biUnion.mp hx
      obtain ⟨hxR, hxEq⟩ := mem_filter.mp hxp
      exact mem_filter.mpr ⟨hxR, by simp [hxEq]⟩
    · intro hx
      obtain ⟨hxR, hxOne⟩ := mem_filter.mp hx
      obtain ⟨p, hEq⟩ := card_eq_one.mp hxOne
      have hp : p ∈ neighbors x := by rw [hEq]; simp
      exact mem_biUnion.mpr ⟨p, (mem_filter.mp hp).1, mem_filter.mpr ⟨hxR, hEq⟩⟩
  have hDis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p _ q _ hn
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact hn (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hScard : S.card = ∑ p ∈ P, (fiber p).card :=
    (congrArg card hCover).symm.trans (card_biUnion hDis)
  have hSum₁ : R.card ≤ crossContacts (G := G) I R a := by simpa [crossContacts, R, neighbors, P] using sum_le_sum hPos
  have hSum₂ : 2 * R.card ≤ crossContacts (G := G) I R a + S.card := by
    have hSsum : S.card = ∑ x ∈ R, if (neighbors x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp [S]
    rw [hSsum]
    change 2 * R.card ≤ (∑ x ∈ R, (neighbors x).card) + _
    rw [← sum_add_distrib]
    have h2 : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← h2]
    exact sum_le_sum fun x hx => by have := hPos x hx; split <;> omega
  exact ⟨hFiber, hSum₁, hScard ▸ hSum₂⟩

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_three_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    max R.card (2 * R.card - 6) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  obtain ⟨hFiber, hSum₁, hSum₂⟩ := eleven_anchor_size_three_cross_ledger hG hNo14 hI hSize ha hThree
  change R.card ≤ crossContacts (G := G) I R a at hSum₁
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSum₂
  have h := sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hBound : (∑ p ∈ P, (fiber p).card) ≤ 6 := by simpa [P, hThree] using h
  change max R.card (2 * R.card - 6) ≤ crossContacts (G := G) I R a
  exact max_le hSum₁ (by omega)

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_two_untouched_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    G.IsClique (tenAnchorUntouched G I (privateGroup (G := G) I a) : Set (Fin 67)) := by
  classical
  intro x hx y hy hne
  by_contra hMissing
  let S : Finset (Fin 67) := {x, y}
  have hS : S ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hInd : G.IsIndepSet S := by
    intro v hv w hw hn hwv
    simp only [mem_coe, S, mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hn rfl
    · exact hMissing hwv
    · exact hMissing hwv.symm
    · exact hn rfl
  have hc := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  have hCard : S.card = 2 := by simp [S, hne]
  rw [hTwo, hCard] at hc
  omega

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_two_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    (residue (G := G) I).card - 3 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨J, hJ, hCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    exact hG J ⟨(eleven_anchor_size_two_untouched_clique hNo14 hI hSize ha hTwo).subset hJ, hCard⟩
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

set_option maxHeartbeats 0 in
open Classical in
theorem eleven_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card ≤ 3 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card ≤ 2 := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hxB : x ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCards := card_sdiff_add_card_eq_card (insert_subset hxT (filter_subset (Bare G x) T))
  rw [card_insert_of_notMem hxB] at hCards
  refine ⟨by simpa [W, Nat.add_assoc] using hCards.symm, eleven_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl
    (filter_subset _ _) (bareNeighbors_independent G T x), ?_⟩
  intro J hJ hIndep
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 (mem_insert_self _ _)
  have hJT : J ⊆ T := hJ.trans sdiff_subset
  have hSafe : Safe G (insert x J) := safe_insert (safe_of_independent hIndep)
    (fun y hy h => (mem_sdiff.mp (hJ hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hJT hy, h⟩)))
    (fun y hy z hz h => hIndep hy hz h.2.2.ne h.2.2)
  have hCap := eleven_anchor_untouched_safe_budget hNo14 hI hSize ha (P := P) Subset.rfl
    (insert_subset hxT hJT) hSafe (by
      intro y hy z hz i hi
      rintro ⟨hyz, hyi, hzi⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact ordinary_unique_misses_retained hx i hi hyi
      rcases mem_insert.mp hz with rfl | hz
      · exact ordinary_unique_misses_retained hx i hi hzi
      exact hIndep hy hz hyz.ne hyz)
  rw [card_insert_of_notMem hxJ] at hCap
  change P.card + (J.card + 1) ≤ 3 at hCap
  change P.card + J.card ≤ 2
  omega

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_two_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (residue (G := G) I).card - 2 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 3 at hB
  have hPC : P.card = 2 := hTwo
  have hEmpty : W.card = 0 := by
    by_contra! hPos
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    have hc := hW {y} (singleton_subset_iff.mpr hy) hInd
    rw [card_singleton] at hc
    change P.card + 1 ≤ 2 at hc
    omega
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_one_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (residue (G := G) I).card - 6 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 3 at hB
  have hPC : P.card = 1 := hOne
  have hClique : G.IsClique (W : Set (Fin 67)) := by
    intro u hu v hv hne
    by_contra hmissing
    have hInd : G.IsIndepSet ({u,v} : Finset (Fin 67)) := by
      intro a ha b hb hne' hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hne' rfl
      · exact hmissing hab
      · exact hmissing hab.symm
      · exact hne' rfl
    have hSub : ({u,v} : Finset (Fin 67)) ⊆ W := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have h := hW {u,v} hSub hInd
    have hCard : ({u,v} : Finset (Fin 67)).card = 2 := by simp [hne]
    rw [hCard] at h
    change P.card + 2 ≤ 2 at h
    omega
  have hWCard : W.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨J,hJ,hCard⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact hG J ⟨hClique.subset hJ,hCard⟩
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_safe_replacement_budget
    {G : SimpleGraph (Fin 67)} {I J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJsub : J ⊆ residue (G := G) I) (hTsub : T ⊆ privateGroup (G := G) I a)
    (hJ : Safe G J)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    J.card + T.card ≤ 3 := by
  let A := I.erase a
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  have hA : G.IsIndepSet A := by
    intro x hx y hy hne hxy
    exact hI (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne hxy
  have hT : G.IsIndepSet T := (privateGroup_independent I a).mono hTsub
  have hBase : Safe G (A ∪ T) := by
    apply safe_union_of_independent hA hT
    intro b hb t ht
    exact privateGroup_pair_compatible b hb t (hTsub ht)
  have hSafe : Safe G ((A ∪ T) ∪ J) := by
    apply safe_union_of_no_cross_triangle hBase hJ
    · intro b hb x hx hbare
      rcases mem_union.mp hb with hb | hb
      · exact residue_misses_anchors (hJsub hx) b (mem_of_mem_erase hb)
          ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
      · exact hMiss x hx b hb hbare.1.symm
    · intro b hb c hc x hx htri
      rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp hc with hc | hc
      · exact hA hb hc htri.1.ne htri.1
      · exact hMiss x hx c hc htri.2.2.symm
      · exact hMiss x hx b hb htri.2.1.symm
      · exact hMiss x hx b hb htri.2.1.symm
    · intro x hx y hy b hb htri
      rcases mem_union.mp hb with hb | hb
      · exact hBlocked b hb x hx y hy htri.1 ⟨htri.2.1.symm, htri.2.2.symm⟩
      · exact hMiss x hx b hb htri.2.1
  have hAT : Disjoint A T := (privateGroup_disjoint_anchors I a).mono
    (erase_subset _ _) hTsub
  have hAJ : Disjoint (A ∪ T) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hxJ
    have hxR := hJsub hxJ
    rcases mem_union.mp hx with hxA | hxT
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxA)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR (hTsub hxT)
  have hBound := hNo14 _ hSafe
  rw [card_union_of_disjoint hAJ, card_union_of_disjoint hAT,
    card_erase_of_mem ha, hSize] at hBound
  omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_safe_of_witnessed_edges
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)}
    (hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3)
    (hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y →
      ∃ w, G.Adj w x ∧ G.Adj w y) : Safe G J := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a,b,c} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
    refine hTri ?_ hclique
    intro d hd
    simp only [mem_coe, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hbare
    exact hbare.2 (hWitness x hx y hy hbare.1)

open Classical in
theorem eleven_anchor_witness_replacement_budget
    {G : SimpleGraph (Fin 67)} {I J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJsub : J ⊆ residue (G := G) I) (hTsub : T ⊆ privateGroup (G := G) I a)
    (hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3)
    (hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y →
      ∃ w, G.Adj w x ∧ G.Adj w y)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    J.card + T.card ≤ 3 :=
  eleven_anchor_safe_replacement_budget hNo14 hI hSize ha hJsub hTsub
    (eleven_anchor_safe_of_witnessed_edges hTri hWitness) hMiss hBlocked

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
theorem unique_anchor_contact {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) : G.Adj x a := by
  have h : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  exact (mem_ordinaryNeighbors.mp h).2

theorem two_uniques_adjacent {I : Finset (Fin 67)} {a x y : Fin 67}
    (hLocal : OrdinaryLocal G I) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) : G.Adj x y := by
  have hPrivate (z : Fin 67) (hz : z ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
      OrdinaryPrivateAt G I a z :=
    ⟨(mem_residue.mp (mem_filter.mp hz).1).1, unique_anchor_contact hz,
      fun j hj hn => ordinary_unique_misses_retained hz j (mem_erase.mpr ⟨hn, hj⟩)⟩
  exact hLocal.2 a ha x y (hPrivate x hx) (hPrivate y hy) hne

open Classical in
theorem common_set_independent {T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hxy : G.Adj x y) :
    G.IsIndepSet (T.filter (fun z => G.Adj x z ∧ G.Adj y z) : Finset (Fin 67)) := by
  classical
  intro u hu v hv _ huv
  obtain ⟨hxu, hyu⟩ := (mem_filter.mp hu).2
  obtain ⟨hxv, hyv⟩ := (mem_filter.mp hv).2
  have hTri : G.IsNClique 3 ({x, y, u} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, u, hxy, hxu, hyu, rfl⟩
  apply hG _ (hTri.insert (a := v) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxv.symm
  · exact hyv.symm
  · exact huv.symm

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
set_option maxHeartbeats 0 in
open Classical in
private theorem bare_class_le_one {T : Finset (Fin 67)} {u v : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hvT : v ∈ T) (huv : G.Adj u v)
    (hNonbare : ¬ Bare G u v) :
    let A := T.filter (Bare G u)
    A.card ≤ 1 := by
  classical
  let A := T.filter (Bare G u)
  have hvA : v ∉ A := fun hv => hNonbare (mem_filter.mp hv).2
  have hMiss (w : Fin 67) (hw : w ∈ A) : ¬ G.Adj v w := fun h =>
    (mem_filter.mp hw).2.2 ⟨v, huv.symm, h⟩
  have hA : G.IsIndepSet A := by
    intro y hy z hz _ hyz
    exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩
  have hSafe := indep_insert_of_misses hA hMiss
  have hCap := hInd (insert v A) (insert_subset hvT (filter_subset _ _)) hSafe
  rw [card_insert_of_notMem hvA] at hCap
  change A.card ≤ 1
  omega

set_option maxHeartbeats 0 in
open Classical in
private theorem no_bare_class_when_two_common {T : Finset (Fin 67)} {x y : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hxy : G.Adj x y)
    (hC : let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
      C.card = 2 ∧ G.IsIndepSet C) :
    let A := T.filter (Bare G x)
    A.card = 0 := by
  classical
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  let A := T.filter (Bare G x)
  obtain ⟨hc, hIndependent⟩ := hC
  by_contra! hNonempty
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
  have hvC : v ∉ C := fun h => (mem_filter.mp hv).2.2 ⟨y, hxy.symm, (mem_filter.mp h).2.2⟩
  have hMiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj v z := fun hvz =>
    (mem_filter.mp hv).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hvz.symm⟩
  have hBound := hInd (insert v C) (insert_subset (mem_filter.mp hv).1 (filter_subset _ _))
    (indep_insert_of_misses hIndependent hMiss)
  rw [card_insert_of_notMem hvC, hc] at hBound
  omega

set_option maxHeartbeats 0 in
private theorem safe_three_of_unique_pair {x y z : Fin 67}
    (hxy : ¬ Bare G x y) (hxz : ¬ Bare G x z) (hyz : ¬ Bare G y z)
    (hCommon : ¬ (G.Adj x z ∧ G.Adj y z)) : Safe G {x, y, z} := by
  classical
  have hOne : G.IsIndepSet ({z} : Finset (Fin 67)) := by
    intro u hu v hv hne
    simp only [mem_coe, mem_singleton] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  have hPair : Safe G ({y, z} : Finset (Fin 67)) := safe_insert (safe_of_independent hOne)
    (by intro w hw; simp only [mem_singleton] at hw; exact hw.symm ▸ hyz)
    (by rintro u hu v hv ⟨_, _, huv⟩; simp only [mem_singleton] at hu hv; exact huv.ne (hu.trans hv.symm))
  apply safe_insert hPair
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · rintro u hu v hv ⟨hxu, hxv, huv⟩
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.irrefl huv
    · exact hCommon ⟨hxv, huv⟩
    · exact hCommon ⟨hxu, huv.symm⟩
    · exact G.irrefl huv

set_option maxHeartbeats 0 in
theorem eleven_anchor_size_one_two_uniques_cross_cost {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let R := residue (G := G) I
    R.card - 5 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hyT : y ∈ T := ten_anchor_unique_is_untouched hy
  have hxy := two_uniques_adjacent hLocal ha hx hy hne
  have hNonbare : ¬ Bare G x y := fun h => h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hReverse : ¬ Bare G y x := fun h => h.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩
  have hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2 := by
    intro S hS hSInd
    have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha (P := P) Subset.rfl hS hSInd
    change P.card = 1 at hOne
    omega
  change ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2 at hInd
  have hA : A.card ≤ 1 := bare_class_le_one hInd hyT hxy hNonbare
  have hB : B.card ≤ 1 := bare_class_le_one hInd hxT hxy.symm hReverse
  have hCInd : G.IsIndepSet C := common_set_independent hG hxy
  have hC : C.card ≤ 2 := hInd C (filter_subset _ _) hCInd
  have hExtra : (A ∪ B ∪ C).card ≤ 3 := by
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    by_cases hFull : C.card = 2
    · have hAZ : A.card = 0 := no_bare_class_when_two_common hInd hxy ⟨hFull, hCInd⟩
      have hBZ : B.card = 0 := no_bare_class_when_two_common hInd hxy.symm (by
        have hSwap : T.filter (fun z => G.Adj y z ∧ G.Adj x z) = C := by ext z; simp [C, and_comm]
        rw [hSwap]
        exact ⟨hFull, hCInd⟩)
      omega
    · omega
  have hCover : T ⊆ ({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C) := by
    intro z hz
    by_contra hMiss
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hMiss
    obtain ⟨⟨hzx, hzy⟩, ⟨hNA, hNB⟩, hNC⟩ := hMiss
    have hxz : ¬ Bare G x z := fun h => hNA (mem_filter.mpr ⟨hz, h⟩)
    have hyz : ¬ Bare G y z := fun h => hNB (mem_filter.mpr ⟨hz, h⟩)
    have hCommon : ¬ (G.Adj x z ∧ G.Adj y z) := fun h => hNC (mem_filter.mpr ⟨hz, h⟩)
    let W : Finset (Fin 67) := {x, y, z}
    have hWT : W ⊆ T := insert_subset hxT (insert_subset hyT (singleton_subset_iff.mpr hz))
    have hW := eleven_anchor_untouched_safe_budget hNo14 hI hSize ha (P := P) Subset.rfl hWT
      (safe_three_of_unique_pair hNonbare hxz hyz hCommon) (by
        intro u hu v hv i hi
        rintro ⟨huv, hui, hvi⟩
        simp only [W, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hui
        · exact ordinary_unique_misses_retained hy i hi hui
        rcases hv with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hvi
        · exact ordinary_unique_misses_retained hy i hi hvi
        · exact G.irrefl huv)
    have hCard : W.card = 3 := by simp [W, hne, Ne.symm hzx, Ne.symm hzy]
    have hPC : P.card = 1 := hOne
    rw [hCard, hPC] at hW
    omega
  have hUpper := (card_le_card hCover).trans (card_union_le _ _)
  have hPair : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
  rw [hPair] at hUpper
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card - 5 ≤ crossContacts (G := G) I R a
  omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
private theorem triangleFree_independentThree_card_le_eight {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 67 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (G.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact ramseyThreeFourOnNine (G.comap f) hTriangle9 hNoFour

private theorem triangleFree_independentTwo_card_le_five {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2) : W.card ≤ 5 := by
  classical
  by_contra! hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  let N := W.filter (G.Adj v)
  let M := W.erase v \ N
  have hNSub : N ⊆ W.erase v := by
    intro x hx
    obtain ⟨hxW, hvx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hvx.ne.symm, hxW⟩
  have hNInd : G.IsIndepSet N := by
    intro x hx y hy hne hxy
    have hvx := (mem_filter.mp hx).2
    have hvy := (mem_filter.mp hy).2
    have ht : G.IsNClique 3 ({v, x, y} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨v, x, y, hvx, hvy, hxy, rfl⟩
    apply hTriangle ?_ ht
    intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hy).1
  have hN : N.card ≤ 2 := hSmall N (filter_subset _ _) hNInd
  have hMClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxyNe
    by_contra hxy
    have hxW := mem_of_mem_erase (mem_sdiff.mp hx).1
    have hyW := mem_of_mem_erase (mem_sdiff.mp hy).1
    have hvx : ¬ G.Adj v x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW, h⟩)
    have hvy : ¬ G.Adj v y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyW, h⟩)
    have hvxNe : v ≠ x := (mem_erase.mp (mem_sdiff.mp hx).1).1.symm
    have hvyNe : v ≠ y := (mem_erase.mp (mem_sdiff.mp hy).1).1.symm
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro a ha b hb _ hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact hxy hab
      · exact hxy hab.symm
      · exact G.irrefl hab
    have hTriple : G.IsIndepSet ({v, x, y} : Finset (Fin 67)) := by
      apply indep_insert_of_misses hPair
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvx
      · exact hvy
    have hSub : ({v, x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv
      · exact hxW
      · exact hyW
    have hb := hSmall _ hSub hTriple
    have hCard : ({v, x, y} : Finset (Fin 67)).card = 3 := by simp [hvxNe, hvyNe, hxyNe]
    omega
  have hM : M.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTM, hTCard⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hCliqueT : G.IsNClique 3 T := ⟨hMClique.subset (coe_subset.mpr hTM), hTCard⟩
    apply hTriangle ?_ hCliqueT
    exact (coe_subset.mpr hTM).trans (coe_subset.mpr ((sdiff_subset : M ⊆ W.erase v).trans (erase_subset _ _)))
  have hPart := card_sdiff_add_card_inter (W.erase v) N
  rw [inter_eq_right.mpr hNSub, card_erase_of_mem hv] at hPart
  change M.card + N.card = W.card - 1 at hPart
  omega

theorem eleven_anchor_link_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let A := tenAnchorLink (G := G) I a
    (p = 0 → A.card ≤ 8) ∧ (p = 1 → A.card ≤ 5) ∧
      (p = 2 → A.card ≤ 2) ∧ (p = 3 → A.card = 0) := by
  classical
  let P := privateGroup (G := G) I a
  let A := tenAnchorLink (G := G) I a
  have hTriangle : G.CliqueFreeOn (A : Set (Fin 67)) 3 := ten_anchor_link_triangle_free hG
  have hSmall (J : Finset (Fin 67)) (hJA : J ⊆ A) (hInd : G.IsIndepSet J) :
      J.card + P.card ≤ 3 := by
    exact eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hInd hJA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    change P.card = 0 at hp
    apply triangleFree_independentThree_card_le_eight hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
  · intro hp
    change P.card = 1 at hp
    apply triangleFree_independentTwo_card_le_five hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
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

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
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

theorem eleven_anchor_unique_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    p + q ≤ 3 ∧ q ≤ 2 ∧ (p = 2 → q ≤ 1) ∧ (p = 3 → q = 0) := by
  classical
  have h := eleven_anchor_link_unique_budget (J := ∅) hG hNo14 hI hSize ha
    (empty_subset _) (by simp)
  simp only [card_empty, zero_add] at h
  have hq := eleven_anchor_unique_le_two hG hLocal ha
  exact ⟨h, hq, by omega, by omega⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenAnchorCrossBase (z p : Nat) : Nat :=
  if p = 2 then z - 3 else if p = 3 then max z (2 * z - 6) else 0

def elevenAnchorUniqueCredit (z p : Nat) : Nat :=
  if p = 0 then 2 else if p = 1 then min 2 (7 - z)
  else if p = 2 then if z ≤ 2 then 1 else 0 else 0

open Classical in
theorem eleven_anchor_actual_joint_credit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I R a).card
    elevenAnchorCrossBase R.card p + q ≤ crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let U := ordinaryUnique (G := G) I R a
  let p := P.card
  let q := U.card
  let cross := crossContacts (G := G) I R a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hq : q ≤ 2 := eleven_anchor_unique_le_two hG hLocal ha
  have hsum := (eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha).1
  change p + q ≤ 3 at hsum
  change elevenAnchorCrossBase R.card p + q ≤ cross + elevenAnchorUniqueCredit R.card p
  interval_cases hp' : p
  · simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
    omega
  · by_cases hq2 : q = 2
    · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < U.card by omega)
      have hc := eleven_anchor_size_one_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha
        (show P.card = 1 from hp') hx hy hxy
      change R.card - 5 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
      omega
    · by_cases hq0 : q = 0
      · simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp', hq0]
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
        have hc := eleven_anchor_size_one_unique_cross_cost hG hNo14 hI hSize ha
          (show P.card = 1 from hp') hx
        change R.card - 6 ≤ cross at hc
        simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
        omega
  · by_cases hq0 : q = 0
    · have hc := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha (show P.card = 2 from hp')
      change R.card - 3 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp', hq0]
      omega
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
      have hc := eleven_anchor_size_two_unique_cross_cost hNo14 hI hSize ha (show P.card = 2 from hp') hx
      change R.card - 2 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
      split <;> omega
  · have hc := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha (show P.card = 3 from hp')
    change max R.card (2 * R.card - 6) ≤ cross at hc
    simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
    omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_residual_edge_floor {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    elevenAnchorResidualEdgeFloor R.card ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card := by
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let z := R.card
  let e := B.edgeFinset.card
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hz : z ≤ 8 := eleven_anchor_residue_size_le_eight hG hNo14 hI hSize
  have hRC : Fintype.card (R : Set (Fin 67)) = z := by simp [z]
  have hFree : Bᶜ.CliqueFree 3 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hMap : G.IsIndepSet (S.map f.toEmbedding) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hInd hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : S.map f.toEmbedding ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.property
    have hc := eleven_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
    rw [card_map, hS.2] at hc
    omega
  have hBClique : B.CliqueFree 4 := hG.comap f.isContained
  have hCompDegree (v : (R : Set (Fin 67))) : Bᶜ.degree v ≤ 3 := by
    let N := Bᶜ.neighborFinset v
    have hClique : B.IsClique (N : Set (R : Set (Fin 67))) := by
      intro x hx y hy hne
      by_contra hxy
      have hvx := (Bᶜ.mem_neighborFinset _ _).mp hx
      have hvy := (Bᶜ.mem_neighborFinset _ _).mp hy
      have htri : Bᶜ.IsNClique 3 ({v,x,y} : Finset (R : Set (Fin 67))) :=
        is3Clique_iff.mpr ⟨v,x,y,hvx,hvy,(B.compl_adj _ _).mpr ⟨hne,hxy⟩,rfl⟩
      exact hFree _ htri
    have hN : N.card ≤ 3 := by
      by_contra! h
      obtain ⟨S,hS,hCard⟩ := exists_subset_card_eq (show 4 ≤ N.card by omega)
      exact hBClique S ⟨hClique.subset hS,hCard⟩
    simpa [N] using hN
  have hMin (v : (R : Set (Fin 67))) : z - 4 ≤ B.degree v := by
    have h := B.degree_compl v
    have hc := hCompDegree v
    change Bᶜ.degree v = Fintype.card (R : Set (Fin 67)) - 1 - B.degree v at h
    rw [hRC] at h
    omega
  have hDegreeSum : z * (z - 4) ≤ 2 * e := by
    have h := sum_le_sum (s := (univ : Finset (R : Set (Fin 67)))) (fun v _ => hMin v)
    simp only [sum_const, card_univ, smul_eq_mul, hRC] at h
    rw [B.sum_degrees_eq_twice_card_edges] at h
    change z * (z - 4) ≤ 2 * e
    omega
  have hComplement : Bᶜ.edgeFinset.card ≤ z * z / 4 := by
    have h := CliqueFree.card_edgeFinset_le (r := 2) hFree
    change Bᶜ.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 -
      (Fintype.card (R : Set (Fin 67)) % 2) ^ 2) * (2 - 1)) / (2 * 2) +
      (Fintype.card (R : Set (Fin 67)) % 2).choose 2 at h
    rw [hRC] at h
    have hmod : z % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases z <;> norm_num at * <;> omega
  have hPairCount : 2 * e + 2 * Bᶜ.edgeFinset.card = z * (z - 1) := by
    have hDegree (v : (R : Set (Fin 67))) : B.degree v + Bᶜ.degree v = z - 1 := by
      have h := B.degree_compl v
      have hle := B.degree_lt_card_verts v
      change Bᶜ.degree v = Fintype.card (R : Set (Fin 67)) - 1 - B.degree v at h
      change B.degree v < Fintype.card (R : Set (Fin 67)) at hle
      rw [hRC] at h hle
      omega
    have h := sum_congr rfl (fun v (_ : v ∈ (univ : Finset (R : Set (Fin 67)))) => hDegree v)
    simp only [sum_add_distrib, B.sum_degrees_eq_twice_card_edges, Bᶜ.sum_degrees_eq_twice_card_edges,
      sum_const, card_univ, smul_eq_mul, hRC] at h
    change 2 * e + 2 * Bᶜ.edgeFinset.card = z * (z - 1)
    exact h
  change elevenAnchorResidualEdgeFloor z ≤ e
  interval_cases z <;> norm_num [elevenAnchorResidualEdgeFloor] at * <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_labeled_residue_restrictions
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    B.CliqueFree 4 ∧ ∀ S : Finset (Fin z), B.IsIndepSet S → S.card ≤ 2 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let E : B ↪g G := SimpleGraph.Embedding.comap j G
  refine ⟨hG.comap E.isContained, ?_⟩
  intro S hS
  have hMap : G.IsIndepSet (S.map j) := by
    intro x hx y hy hne hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hS hu hv (fun h => hne (congrArg j h)) (E.map_rel_iff.mp hxy)
  have hSub : S.map j ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact (f u).property
  have h := eleven_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  simpa using h

open Classical in
theorem eleven_anchor_labeled_residue_edges
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    (G.comap j).edgeFinset.card =
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let C := G.induce (residue (G := G) I : Set (Fin 67))
  let iso : B ≃g C := ⟨f, Iff.rfl⟩
  exact iso.card_edgeFinset_eq

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
def AtlasTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

def deleteLastGraph {n : Nat} (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) where
  Adj i j := G.Adj (Fin.castSucc i) (Fin.castSucc j)
  symm := ⟨fun i j h => G.adj_symm h⟩
  loopless := ⟨fun i => G.irrefl⟩

noncomputable def lastNeighborMask {n : Nat} (G : SimpleGraph (Fin (n + 1))) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => G.Adj (Fin.castSucc i) (Fin.last n)

private def insertLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

def insertLastGraph {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := insertLastAdj G M
  symm := ⟨by
    intro i j h
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases <;> simpa [insertLastAdj] using h
    | cast i =>
        cases j using Fin.lastCases with
        | last => simpa [insertLastAdj] using h
        | cast j =>
            have h' : G.Adj i j := by simpa [insertLastAdj] using h
            simpa [insertLastAdj] using G.adj_symm h'⟩
  loopless := ⟨by
    intro i
    cases i using Fin.lastCases with
    | last => simp [insertLastAdj]
    | cast i => simp [insertLastAdj, G.irrefl]⟩

def AtlasIndependentMask {V : Type*} (G : SimpleGraph V) (M : Finset V) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ¬ G.Adj i j

private def liftLastEquiv {n : Nat} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (e i))
  invFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (e.symm i))
  left_inv := by
    intro i
    cases i using Fin.lastCases <;> simp
  right_inv := by
    intro i
    cases i using Fin.lastCases <;> simp

private def transportLastMask {n : Nat} {G R : SimpleGraph (Fin n)}
    (e : G ≃g R) (M : Finset (Fin n)) :
    Finset (Fin n) := M.map e.toEquiv.toEmbedding

private def liftLastGraphIso {n : Nat} {G R : SimpleGraph (Fin n)}
    (e : G ≃g R) (M : Finset (Fin n)) :
    insertLastGraph G M ≃g insertLastGraph R (transportLastMask e M) where
  toEquiv := liftLastEquiv e.toEquiv
  map_rel_iff' := by
    have hMask (i : Fin n) : i ∈ M ↔ e i ∈ transportLastMask e M := by
      constructor
      · intro hi
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
        have : j = i := e.toEquiv.injective hji
        simpa [this] using hj
    intro i j
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases <;>
          simp [insertLastGraph, insertLastAdj, liftLastEquiv, hMask]
    | cast i =>
        cases j using Fin.lastCases with
        | last => simp [insertLastGraph, insertLastAdj, liftLastEquiv, hMask]
        | cast j =>
            simp [insertLastGraph, insertLastAdj, liftLastEquiv, e.map_rel_iff]

private theorem deleteLast_triangleFree {n : Nat} {G : SimpleGraph (Fin (n + 1))}
    (hG : AtlasTriangleFree G) : AtlasTriangleFree (deleteLastGraph G) := by
  intro a b c hab hbc hca
  exact hG (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) hab hbc hca

private theorem lastNeighborMask_independent {n : Nat} {G : SimpleGraph (Fin (n + 1))}
    (hG : AtlasTriangleFree G) :
    AtlasIndependentMask (deleteLastGraph G) (lastNeighborMask G) := by
  classical
  intro i hi j hj hij
  have hLastI : G.Adj (Fin.castSucc i) (Fin.last n) := by simpa [lastNeighborMask] using hi
  have hLastJ : G.Adj (Fin.castSucc j) (Fin.last n) := by simpa [lastNeighborMask] using hj
  have hBase : (deleteLastGraph G).Adj i j := by simpa [deleteLastGraph] using hij
  exact hG (Fin.castSucc i) (Fin.castSucc j) (Fin.last n) hBase hLastJ
    (G.adj_symm hLastI)

private theorem graph_eq_insertLast {n : Nat} (G : SimpleGraph (Fin (n + 1))) :
    G = insertLastGraph (deleteLastGraph G) (lastNeighborMask G) := by
  classical
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [insertLastGraph, insertLastAdj, deleteLastGraph, lastNeighborMask] <;>
      (constructor <;> intro h <;> exact G.adj_symm h)

theorem triangle_free_atlas_coverage_step {n : Nat}
    (representatives : List (SimpleGraph (Fin n)))
    (nextRepresentatives : List (SimpleGraph (Fin (n + 1))))
    (hBase : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B →
      ∃ R, R ∈ representatives ∧ Nonempty (B ≃g R))
    (hInsert : ∀ R, R ∈ representatives → ∀ M : Finset (Fin n),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ nextRepresentatives ∧
        Nonempty (insertLastGraph R M ≃g Q))
    (G : SimpleGraph (Fin (n + 1))) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ nextRepresentatives ∧ Nonempty (G ≃g Q) := by
  let B := deleteLastGraph G
  let M := lastNeighborMask G
  obtain ⟨R, hR, hIso⟩ := hBase B (deleteLast_triangleFree hG)
  let M' := transportLastMask hIso.some M
  have hM : AtlasIndependentMask B M := lastNeighborMask_independent hG
  have hM' : AtlasIndependentMask R M' := by
    intro i hi j hj hEdge
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    exact hM a ha b hb ((hIso.some.map_rel_iff).mp hEdge)
  obtain ⟨Q, hQ, hCover⟩ := hInsert R hR M' hM'
  have hGraphEq : G = insertLastGraph B M := graph_eq_insertLast G
  have hBaseLift : insertLastGraph B M ≃g insertLastGraph R M' :=
    liftLastGraphIso hIso.some M
  have hStart : G ≃g insertLastGraph B M := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    simpa [hGraphEq]
  exact ⟨Q, hQ, ⟨hStart.trans (hBaseLift.trans hCover.some)⟩⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
def atlasGraphOfRows {n : Nat} (rows : Array Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true)
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance {n : Nat} (rows : Array Nat) : DecidableRel (atlasGraphOfRows (n := n) rows).Adj := by
  intro i j
  change Decidable (i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true))
  infer_instance

def atlasLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

def atlasInsertGraph {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := atlasLastAdj G M
  symm := ⟨by
    intro i j h
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases <;> simpa [atlasLastAdj] using h
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa [atlasLastAdj] using h
      | cast j =>
        have h' : G.Adj i j := by simpa [atlasLastAdj] using h
        simpa [atlasLastAdj] using G.adj_symm h'⟩
  loopless := ⟨by
    intro i
    cases i using Fin.lastCases with
    | last => simp [atlasLastAdj]
    | cast i => simp [atlasLastAdj, G.irrefl]⟩

instance {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    [DecidableRel G.Adj] : DecidableRel (atlasInsertGraph G M).Adj := by
  intro i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance
  | cast i =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance

def atlasInsertGraphIso {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    atlasInsertGraph G M ≃g insertLastGraph G M where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro i j; rfl

def atlasMaskOfNat (n : Nat) (mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val = true

def atlasPermAt (N : Nat) (p : Array Nat) (i : Nat) : Nat :=
  (p[i]?.getD 0) % N

def atlasArrayEquiv {N : Nat} (hN : 0 < N) (p inv : Array Nat)
    (hLeft : ∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val)
    (hRight : ∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) :
    Fin N ≃ Fin N where
  toFun i := ⟨atlasPermAt N p i.val, Nat.mod_lt _ hN⟩
  invFun i := ⟨atlasPermAt N inv i.val, Nat.mod_lt _ hN⟩
  left_inv := by
    intro i
    apply Fin.ext
    exact hLeft i
  right_inv := by
    intro i
    apply Fin.ext
    exact hRight i

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
def atlasSameSupport {n : Nat} (A B : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ A ↔ i ∈ B

def atlasSupportCheck {n : Nat} (A B : Finset (Fin n)) : Bool :=
  (List.finRange n).all (fun i => decide (i ∈ A ↔ i ∈ B))

theorem atlasSupportCheck_true_iff {n : Nat} (A B : Finset (Fin n)) :
    atlasSupportCheck A B = true ↔ atlasSameSupport A B := by
  rw [atlasSupportCheck, List.all_eq_true]
  constructor
  · intro h i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i hi
    exact decide_eq_true (h i)

theorem atlasSameSupport.eq {n : Nat} {A B : Finset (Fin n)}
    (h : atlasSameSupport A B) : A = B := by
  ext i
  exact h i

def atlasAnySupport {n : Nat} (M : Finset (Fin n)) :
    List (Finset (Fin n)) → Bool
  | [] => false
  | N :: rest => atlasSupportCheck M N || atlasAnySupport M rest

theorem atlasAnySupport_sound {n : Nat} (M : Finset (Fin n))
    (candidates : List (Finset (Fin n)))
    (h : atlasAnySupport M candidates = true) :
    ∃ N ∈ candidates, atlasSameSupport M N := by
  induction candidates with
  | nil => simp [atlasAnySupport] at h
  | cons N rest ih =>
      simp only [atlasAnySupport, Bool.or_eq_true] at h
      rcases h with hN | hRest
      · exact ⟨N, by simp, (atlasSupportCheck_true_iff M N).mp hN⟩
      · obtain ⟨P, hP, hSame⟩ := ih hRest
        exact ⟨P, by simp [hP], hSame⟩

def atlasIndependentCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !(decide (i ∈ M)) || !(decide (j ∈ M)) || decide (¬ G.Adj i j)

theorem atlasIndependentCheck_true_iff {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) :
    atlasIndependentCheck G M = true ↔ AtlasIndependentMask G M := by
  unfold atlasIndependentCheck
  constructor
  · intro h i hiM j hjM
    have hInner := (List.all_eq_true.mp h) i (List.mem_finRange i)
    have hPair := (List.all_eq_true.mp hInner) j (List.mem_finRange j)
    simp only [Bool.or_eq_true] at hPair
    rcases hPair with hSupport | hAdj
    · rcases hSupport with hI | hJ
      · simp [hiM] at hI
      · simp [hjM] at hJ
    · exact of_decide_eq_true hAdj
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hiM : i ∈ M
    · by_cases hjM : j ∈ M
      · have hAdj : ¬ G.Adj i j := h i hiM j hjM
        simp [hiM, hjM, hAdj]
      · simp [hjM]
    · simp [hiM]

def atlasFinsetCode {n : Nat} (M : Finset (Fin n)) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).toNat

@[simp] theorem atlasFinsetCode_testBit {n : Nat} (M : Finset (Fin n))
    (i : Fin n) : (atlasFinsetCode M).testBit i.val = decide (i ∈ M) := by
  rw [atlasFinsetCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem atlasFinsetCode_lt {n : Nat} (M : Finset (Fin n)) : atlasFinsetCode M < 2 ^ n := by
  simpa [atlasFinsetCode] using
    (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).isLt

theorem atlasMaskOfNat_finsetCode {n : Nat} (M : Finset (Fin n)) :
    atlasMaskOfNat n (atlasFinsetCode M) = M := by
  ext i
  simp [atlasMaskOfNat, atlasFinsetCode_testBit]

def atlasParentRangeCoverageCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n))) : Bool :=
  (List.range (2 ^ n)).all fun code =>
    if atlasIndependentCheck G (atlasMaskOfNat n code) then
      atlasAnySupport (atlasMaskOfNat n code) candidates else true

theorem atlasParentRangeCoverageCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n)))
    (hCheck : atlasParentRangeCoverageCheck G candidates = true) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ N ∈ candidates, M = N := by
  intro M hM
  let code := atlasFinsetCode M
  have hCode : code ∈ List.range (2 ^ n) := List.mem_range.mpr (atlasFinsetCode_lt M)
  have hAt := (List.all_eq_true.mp hCheck) code hCode
  have hMask : atlasMaskOfNat n code = M := atlasMaskOfNat_finsetCode M
  have hInd : atlasIndependentCheck G (atlasMaskOfNat n code) = true := by
    rw [hMask]
    exact (atlasIndependentCheck_true_iff G M).mpr hM
  rw [hInd] at hAt
  obtain ⟨N, hN, hSame⟩ := atlasAnySupport_sound (atlasMaskOfNat n code) candidates hAt
  have hSameM : atlasSameSupport M N := by
    intro i
    rw [← hMask]
    exact hSame i
  exact ⟨N, hN, atlasSameSupport.eq hSameM⟩

def atlasPermutationCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) &&
      decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val)

theorem atlasPermutationCheck_true {N : Nat} (_hN : 0 < N) (p inv : Array Nat)
    (hCheck : atlasPermutationCheck N p inv = true) :
    (∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val) ∧
    (∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) := by
  unfold atlasPermutationCheck at hCheck
  constructor
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
    exact of_decide_eq_true hAnd
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
      exact hAt
    exact of_decide_eq_true hAnd

def atlasGraphIsoCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (p : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide ((atlasInsertGraph G M).Adj i j ↔
        Q.Adj ⟨atlasPermAt (n + 1) p i.val, Nat.mod_lt _ (by omega)⟩
          ⟨atlasPermAt (n + 1) p j.val, Nat.mod_lt _ (by omega)⟩)

theorem atlasGraphIsoCheck_true {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (p inv : Array Nat) (hPerm : atlasPermutationCheck (n + 1) p inv = true)
    (hIso : atlasGraphIsoCheck G M Q p = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN p inv hPerm
  let e := atlasArrayEquiv (N := n + 1) hN p inv hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph G M).Adj i j ↔ Q.Adj (e i) (e j) := by
    intro i j
    have hI := (List.all_eq_true.mp hIso) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    have hProp := of_decide_eq_true hIJ
    simpa [e, atlasArrayEquiv, atlasPermAt] using hProp
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

def atlasPackedMask (row : Array Nat) : Nat := row[0]?.getD 0

def atlasPackedChild (row : Array Nat) : Nat := row[1]?.getD 0

def atlasPackedPerm (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + 2)]?.getD 0

def atlasPackedInv (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + n + 3)]?.getD 0

def atlasPackedMaskSet (n : Nat) (row : Array Nat) : Finset (Fin n) :=
  atlasMaskOfNat n (atlasPackedMask row)

def atlasPackedRowCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat) : Bool :=
  atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasGraphIsoCheck G M Q (atlasPackedPerm n row)

theorem atlasPackedRowCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat)
    (hCheck : atlasPackedRowCheck G M Q row = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) <;> simp [atlasPackedRowCheck, hp] at hCheck ⊢
  have hIso : atlasGraphIsoCheck G M Q (atlasPackedPerm n row) = true := by
    have h := hCheck
    simp [atlasPackedRowCheck, hPerm] at h
    exact h
  exact atlasGraphIsoCheck_true G M Q (atlasPackedPerm n row)
    (atlasPackedInv n row) hPerm hIso

theorem atlasListForall_of_mem {α : Type*} {P : α → Prop} {l : List α}
    (hAll : List.Forall P l) {a : α} (ha : a ∈ l) : P a := by
  exact (List.forall_iff_forall_mem.mp hAll) a ha

theorem atlasPackedParentInsertionCover {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (target : Array Nat → SimpleGraph (Fin (n + 1)))
    (targetDec : ∀ row, DecidableRel (target row).Adj)
    (hTarget : ∀ row ∈ rows, target row ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck G (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => (letI := targetDec row
        atlasPackedRowCheck G (atlasPackedMaskSet n row) (target row) row = true))
      rows) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty (insertLastGraph G M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ :=
    atlasParentRangeCoverageCheck_sound G (rows.map (atlasPackedMaskSet n)) hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRowCheck := atlasListForall_of_mem hRows hRow
  letI := targetDec row
  have hIso := atlasPackedRowCheck_sound G (atlasPackedMaskSet n row) (target row) row hRowCheck
  rw [← hMRow] at hIso
  refine ⟨target row, hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso G M).symm.trans hIso.some⟩

def atlasRowBit (rows : Array Nat) (i j : Nat) : Bool :=
  (rows[i]?.getD 0).testBit j

def atlasRawGraphAdj (rows : Array Nat) (i j : Nat) : Bool :=
  decide (i ≠ j) && atlasRowBit rows i j

def atlasRawInsertAdj (n : Nat) (parentRows : Array Nat) (mask i j : Nat) : Bool :=
  if i < n then
    if j < n then decide (i ≠ j) && atlasRowBit parentRows i j
    else mask.testBit i
  else if j < n then mask.testBit j else false

def atlasRowsSymmetricCheck (n : Nat) (rows : Array Nat) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide (atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)

theorem atlasRowsSymmetricCheck_true {n : Nat} (rows : Array Nat)
    (h : atlasRowsSymmetricCheck n rows = true) :
    ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val := by
  unfold atlasRowsSymmetricCheck at h
  intro i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hij := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact of_decide_eq_true hij

def atlasPermutationBoundsCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (p[i.val]?.getD 0 < N) && decide (inv[i.val]?.getD 0 < N)

def atlasPackedNatAdjCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))

def atlasPackedNatSymCheck (n : Nat) (parentRows childRows : Array Nat) : Bool :=
  atlasRowsSymmetricCheck n parentRows && atlasRowsSymmetricCheck (n + 1) childRows

def atlasPackedNatPermCheck (n : Nat) (row : Array Nat) : Bool :=
  atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row)

def atlasPackedNatIsoCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  atlasPackedNatSymCheck n parentRows childRows &&
    (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)

theorem atlasGraphOfRows_rawAdj {n : Nat} (rows : Array Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)
    (i j : Fin n) :
    (atlasGraphOfRows rows).Adj i j ↔ atlasRawGraphAdj rows i.val j.val = true := by
  change i ≠ j ∧
    (atlasRowBit rows i.val j.val = true ∨ atlasRowBit rows j.val i.val = true) ↔ _
  simp [atlasRawGraphAdj, hSym i j, Fin.ext_iff]

theorem atlasInsertGraph_rawAdj {n : Nat} (parentRows : Array Nat) (mask : Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit parentRows i.val j.val =
      atlasRowBit parentRows j.val i.val) (i j : Fin (n + 1)) :
    (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows) (atlasMaskOfNat n mask)).Adj i j ↔
      atlasRawInsertAdj n parentRows mask i.val j.val = true := by
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases <;>
        simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
      | cast j =>
          simp [atlasInsertGraph, atlasLastAdj, atlasGraphOfRows, atlasRawInsertAdj,
            atlasRowBit, Fin.ext_iff]
          intro _ hbit
          have hSym' := hSym i j
          change (parentRows[i.val]?.getD 0).testBit j.val =
            (parentRows[j.val]?.getD 0).testBit i.val at hSym'
          rw [← hSym'] at hbit
          exact hbit

theorem atlasPackedNatIsoCheck_sound {n : Nat} (parentRows childRows row : Array Nat)
    (hCheck : atlasPackedNatIsoCheck n parentRows childRows row = true) :
    Nonempty (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
      (atlasMaskOfNat n (atlasPackedMask row)) ≃g
      atlasGraphOfRows (n := n + 1) childRows) := by
  have hTop : (atlasPackedNatSymCheck n parentRows childRows &&
      (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)) = true := by
    change atlasPackedNatIsoCheck n parentRows childRows row = true
    exact hCheck
  have hSymPair : atlasPackedNatSymCheck n parentRows childRows = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows <;> simp [hs] at hTop ⊢
  have hTail : (atlasPackedNatPermCheck n row &&
      atlasPackedNatAdjCheck n parentRows childRows row) = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows with
    | false => simp [hs] at hTop
    | true => simpa [hs] using hTop
  have hPermPair : atlasPackedNatPermCheck n row = true := by
    cases hp : atlasPackedNatPermCheck n row <;> simp [hp] at hTail ⊢
  have hAdj : atlasPackedNatAdjCheck n parentRows childRows row = true := by
    cases hp : atlasPackedNatPermCheck n row with
    | false => simp [hp] at hTail
    | true => simpa [hp] using hTail
  have hSymPair' : (atlasRowsSymmetricCheck n parentRows &&
      atlasRowsSymmetricCheck (n + 1) childRows) = true := by
    simpa [atlasPackedNatSymCheck] using hSymPair
  have hSymParent : atlasRowsSymmetricCheck n parentRows = true := by
    cases hp : atlasRowsSymmetricCheck n parentRows <;> simp [hp] at hSymPair' ⊢
  have hSymChild : atlasRowsSymmetricCheck (n + 1) childRows = true := by
    cases hp : atlasRowsSymmetricCheck (n + 1) childRows with
    | false => simp [hp] at hSymPair'
    | true => simpa [hp] using hSymPair'
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) with
    | false => simp [atlasPackedNatPermCheck, hp] at hPermPair
    | true => simpa [atlasPackedNatPermCheck, hp] using hPermPair
  have hSymP := atlasRowsSymmetricCheck_true parentRows hSymParent
  have hSymQ := atlasRowsSymmetricCheck_true childRows hSymChild
  have hAdjRows := hAdj
  change ((List.finRange (n + 1)).all (fun i =>
      (List.finRange (n + 1)).all (fun j =>
        decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
          atlasRawGraphAdj childRows
            (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
            (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))))) = true at hAdjRows
  have hAdjAll : ∀ i j : Fin (n + 1),
      atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val) := by
    intro i j
    have hI := (List.all_eq_true.mp hAdjRows) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    exact of_decide_eq_true hIJ
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN
    (atlasPackedPerm n row) (atlasPackedInv n row) hPerm
  let e := atlasArrayEquiv (N := n + 1) hN (atlasPackedPerm n row)
    (atlasPackedInv n row) hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
        (atlasMaskOfNat n (atlasPackedMask row))).Adj i j ↔
      (atlasGraphOfRows (n := n + 1) childRows).Adj (e i) (e j) := by
    intro i j
    have hSource := atlasInsertGraph_rawAdj parentRows (atlasPackedMask row) hSymP i j
    have hTarget := atlasGraphOfRows_rawAdj (n := n + 1) childRows hSymQ (e i) (e j)
    have hEq := hAdjAll i j
    have hPermI : (e i).val = atlasPermAt (n + 1) (atlasPackedPerm n row) i.val := rfl
    have hPermJ : (e j).val = atlasPermAt (n + 1) (atlasPackedPerm n row) j.val := rfl
    rw [hPermI, hPermJ] at hTarget
    constructor
    · intro hs
      apply hTarget.mpr
      rw [← hEq]
      exact hSource.mp hs
    · intro ht
      apply hSource.mpr
      rw [hEq]
      exact hTarget.mp ht
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

theorem atlasPackedNatParentInsertionCover {n : Nat} (parentRows : Array Nat)
    (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (targetRows : Array Nat → Array Nat)
    (hTarget : ∀ row ∈ rows,
      atlasGraphOfRows (targetRows row) ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck
      (atlasGraphOfRows (n := n) parentRows)
      (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => atlasPackedNatIsoCheck n parentRows (targetRows row) row = true)
      rows) :
    ∀ M : Finset (Fin n),
      AtlasIndependentMask (atlasGraphOfRows (n := n) parentRows) M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty
        (insertLastGraph (atlasGraphOfRows (n := n) parentRows) M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ := atlasParentRangeCoverageCheck_sound
    (atlasGraphOfRows (n := n) parentRows) (rows.map (atlasPackedMaskSet n))
    hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRaw := atlasListForall_of_mem hRows hRow
  have hIso := atlasPackedNatIsoCheck_sound parentRows (targetRows row) row hRaw
  have hMRow' : M = atlasMaskOfNat n (atlasPackedMask row) := hMRow
  rw [← hMRow'] at hIso
  refine ⟨atlasGraphOfRows (targetRows row), hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso (atlasGraphOfRows (n := n) parentRows) M).symm.trans
    hIso.some⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel0Rows : Array (Array Nat) := #[
#[]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel1Rows : Array (Array Nat) := #[
#[0]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel0InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 0]]
]

set_option maxRecDepth 10000 in
def atlasLevel0Insertions : Array (Array (Array Nat)) := atlasLevel0InsertionsPart0

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
def atlasEightGraph0 (i : Fin 1) : SimpleGraph (Fin 0) :=
  atlasGraphOfRows (atlasLevel0Rows[i.val]?.getD #[])

def atlasEightGraph1 (i : Fin 1) : SimpleGraph (Fin 1) :=
  atlasGraphOfRows (atlasLevel1Rows[i.val]?.getD #[])

instance (i : Fin 1) : DecidableRel (atlasEightGraph0 i).Adj := by
  dsimp [atlasEightGraph0]
  infer_instance

instance (i : Fin 1) : DecidableRel (atlasEightGraph1 i).Adj := by
  dsimp [atlasEightGraph1]
  infer_instance

def atlasEightReps0 : List (SimpleGraph (Fin 0)) :=
  (List.finRange 1).map atlasEightGraph0

def atlasEightReps1 : List (SimpleGraph (Fin 1)) :=
  (List.finRange 1).map atlasEightGraph1

def atlasEightParent0Rows : List (Array Nat) :=
  (atlasLevel0Insertions[0]?.getD #[]).toList

def atlasEightParent0Target (row : Array Nat) : SimpleGraph (Fin 1) :=
  atlasEightGraph1 ⟨atlasPackedChild row % 1, by omega⟩

instance (row : Array Nat) : DecidableRel (atlasEightParent0Target row).Adj := by
  dsimp [atlasEightParent0Target, atlasEightGraph1]
  infer_instance

set_option maxHeartbeats 0 in
theorem atlasEightParent0Insert :
    ∀ M : Finset (Fin 0), AtlasIndependentMask (atlasEightGraph0 0) M →
      ∃ Q, Q ∈ atlasEightReps1 ∧
        Nonempty (insertLastGraph (atlasEightGraph0 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent0Rows,
      atlasEightParent0Target row ∈ atlasEightReps1 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 1, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph0 0)
      (atlasEightParent0Rows.map (atlasPackedMaskSet 0)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph0 0)
        (atlasPackedMaskSet 0 row) (atlasEightParent0Target row) row = true)
      atlasEightParent0Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent0Rows, atlasLevel0Insertions,
      atlasLevel0InsertionsPart0] at hrow
    subst row
    decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph0 0)
    atlasEightParent0Rows atlasEightReps1 atlasEightParent0Target
    (fun row => by
      dsimp [atlasEightParent0Target, atlasEightGraph1]
      infer_instance) hTarget hCoverage hRows

theorem atlasEightBase0 (B : SimpleGraph (Fin 0)) (hB : AtlasTriangleFree B) :
    ∃ R, R ∈ atlasEightReps0 ∧ Nonempty (B ≃g R) := by
  let R := atlasEightGraph0 0
  have hIso : B ≃g R := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    exact Fin.elim0 i
  refine ⟨R, ?_, ⟨hIso⟩⟩
  exact List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩

theorem atlasEightInsertCover0 :
    ∀ R, R ∈ atlasEightReps0 → ∀ M : Finset (Fin 0),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph0 0 = R := by simpa [atlasEightReps0] using hR
  have hEq : R = atlasEightGraph0 0 := hEq'.symm
  subst R
  exact atlasEightParent0Insert M hM

theorem atlasEightCover1 (G : SimpleGraph (Fin 1)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps0 atlasEightReps1
    atlasEightBase0 atlasEightInsertCover0 G hG

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel2Rows : Array (Array Nat) := #[
#[0, 0],
#[2, 1]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel1InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 0, 1],
#[1, 1, 0, 1, 0, 1]]
]

set_option maxRecDepth 10000 in
def atlasLevel1Insertions : Array (Array (Array Nat)) := atlasLevel1InsertionsPart0

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightGraph2 (i : Fin 2) : SimpleGraph (Fin 2) :=
  atlasGraphOfRows (atlasLevel2Rows[i.val]?.getD #[])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightReps2 : List (SimpleGraph (Fin 2)) :=
  (List.finRange 2).map atlasEightGraph2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
instance (i : Fin 2) : DecidableRel (atlasEightGraph2 i).Adj := by
  dsimp [atlasEightGraph2]
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightParent1Rows : List (Array Nat) :=
  (atlasLevel1Insertions[0]?.getD #[]).toList

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightParent1Target (row : Array Nat) : SimpleGraph (Fin 2) :=
  atlasEightGraph2 ⟨atlasPackedChild row % 2, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
instance (row : Array Nat) : DecidableRel (atlasEightParent1Target row).Adj := by
  dsimp [atlasEightParent1Target, atlasEightGraph2]
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightParent1Insert :
    ∀ M : Finset (Fin 1), AtlasIndependentMask (atlasEightGraph1 0) M →
      ∃ Q, Q ∈ atlasEightReps2 ∧
        Nonempty (insertLastGraph (atlasEightGraph1 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent1Rows,
      atlasEightParent1Target row ∈ atlasEightReps2 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 2, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph1 0)
      (atlasEightParent1Rows.map (atlasPackedMaskSet 1)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph1 0)
        (atlasPackedMaskSet 1 row) (atlasEightParent1Target row) row = true)
      atlasEightParent1Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent1Rows, atlasLevel1Insertions,
      atlasLevel1InsertionsPart0] at hrow
    rcases hrow with hrow | hrow <;> subst row <;> decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph1 0)
    atlasEightParent1Rows atlasEightReps2 atlasEightParent1Target
    (fun row => by
      dsimp [atlasEightParent1Target, atlasEightGraph2]
      infer_instance) hTarget hCoverage hRows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightStep1InsertCover :
    ∀ R, R ∈ atlasEightReps1 → ∀ M : Finset (Fin 1),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph1 0 = R := by simpa [atlasEightReps1] using hR
  subst R
  exact atlasEightParent1Insert M hM

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover2 (G : SimpleGraph (Fin 2)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps1 atlasEightReps2
    atlasEightCover1 atlasEightStep1InsertCover G hG

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel3Rows : Array (Array Nat) := #[
#[0, 0, 0],
#[0, 4, 2],
#[4, 4, 3]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel4Rows : Array (Array Nat) := #[
#[0, 0, 0, 0],
#[0, 0, 8, 4],
#[0, 8, 8, 6],
#[2, 1, 8, 4],
#[4, 8, 9, 6],
#[6, 9, 9, 6],
#[8, 8, 8, 7]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel5Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0],
#[0, 0, 0, 16, 8],
#[0, 0, 16, 16, 12],
#[0, 4, 2, 16, 8],
#[0, 8, 16, 18, 12],
#[0, 12, 18, 18, 12],
#[0, 16, 16, 16, 14],
#[2, 1, 16, 16, 12],
#[4, 8, 17, 18, 12],
#[6, 9, 17, 18, 12],
#[8, 16, 16, 17, 14],
#[16, 12, 18, 18, 13],
#[16, 16, 16, 16, 15],
#[24, 24, 24, 7, 7]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel6Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0, 0],
#[0, 0, 0, 0, 32, 16],
#[0, 0, 0, 32, 32, 24],
#[0, 0, 8, 4, 32, 16],
#[0, 0, 16, 32, 36, 24],
#[0, 0, 24, 36, 36, 24],
#[0, 0, 32, 32, 32, 28],
#[0, 4, 2, 32, 32, 24],
#[0, 8, 16, 34, 36, 24],
#[0, 12, 18, 34, 36, 24],
#[0, 16, 32, 32, 34, 28],
#[0, 32, 24, 36, 36, 26],
#[0, 32, 32, 32, 32, 30],
#[0, 48, 48, 48, 14, 14],
#[2, 1, 8, 4, 32, 16],
#[2, 1, 16, 32, 36, 24],
#[2, 1, 24, 36, 36, 24],
#[2, 1, 32, 32, 32, 28],
#[2, 33, 24, 36, 36, 26],
#[4, 8, 17, 34, 36, 24],
#[6, 9, 17, 34, 36, 24],
#[8, 16, 32, 33, 34, 28],
#[8, 32, 32, 17, 40, 22],
#[8, 48, 48, 49, 14, 14],
#[12, 48, 49, 49, 14, 14],
#[14, 49, 49, 49, 14, 14],
#[16, 16, 32, 32, 3, 12],
#[16, 16, 32, 32, 35, 28],
#[16, 32, 24, 36, 37, 26],
#[16, 32, 32, 32, 33, 30],
#[16, 32, 48, 48, 13, 14],
#[18, 33, 24, 36, 37, 26],
#[18, 33, 48, 48, 13, 14],
#[32, 12, 18, 34, 36, 25],
#[32, 32, 24, 36, 36, 27],
#[32, 32, 32, 32, 32, 31],
#[32, 48, 48, 48, 14, 15],
#[48, 48, 48, 48, 15, 15]
]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel2InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 2, 0, 1, 2],
#[1, 1, 1, 0, 2, 1, 0, 2],
#[2, 1, 0, 1, 2, 0, 1, 2],
#[3, 2, 0, 1, 2, 0, 1, 2]],
#[#[0, 1, 1, 2, 0, 2, 0, 1],
#[1, 2, 2, 0, 1, 1, 2, 0],
#[2, 2, 0, 2, 1, 0, 2, 1]]
]

set_option maxRecDepth 10000 in
def atlasLevel2Insertions : Array (Array (Array Nat)) := atlasLevel2InsertionsPart0

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel3InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 2, 3, 0, 1, 2, 3],
#[1, 1, 2, 0, 1, 3, 1, 2, 0, 3],
#[2, 1, 0, 2, 1, 3, 0, 2, 1, 3],
#[3, 2, 1, 2, 0, 3, 2, 0, 1, 3],
#[4, 1, 0, 1, 2, 3, 0, 1, 2, 3],
#[5, 2, 1, 0, 2, 3, 1, 0, 2, 3],
#[6, 2, 0, 1, 2, 3, 0, 1, 2, 3],
#[7, 6, 0, 1, 2, 3, 0, 1, 2, 3]],
#[#[0, 1, 0, 2, 3, 1, 0, 3, 1, 2],
#[1, 3, 0, 2, 3, 1, 0, 3, 1, 2],
#[2, 2, 0, 3, 1, 2, 0, 2, 3, 1],
#[3, 4, 0, 3, 1, 2, 0, 2, 3, 1],
#[4, 2, 0, 1, 3, 2, 0, 1, 3, 2],
#[5, 4, 0, 1, 3, 2, 0, 1, 3, 2]],
#[#[0, 2, 1, 2, 3, 0, 3, 0, 1, 2],
#[1, 4, 3, 0, 2, 1, 1, 3, 2, 0],
#[2, 4, 0, 3, 2, 1, 0, 3, 2, 1],
#[3, 5, 0, 3, 1, 2, 0, 2, 3, 1],
#[4, 6, 0, 1, 3, 2, 0, 1, 3, 2]]
]

set_option maxRecDepth 10000 in
def atlasLevel3Insertions : Array (Array (Array Nat)) := atlasLevel3InsertionsPart0

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel4InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
#[1, 1, 3, 0, 1, 2, 4, 1, 2, 3, 0, 4],
#[2, 1, 0, 3, 1, 2, 4, 0, 2, 3, 1, 4],
#[3, 2, 2, 3, 0, 1, 4, 2, 3, 0, 1, 4],
#[4, 1, 0, 1, 3, 2, 4, 0, 1, 3, 2, 4],
#[5, 2, 2, 0, 3, 1, 4, 1, 3, 0, 2, 4],
#[6, 2, 0, 2, 3, 1, 4, 0, 3, 1, 2, 4],
#[7, 6, 1, 2, 3, 0, 4, 3, 0, 1, 2, 4],
#[8, 1, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
#[9, 2, 2, 0, 1, 3, 4, 1, 2, 0, 3, 4],
#[10, 2, 0, 2, 1, 3, 4, 0, 2, 1, 3, 4],
#[11, 6, 1, 2, 0, 3, 4, 2, 0, 1, 3, 4],
#[12, 2, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
#[13, 6, 1, 0, 2, 3, 4, 1, 0, 2, 3, 4],
#[14, 6, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
#[15, 12, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4]],
#[#[0, 1, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
#[1, 3, 1, 0, 3, 4, 2, 1, 0, 4, 2, 3],
#[2, 3, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
#[3, 7, 2, 3, 0, 1, 4, 2, 3, 0, 1, 4],
#[4, 2, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
#[5, 4, 1, 0, 4, 2, 3, 1, 0, 3, 4, 2],
#[6, 4, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
#[7, 10, 1, 2, 3, 0, 4, 3, 0, 1, 2, 4],
#[8, 2, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
#[9, 4, 1, 0, 2, 4, 3, 1, 0, 2, 4, 3],
#[10, 4, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
#[11, 10, 1, 2, 0, 3, 4, 2, 0, 1, 3, 4]],
#[#[0, 2, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
#[1, 7, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
#[2, 4, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
#[3, 8, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
#[4, 4, 0, 1, 4, 3, 2, 0, 1, 4, 3, 2],
#[5, 8, 0, 1, 4, 3, 2, 0, 1, 4, 3, 2],
#[6, 5, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
#[7, 11, 0, 2, 3, 1, 4, 0, 3, 1, 2, 4],
#[8, 6, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
#[9, 10, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3]],
#[#[0, 3, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[1, 7, 4, 2, 0, 1, 3, 2, 3, 1, 4, 0],
#[2, 7, 2, 4, 0, 1, 3, 2, 3, 0, 4, 1],
#[4, 7, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
#[5, 8, 2, 0, 3, 1, 4, 1, 3, 0, 2, 4],
#[6, 8, 0, 2, 3, 1, 4, 0, 3, 1, 2, 4],
#[8, 7, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
#[9, 8, 2, 0, 1, 3, 4, 1, 2, 0, 3, 4],
#[10, 8, 0, 2, 1, 3, 4, 0, 2, 1, 3, 4]]
]

set_option maxRecDepth 10000 in
def atlasLevel4InsertionsPart1 : Array (Array (Array Nat)) := #[
#[#[0, 4, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[1, 8, 3, 0, 4, 2, 1, 1, 4, 3, 0, 2],
#[2, 8, 0, 3, 2, 4, 1, 0, 4, 2, 1, 3],
#[3, 9, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
#[4, 10, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2],
#[6, 11, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
#[8, 10, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
#[9, 11, 1, 0, 2, 4, 3, 1, 0, 2, 4, 3]],
#[#[0, 5, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[1, 11, 4, 2, 3, 1, 0, 4, 3, 1, 2, 0],
#[2, 11, 2, 4, 1, 3, 0, 4, 2, 0, 3, 1],
#[4, 11, 2, 1, 4, 3, 0, 4, 1, 0, 3, 2],
#[6, 13, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2],
#[8, 11, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[9, 13, 3, 0, 1, 4, 2, 1, 2, 4, 0, 3]],
#[#[0, 6, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[1, 10, 3, 1, 2, 4, 0, 4, 1, 2, 0, 3],
#[2, 10, 1, 3, 2, 4, 0, 4, 0, 2, 1, 3],
#[3, 11, 2, 3, 0, 4, 1, 2, 4, 0, 1, 3],
#[4, 10, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
#[5, 11, 2, 0, 3, 4, 1, 1, 4, 0, 2, 3],
#[6, 11, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
#[7, 13, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
#[8, 12, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3]]
]

set_option maxRecDepth 10000 in
def atlasLevel4Insertions : Array (Array (Array Nat)) := atlasLevel4InsertionsPart0 ++ atlasLevel4InsertionsPart1

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def atlasLevel5InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[1, 1, 4, 0, 1, 2, 3, 5, 1, 2, 3, 4, 0, 5],
#[2, 1, 0, 4, 1, 2, 3, 5, 0, 2, 3, 4, 1, 5],
#[3, 2, 3, 4, 0, 1, 2, 5, 2, 3, 4, 0, 1, 5],
#[4, 1, 0, 1, 4, 2, 3, 5, 0, 1, 3, 4, 2, 5],
#[5, 2, 3, 0, 4, 1, 2, 5, 1, 3, 4, 0, 2, 5],
#[6, 2, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 5],
#[7, 6, 2, 3, 4, 0, 1, 5, 3, 4, 0, 1, 2, 5],
#[8, 1, 0, 1, 2, 4, 3, 5, 0, 1, 2, 4, 3, 5],
#[9, 2, 3, 0, 1, 4, 2, 5, 1, 2, 4, 0, 3, 5],
#[10, 2, 0, 3, 1, 4, 2, 5, 0, 2, 4, 1, 3, 5],
#[11, 6, 2, 3, 0, 4, 1, 5, 2, 4, 0, 1, 3, 5],
#[12, 2, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
#[13, 6, 2, 0, 3, 4, 1, 5, 1, 4, 0, 2, 3, 5],
#[14, 6, 0, 2, 3, 4, 1, 5, 0, 4, 1, 2, 3, 5],
#[15, 12, 1, 2, 3, 4, 0, 5, 4, 0, 1, 2, 3, 5],
#[16, 1, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[17, 2, 3, 0, 1, 2, 4, 5, 1, 2, 3, 0, 4, 5],
#[18, 2, 0, 3, 1, 2, 4, 5, 0, 2, 3, 1, 4, 5],
#[19, 6, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5],
#[20, 2, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 4, 5],
#[21, 6, 2, 0, 3, 1, 4, 5, 1, 3, 0, 2, 4, 5],
#[22, 6, 0, 2, 3, 1, 4, 5, 0, 3, 1, 2, 4, 5],
#[23, 12, 1, 2, 3, 0, 4, 5, 3, 0, 1, 2, 4, 5],
#[24, 2, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[25, 6, 2, 0, 1, 3, 4, 5, 1, 2, 0, 3, 4, 5],
#[26, 6, 0, 2, 1, 3, 4, 5, 0, 2, 1, 3, 4, 5],
#[27, 12, 1, 2, 0, 3, 4, 5, 2, 0, 1, 3, 4, 5],
#[28, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[29, 12, 1, 0, 2, 3, 4, 5, 1, 0, 2, 3, 4, 5],
#[30, 12, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[31, 35, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5]],
#[#[0, 1, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[1, 3, 2, 0, 1, 4, 5, 3, 1, 2, 0, 5, 3, 4],
#[2, 3, 0, 2, 1, 4, 5, 3, 0, 2, 1, 5, 3, 4],
#[3, 7, 3, 4, 0, 1, 2, 5, 2, 3, 4, 0, 1, 5],
#[4, 3, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[5, 7, 3, 0, 4, 1, 2, 5, 1, 3, 4, 0, 2, 5],
#[6, 7, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 5],
#[7, 17, 2, 3, 4, 0, 1, 5, 3, 4, 0, 1, 2, 5],
#[8, 2, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[9, 4, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
#[10, 4, 0, 2, 1, 5, 3, 4, 0, 2, 1, 4, 5, 3],
#[11, 10, 2, 3, 0, 4, 1, 5, 2, 4, 0, 1, 3, 5],
#[12, 4, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[13, 10, 2, 0, 3, 4, 1, 5, 1, 4, 0, 2, 3, 5],
#[14, 10, 0, 2, 3, 4, 1, 5, 0, 4, 1, 2, 3, 5],
#[15, 29, 1, 2, 3, 4, 0, 5, 4, 0, 1, 2, 3, 5],
#[16, 2, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[17, 4, 2, 0, 1, 3, 5, 4, 1, 2, 0, 3, 5, 4],
#[18, 4, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
#[19, 10, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5],
#[20, 4, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[21, 10, 2, 0, 3, 1, 4, 5, 1, 3, 0, 2, 4, 5],
#[22, 10, 0, 2, 3, 1, 4, 5, 0, 3, 1, 2, 4, 5],
#[23, 29, 1, 2, 3, 0, 4, 5, 3, 0, 1, 2, 4, 5]],
#[#[0, 2, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[1, 7, 1, 0, 3, 4, 5, 2, 1, 0, 5, 2, 3, 4],
#[2, 7, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[3, 26, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[4, 4, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
#[5, 8, 1, 0, 5, 2, 4, 3, 1, 0, 3, 5, 4, 2],
#[6, 8, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
#[7, 22, 1, 2, 4, 0, 3, 5, 3, 0, 1, 4, 2, 5],
#[8, 4, 0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3],
#[9, 8, 1, 0, 2, 5, 4, 3, 1, 0, 2, 5, 4, 3],
#[10, 8, 0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3],
#[11, 22, 1, 2, 0, 4, 3, 5, 2, 0, 1, 4, 3, 5],
#[12, 5, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[13, 11, 1, 0, 3, 4, 2, 5, 1, 0, 4, 2, 3, 5],
#[14, 11, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
#[15, 34, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
#[16, 6, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[17, 10, 1, 0, 2, 3, 5, 4, 1, 0, 2, 3, 5, 4],
#[18, 10, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[19, 27, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4]],
#[#[0, 3, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[1, 14, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[2, 7, 0, 5, 3, 1, 2, 4, 0, 3, 4, 2, 5, 1],
#[3, 15, 2, 5, 3, 0, 1, 4, 3, 4, 0, 2, 5, 1],
#[4, 7, 0, 3, 5, 1, 2, 4, 0, 3, 4, 1, 5, 2],
#[5, 15, 2, 3, 5, 0, 1, 4, 3, 4, 0, 1, 5, 2],
#[8, 7, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[9, 15, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
#[10, 8, 0, 3, 1, 4, 2, 5, 0, 2, 4, 1, 3, 5],
#[11, 21, 2, 3, 0, 4, 1, 5, 2, 4, 0, 1, 3, 5],
#[12, 8, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
#[13, 21, 2, 0, 3, 4, 1, 5, 1, 4, 0, 2, 3, 5],
#[16, 7, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[17, 15, 2, 0, 1, 3, 5, 4, 1, 2, 0, 3, 5, 4],
#[18, 8, 0, 3, 1, 2, 4, 5, 0, 2, 3, 1, 4, 5],
#[19, 21, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5],
#[20, 8, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 4, 5],
#[21, 21, 2, 0, 3, 1, 4, 5, 1, 3, 0, 2, 4, 5]]
]

set_option maxRecDepth 10000 in
def atlasLevel5InsertionsPart1 : Array (Array (Array Nat)) := #[
#[#[0, 4, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[1, 15, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[2, 8, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
#[3, 19, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
#[4, 8, 0, 1, 4, 3, 5, 2, 0, 1, 5, 3, 2, 4],
#[5, 19, 0, 1, 4, 3, 5, 2, 0, 1, 5, 3, 2, 4],
#[6, 9, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
#[7, 33, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 5],
#[8, 10, 0, 2, 1, 5, 4, 3, 0, 2, 1, 5, 4, 3],
#[9, 21, 0, 2, 1, 5, 4, 3, 0, 2, 1, 5, 4, 3],
#[12, 11, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[13, 28, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[16, 10, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[17, 21, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[18, 11, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
#[19, 28, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4]],
#[#[0, 5, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[1, 16, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[2, 11, 0, 5, 3, 4, 2, 1, 0, 5, 4, 2, 3, 1],
#[3, 18, 0, 5, 3, 4, 2, 1, 0, 5, 4, 2, 3, 1],
#[4, 11, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
#[5, 18, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
#[8, 11, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
#[9, 18, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
#[12, 13, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
#[13, 23, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
#[16, 11, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[17, 18, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[18, 13, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4],
#[19, 23, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]],
#[#[0, 6, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[1, 17, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[2, 10, 0, 4, 2, 3, 5, 1, 0, 5, 2, 3, 1, 4],
#[3, 22, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4],
#[4, 10, 0, 2, 4, 3, 5, 1, 0, 5, 1, 3, 2, 4],
#[5, 22, 0, 1, 4, 2, 5, 3, 0, 1, 3, 5, 2, 4],
#[6, 11, 0, 3, 4, 1, 5, 2, 0, 3, 5, 1, 2, 4],
#[7, 30, 0, 2, 3, 1, 5, 4, 0, 3, 1, 2, 5, 4],
#[8, 10, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[9, 22, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[10, 11, 0, 3, 1, 4, 5, 2, 0, 2, 5, 1, 3, 4],
#[11, 30, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
#[12, 11, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[13, 30, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[14, 13, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[15, 36, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[16, 12, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[17, 29, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4]],
#[#[0, 7, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 26, 4, 0, 2, 3, 5, 1, 1, 5, 2, 3, 0, 4],
#[2, 26, 0, 4, 2, 3, 5, 1, 0, 5, 2, 3, 1, 4],
#[4, 15, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
#[5, 19, 2, 0, 5, 1, 3, 4, 1, 3, 0, 4, 5, 2],
#[6, 19, 0, 2, 5, 1, 3, 4, 0, 3, 1, 4, 5, 2],
#[8, 15, 0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3],
#[9, 19, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
#[10, 19, 0, 2, 1, 5, 3, 4, 0, 2, 1, 4, 5, 3],
#[12, 16, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
#[13, 18, 1, 0, 3, 4, 2, 5, 1, 0, 4, 2, 3, 5],
#[14, 18, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
#[16, 17, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[17, 22, 3, 0, 1, 2, 5, 4, 1, 2, 3, 0, 5, 4],
#[18, 22, 0, 3, 1, 2, 5, 4, 0, 2, 3, 1, 5, 4]]
]

set_option maxRecDepth 10000 in
def atlasLevel5InsertionsPart2 : Array (Array (Array Nat)) := #[
#[#[0, 8, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 19, 3, 0, 5, 2, 4, 1, 1, 5, 3, 0, 4, 2],
#[2, 19, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
#[3, 20, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
#[4, 22, 1, 0, 5, 3, 4, 2, 1, 0, 5, 3, 4, 2],
#[6, 33, 0, 2, 5, 1, 3, 4, 0, 3, 1, 4, 5, 2],
#[8, 22, 0, 1, 3, 5, 4, 2, 0, 1, 5, 2, 4, 3],
#[9, 33, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
#[12, 30, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
#[16, 21, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[17, 18, 2, 0, 3, 1, 5, 4, 1, 3, 0, 2, 5, 4],
#[18, 18, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
#[19, 31, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4]],
#[#[0, 9, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 33, 5, 3, 4, 1, 2, 0, 5, 3, 4, 1, 2, 0],
#[2, 33, 3, 5, 1, 4, 2, 0, 5, 2, 4, 0, 3, 1],
#[4, 33, 3, 1, 5, 2, 4, 0, 5, 1, 3, 0, 4, 2],
#[6, 32, 2, 4, 5, 0, 1, 3, 3, 4, 0, 5, 1, 2],
#[8, 33, 1, 3, 2, 5, 4, 0, 5, 0, 2, 1, 4, 3],
#[9, 32, 4, 2, 0, 5, 1, 3, 2, 4, 1, 5, 0, 3],
#[12, 32, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
#[16, 33, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[17, 32, 4, 0, 2, 1, 5, 3, 1, 3, 2, 5, 0, 4],
#[18, 32, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]],
#[#[0, 10, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 22, 3, 1, 2, 4, 5, 0, 5, 1, 2, 0, 3, 4],
#[2, 21, 0, 4, 2, 3, 5, 1, 0, 5, 2, 3, 1, 4],
#[3, 33, 2, 3, 0, 4, 5, 1, 2, 5, 0, 1, 3, 4],
#[4, 21, 0, 2, 4, 3, 5, 1, 0, 5, 1, 3, 2, 4],
#[5, 33, 2, 0, 3, 4, 5, 1, 1, 5, 0, 2, 3, 4],
#[6, 18, 0, 3, 4, 1, 5, 2, 0, 3, 5, 1, 2, 4],
#[7, 32, 0, 2, 3, 1, 5, 4, 0, 3, 1, 2, 5, 4],
#[8, 27, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[10, 28, 0, 3, 1, 4, 5, 2, 0, 2, 5, 1, 3, 4],
#[12, 28, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[14, 23, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[16, 29, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
#[17, 34, 2, 0, 1, 3, 5, 4, 1, 2, 0, 3, 5, 4]],
#[#[0, 11, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 18, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[2, 30, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 4, 1],
#[3, 32, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 4, 1],
#[4, 28, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
#[5, 31, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
#[8, 28, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
#[9, 31, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
#[12, 23, 0, 1, 4, 5, 3, 2, 0, 1, 5, 4, 2, 3],
#[13, 24, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
#[16, 34, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
#[18, 36, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]]
]

set_option maxRecDepth 10000 in
def atlasLevel5InsertionsPart3 : Array (Array (Array Nat)) := #[
#[#[0, 12, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 29, 4, 1, 2, 3, 5, 0, 5, 1, 2, 3, 0, 4],
#[2, 29, 1, 4, 2, 3, 5, 0, 5, 0, 2, 3, 1, 4],
#[3, 34, 3, 4, 0, 1, 5, 2, 2, 3, 5, 0, 1, 4],
#[4, 29, 1, 2, 4, 3, 5, 0, 5, 0, 1, 3, 2, 4],
#[5, 34, 3, 0, 4, 1, 5, 2, 1, 3, 5, 0, 2, 4],
#[6, 34, 0, 3, 4, 1, 5, 2, 0, 3, 5, 1, 2, 4],
#[7, 36, 1, 2, 3, 0, 5, 4, 3, 0, 1, 2, 5, 4],
#[8, 29, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[9, 34, 3, 0, 1, 4, 5, 2, 1, 2, 5, 0, 3, 4],
#[10, 34, 0, 3, 1, 4, 5, 2, 0, 2, 5, 1, 3, 4],
#[11, 36, 1, 2, 0, 3, 5, 4, 2, 0, 1, 3, 5, 4],
#[12, 34, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
#[13, 36, 1, 0, 2, 3, 5, 4, 1, 0, 2, 3, 5, 4],
#[14, 36, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
#[15, 37, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
#[16, 35, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4]],
#[#[0, 13, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[1, 23, 3, 1, 2, 4, 5, 0, 5, 1, 2, 0, 3, 4],
#[2, 23, 1, 3, 2, 4, 5, 0, 5, 0, 2, 1, 3, 4],
#[3, 24, 4, 5, 0, 2, 3, 1, 2, 5, 3, 4, 0, 1],
#[4, 23, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[5, 24, 4, 0, 5, 2, 3, 1, 1, 5, 3, 4, 0, 2],
#[6, 24, 0, 4, 5, 2, 3, 1, 0, 5, 3, 4, 1, 2],
#[7, 25, 0, 4, 5, 1, 2, 3, 0, 3, 4, 5, 1, 2],
#[8, 36, 1, 2, 3, 5, 4, 0, 5, 0, 1, 2, 4, 3],
#[16, 36, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
#[24, 37, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4]]
]

set_option maxRecDepth 10000 in
def atlasLevel5Insertions : Array (Array (Array Nat)) := atlasLevel5InsertionsPart0 ++ atlasLevel5InsertionsPart1 ++ atlasLevel5InsertionsPart2 ++ atlasLevel5InsertionsPart3

end Erdos151.SixNinePort
end

section
open Erdos151.SixNinePort
def rawLevel2ParentChecks : Bool :=
  (List.finRange 2).all fun p =>
    (atlasLevel2Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 2 (atlasLevel2Rows[p.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row

theorem rawLevel2ParentChecks_true : rawLevel2ParentChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
def rawLevel3AllChecks : Bool :=
  (List.finRange 3).all fun p =>
    (atlasLevel3Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 3 (atlasLevel3Rows[p.val]?.getD #[])
        (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row

theorem rawLevel3AllChecks_true : rawLevel3AllChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
def rawLevel4AllChecks : Bool :=
  (List.finRange 7).all fun p =>
    (atlasLevel4Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 4 (atlasLevel4Rows[p.val]?.getD #[])
        (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row

theorem rawLevel4AllChecks_true : rawLevel4AllChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
def rawLevel5AllChecks : Bool :=
  (List.finRange 14).all fun p =>
    (atlasLevel5Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[p.val]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent0 : ((atlasLevel5Insertions[0]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[0]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent1 : ((atlasLevel5Insertions[1]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[1]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent2 : ((atlasLevel5Insertions[2]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[2]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent3 : ((atlasLevel5Insertions[3]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[3]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent4 : ((atlasLevel5Insertions[4]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[4]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent5 : ((atlasLevel5Insertions[5]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[5]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent6 : ((atlasLevel5Insertions[6]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[6]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent7 : ((atlasLevel5Insertions[7]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[7]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent8 : ((atlasLevel5Insertions[8]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[8]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent9 : ((atlasLevel5Insertions[9]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[9]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent10 : ((atlasLevel5Insertions[10]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[10]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent11 : ((atlasLevel5Insertions[11]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[11]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent12 : ((atlasLevel5Insertions[12]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[12]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawLevel5AllChecks_parent13 : ((atlasLevel5Insertions[13]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[13]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
  decide +kernel

theorem rawLevel5AllChecks_true : rawLevel5AllChecks = true := by
  unfold rawLevel5AllChecks
  apply List.all_eq_true.mpr
  intro p _
  fin_cases p
  · exact rawLevel5AllChecks_parent0
  · exact rawLevel5AllChecks_parent1
  · exact rawLevel5AllChecks_parent2
  · exact rawLevel5AllChecks_parent3
  · exact rawLevel5AllChecks_parent4
  · exact rawLevel5AllChecks_parent5
  · exact rawLevel5AllChecks_parent6
  · exact rawLevel5AllChecks_parent7
  · exact rawLevel5AllChecks_parent8
  · exact rawLevel5AllChecks_parent9
  · exact rawLevel5AllChecks_parent10
  · exact rawLevel5AllChecks_parent11
  · exact rawLevel5AllChecks_parent12
  · exact rawLevel5AllChecks_parent13

end

section
open Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def rawCoverageStep2AllChecks : Bool :=
  (List.finRange 2).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 2)
      (atlasLevel2Rows[p.val]?.getD #[]))
      ((atlasLevel2Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 2))

set_option maxRecDepth 10000 in
theorem rawCoverageStep2AllChecks_true : rawCoverageStep2AllChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def rawCoverageStep3AllChecks : Bool :=
  (List.finRange 3).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 3)
      (atlasLevel3Rows[p.val]?.getD #[]))
      ((atlasLevel3Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 3))

set_option maxRecDepth 10000 in
theorem rawCoverageStep3AllChecks_true : rawCoverageStep3AllChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def rawCoverageStep4AllChecks : Bool :=
  (List.finRange 7).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 4)
      (atlasLevel4Rows[p.val]?.getD #[]))
      ((atlasLevel4Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 4))

set_option maxRecDepth 10000 in
theorem rawCoverageStep4AllChecks_true : rawCoverageStep4AllChecks = true := by decide +kernel

end

section
open Erdos151.SixNinePort
set_option maxRecDepth 10000 in
def rawCoverageStep5AllChecks : Bool :=
  (List.finRange 14).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[p.val]?.getD #[]))
      ((atlasLevel5Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 5))

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent0 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[0]?.getD #[]))
      ((atlasLevel5Insertions[0]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent1 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[1]?.getD #[]))
      ((atlasLevel5Insertions[1]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent2 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[2]?.getD #[]))
      ((atlasLevel5Insertions[2]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent3 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[3]?.getD #[]))
      ((atlasLevel5Insertions[3]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent4 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[4]?.getD #[]))
      ((atlasLevel5Insertions[4]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent5 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[5]?.getD #[]))
      ((atlasLevel5Insertions[5]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent6 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[6]?.getD #[]))
      ((atlasLevel5Insertions[6]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent7 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[7]?.getD #[]))
      ((atlasLevel5Insertions[7]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent8 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[8]?.getD #[]))
      ((atlasLevel5Insertions[8]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent9 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[9]?.getD #[]))
      ((atlasLevel5Insertions[9]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent10 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[10]?.getD #[]))
      ((atlasLevel5Insertions[10]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent11 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[11]?.getD #[]))
      ((atlasLevel5Insertions[11]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent12 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[12]?.getD #[]))
      ((atlasLevel5Insertions[12]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rawCoverageStep5AllChecks_parent13 : (atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[13]?.getD #[]))
      ((atlasLevel5Insertions[13]?.getD #[]).toList.map (atlasPackedMaskSet 5))) = true := by
  decide +kernel

theorem rawCoverageStep5AllChecks_true : rawCoverageStep5AllChecks = true := by
  unfold rawCoverageStep5AllChecks
  apply List.all_eq_true.mpr
  intro p _
  fin_cases p
  · exact rawCoverageStep5AllChecks_parent0
  · exact rawCoverageStep5AllChecks_parent1
  · exact rawCoverageStep5AllChecks_parent2
  · exact rawCoverageStep5AllChecks_parent3
  · exact rawCoverageStep5AllChecks_parent4
  · exact rawCoverageStep5AllChecks_parent5
  · exact rawCoverageStep5AllChecks_parent6
  · exact rawCoverageStep5AllChecks_parent7
  · exact rawCoverageStep5AllChecks_parent8
  · exact rawCoverageStep5AllChecks_parent9
  · exact rawCoverageStep5AllChecks_parent10
  · exact rawCoverageStep5AllChecks_parent11
  · exact rawCoverageStep5AllChecks_parent12
  · exact rawCoverageStep5AllChecks_parent13

end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasGraphList {n m : Nat} (rows : Array (Array Nat)) :
    List (SimpleGraph (Fin n)) :=
  (List.finRange m).map fun i => atlasGraphOfRows (rows[i.val]?.getD #[])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasGraphOfTarget_mem {n m : Nat} (rows : Array (Array Nat))
    (hm : 0 < m) (row : Array Nat) :
    atlasGraphOfRows (rows[(atlasPackedChild row) % m]?.getD #[]) ∈
      atlasGraphList (n := n) (m := m) rows := by
  let child : Fin m := ⟨(atlasPackedChild row) % m, Nat.mod_lt _ hm⟩
  exact List.mem_map.mpr ⟨child, List.mem_finRange _, by simp [atlasGraphList, child]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasFinRangeAllBool {m : Nat} (P : Fin m → Bool)
    (h : (List.finRange m).all P = true) (i : Fin m) : P i = true := by
  exact (List.all_eq_true.mp h) i (List.mem_finRange i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasFinRangeArrayRows {m : Nat} {α : Type*}
    (rows : Array (Array α)) (P : Fin m → α → Bool)
    (h : (List.finRange m).all (fun i =>
      (rows[i.val]?.getD #[]).all (P i)) = true) (i : Fin m) :
    List.Forall (fun row => P i row = true)
      ((rows[i.val]?.getD #[]).toList) := by
  have hAt := (List.all_eq_true.mp h) i (List.mem_finRange i)
  rw [List.forall_iff_forall_mem]
  intro row hrow
  exact (Array.all_eq_true_iff_forall_mem.mp hAt) row (by simpa using hrow)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasAllParentInsertionCover {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)) )
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRawRows : ∀ i : Fin N, List.Forall
      (fun row => atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
        (targetRows[(atlasPackedChild row) % M]?.getD #[]) row = true)
      ((insertions[i.val]?.getD #[]).toList))
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  intro R hR mask hMask
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
  exact atlasPackedNatParentInsertionCover
    (sourceRows[i.val]?.getD #[]) ((insertions[i.val]?.getD #[]).toList)
    (atlasGraphList (n := n + 1) (m := M) targetRows)
    (fun row => targetRows[(atlasPackedChild row) % M]?.getD #[])
    (by intro row _; exact atlasGraphOfTarget_mem targetRows hm row)
    (hCoverage i) (hRawRows i) mask hMask

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasAllParentInsertionCoverOfChecks {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)))
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRaw : ∀ i : Fin N,
      (insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
          (targetRows[(atlasPackedChild row) % M]?.getD #[]) row) = true)
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  apply atlasAllParentInsertionCover sourceRows insertions targetRows hCoverage
  intro i
  rw [List.forall_iff_forall_mem]
  intro row hrow
  have hmem : row ∈ insertions[i.val]?.getD #[] := by simpa using hrow
  exact (Array.all_eq_true_iff_forall_mem.mp (hRaw i)) row hmem
  exact hm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightReps3 : List (SimpleGraph (Fin 3)) :=
  atlasGraphList (n := 3) (m := 3) atlasLevel3Rows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover2 :
    ∀ R, R ∈ atlasEightReps2 → ∀ M : Finset (Fin 2),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps3 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 2,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[i.val]?.getD #[]))
        (((atlasLevel2Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[j.val]?.getD #[]))
        (((atlasLevel2Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2))) rawCoverageStep2AllChecks_true i
  have hRawRows : ∀ i : Fin 2, List.Forall
      (fun row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[i.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row = true)
      ((atlasLevel2Insertions[i.val]?.getD #[]).toList) := by
    intro i
    exact atlasFinRangeArrayRows atlasLevel2Insertions
      (fun j row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[j.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row)
      rawLevel2ParentChecks_true i
  have hCover := atlasAllParentInsertionCover atlasLevel2Rows
    atlasLevel2Insertions atlasLevel3Rows hCoverage hRawRows (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 2) (m := 2) atlasLevel2Rows := by
    simpa [atlasEightReps2, atlasEightGraph2, atlasGraphList] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps3] using hQ, hIso⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover3 (G : SimpleGraph (Fin 3))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps3 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps2 atlasEightReps3
    atlasEightCover2 atlasEightInsertCover2 G hG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightReps4 : List (SimpleGraph (Fin 4)) :=
  atlasGraphList (n := 4) (m := 7) atlasLevel4Rows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover3 :
    ∀ R, R ∈ atlasEightReps3 → ∀ M : Finset (Fin 3),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps4 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 3,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 3) (atlasLevel3Rows[i.val]?.getD #[]))
        (((atlasLevel3Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 3)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 3) (atlasLevel3Rows[j.val]?.getD #[]))
        (((atlasLevel3Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 3))) rawCoverageStep3AllChecks_true i
  have hRaw : ∀ i : Fin 3,
      (atlasLevel3Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 3 (atlasLevel3Rows[i.val]?.getD #[])
          (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel3Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 3 (atlasLevel3Rows[j.val]?.getD #[])
          (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row))
      rawLevel3AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel3Rows
    atlasLevel3Insertions atlasLevel4Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 3) (m := 3) atlasLevel3Rows := by
    simpa [atlasEightReps3] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps4] using hQ, hIso⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover4 (G : SimpleGraph (Fin 4))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps4 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps3 atlasEightReps4
    atlasEightCover3 atlasEightInsertCover3 G hG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightReps5 : List (SimpleGraph (Fin 5)) :=
  atlasGraphList (n := 5) (m := 14) atlasLevel5Rows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover4 :
    ∀ R, R ∈ atlasEightReps4 → ∀ M : Finset (Fin 4),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps5 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 7,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))
        (((atlasLevel4Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 4)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 4) (atlasLevel4Rows[j.val]?.getD #[]))
        (((atlasLevel4Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 4))) rawCoverageStep4AllChecks_true i
  have hRaw : ∀ i : Fin 7,
      (atlasLevel4Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 4 (atlasLevel4Rows[i.val]?.getD #[])
          (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel4Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 4 (atlasLevel4Rows[j.val]?.getD #[])
          (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row))
      rawLevel4AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel4Rows
    atlasLevel4Insertions atlasLevel5Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 4) (m := 7) atlasLevel4Rows := by
    simpa [atlasEightReps4] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps5] using hQ, hIso⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover5 (G : SimpleGraph (Fin 5))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps5 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps4 atlasEightReps5
    atlasEightCover4 atlasEightInsertCover4 G hG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def atlasEightReps6 : List (SimpleGraph (Fin 6)) :=
  atlasGraphList (n := 6) (m := 38) atlasLevel6Rows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover5 :
    ∀ R, R ∈ atlasEightReps5 → ∀ M : Finset (Fin 5),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps6 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 14,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))
        (((atlasLevel5Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 5)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 5) (atlasLevel5Rows[j.val]?.getD #[]))
        (((atlasLevel5Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 5))) rawCoverageStep5AllChecks_true i
  have hRaw : ∀ i : Fin 14,
      (atlasLevel5Insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 5 (atlasLevel5Rows[i.val]?.getD #[])
          (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      (atlasLevel5Insertions[j.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck 5 (atlasLevel5Rows[j.val]?.getD #[])
          (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row))
      rawLevel5AllChecks_true i
  have hCover := atlasAllParentInsertionCoverOfChecks atlasLevel5Rows
    atlasLevel5Insertions atlasLevel6Rows hCoverage hRaw (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows := by
    simpa [atlasEightReps5] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps6] using hQ, hIso⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover6 (G : SimpleGraph (Fin 6))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps6 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps5 atlasEightReps6
    atlasEightCover5 atlasEightInsertCover5 G hG

end Erdos151.SixNinePort
end

/- Relabelling the physical residue -/

section
namespace Erdos151.SixNinePort
open SimpleGraph
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private abbrev AtlasFourWitness (rows : Array Nat) (n mask : Nat) : Prop :=
  atlasIndependentCheck (atlasGraphOfRows rows) (atlasMaskOfNat n mask) = true ∧
    (atlasMaskOfNat n mask).card = 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem atlas_cover_with_witnesses {n m : Nat} {G : SimpleGraph (Fin n)}
    (rows : Array (Array Nat)) (good : List Nat) (witnesses : Array Nat)
    (hWitness : ∀ i : Fin m, i.val ∉ good →
      AtlasFourWitness (rows[i.val]?.getD #[]) n (witnesses[i.val]?.getD 0))
    (hCover : ∃ Q, Q ∈ atlasGraphList (n := n) (m := m) rows ∧ Nonempty (G ≃g Q))
    (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin m, i.val ∈ good ∧ Nonempty (G ≃g atlasGraphOfRows (n := n) (rows[i.val]?.getD #[])) := by
  obtain ⟨Q, hQ, ⟨f⟩⟩ := hCover
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  refine ⟨i, ?_, ⟨f⟩⟩
  by_contra hi
  obtain ⟨hIndependent, hCard⟩ := hWitness i hi
  have hInd := (atlasIndependentCheck_true_iff _ _).mp hIndependent
  have hQFree := hFree.comap (Embedding.complEquiv f.symm.toEmbedding).isContained
  exact hQFree _ ⟨fun x hx y hy hxy => (compl_adj _ _ _).mpr ⟨hxy, hInd x hx y hy⟩, hCard⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def residualAtlasGood6 : List Nat := [9, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def witnesses6 : Array Nat := #[
  15, 15, 15, 23, 15, 39, 15, 27, 39, 0, 15, 27, 15, 15, 0, 0, 0, 29, 0, 0,
  0, 0, 23, 0, 0, 0, 15, 15, 0, 15, 15, 0, 0, 0, 27, 15, 15, 15]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem atlas_witnesses_6 :
    ∀ i : Fin 38, i.val ∉ residualAtlasGood6 →
      AtlasFourWitness (atlasLevel6Rows[i.val]?.getD #[]) 6 (witnesses6[i.val]?.getD 0) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residual_atlas_cover_6 (G : SimpleGraph (Fin 6))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 38, i.val ∈ residualAtlasGood6 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel6Rows residualAtlasGood6 witnesses6
    atlas_witnesses_6 (atlasEightCover6 G hTri) hFree

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_labeled_residue_atlas
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z count : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin z), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    ∃ i : Fin count, i.val ∈ good ∧
      Nonempty ((G.comap j)ᶜ ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[])) := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  obtain ⟨hFree, hInd⟩ := eleven_anchor_labeled_residue_restrictions hG hNo14 hI hSize f
  have hTri : AtlasTriangleFree Bᶜ := by
    intro a b c hab hbc hca
    have hcl : Bᶜ.IsNClique 3 ({a,b,c} : Finset (Fin z)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,Bᶜ.adj_symm hca,hbc,rfl⟩
    have hi : B.IsIndepSet ({a,b,c} : Finset (Fin z)) := by
      simpa only [isClique_compl] using hcl.1
    have h := hInd _ hi
    rw [hcl.2] at h
    omega
  exact hCover Bᶜ hTri (by simpa only [compl_compl] using hFree)

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
def elevenResidueAtlasGood6 : List Nat := [9, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

set_option maxHeartbeats 0 in
theorem eleven_residue_atlas_filter6 : ∀ i : Fin 38,
    i.val ∈ residualAtlasGood6 →
    ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ 10 →
    i.val ∈ elevenResidueAtlasGood6 := by
  decide +kernel

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_filtered_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z count bound : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ bound)
    (level : Array (Array Nat)) (good filtered : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin z), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := z) (level[i.val]?.getD #[])))
    (hFilter : ∀ i : Fin count, i.val ∈ good →
      ((atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ bound →
      i.val ∈ filtered) :
    ∃ i : Fin count, i.val ∈ filtered ∧
      ∃ e : Fin z ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).1 (e y).1 ↔
          ((atlasGraphOfRows (n := z) (level[i.val]?.getD #[]))ᶜ).Adj x y := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  obtain ⟨i, hi, ⟨iso⟩⟩ :=
    eleven_anchor_labeled_residue_atlas hG hNo14 hI hSize f level good hCover
  let A := atlasGraphOfRows (n := z) (level[i.val]?.getD #[])
  let isoC : B ≃g Aᶜ := ⟨iso.toEquiv, by
    intro x y
    simpa [A, B, j, Embedding.complEquiv] using (Embedding.complEquiv iso.toEmbedding).map_rel_iff (a := x) (b := y)⟩
  have hB : B.edgeFinset.card ≤ bound := by
    rw [eleven_anchor_labeled_residue_edges f]
    exact hEdges
  have hA : Aᶜ.edgeFinset.card ≤ bound := by
    rw [← isoC.card_edgeFinset_eq]
    exact hB
  refine ⟨i, hFilter i hi hA, isoC.symm.toEquiv.trans f, ?_⟩
  intro x y
  exact isoC.symm.map_rel_iff

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
noncomputable def elevenAnchorPrivateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67))
    (a : Fin 67) : Fin 4 :=
  ⟨min (privateGroup (G := G) I a).card 3, (min_le_right _ _).trans_lt (by decide)⟩

theorem eleven_anchor_private_size_eq {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    (elevenAnchorPrivateSize G I a).val = (privateGroup (G := G) I a).card := by
  exact min_eq_left (eleven_anchor_private_size_le_three hNo14 hI hSize ha)

def elevenAnchorGroupCount {ι : Type*} (I : Finset ι) (p : ι → Fin 4) (j : Fin 4) : Nat :=
  (I.filter fun a => p a = j).card

theorem eleven_anchor_sum_private_weights {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (weight : Nat → Nat) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      weight 0 * c 0 + weight 1 * c 1 + weight 2 * c 2 + weight 3 * c 3 := by
  have hSum : (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      ∑ a ∈ I, weight (elevenAnchorPrivateSize G I a).val := by
    apply sum_congr rfl
    intro a ha
    rw [eleven_anchor_private_size_eq hNo14 hI hSize ha]
  rw [hSum, ← sum_fiberwise' I (elevenAnchorPrivateSize G I) (fun j => weight j.val)]
  simp [elevenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

open Classical in
theorem eleven_anchor_actual_numeric_budgets {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let priv := c 1 + 2 * c 2 + 3 * c 3
    z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
      (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
      2 * e + (z - 3) * c 2 + max z (2 * z - 6) * c 3 + z ≤
        12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2 := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let priv := c 1 + 2 * c 2 + 3 * c 3
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := fun a => crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
    2 * e + (z - 3) * c 2 + max z (2 * z - 6) * c 3 + z ≤
      12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2
  have hz : z ≤ 8 := eleven_anchor_residue_size_le_eight hG hNo14 hI hSize
  have hCount := eleven_anchor_sum_private_weights hNo14 hI hSize (fun _ => 1)
  change (∑ _a ∈ I, (1 : Nat)) = _ at hCount
  simp [hSize] at hCount
  change 11 = c 0 + c 1 + c 2 + c 3 at hCount
  have hPrivate := eleven_anchor_sum_private_weights hNo14 hI hSize id
  change (∑ a ∈ I, (privateGroup (G := G) I a).card) = _ at hPrivate
  simp only [id_eq, zero_mul, one_mul, zero_add] at hPrivate
  change (∑ a ∈ I, (privateGroup (G := G) I a).card) = priv at hPrivate
  have hIdentity := eleven_anchor_effective_profile_identity (G := G) hSize
  rw [hPrivate] at hIdentity
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) at hIdentity
  have hPrivateBound : priv ≤ 56 - z := by
    have hOut : (univ \ I).card = 56 := by simp [card_sdiff, hSize]
    have hRSub : R ⊆ univ \ I := filter_subset _ _
    have hOneSub : ((univ \ I).filter fun x => bareContacts G I x = 1) ⊆ (univ \ I) \ R := by
      intro x hx
      apply mem_sdiff.mpr
      refine ⟨(mem_filter.mp hx).1, ?_⟩
      intro hxR
      have hz' : bareContacts G I x = 0 := by
        rw [← card_bareSupport, (mem_residue.mp hxR).2, card_empty]
      have hxOne := (mem_filter.mp hx).2
      omega
    have h := card_le_card hOneSub
    rw [card_sdiff_of_subset hRSub, hOut, ← privateGroup_card_sum, hPrivate] at h
    exact h
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  change z ≤ ord ∧ 2 * z ≤ ord + ∑ a ∈ I, q a ∧
    2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z at hPhys
  have hJoint := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_joint_credit hG hNo14 hI hLocal hSize ha)
  change (∑ a ∈ I, (elevenAnchorCrossBase z (privateGroup (G := G) I a).card + q a)) ≤
    ∑ a ∈ I, (cross a + elevenAnchorUniqueCredit z (privateGroup (G := G) I a).card) at hJoint
  simp only [sum_add_distrib] at hJoint
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorCrossBase z),
    eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorUniqueCredit z)] at hJoint
  change _ ≤ (∑ a ∈ I, cross a) + _ at hJoint
  norm_num only [elevenAnchorCrossBase, elevenAnchorUniqueCredit] at hJoint
  simp only [if_true, if_false, zero_mul, zero_add, add_zero] at hJoint
  change (z - 3) * c 2 + max z (2 * z - 6) * c 3 + (∑ a ∈ I, q a) ≤
    (∑ a ∈ I, cross a) + (2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2) at hJoint
  exact ⟨hz, hCount.symm, hPrivateBound, hIdentity, by omega⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_six_residue_turan {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) :
    Nonempty ((G.induce (residue (G := G) I : Set (Fin 67)))ᶜ ≃g turanGraph 6 2) := by
  classical
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hRC : Fintype.card (R : Set (Fin 67)) = 6 := by simpa [R] using hR
  have hFree : Bᶜ.CliqueFree 3 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hMap : G.IsIndepSet (S.map f.toEmbedding) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hInd hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : S.map f.toEmbedding ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.property
    have hc := eleven_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
    rw [card_map, hS.2] at hc
    omega
  have hDegree (x : (R : Set (Fin 67))) : Bᶜ.degree x + B.degree x = 5 := by
    have h := B.degree_compl x
    have hle := B.degree_lt_card_verts x
    change Bᶜ.degree x = Fintype.card (R : Set (Fin 67)) - 1 - B.degree x at h
    change B.degree x < Fintype.card (R : Set (Fin 67)) at hle
    rw [hRC] at h hle
    omega
  have hCount : Bᶜ.edgeFinset.card = 9 := by
    have hSum : (∑ x : (R : Set (Fin 67)), (Bᶜ.degree x + B.degree x)) = 30 := by
      simp only [hDegree, sum_const, card_univ, smul_eq_mul, hRC]
    rw [sum_add_distrib, Bᶜ.sum_degrees_eq_twice_card_edges, B.sum_degrees_eq_twice_card_edges] at hSum
    change B.edgeFinset.card = 6 at hEdges
    omega
  have hMax : Bᶜ.IsTuranMaximal 2 := by
    refine ⟨hFree, ?_⟩
    intro H _ hH
    have h := CliqueFree.card_edgeFinset_le (r := 2) hH
    change H.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 - (Fintype.card (R : Set (Fin 67)) % 2) ^ 2) *
      (2 - 1)) / (2 * 2) + (Fintype.card (R : Set (Fin 67)) % 2).choose 2 at h
    rw [hRC] at h
    simpa [hCount] using h
  have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 2)).mp hMax
  change Nonempty (Bᶜ ≃g turanGraph (Fintype.card (R : Set (Fin 67))) 2) at h
  rw [hRC] at h
  exact h

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_six_saturated_cross_cost {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 6)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6)
    (hThree : (privateGroup (G := G) I a).card = 3) :
    7 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  let B := G.induce (R : Set (Fin 67))
  change R.card = 6 at hR
  have hP : P.card = 3 := hThree
  obtain ⟨iso⟩ := eleven_anchor_six_residue_turan hNo14 hI hSize hR hEdges
  change Bᶜ ≃g turanGraph 6 2 at iso
  obtain ⟨hFiber, _, hSpend⟩ := eleven_anchor_size_three_cross_ledger hG hNo14 hI hSize ha hThree
  change (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) at hFiber
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSpend
  change 7 ≤ crossContacts (G := G) I R a
  by_contra! hSmall
  have hUpper : (∑ p ∈ P, (fiber p).card) ≤ 6 := by
    simpa [hP] using sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hSum : (∑ p ∈ P, (fiber p).card) = ∑ _p ∈ P, (2 : Nat) := by
    rw [sum_const, smul_eq_mul, hP]
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun p hp => (hFiber p hp).2)).mp hSum
  have hFiberR (p : Fin 67) : fiber p ⊆ R := filter_subset _ _
  have hColor (p : Fin 67) (hp : p ∈ P) (x y : Fin 67) (hx : x ∈ fiber p) (hy : y ∈ fiber p) :
      (iso ⟨x, hFiberR p hx⟩).val % 2 = (iso ⟨y, hFiberR p hy⟩).val % 2 := by
    by_cases hxy : x = y
    · subst y
      rfl
    by_contra hDiff
    have hT : (turanGraph 6 2).Adj (iso ⟨x, hFiberR p hx⟩) (iso ⟨y, hFiberR p hy⟩) :=
      turanGraph_adj.mpr hDiff
    have hNeg := (B.compl_adj _ _).mp (iso.map_rel_iff.mp hT)
    exact hNeg.2 ((hFiber p hp).1 hx hy hxy)
  have hDis (p q : Fin 67) (hne : p ≠ q) : Disjoint (fiber p) (fiber q) :=
    Finset.disjoint_left.mpr fun _ hp hq => hne (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hNonempty (p : P) : (fiber p.val).Nonempty := card_pos.mp (by rw [hEach p.val p.property]; decide)
  let pick (p : P) := (hNonempty p).choose
  have hPick (p : P) : pick p ∈ fiber p.val := (hNonempty p).choose_spec
  let color (p : P) : Fin 2 := Fin.ofNat 2 (iso ⟨pick p, hFiberR p.val (hPick p)⟩).val
  have hClass (i : Fin 2) : Fintype.card {v : Fin 6 // v.val % 2 = i.val} = 3 := by
    revert i
    decide +kernel
  have hInj : Function.Injective color := by
    intro p q hEq
    by_contra hne
    have hval : p.val ≠ q.val := fun h => hne (Subtype.ext h)
    let U := fiber p.val ∪ fiber q.val
    have hU : U.card = 4 := by
      change (fiber p.val ∪ fiber q.val).card = 4
      rw [card_union_of_disjoint (hDis p.val q.val hval), hEach p.val p.property, hEach q.val q.property]
    have hUR : U ⊆ R := union_subset (hFiberR _) (hFiberR _)
    have hSame (u : U) : (iso ⟨u.val, hUR u.property⟩).val % 2 = (color p).val := by
      rcases mem_union.mp u.property with hu | hu
      · exact hColor p.val p.property u.val (pick p) hu (hPick p)
      · rw [hEq]
        exact hColor q.val q.property u.val (pick q) hu (hPick q)
    let toClass (u : U) : {v : Fin 6 // v.val % 2 = (color p).val} := ⟨iso ⟨u.val, hUR u.property⟩, hSame u⟩
    have hInjective : Function.Injective toClass := by
      intro u v he
      apply Subtype.ext
      have hUV : (⟨u.val, hUR u.property⟩ : (R : Set (Fin 67))) = ⟨v.val, hUR v.property⟩ :=
        iso.injective (congrArg Subtype.val he)
      exact congrArg (fun z : (R : Set (Fin 67)) => z.val) hUV
    have hc := Fintype.card_le_of_injective _ hInjective
    rw [Fintype.card_coe, hU, hClass] at hc
    omega
  have hc := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_coe, hP, Fintype.card_fin] at hc
  omega

end Erdos151.SixNinePort
end

/- Eleven-anchor score and profile constraints -/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenAnchorRefinedCrossBase (z e p : Nat) : Nat :=
  if z = 6 ∧ e = 6 ∧ p = 3 then 7 else elevenAnchorCrossBase z p

open Classical in
theorem eleven_anchor_actual_refined_joint_credit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I R a).card
    elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card p + q ≤
      crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p := by
  let R := residue (G := G) I
  let p := (privateGroup (G := G) I a).card
  let q := (ordinaryUnique (G := G) I R a).card
  change elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card p + q ≤
    crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p
  by_cases h : R.card = 6 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card = 6 ∧ p = 3
  · obtain ⟨hR, hE, hp⟩ := h
    have hq := (eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha).2.2.2 hp
    change q = 0 at hq
    have hc := eleven_anchor_six_saturated_cross_cost hG hNo14 hI hSize ha hR hE hp
    simpa [elevenAnchorRefinedCrossBase, elevenAnchorUniqueCredit, hR, hE, hp, hq] using hc
  · have hc := eleven_anchor_actual_joint_credit hG hNo14 hI hLocal hSize ha
    change elevenAnchorCrossBase R.card p + q ≤ crossContacts (G := G) I R a +
      elevenAnchorUniqueCredit R.card p at hc
    simpa [elevenAnchorRefinedCrossBase, h] using hc

open Classical in
theorem eleven_anchor_actual_refined_base {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
      (privateGroup (G := G) I a).card ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let p := (privateGroup (G := G) I a).card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change elevenAnchorRefinedCrossBase R.card e p ≤ crossContacts (G := G) I R a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  interval_cases hp' : p
  · simp [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase]
  · simp [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase]
  · have hc := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha (show p = 2 from hp')
    simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase] using hc
  · by_cases h : R.card = 6 ∧ e = 6
    · have hc := eleven_anchor_six_saturated_cross_cost hG hNo14 hI hSize ha h.1 h.2 (show p = 3 from hp')
      simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, h.1, h.2] using hc
    · have hc := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha (show p = 3 from hp')
      simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, h] using hc

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenAnchorRefinedSaturatedCost (z e : Nat) : Nat :=
  if z = 6 ∧ e = 6 then 7 else max z (2 * z - 6)

open Classical in
theorem eleven_anchor_actual_refined_numeric_budgets {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let priv := c 1 + 2 * c 2 + 3 * c 3
    z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
      (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
      2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + z ≤
        12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2 := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let priv := c 1 + 2 * c 2 + 3 * c 3
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := fun a => crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
    2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + z ≤
      12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2
  obtain ⟨hz,hcounts,hpriv,hidentity,_⟩ := eleven_anchor_actual_numeric_budgets hG hNo14 hI hLocal hSize
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  change z ≤ ord ∧ 2 * z ≤ ord + ∑ a ∈ I, q a ∧
    2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z at hPhys
  have hJoint := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_refined_joint_credit hG hNo14 hI hLocal hSize ha)
  change (∑ a ∈ I, (elevenAnchorRefinedCrossBase z e (privateGroup (G := G) I a).card + q a)) ≤
    ∑ a ∈ I, (cross a + elevenAnchorUniqueCredit z (privateGroup (G := G) I a).card) at hJoint
  simp only [sum_add_distrib] at hJoint
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorRefinedCrossBase z e),
    eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorUniqueCredit z)] at hJoint
  norm_num only [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, elevenAnchorUniqueCredit] at hJoint
  simp only [and_false, and_true, false_and, true_and, if_true, if_false,
    zero_mul, zero_add, add_zero] at hJoint
  change (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + (∑ a ∈ I, q a) ≤
    (∑ a ∈ I, cross a) + (2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2) at hJoint
  exact ⟨hz,hcounts,hpriv,hidentity,by omega⟩

open Classical in
theorem eleven_anchor_actual_refined_baseline_budget {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ 12 * z := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let cross := fun a => crossContacts (G := G) I R a
  change 2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ 12 * z
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  have hOrd : z ≤ ord := hPhys.1
  have hBudget : 2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z := hPhys.2.2
  have hCosts := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_refined_base hG hNo14 hI hSize ha)
  change (∑ a ∈ I, elevenAnchorRefinedCrossBase z e (privateGroup (G := G) I a).card) ≤
    ∑ a ∈ I, cross a at hCosts
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorRefinedCrossBase z e)] at hCosts
  norm_num only [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase] at hCosts
  simp only [and_false, and_true, false_and, true_and, if_true, if_false,
    zero_mul, zero_add, add_zero] at hCosts
  change (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ ∑ a ∈ I, cross a at hCosts
  omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profile_residue_range (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2) :
    4 ≤ z ∧ z ≤ 6 ∧ 71 ≤ effective ∧ e ≤ 10 := by
  interval_cases z <;> by_cases he : e = 6
  all_goals try subst e
  all_goals simp_all [elevenAnchorResidualEdgeFloor, elevenAnchorRefinedSaturatedCost, Nat.max_def] <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
def elevenAnchorProfiles73 : List (List Nat) := [
    [71, 6, 7, 0, 2, 0, 9],
    [72, 5, 4, 0, 0, 3, 8],
    [72, 5, 4, 0, 1, 1, 9],
    [72, 5, 5, 0, 1, 1, 9],
    [72, 6, 7, 0, 0, 5, 6],
    [72, 6, 7, 0, 1, 3, 7],
    [72, 6, 7, 0, 2, 1, 8],
    [72, 6, 7, 1, 0, 2, 8],
    [72, 6, 7, 1, 1, 0, 9],
    [72, 6, 8, 0, 1, 3, 7],
    [72, 6, 8, 0, 2, 1, 8],
    [73, 4, 2, 0, 0, 2, 9],
    [73, 4, 2, 0, 1, 0, 10],
    [73, 4, 3, 0, 0, 2, 9],
    [73, 4, 3, 0, 1, 0, 10],
    [73, 5, 4, 0, 0, 4, 7],
    [73, 5, 4, 0, 1, 2, 8],
    [73, 5, 4, 0, 2, 0, 9],
    [73, 5, 4, 1, 0, 1, 9],
    [73, 5, 5, 0, 0, 4, 7],
    [73, 5, 5, 0, 1, 2, 8],
    [73, 5, 5, 0, 2, 0, 9],
    [73, 5, 5, 1, 0, 1, 9],
    [73, 5, 6, 0, 0, 4, 7],
    [73, 5, 6, 0, 1, 2, 8],
    [73, 5, 6, 0, 2, 0, 9],
    [73, 5, 7, 0, 2, 0, 9],
    [73, 6, 6, 0, 0, 6, 5],
    [73, 6, 6, 0, 1, 4, 6],
    [73, 6, 6, 0, 2, 2, 7],
    [73, 6, 6, 0, 3, 0, 8],
    [73, 6, 7, 0, 0, 6, 5],
    [73, 6, 7, 0, 1, 4, 6],
    [73, 6, 7, 0, 2, 2, 7],
    [73, 6, 7, 0, 3, 0, 8],
    [73, 6, 7, 1, 0, 3, 7],
    [73, 6, 7, 1, 1, 1, 8],
    [73, 6, 7, 2, 0, 0, 9],
    [73, 6, 8, 0, 0, 6, 5],
    [73, 6, 8, 0, 1, 4, 6],
    [73, 6, 8, 0, 2, 2, 7],
    [73, 6, 8, 0, 3, 0, 8],
    [73, 6, 8, 1, 0, 3, 7],
    [73, 6, 8, 1, 1, 1, 8],
    [73, 6, 8, 2, 0, 0, 9],
    [73, 6, 9, 0, 0, 6, 5],
    [73, 6, 9, 0, 1, 4, 6],
    [73, 6, 9, 0, 2, 2, 7],
    [73, 6, 9, 0, 3, 0, 8],
    [73, 6, 9, 1, 1, 1, 8],
    [73, 6, 10, 0, 2, 2, 7],
    [73, 6, 10, 0, 3, 0, 8]]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case4 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 4) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at * <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case5 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 5) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at * <;> first
      | omega
      | have hc2bound : c2 ≤ 11 := by omega
        interval_cases c2 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6A (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : e = 6) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at * <;> first
      | omega
      | have hc2bound : c2 ≤ 11 := by omega
        interval_cases c2 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7V71 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 7)
    (hbexact : effective = 71) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at * <;> first
      | omega
      | have hc2bound : c2 ≤ 11 := by omega
        interval_cases c2 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7V72 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 7)
    (hbexact : effective = 72) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at *
  all_goals have hc3bound : c3 ≤ 11 := by omega
  all_goals interval_cases c3 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eleven_finite_6_7_73 :
    ∀ a b c : Fin 12,
      let x := a.val
      let y := b.val
      let w := c.val
      let u := 11 - (x+y+w)
      x+y+w ≤ 11 →
      x+2*y+3*w ≤ 50 →
      73+(x+2*y+3*w) = 100 →
      14+3*y+6*w ≤ 72 →
      14+3*y+6*w+6 ≤ 72+2*u+min 2 1*x →
      [73,6,7,u,x,y,w] ∈ elevenAnchorProfiles73 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7V73 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 7)
    (hbexact : effective = 73) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  subst z
  subst e
  subst effective
  norm_num [elevenAnchorResidualEdgeFloor, elevenAnchorRefinedSaturatedCost] at *
  have hc1 : c1 < 12 := by omega
  have hc2 : c2 < 12 := by omega
  have hc3 : c3 < 12 := by omega
  have hc0 : c0 = 11 - (c1 + c2 + c3) := by omega
  have hf := eleven_finite_6_7_73 ⟨c1,hc1⟩ ⟨c2,hc2⟩ ⟨c3,hc3⟩
  norm_num at hf
  rw [hc0]
  exact hf (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E8V71 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 8)
    (hbexact : effective = 71) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at *
  all_goals have hc3bound : c3 ≤ 11 := by omega
  all_goals interval_cases c3 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E8V72 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 8)
    (hbexact : effective = 72) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at *
  all_goals have hc3bound : c3 ≤ 11 := by omega
  all_goals interval_cases c3 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eleven_finite_6_8_73 :
    ∀ a b c : Fin 12,
      let x := a.val
      let y := b.val
      let w := c.val
      let u := 11 - (x+y+w)
      x+y+w ≤ 11 →
      x+2*y+3*w ≤ 50 →
      73+(x+2*y+3*w) = 100 →
      16+3*y+6*w ≤ 72 →
      16+3*y+6*w+6 ≤ 72+2*u+min 2 1*x →
      [73,6,8,u,x,y,w] ∈ elevenAnchorProfiles73 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E8V73 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 8)
    (hbexact : effective = 73) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  subst z
  subst e
  subst effective
  norm_num [elevenAnchorResidualEdgeFloor, elevenAnchorRefinedSaturatedCost] at *
  have hc1 : c1 < 12 := by omega
  have hc2 : c2 < 12 := by omega
  have hc3 : c3 < 12 := by omega
  have hc0 : c0 = 11 - (c1 + c2 + c3) := by omega
  have hf := eleven_finite_6_8_73 ⟨c1,hc1⟩ ⟨c2,hc2⟩ ⟨c3,hc3⟩
  norm_num at hf
  rw [hc0]
  exact hf (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6B2 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : 9 ≤ e) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, hblo, hehi⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  subst z
  interval_cases e <;> interval_cases effective <;>
    norm_num [elevenAnchorProfiles73, elevenAnchorResidualEdgeFloor,
      elevenAnchorRefinedSaturatedCost, Nat.max_def] at *
  all_goals have hc3bound : c3 ≤ 11 := by omega
  all_goals interval_cases c3 <;> omega

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E7 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 7) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨_, _, hlo, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have h : effective = 71 ∨ effective = 72 ∨ effective = 73 := by omega
  rcases h with h | h | h
  · exact eleven_anchor_profiles73_case6E7V71 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E7V72 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E7V73 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6E8 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8)
    (heexact : e = 8) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨_, _, hlo, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have h : effective = 71 ∨ effective = 72 ∨ effective = 73 := by omega
  rcases h with h | h | h
  · exact eleven_anchor_profiles73_case6E8V71 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E8V72 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h
  · exact eleven_anchor_profiles73_case6E8V73 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb heexact h

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6B1 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e)
    (heb : e ≤ 8) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  have h : e = 7 ∨ e = 8 := by omega
  rcases h with h | h
  · exact eleven_anchor_profiles73_case6E7 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb h
  · exact eleven_anchor_profiles73_case6E8 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase heb h

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6B (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6)
    (hecase : 7 ≤ e) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  by_cases h : e ≤ 8
  · exact eleven_anchor_profiles73_case6B1 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase h
  · have h9 : 9 ≤ e := by omega
    exact eleven_anchor_profiles73_case6B2 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hecase h9

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_case6 (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2)
    (hzcase : z = 6) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  by_cases he : e = 6
  · exact eleven_anchor_profiles73_case6A effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase he
  · have hlo : 7 ≤ e := by
      subst z
      norm_num [elevenAnchorResidualEdgeFloor] at hedges
      omega
    exact eleven_anchor_profiles73_case6B effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint hzcase hlo

set_option maxHeartbeats 0 in
theorem eleven_anchor_profiles73_arithmetic (effective z e c0 c1 c2 c3 : Nat)
    (hz : z ≤ 8) (hgroups : c0+c1+c2+c3 = 11)
    (hprivate : c1+2*c2+3*c3 ≤ 56-z)
    (heffective : effective + (c1+2*c2+3*c3) = 2*(56-z)) (hcut : effective ≤ 73)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbase : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 ≤ 12*z)
    (hjoint : 2*e + (z-3)*c2 + elevenAnchorRefinedSaturatedCost z e*c3 + z ≤
      12*z + 2*c0 + min 2 (7-z)*c1 + (if z≤2 then 1 else 0)*c2) :
    [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73 := by
  obtain ⟨hzlo, hzhi, _, _⟩ := eleven_anchor_profile_residue_range effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint
  have hzcase : z = 4 ∨ z = 5 ∨ z = 6 := by omega
  rcases hzcase with h | h | h
  exact eleven_anchor_profiles73_case4 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h
  exact eleven_anchor_profiles73_case5 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h
  exact eleven_anchor_profiles73_case6 effective z e c0 c1 c2 c3 hz hgroups hprivate heffective hcut hedges hbase hjoint h

end Erdos151.SixNinePort
end

section
open Finset
namespace Erdos151.SixNinePort
open Classical in
theorem eleven_anchor_actual_profile_mem_catalogue
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let R := TwelveAnchorFloor.residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    [∑ x ∈ univ \ I, min (bareContacts G I x) 2,
      R.card, (G.induce (R : Set (Fin 67))).edgeFinset.card,
      c 0, c 1, c 2, c 3] ∈ elevenAnchorProfiles73 := by
  let R := TwelveAnchorFloor.residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  obtain ⟨hz,hgroups,hprivate,heffective,hjoint⟩ :=
    eleven_anchor_actual_refined_numeric_budgets hG hNo14 hI hLocal hSize
  have hedges := eleven_anchor_residual_edge_floor hG hNo14 hI hSize
  have hbase := eleven_anchor_actual_refined_baseline_budget hG hNo14 hI hLocal hSize
  exact eleven_anchor_profiles73_arithmetic _ _ _ _ _ _ _
    hz hgroups hprivate heffective hcut hedges hbase hjoint

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_six_one_unique_cross_of_bare_neighbors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a x : Fin 67} {k : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hR : (residue (G := G) I).card = 6)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hBare : ((residue (G := G) I).filter (Bare G x)).card ≤ k) :
    2 ≤ crossContacts (G := G) I (residue (G := G) I) a + k := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, _, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  have hWcard : W.card ≤ 3 := card_le_three_of_independent_one hG (T := W) (by
    intro J hJW hInd
    have hj := hW J hJW hInd
    change P.card + J.card ≤ 2 at hj
    change P.card = 1 at hOne
    omega)
  have hBsub : B ⊆ R.filter (Bare G x) := by
    intro y hy
    obtain ⟨hyT, hyB⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_tenAnchorUntouched.mp hyT).1, hyB⟩
  have hBcard : B.card ≤ k := (card_le_card hBsub).trans hBare
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 6 at hR
  change 2 ≤ crossContacts (G := G) I R a + k
  omega

def elevenSixTenInternallyUnwitnessed (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (a b : Fin 6) : Prop :=
  H.Adj a b ∧ ∀ z : Fin 6, ¬ (H.Adj a z ∧ H.Adj b z)

instance (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (a b : Fin 6) :
    Decidable (elevenSixTenInternallyUnwitnessed H a b) := by
  unfold elevenSixTenInternallyUnwitnessed
  infer_instance

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def ElevenAnchorForcedEdge (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) (x y : Fin 67) : Prop :=
  G.Adj x y ∧ (∃ w ∈ R, G.Adj w x ∧ G.Adj w y) ∧
    ∃ J ⊆ R, J.card = 1 ∧ G.IsIndepSet J ∧ ∀ j ∈ J, ¬ G.Adj x j ∧ ¬ G.Adj y j

open Classical in
theorem eleven_anchor_forced_edge_common {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hForced : ElevenAnchorForcedEdge G (residue (G := G) I) x y) :
    ∃ a ∈ I, G.Adj a x ∧ G.Adj a y := by
  obtain ⟨hxy, ⟨w, _, hwx, hwy⟩, J, hJR, hJSize, hJ, hMiss⟩ := hForced
  by_contra! hNoCommon
  let S := insert x (insert y J)
  have hSR : S ⊆ residue (G := G) I := insert_subset hx (insert_subset hy hJR)
  have hxJ : x ∉ J := fun h => (hMiss x h).2 hxy.symm
  have hyJ : y ∉ J := fun h => (hMiss y h).1 hxy
  have hxNew : x ∉ insert y J := by simp [hxy.ne, hxJ]
  have hySafe : Safe G (insert y J) := safe_insert (safe_of_independent hJ)
    (fun j hj h => (hMiss j hj).2 h.1) (fun u hu v hv h => hJ hu hv h.2.2.ne h.2.2)
  have hsSafe : Safe G S := by
    apply safe_insert hySafe
    · intro z hz hBare
      rcases mem_insert.mp hz with hzEq | hzJ
      · subst z
        exact hBare.2 ⟨w, hwx, hwy⟩
      · exact (hMiss z hzJ).1 hBare.1
    · rintro u hu v hv ⟨hxu, hxv, huv⟩
      rcases mem_insert.mp hu with huEq | huJ
      · subst u
        rcases mem_insert.mp hv with hvEq | hvJ
        · subst v
          exact G.irrefl huv
        · exact (hMiss v hvJ).1 hxv
      · exact (hMiss u huJ).1 hxu
  have hCombined : Safe G (I ∪ S) := by
    refine safe_union_of_no_cross_triangle (safe_of_independent hI) hsSafe ?_ ?_ ?_
    · intro a ha z hz hb
      exact residue_misses_anchors (hSR hz) a ha
        ⟨hb.1.symm, fun ⟨v, hva, hvz⟩ => hb.2 ⟨v, hvz, hva⟩⟩
    · rintro a ha b hb z hz ⟨hab, _, _⟩
      exact hI ha hb hab.ne hab
    · rintro u hu v hv a ha ⟨huv, hua, hva⟩
      simp only [S, mem_insert] at hu hv
      rcases hu with rfl | rfl | hu
      · rcases hv with rfl | rfl | hv
        · exact G.irrefl huv
        · exact hNoCommon a ha hua.symm hva.symm
        · exact (hMiss v hv).1 huv
      · rcases hv with rfl | rfl | hv
        · exact hNoCommon a ha hva.symm hua.symm
        · exact G.irrefl huv
        · exact (hMiss v hv).2 huv
      · rcases hv with rfl | rfl | hv
        · exact (hMiss u hu).1 huv.symm
        · exact (hMiss u hu).2 huv.symm
        · exact hJ hu hv huv.ne huv
  have hDis : Disjoint I S := Finset.disjoint_left.mpr fun u huI huS => (mem_residue.mp (hSR huS)).1 huI
  have hCard := hNo14 _ hCombined
  rw [card_union_of_disjoint hDis, hSize] at hCard
  change 11 + (insert x (insert y J)).card ≤ 13 at hCard
  rw [card_insert_of_notMem hxNew, card_insert_of_notMem hyJ, hJSize] at hCard
  omega

open Classical in
theorem eleven_forced_triangle_two_anchors {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {x y z : Fin 67} (hG : G.CliqueFree 4)
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (hx : x ∈ residue (G := G) I)
    (hy : y ∈ residue (G := G) I) (hz : z ∈ residue (G := G) I)
    (hxy : ElevenAnchorForcedEdge G (residue (G := G) I) x y)
    (hxz : ElevenAnchorForcedEdge G (residue (G := G) I) x z)
    (hyz : G.Adj y z) : 2 ≤ (ordinaryNeighbors (G := G) I x).card := by
  obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hy hxy
  obtain ⟨b, hb, hbx, hbz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hz hxz
  have hab : a ≠ b := by
    intro h
    subst b
    have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz, rfl⟩
    apply hG _
    apply hTri.insert (a := a)
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have haN : a ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨ha, hax.symm⟩
  have hbN : b ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨hb, hbx.symm⟩
  exact one_lt_card.mpr ⟨a, haN, b, hbN, hab⟩

open Classical in
theorem eleven_two_private_forced_triangle_degree
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a x y z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hz : z ∈ residue (G := G) I)
    (hxy : G.Adj x y) (hxz : ElevenAnchorForcedEdge G (residue (G := G) I) x z)
    (hyz : ElevenAnchorForcedEdge G (residue (G := G) I) y z)
    (hax : G.Adj a x) (hay : G.Adj a y) :
    3 ≤ (ordinaryNeighbors (G := G) I x).card ∧
      3 ≤ (ordinaryNeighbors (G := G) I y).card := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let L := R.filter (G.Adj a)
  have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
    (mem_filter.mpr ⟨hx, hax⟩)
  have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
    (mem_filter.mpr ⟨hy, hay⟩)
  obtain ⟨b, hb, hxb, hyb⟩ :=
    (local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hxT hyT hxy.ne).resolve_left
      (fun h => h.2 ⟨a, hax, hay⟩)
  obtain ⟨c, hc, hcx, hcz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hz hxz
  obtain ⟨d, hd, hdy, hdz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hy hz hyz
  have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy, hxz.1, hyz.1, rfl⟩
  have hNotZ (v : Fin 67) (hvx : G.Adj v x) (hvy : G.Adj v y) : ¬ G.Adj v z := by
    intro hvz
    apply hG _
    apply hTri.insert (a := v)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have haZ := hNotZ a hax hay
  have hbZ := hNotZ b hxb.symm hyb.symm
  have hab : a ≠ b := (mem_erase.mp hb).1.symm
  have hac : a ≠ c := fun h => haZ (h.symm ▸ hcz)
  have hbc : b ≠ c := fun h => hbZ (h.symm ▸ hcz)
  have had : a ≠ d := fun h => haZ (h.symm ▸ hdz)
  have hbd : b ≠ d := fun h => hbZ (h.symm ▸ hdz)
  have hThree (v p q r : Fin 67) (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I)
      (hpv : G.Adj p v) (hqv : G.Adj q v) (hrv : G.Adj r v)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
      3 ≤ (ordinaryNeighbors (G := G) I v).card := by
    have hSub : ({p, q, r} : Finset (Fin 67)) ⊆ ordinaryNeighbors (G := G) I v := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_ordinaryNeighbors.mpr ⟨hp, hpv.symm⟩
      · exact mem_ordinaryNeighbors.mpr ⟨hq, hqv.symm⟩
      · exact mem_ordinaryNeighbors.mpr ⟨hr, hrv.symm⟩
    have hc := card_le_card hSub
    simpa [hpq, hpr, hqr] using hc
  exact ⟨hThree x a b c ha (mem_of_mem_erase hb) hc hax hxb.symm hcx hab hac hbc,
    hThree y a b d ha (mem_of_mem_erase hb) hd hay hyb.symm hdy hab had hbd⟩

open Classical in
theorem eleven_six_ordinary_one_excess {R : Finset (Fin 67)} {d : Fin 67 → Nat}
    (hR : R.card = 6) (hLow : ∀ x ∈ R, 2 ≤ d x) (hSum : ∑ x ∈ R, d x ≤ 13)
    {x y : Fin 67} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hX : 3 ≤ d x) (hY : 3 ≤ d y) : False := by
  have hy' : y ∈ R.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hBase := sum_le_sum (s := (R.erase x).erase y)
    (fun z hz => hLow z (mem_of_mem_erase (mem_of_mem_erase hz)))
  simp only [sum_const, smul_eq_mul] at hBase
  have hSplitX := sum_erase_add R d hx
  have hSplitY := sum_erase_add (R.erase x) d hy'
  rw [card_erase_of_mem hy', card_erase_of_mem hx, hR] at hBase
  omega

theorem eleven_forced_edge_symm {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}
    {x y : Fin 67} (h : ElevenAnchorForcedEdge G R x y) : ElevenAnchorForcedEdge G R y x := by
  obtain ⟨hxy, ⟨w, hw, hwx, hwy⟩, J, hJR, hJ, hInd, hMiss⟩ := h
  exact ⟨hxy.symm, ⟨w, hw, hwy, hwx⟩, J, hJR, hJ, hInd,
    fun j hj => ⟨(hMiss j hj).2, (hMiss j hj).1⟩⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset
open scoped BigOperators
private theorem support_count_reindex {V W : Type*} (edges : Finset W) (anchors : Finset V)
    (covers : W → V → Prop) [DecidableRel covers] :
    (∑ e ∈ edges, (anchors.filter (covers e)).card) =
      ∑ a ∈ anchors, (edges.filter (fun e => covers e a)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem forced_edge_support_count {V W : Type*} (edges : Finset W) (small medium : Finset V)
    (covers : W → V → Prop) [DecidableRel covers]
    (hCover : ∀ e ∈ edges,
      (∃ a ∈ small, covers e a) ∨
        (∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers e a ∧ covers e b))
    (hSmall : ∀ a ∈ small, (edges.filter (fun e => covers e a)).card ≤ 2)
    (hMedium : ∀ a ∈ medium, (edges.filter (fun e => covers e a)).card ≤ 1) :
    2 * edges.card ≤ 4 * small.card + medium.card := by
  have hEdge (e : W) (he : e ∈ edges) :
      2 ≤ 2 * (small.filter (covers e)).card + (medium.filter (covers e)).card := by
    rcases hCover e he with ⟨a, ha, hca⟩ | ⟨a, ha, b, hb, hne, hca, hcb⟩
    · have h : 0 < (small.filter (covers e)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hca⟩⟩
      omega
    · have h : 1 < (medium.filter (covers e)).card := one_lt_card.mpr
        ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hne⟩
      omega
  calc
    2 * edges.card = ∑ _e ∈ edges, (2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ edges, (2 * (small.filter (covers e)).card + (medium.filter (covers e)).card) :=
      sum_le_sum hEdge
    _ = (∑ a ∈ small, 2 * (edges.filter (fun e => covers e a)).card) +
          (∑ a ∈ medium, (edges.filter (fun e => covers e a)).card) := by
      rw [sum_add_distrib, ← mul_sum, support_count_reindex edges small covers,
        support_count_reindex edges medium covers, mul_sum]
    _ ≤ (∑ _a ∈ small, (4 : Nat)) + (∑ _a ∈ medium, (1 : Nat)) := by
      apply add_le_add
      · apply sum_le_sum
        intro a ha
        have h := hSmall a ha
        omega
      · exact sum_le_sum hMedium
    _ = 4 * small.card + medium.card := by simp [Nat.mul_comm]

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenSevenGraph : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[24]?.getD #[]))ᶜ

instance : DecidableRel elevenSevenGraph.Adj := by
  unfold elevenSevenGraph
  infer_instance

def elevenSevenCovers (S : Finset (Fin 6)) (e : Fin 6 × Fin 6) : Prop :=
  e.1 ∈ S ∧ e.2 ∈ S

instance (S : Finset (Fin 6)) : DecidablePred (elevenSevenCovers S) := by
  intro e
  unfold elevenSevenCovers
  infer_instance

def elevenSevenTriangleFree (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ (elevenSevenGraph.Adj x y ∧ elevenSevenGraph.Adj x z ∧ elevenSevenGraph.Adj y z)

instance (S : Finset (Fin 6)) : Decidable (elevenSevenTriangleFree S) := by
  unfold elevenSevenTriangleFree
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_three_support_triangle_colors :
    ∀ S : Fin 3 → Finset (Fin 3),
      (∀ i, (S i).card ≤ 2) →
      (∀ x y, x ≠ y → ∃ i, x ∈ S i ∧ y ∈ S i) →
      ∃ color : Fin 3 → Fin 3,
        Function.Injective color ∧ ∀ x i, x ∈ S i ↔ color x ≠ i := by
  decide +kernel

open Classical in
noncomputable def elevenSevenSupport (G : SimpleGraph (Fin 67))
    {R : Finset (Fin 67)} (e : Fin 6 ≃ (R : Set (Fin 67))) (a : Fin 67) : Finset (Fin 6) :=
  univ.filter fun i => G.Adj a (e i).val

open Classical in
theorem eleven_seven_support_card_le_link
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 67) :
    (elevenSevenSupport G e a).card ≤ (tenAnchorLink (G := G) I a).card := by
  apply card_le_card_of_injOn (fun i => (e i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
  · intro i hi j hj hij
    exact e.injective (Subtype.ext hij)

open Classical in
theorem eleven_seven_link_anchor_one_private
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hZero : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 = 0)
    (hTwo : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 = 0)
    {a x : Fin 67} (ha : a ∈ I) (hx : x ∈ residue (G := G) I) (hax : G.Adj a x) :
    (privateGroup (G := G) I a).card = 1 := by
  have hp := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hs := eleven_anchor_private_size_eq hNo14 hI hSize ha
  have hp0 : (privateGroup (G := G) I a).card ≠ 0 := by
    intro h
    have ha0 : elevenAnchorPrivateSize G I a = 0 := Fin.ext (by rw [hs, h]; rfl)
    have hm : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 0) := mem_filter.mpr ⟨ha, ha0⟩
    have hc := card_pos.mpr ⟨a, hm⟩
    change 0 < elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 at hc
    omega
  have hp2 : (privateGroup (G := G) I a).card ≠ 2 := by
    intro h
    have ha2 : elevenAnchorPrivateSize G I a = 2 := Fin.ext (by rw [hs, h]; rfl)
    have hm : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 2) := mem_filter.mpr ⟨ha, ha2⟩
    have hc := card_pos.mpr ⟨a, hm⟩
    change 0 < elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 at hc
    omega
  have hp3 : (privateGroup (G := G) I a).card ≠ 3 := by
    intro h
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2 h)
    have hxLink : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hx, hax⟩
    rw [hEmpty] at hxLink
    simp at hxLink
  omega

end Erdos151.SixNinePort
end

/- The four six-vertex shapes with nine edges -/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenNineGraph (i : Nat) : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i]?.getD #[]))ᶜ

instance (i : Nat) : DecidableRel (elevenNineGraph i).Adj := by
  unfold elevenNineGraph
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_nine_atlas_shapes :
    ∀ i : Fin 38, i.val ∈ elevenResidueAtlasGood6 →
      (elevenNineGraph i.val).edgeFinset.card = 9 →
      i.val = 18 ∨ i.val = 20 ∨ i.val = 28 ∨ i.val = 33 := by
  decide +kernel

open Classical in
theorem eleven_nine_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) :
    ∃ i : Nat, (i = 18 ∨ i = 20 ∨ i = 28 ∨ i = 33) ∧
      ∃ e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y := by
  let R := residue (G := G) I
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 9 at hE
  have hc : Fintype.card (R : Set (Fin 67)) = 6 := by simpa [R] using hR
  let f : Fin 6 ≃ (R : Set (Fin 67)) := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨i, hi, e, hAdj⟩ := eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f
    (show (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 10 by omega)
    atlasLevel6Rows residualAtlasGood6 elevenResidueAtlasGood6 residual_atlas_cover_6
    eleven_residue_atlas_filter6
  let j : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hIso : G.comap j ≃g elevenNineGraph i.val := ⟨Equiv.refl _, by
    intro x y
    exact (hAdj x y).symm⟩
  have hCard : (elevenNineGraph i.val).edgeFinset.card = 9 := by
    rw [← hIso.card_edgeFinset_eq, eleven_anchor_labeled_residue_edges e]
    exact hE
  exact ⟨i.val, eleven_nine_atlas_shapes i hi hCard, e, hAdj⟩

def elevenNineForced (i : Nat) (x y : Fin 6) : Prop :=
  (elevenNineGraph i).Adj x y ∧
    (∃ w : Fin 6, (elevenNineGraph i).Adj w x ∧ (elevenNineGraph i).Adj w y) ∧
    ∃ w : Fin 6, ¬ (elevenNineGraph i).Adj x w ∧ ¬ (elevenNineGraph i).Adj y w

instance (i : Nat) (x y : Fin 6) : Decidable (elevenNineForced i x y) := by
  unfold elevenNineForced
  infer_instance

open Classical in
theorem eleven_nine_physical_forced
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {i : Nat}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y)
    {x y : Fin 6} (h : elevenNineForced i x y) :
    ElevenAnchorForcedEdge G (residue (G := G) I) (e x).val (e y).val := by
  obtain ⟨hxy, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩ := h
  refine ⟨(hAdj x y).mpr hxy,
    ⟨(e z).val, (e z).property, (hAdj z x).mpr hzx, (hAdj z y).mpr hzy⟩,
    {(e w).val}, ?_, by simp, by simp, ?_⟩
  · simpa using (e w).property
  · intro v hv
    have hv' : v = (e w).val := mem_singleton.mp hv
    subst v
    exact ⟨fun h => hwx ((hAdj x w).mp h), fun h => hwy ((hAdj y w).mp h)⟩

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_residue_filter_card
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (P : Fin 67 → Prop) :
    ((univ : Finset (Fin z)).filter fun i => P (f i).1).card =
      ((residue (G := G) I).filter P).card := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let S : Finset (Fin z) := univ.filter fun i => P (f i).1
  have hMap : S.map j = (residue (G := G) I).filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(f i).property, (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hxR, hxP⟩ := mem_filter.mp hx
      let y : (residue (G := G) I : Set (Fin 67)) := ⟨x, hxR⟩
      refine mem_map.mpr ⟨f.symm y, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        simpa [y] using hxP
      · simp [j, y]
  have hc := congrArg Finset.card hMap
  simpa [S] using hc

end Erdos151.SixNinePort
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenNineTwoTriangleLabel (k : Fin 2) : Nat := if k = 0 then 20 else 28

def elevenNineTriangle (k : Fin 2) (side : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then if side = 0 then ![0, 3, 4] else ![1, 2, 5]
  else if side = 0 then ![0, 2, 5] else ![1, 3, 4]

def elevenNineTwoTriangleEdges (k : Fin 2) : Finset (Fin 6 × Fin 6) :=
  if k = 0 then {(0, 3), (0, 4), (3, 4), (1, 2), (1, 5), (2, 5)}
  else {(0, 2), (0, 5), (2, 5), (1, 3), (1, 4), (3, 4)}

def elevenNineTriangleFree (i : Nat) (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ ((elevenNineGraph i).Adj x y ∧ (elevenNineGraph i).Adj x z ∧ (elevenNineGraph i).Adj y z)

instance (i : Nat) (S : Finset (Fin 6)) : Decidable (elevenNineTriangleFree i S) := by
  unfold elevenNineTriangleFree
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_nine_two_triangle_finite :
    (∀ k, ∀ p ∈ elevenNineTwoTriangleEdges k, elevenNineForced (elevenNineTwoTriangleLabel k) p.1 p.2) ∧
    (∀ k, ∀ S : Finset (Fin 6), elevenNineTriangleFree (elevenNineTwoTriangleLabel k) S →
      ((elevenNineTwoTriangleEdges k).filter (elevenSevenCovers S)).card ≤ 2 ∧
      ∀ s, ((univ : Finset (Fin 3)).filter fun x => elevenNineTriangle k s x ∈ S).card ≤ 2) ∧
    (∀ k, ∀ S : Finset (Fin 6), S.card ≤ 2 →
      ((elevenNineTwoTriangleEdges k).filter (elevenSevenCovers S)).card ≤ 1) ∧
    (∀ k s x y, x ≠ y →
      (elevenNineTriangle k s x, elevenNineTriangle k s y) ∈ elevenNineTwoTriangleEdges k ∨
      (elevenNineTriangle k s y, elevenNineTriangle k s x) ∈ elevenNineTwoTriangleEdges k) ∧
    (∀ k v, ∃ s x, elevenNineTriangle k s x = v) := by
  decide +kernel

open Classical in
theorem eleven_nine_support_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {i : Nat} (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (R : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y) (a : Fin 67) :
    elevenNineTriangleFree i (elevenSevenSupport G e a) := by
  intro x hx y hy z hz hTri
  have hTriangle : G.IsNClique 3 ({(e x).val, (e y).val, (e z).val} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨(e x).val, (e y).val, (e z).val,
      (hAdj x y).mpr hTri.1, (hAdj x z).mpr hTri.2.1, (hAdj y z).mpr hTri.2.2, rfl⟩
  apply hG _
  apply hTriangle.insert (a := a)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact (mem_filter.mp hx).2
  · exact (mem_filter.mp hy).2
  · exact (mem_filter.mp hz).2

open Classical in
theorem eleven_nine_two_triangle_support_bound
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj i j) :
    let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
    let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
    12 ≤ 4 * small.card + medium.card := by
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  let covers := fun p a => elevenSevenCovers (elevenSevenSupport G e a) p
  have hClass (a : Fin 67) (ha : a ∈ I) (i : Fin 6) (hai : G.Adj a (e i).val) :
      a ∈ small ∨ a ∈ medium := by
    have hp := eleven_anchor_private_size_le_three hNo14 hI hSize ha
    by_cases hs : (privateGroup (G := G) I a).card ≤ 1
    · exact Or.inl (mem_filter.mpr ⟨ha, hs⟩)
    by_cases hm : (privateGroup (G := G) I a).card = 2
    · exact Or.inr (mem_filter.mpr ⟨ha, hm⟩)
    have hp3 : (privateGroup (G := G) I a).card = 3 := by omega
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2 hp3)
    have hiLink : (e i).val ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨(e i).property, hai⟩
    rw [hEmpty] at hiLink
    simp at hiLink
  have hCover : ∀ p ∈ elevenNineTwoTriangleEdges k, (∃ a ∈ small, covers p a) ∨
      ∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers p a ∧ covers p b := by
    intro p hp
    have hf := eleven_nine_physical_forced e hAdj (eleven_nine_two_triangle_finite.1 k p hp)
    obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e p.1).property (e p.2).property hf
    have haCover : covers p a := ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, mem_filter.mpr ⟨mem_univ _, hay⟩⟩
    rcases hClass a ha p.1 hax with hs | hm
    · exact Or.inl ⟨a, hs, haCover⟩
    · have hp2 : (privateGroup (G := G) I a).card = 2 := (mem_filter.mp hm).2
      have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨(e p.1).property, hax⟩)
      have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨(e p.2).property, hay⟩)
      obtain ⟨b, hb, hxb, hyb⟩ :=
        (local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hxT hyT hf.1.ne).resolve_left
          (fun h => h.2 ⟨a, hax, hay⟩)
      have hbI : b ∈ I := mem_of_mem_erase hb
      have hbCover : covers p b := ⟨mem_filter.mpr ⟨mem_univ _, hxb.symm⟩,
        mem_filter.mpr ⟨mem_univ _, hyb.symm⟩⟩
      rcases hClass b hbI p.1 hxb.symm with hs | hmB
      · exact Or.inl ⟨b, hs, hbCover⟩
      · exact Or.inr ⟨a, hm, b, hmB, (mem_erase.mp hb).1.symm, haCover, hbCover⟩
  have hSmall : ∀ a ∈ small, ((elevenNineTwoTriangleEdges k).filter (fun p => covers p a)).card ≤ 2 := by
    intro a ha
    exact (eleven_nine_two_triangle_finite.2.1 k _ (eleven_nine_support_triangle_free hG e hAdj a)).1
  have hMedium : ∀ a ∈ medium, ((elevenNineTwoTriangleEdges k).filter (fun p => covers p a)).card ≤ 1 := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hc := ((eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 haP)
    exact eleven_nine_two_triangle_finite.2.2.1 k _ ((eleven_seven_support_card_le_link e a).trans hc)
  have h := forced_edge_support_count (elevenNineTwoTriangleEdges k) small medium covers hCover hSmall hMedium
  change 12 ≤ 4 * small.card + medium.card
  fin_cases k <;> norm_num [elevenNineTwoTriangleEdges] at h <;> exact h

open Classical in
theorem eleven_nine_two_triangle_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hG : G.CliqueFree 4)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj i j) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  have hCount := eleven_nine_two_triangle_support_bound hG hNo14 hI hSize k e hAdj
  change 12 ≤ 4 * small.card + medium.card at hCount
  have hSmall : small.card = c 0 + c 1 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p ≤ 1 then 1 else 0)
    norm_num at h
    exact h
  have hMedium : medium.card = c 2 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p = 2 then 1 else 0)
    norm_num at h
    exact h
  rw [hSmall, hMedium] at hCount
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 9, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8
  rcases hProfile with h | h | h | h | h <;> omega

open Classical in
theorem eleven_anchor_three_one_private_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hProf : let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8) :
    ∃ a : Fin 3 ↪ Fin 67,
      (∀ j, a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1) ∧
      ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j := by
  let A := I.filter fun a => elevenAnchorPrivateSize G I a = 1
  have hACard : A.card = 3 := hProf.2.1
  have hAType : Fintype.card (A : Set (Fin 67)) = 3 := by simpa using hACard
  let f : Fin 3 ≃ (A : Set (Fin 67)) := (Fintype.equivFinOfCardEq hAType).symm
  let a : Fin 3 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨a, ?_, ?_⟩
  · intro j
    obtain ⟨hj, hp⟩ := mem_filter.mp (f j).property
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hj
    refine ⟨hj, ?_⟩
    change (privateGroup (G := G) I (f j).val).card = 1
    rw [← hVal, hp]
    rfl
  · intro b hb x hx hbx
    have hp := eleven_seven_link_anchor_one_private hG hNo14 hI hSize hProf.1 hProf.2.2.1 hb hx hbx
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hb
    have hOne : elevenAnchorPrivateSize G I b = 1 := Fin.ext (by rw [hVal, hp]; rfl)
    have hbA : b ∈ A := mem_filter.mpr ⟨hb, hOne⟩
    refine ⟨f.symm ⟨b, hbA⟩, ?_⟩
    simp [a]

open Classical in
theorem eleven_nine_forced_triangle_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {i : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y)
    (a : Fin 3 ↪ Fin 67)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j)
    (t : Fin 3 → Fin 6) (hForced : ∀ x y, x ≠ y → elevenNineForced i (t x) (t y)) :
    ∃ color : Fin 3 → Fin 3, Function.Injective color ∧
      ∀ x j, G.Adj (a j) (e (t x)).val ↔ color x ≠ j := by
  let S := fun j : Fin 3 => (univ : Finset (Fin 3)).filter fun x => G.Adj (a j) (e (t x)).val
  have hSizeS (j : Fin 3) : (S j).card ≤ 2 := by
    by_contra! hn
    have hEq : S j = univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    have hSees (x : Fin 3) : G.Adj (a j) (e (t x)).val :=
      (mem_filter.mp (show x ∈ S j by rw [hEq]; simp)).2
    have hEdge (x y : Fin 3) (hxy : x ≠ y) : G.Adj (e (t x)).val (e (t y)).val :=
      (hAdj (t x) (t y)).mpr (hForced x y hxy).1
    have hTriangle : G.IsNClique 3 ({(e (t 0)).val, (e (t 1)).val, (e (t 2)).val} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨_, _, _, hEdge 0 1 (by decide), hEdge 0 2 (by decide), hEdge 1 2 (by decide), rfl⟩
    apply hG _ (hTriangle.insert (a := a j) ?_)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hSees 0
    · exact hSees 1
    · exact hSees 2
  have hCover (x y : Fin 3) (hxy : x ≠ y) : ∃ j, x ∈ S j ∧ y ∈ S j := by
    have hf := eleven_nine_physical_forced e hAdj (hForced x y hxy)
    obtain ⟨b, hb, hbx, hby⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e (t x)).property (e (t y)).property hf
    obtain ⟨j, rfl⟩ := hAll b hb _ (e (t x)).property hbx
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hbx⟩, mem_filter.mpr ⟨mem_univ _, hby⟩⟩
  obtain ⟨color, hColor, hRel⟩ := eleven_three_support_triangle_colors S hSizeS hCover
  exact ⟨color, hColor, by simpa [S] using hRel⟩

open Classical in
theorem eleven_nine_two_triangle_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj x y)
    (a : Fin 3 ↪ Fin 67)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j) :
    ∃ color : Fin 6 → Fin 3,
      (∀ v j, G.Adj (a j) (e v).val ↔ color v ≠ j) ∧
      ∀ s, Function.Injective (color ∘ elevenNineTriangle k s) := by
  have hForced (s : Fin 2) (x y : Fin 3) (hxy : x ≠ y) :
      elevenNineForced (elevenNineTwoTriangleLabel k) (elevenNineTriangle k s x) (elevenNineTriangle k s y) := by
    rcases eleven_nine_two_triangle_finite.2.2.2.1 k s x y hxy with h | h
    · exact eleven_nine_two_triangle_finite.1 k _ h
    · obtain ⟨hadj, ⟨z, hzy, hzx⟩, w, hwy, hwx⟩ := eleven_nine_two_triangle_finite.1 k _ h
      exact ⟨hadj.symm, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩
  choose colors hInj hColors using fun s => eleven_nine_forced_triangle_colors
    hG hNo14 hI hSize e hAdj a hAll (elevenNineTriangle k s) (hForced s)
  have hMiss (v : Fin 6) : ∃ j : Fin 3, ¬ G.Adj (a j) (e v).val := by
    obtain ⟨s, x, rfl⟩ := eleven_nine_two_triangle_finite.2.2.2.2 k v
    exact ⟨colors s x, fun h => (hColors s x _).mp h rfl⟩
  let color : Fin 6 → Fin 3 := fun v => (hMiss v).choose
  have hColorEq (s : Fin 2) (x : Fin 3) : color (elevenNineTriangle k s x) = colors s x := by
    by_contra hn
    exact (hMiss (elevenNineTriangle k s x)).choose_spec ((hColors s x _).mpr fun h => hn h.symm)
  refine ⟨color, ?_, ?_⟩
  · intro v j
    obtain ⟨s, x, rfl⟩ := eleven_nine_two_triangle_finite.2.2.2.2 k v
    rw [hColorEq]
    exact hColors s x j
  · intro s x y hxy
    change color (elevenNineTriangle k s x) = color (elevenNineTriangle k s y) at hxy
    rw [hColorEq, hColorEq] at hxy
    exact hInj s hxy

end Erdos151.SixNinePort
end

/- The shape with no bare residual edge -/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}
theorem six_residue_vertices_repeat_three_colors
    {R : Finset (Fin 67)} (hR : R.card = 6) (color : Fin 67 → Fin 3) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ color x = color y := by
  classical
  by_contra hNoPair
  have hInj : Set.InjOn color (R : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hne
    exact hNoPair ⟨x, hx, y, hy, hne, hxy⟩
  have hImage : (R.image color).card = R.card := card_image_iff.mpr hInj
  have hLe : (R.image color).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    card_le_card (image_subset_iff.mpr fun _ _ => mem_univ _)
  rw [hImage] at hLe
  norm_num at hLe
  omega

theorem same_color_residue_vertices_nonadjacent
    {R : Finset (Fin 67)} (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    {x y : Fin 67} (hx : x ∈ R) (hy : y ∈ R)
    (hxy : color x = color y) : ¬ G.Adj x y := by
  intro hadj
  obtain ⟨z, hz, hxz, hyz⟩ := hEdgeTriangle x hx y hy hadj
  exact (hTriangle x hx y hy z hz hadj hxz hyz).1 hxy

theorem residue_color_class_independent
    {R : Finset (Fin 67)} (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (c : Fin 3) : G.IsIndepSet (R.filter fun x => color x = c : Finset (Fin 67)) := by
  intro x hx y hy _ hxy
  have hxR := (mem_filter.mp hx).1
  have hyR := (mem_filter.mp hy).1
  exact (same_color_residue_vertices_nonadjacent color hTriangle hEdgeTriangle hxR hyR
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) hxy

theorem eleven_anchor_residue_color_class_card_le_two
    {I R : Finset (Fin 67)} (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin 67))) (hISize : I.card = 11)
    (hIR : Disjoint I R) (hNoBare : ∀ x ∈ R, ∀ a ∈ I, ¬ Bare G x a)
    (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (c : Fin 3) : (R.filter fun x => color x = c).card ≤ 2 := by
  classical
  let C := R.filter fun x => color x = c
  have hC : G.IsIndepSet (C : Set (Fin 67)) :=
    residue_color_class_independent color hTriangle hEdgeTriangle c
  have hSafe : Safe G (I ∪ C) := by
    constructor
    · rintro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      rcases mem_union.mp hx with hxI | hxC
      · rcases mem_union.mp hy with hyI | hyC
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hxI hyI hxy.ne hxy
          · exact hI hxI hyI hxy.ne hxy
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hxI hzI hxz.ne hxz
          · exact hC hyC hzC hyz.ne hyz
      · rcases mem_union.mp hy with hyI | hyC
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hyI hzI hyz.ne hyz
          · exact hC hxC hzC hxz.ne hxz
        · rcases mem_union.mp hz with hzI | hzC
          · exact hC hxC hyC hxy.ne hxy
          · exact hC hxC hyC hxy.ne hxy
    · intro x hx y hy hbare
      rcases mem_union.mp hx with hxI | hxC
      · rcases mem_union.mp hy with hyI | hyC
        · exact hI hxI hyI hbare.1.ne hbare.1
        · apply hNoBare y (mem_filter.mp hyC).1 x hxI
          exact ⟨hbare.1.symm, fun ⟨w, hwa, hwy⟩ => hbare.2 ⟨w, hwy, hwa⟩⟩
      · rcases mem_union.mp hy with hyI | hyC
        · apply hNoBare x (mem_filter.mp hxC).1 y hyI
          exact hbare
        · exact hC hxC hyC hbare.1.ne hbare.1
  have hDis : Disjoint I C := hIR.mono_right (filter_subset _ _)
  have hCap := hNo14 (I ∪ C) hSafe
  rw [card_union_of_disjoint hDis, hISize] at hCap
  have hCcard : C.card ≤ 2 := by omega
  simpa [C] using hCcard

theorem six_residue_has_other_color
    {R : Finset (Fin 67)} (hR : R.card = 6) (color : Fin 67 → Fin 3)
    (hClass : ∀ c, (R.filter fun x => color x = c).card ≤ 2)
    {x : Fin 67} (hx : x ∈ R) :
    ∃ z ∈ R, color z ≠ color x := by
  have hClassX := hClass (color x)
  have hClassXCard : (R.filter fun z => color z = color x).card < R.card := by omega
  have hNotSub : ¬ R ⊆ R.filter fun z => color z = color x := by
    intro hSub
    have hle := card_le_card hSub
    omega
  obtain ⟨z, hzR, hzNot⟩ := not_subset.mp hNotSub
  refine ⟨z, hzR, ?_⟩
  intro hColor
  exact hzNot (mem_filter.mpr ⟨hzR, hColor⟩)

open Classical in
theorem eleven_anchor_six_nine_colored_replacement
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (a : Fin 3 → Fin 67) (color : Fin 67 → Fin 3)
    (haI : ∀ j, a j ∈ I) (haInj : Function.Injective a)
    (hSingleton : ∀ j, (privateGroup (G := G) I (a j)).card = 1)
    (hPattern : ∀ x ∈ residue (G := G) I, ∀ j,
      (G.Adj x (a j) ↔ color x ≠ j))
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I,
      ¬ Bare G x y)
    (hOutside : ∀ x ∈ residue (G := G) I, ∀ b ∈ I,
      (∀ j, a j ≠ b) → ¬ G.Adj x b)
    (hEdgeTriangle : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I,
      G.Adj x y → ∃ z ∈ residue (G := G) I, G.Adj x z ∧ G.Adj y z) : False := by
  let R := residue (G := G) I
  have hThirdLabel (c d : Fin 3) : ∃ j : Fin 3, j ≠ c ∧ j ≠ d := by
    by_contra h
    push_neg at h
    have hSub : (Finset.univ : Finset (Fin 3)) ⊆ {c, d} := by
      intro j hj
      have hjcd : j = c ∨ j = d := by
        by_cases hjc : j = c
        · exact Or.inl hjc
        · exact Or.inr (h j hjc)
      simpa using hjcd
    have hCard := card_le_card hSub
    have hUniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hPair : ({c, d} : Finset (Fin 3)).card ≤ 2 := by
      fin_cases c <;> fin_cases d <;> decide
    omega
  have hRainbow : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z := by
    intro x hx y hy z hz hxy' hxz' hyz'
    have hPairDifferent {u v w : Fin 67} (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
        (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : color u ≠ color v := by
      intro hSame
      obtain ⟨j, hju, hjw⟩ := hThirdLabel (color u) (color w)
      have hAdjU : G.Adj u (a j) := (hPattern u hu j).2 hju.symm
      have hAdjV : G.Adj v (a j) := (hPattern v hv j).2 (by simpa [hSame] using hju.symm)
      have hAdjW : G.Adj w (a j) := (hPattern w hw j).2 hjw.symm
      have hTriangle : G.IsNClique 3 ({u, v, w} : Finset (Fin 67)) :=
        is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
      have hClique4 : G.IsNClique 4 (insert (a j) ({u, v, w} : Finset (Fin 67))) :=
        hTriangle.insert (a := a j) (by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hAdjU.symm
          · exact hAdjV.symm
          · exact hAdjW.symm)
      exact hG _ hClique4
    exact ⟨hPairDifferent hx hy hz hxy' hxz' hyz',
      hPairDifferent hx hz hy hxz' hxy' hyz'.symm,
      hPairDifferent hy hz hx hyz' hxy'.symm hxz'.symm⟩
  have hNoBareRI : ∀ x ∈ R, ∀ b ∈ I, ¬ Bare G x b := by
    intro x hx b hb hbare
    exact residue_misses_anchors hx b hb hbare
  have hClass : ∀ c : Fin 3, (R.filter fun x => color x = c).card ≤ 2 := by
    intro c
    exact eleven_anchor_residue_color_class_card_le_two hNo14 hI hSize
      (disjoint_left.mpr fun x hxI hxR => (mem_residue.mp (by simpa [R] using hxR)).1 hxI)
      hNoBareRI color hRainbow hEdgeTriangle c
  obtain ⟨x, hx, y, hy, hxy, hxyColor⟩ :=
    six_residue_vertices_repeat_three_colors hR color
  obtain ⟨z, hz, hzColor⟩ := six_residue_has_other_color hR color hClass hx
  let J : Finset (Fin 67) := {x, y, z}
  have hxz : x ≠ z := by intro h; subst z; exact hzColor rfl
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hzColor hxyColor.symm
  have hJcard : J.card = 3 := by simp [J, hxy, hxz, hyz]
  have hJsub : J ⊆ R := by
    intro w hw
    simp only [J, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  obtain ⟨e, heX, heZ⟩ := hThirdLabel (color x) (color z)
  let T := privateGroup (G := G) I (a e)
  have hAe : a e ∈ I := haI e
  have hTcard : T.card = 1 := by simpa [T] using hSingleton e
  have hTsub : T ⊆ privateGroup (G := G) I (a e) := by simp [T]
  have hSameXY : ¬ G.Adj x y :=
    same_color_residue_vertices_nonadjacent color hRainbow hEdgeTriangle hx hy hxyColor
  have hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3 := by
    intro K hK hClique
    have hKsub : K ⊆ J := fun w hw => hK hw
    have hKeq : K = J := eq_of_subset_of_card_le hKsub (by rw [hJcard, hClique.2])
    have hxK : x ∈ K := by rw [hKeq]; simp [J]
    have hyK : y ∈ K := by rw [hKeq]; simp [J]
    exact hSameXY (hClique.1 hxK hyK hxy)
  have hWitness : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v →
      ∃ w, G.Adj w u ∧ G.Adj w v := by
    intro u hu v hv huv
    have huR := hJsub hu
    have hvR := hJsub hv
    by_contra hNoWitness
    exact hNoBare u huR v hvR ⟨huv, hNoWitness⟩
  have hMiss : ∀ u ∈ J, ∀ t ∈ T, ¬ G.Adj u t := by
    intro u hu t ht hadj
    have huR := hJsub hu
    have huColor : color u ≠ e := by
      have huCases : u = x ∨ u = y ∨ u = z := by simpa [J] using hu
      rcases huCases with h | h | h
      · subst u; exact heX.symm
      · subst u; simpa [hxyColor] using heX.symm
      · subst u; exact heZ.symm
    have hAnchorAdj : G.Adj u (a e) := (hPattern u huR e).2 huColor
    have hBare := privateGroup_bare ht
    exact hBare.2 ⟨u, hAnchorAdj, hadj⟩
  have hBlocked : ∀ b ∈ I.erase (a e), ∀ u ∈ J, ∀ v ∈ J,
      G.Adj u v → ¬ (G.Adj b u ∧ G.Adj b v) := by
    intro b hb u hu v hv huv hbu
    by_cases hIn : ∃ j : Fin 3, b = a j
    · obtain ⟨j, rfl⟩ := hIn
      have hje : j ≠ e := by
        intro h
        subst j
        exact (mem_erase.mp hb).1 rfl
      have hAdjColor (w : Fin 67) (hw : w ∈ R) :
          G.Adj w (a j) ↔ color w ≠ j := hPattern w hw j
      have huColor : color u ≠ j := (hAdjColor u (hJsub hu)).mp hbu.1.symm
      have hvColor : color v ≠ j := (hAdjColor v (hJsub hv)).mp hbu.2.symm
      have hJcolors : u = x ∨ u = y ∨ u = z := by simpa [J] using hu
      have hKcolors : v = x ∨ v = y ∨ v = z := by simpa [J] using hv
      by_cases hjx : j = color x
      · subst j
        have huNotX : u ≠ x := by intro h; subst u; exact huColor rfl
        have huNotY : u ≠ y := by intro h; subst u; exact huColor hxyColor.symm
        have huZ : u = z := by
          rcases hJcolors with h | h | h
          · exact False.elim (huNotX h)
          · exact False.elim (huNotY h)
          · exact h
        have hvNotX : v ≠ x := by intro h; subst v; exact hvColor rfl
        have hvNotY : v ≠ y := by intro h; subst v; exact hvColor hxyColor.symm
        have hvZ : v = z := by
          rcases hKcolors with h | h | h
          · exact False.elim (hvNotX h)
          · exact False.elim (hvNotY h)
          · exact h
        subst u
        subst v
        exact G.irrefl huv
      · have hjz : j = color z := by
          by_contra h
          have hjxv : j.val ≠ (color x).val := by
            intro hv
            exact hjx (Fin.ext hv)
          have hjzv : j.val ≠ (color z).val := by
            intro hv
            exact h (Fin.ext hv)
          have hexv : e.val ≠ (color x).val := by
            intro hv
            exact heX (Fin.ext hv)
          have hezv : e.val ≠ (color z).val := by
            intro hv
            exact heZ (Fin.ext hv)
          have hjev : j.val ≠ e.val := by
            intro hv
            exact hje (Fin.ext hv)
          omega
        subst j
        have huNotZ : u ≠ z := by intro h; subst u; exact huColor rfl
        have huXY : u = x ∨ u = y := by
          rcases hJcolors with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (huNotZ h)
        have hvNotZ : v ≠ z := by intro h; subst v; exact hvColor rfl
        have hvXY : v = x ∨ v = y := by
          rcases hKcolors with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hvNotZ h)
        rcases huXY with rfl | rfl <;> rcases hvXY with rfl | rfl
        · exact G.irrefl huv
        · exact hSameXY huv
        · exact hSameXY huv.symm
        · exact G.irrefl huv
    · have hNotAnchor : ∀ j : Fin 3, a j ≠ b := by
        intro j hj
        exact hIn ⟨j, hj.symm⟩
      exact (hOutside u (hJsub hu) b (mem_of_mem_erase hb) hNotAnchor) hbu.1.symm
  have hBound := eleven_anchor_witness_replacement_budget
    hNo14 hI hSize hAe hJsub hTsub hTri hWitness hMiss hBlocked
  omega

open Classical in
private theorem eleven_nine_graph28_edge_has_triangle :
    ∀ x y : Fin 6, (elevenNineGraph 28).Adj x y →
      ∃ z : Fin 6, (elevenNineGraph 28).Adj x z ∧ (elevenNineGraph 28).Adj y z := by
  decide +kernel

open Classical in
theorem eleven_nine_no_bare_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph 28).Adj x y) : False := by
  have hProf := eleven_nine_two_triangle_profile hNo14 hG hI hLocal hSize hCut hR hE
    (1 : Fin 2) e (by simpa [elevenNineTwoTriangleLabel] using hAdj)
  obtain ⟨a, ha, hAll⟩ := eleven_anchor_three_one_private_labels hG hNo14 hI hSize hProf
  obtain ⟨color, hColors, _⟩ := eleven_nine_two_triangle_colors hG hNo14 hI hSize
    (1 : Fin 2) e (by simpa [elevenNineTwoTriangleLabel] using hAdj) a hAll
  let R := residue (G := G) I
  let colorR : Fin 67 → Fin 3 := fun x => if hx : x ∈ R then color (e.symm ⟨x, hx⟩) else 0
  have hPattern : ∀ x ∈ R, ∀ j, G.Adj x (a j) ↔ colorR x ≠ j := by
    intro x hx j
    let v := e.symm ⟨x, hx⟩
    have hv : (e v).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have h : G.Adj (e v).val (a j) ↔ color v ≠ j := by
      constructor
      · intro hadj
        exact (hColors v j).mp hadj.symm
      · intro hcolor
        exact ((hColors v j).mpr hcolor).symm
    rw [hv] at h
    simpa [colorR, R, hx, v] using h
  have hOutside : ∀ x ∈ R, ∀ b ∈ I, (∀ j, a j ≠ b) → ¬ G.Adj x b := by
    intro x hx b hb hnot hadj
    obtain ⟨j, hj⟩ := hAll b hb x hx hadj.symm
    exact hnot j hj.symm
  have hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z := by
    intro x hx y hy hxy
    let u := e.symm ⟨x, hx⟩
    let v := e.symm ⟨y, hy⟩
    have hu : (e u).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hv : (e v).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hGraphAdj : (elevenNineGraph 28).Adj u v :=
      (hAdj u v).mp (by simpa [hu, hv] using hxy)
    obtain ⟨w, huw, hvw⟩ := eleven_nine_graph28_edge_has_triangle u v hGraphAdj
    exact ⟨(e w).val, (e w).property, by simpa [hu] using (hAdj u w).mpr huw, by simpa [hv] using (hAdj v w).mpr hvw⟩
  have hNoBare : ∀ x ∈ R, ∀ y ∈ R, ¬ Bare G x y := by
    intro x hx y hy hbare
    obtain ⟨z, hz, hxz, hyz⟩ := hEdgeTriangle x hx y hy hbare.1
    exact hbare.2 ⟨z, hxz.symm, hyz.symm⟩
  have hAnchors : ∀ j, a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1 := by
    intro j
    obtain ⟨hj, hOne⟩ := ha j
    exact ⟨hj, by simpa using hOne⟩
  exact eleven_anchor_six_nine_colored_replacement hG hNo14 hI hSize hR a colorR
    (fun j => (hAnchors j).1) a.injective (fun j => (hAnchors j).2)
    hPattern hNoBare hOutside hEdgeTriangle

end Erdos151.SixNinePort
end

/- The triangular prism -/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
def elevenPrismKeep (color : Fin 6 → Fin 3) : Finset (Fin 3) :=
  if color 1 = 2 ∧ color 2 = 1 then {0} else {1, 2}

def elevenPrismDelete (color : Fin 6 → Fin 3) : Fin 3 :=
  if color 1 = 2 ∧ color 2 = 1 then 1 else 0

def elevenPrismTake (color : Fin 6 → Fin 3) : Finset (Fin 6) :=
  if color 1 = 0 then if color 2 = 1 then {2, 4, 5} else {2, 3, 4}
  else if color 1 = 1 then if color 2 = 0 then {1, 3, 4} else {1, 2, 3}
  else if color 2 = 0 then {1, 3, 5} else {0, 1, 3, 5}

def elevenPrismReplacement (color : Fin 6 → Fin 3) : Prop :=
    elevenPrismDelete color ∉ elevenPrismKeep color ∧
    (elevenPrismKeep color).card + (elevenPrismTake color).card = 5 ∧
    elevenNineTriangleFree 20 (elevenPrismTake color) ∧
    ∀ j ∈ elevenPrismKeep color, ∀ x ∈ elevenPrismTake color, ∀ y ∈ elevenPrismTake color,
      (elevenNineGraph 20).Adj x y → color x = j ∨ color y = j

private def elevenPrismReplacementCheck (color : Fin 6 → Fin 3) : Bool :=
  let A := elevenPrismKeep color
  let J := elevenPrismTake color
  decide (elevenPrismDelete color ∉ A) && decide (A.card + J.card = 5) &&
    decide (elevenNineTriangleFree 20 J) &&
    (List.finRange 3).all fun j => (List.finRange 6).all fun x => (List.finRange 6).all fun y =>
      decide (j ∈ A → x ∈ J → y ∈ J → (elevenNineGraph 20).Adj x y → color x = j ∨ color y = j)

private theorem eleven_prism_check_sound (color : Fin 6 → Fin 3)
    (h : elevenPrismReplacementCheck color = true) : elevenPrismReplacement color := by
  simp only [elevenPrismReplacementCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hDelete, hCard⟩, hTri⟩, hBlock⟩ := h
  refine ⟨hDelete, hCard, hTri, ?_⟩
  intro j hj x hx y hy hxy
  have hj' := List.all_eq_true.mp hBlock j (List.mem_finRange j)
  have hx' := List.all_eq_true.mp hj' x (List.mem_finRange x)
  have hy' := List.all_eq_true.mp hx' y (List.mem_finRange y)
  exact of_decide_eq_true hy' hj hx hy hxy

set_option maxHeartbeats 0 in
private theorem eleven_prism_table : ∀ a b c : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → elevenPrismReplacementCheck ![0, a, b, 1, 2, c] = true := by
  decide +kernel

theorem eleven_prism_replacement_finite (color : Fin 6 → Fin 3)
    (h0 : color 0 = 0) (h3 : color 3 = 1) (h4 : color 4 = 2)
    (h12 : color 1 ≠ color 2) (h15 : color 1 ≠ color 5) (h25 : color 2 ≠ color 5) :
    elevenPrismReplacement color := by
  have hEq : color = ![0, color 1, color 2, 1, 2, color 5] := by
    funext v
    fin_cases v <;> simp [h0, h3, h4]
  rw [hEq]
  exact eleven_prism_check_sound _ (eleven_prism_table (color 1) (color 2) (color 5) h12 h15 h25)

private theorem eleven_three_colors_have_common_anchor : ∀ x y : Fin 3, ∃ j : Fin 3, x ≠ j ∧ y ≠ j := by
  decide +kernel

open Classical in
theorem eleven_nine_ordinary_neighbors_of_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 3 ↪ Fin 67)
    (hA : ∀ j, a j ∈ I)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j)
    (color : Fin 6 → Fin 3) (hColor : ∀ v j, G.Adj (a j) (e v).val ↔ color v ≠ j) (v : Fin 6) :
    ordinaryNeighbors (G := G) I (e v).val = ((univ : Finset (Fin 3)).erase (color v)).map a := by
  ext b
  constructor
  · intro hb
    obtain ⟨hbI, hbAdj⟩ := mem_ordinaryNeighbors.mp hb
    obtain ⟨j, rfl⟩ := hAll b hbI _ (e v).property hbAdj.symm
    exact mem_map.mpr ⟨j, mem_erase.mpr ⟨((hColor v j).mp hbAdj.symm).symm, mem_univ _⟩, rfl⟩
  · intro hb
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact mem_ordinaryNeighbors.mpr ⟨hA j, ((hColor v j).mpr (mem_erase.mp hj).1.symm).symm⟩

open Classical in
theorem eleven_nine_one_private_misses_residue
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hProf : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 3 = 8)
    (hDegree : ∀ x ∈ residue (G := G) I, 2 ≤ (ordinaryNeighbors (G := G) I x).card)
    {b : Fin 67} (hb : b ∈ I) (hbP : (privateGroup (G := G) I b).card = 1) :
    ∀ x ∈ residue (G := G) I, ∀ p ∈ privateGroup (G := G) I b, ¬ G.Adj x p := by
  let R := residue (G := G) I
  let cross := crossContacts (G := G) I R
  let base := fun a => if (privateGroup (G := G) I a).card = 3 then 6 else 0
  have hOrd : 12 ≤ ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card := by
    calc
      12 = ∑ _x ∈ R, 2 := by simp [R, hR]
      _ ≤ _ := sum_le_sum hDegree
  have hPhys := (eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal).2.2
  change 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card +
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) + (∑ a ∈ I, cross a) ≤ 13 * R.card at hPhys
  rw [hR, hE] at hPhys
  have hCross : (∑ a ∈ I, cross a) ≤ 48 := by omega
  have hBase : (∑ a ∈ I, base a) = 48 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p = 3 then 6 else 0)
    simpa [base, hProf] using h
  have hPoint (a : Fin 67) (ha : a ∈ I) : base a ≤ cross a := by
    by_cases hp : (privateGroup (G := G) I a).card = 3
    · have h := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha hp
      change max R.card (2 * R.card - 6) ≤ cross a at h
      rw [hR] at h
      simpa [base, hp] using h
    · simp [base, hp]
  have hSum := sum_le_sum (s := I.erase b) (fun a ha => hPoint a (mem_of_mem_erase ha))
  have hBaseSplit := sum_erase_add _ base hb
  have hCrossSplit := sum_erase_add _ cross hb
  have hBaseB : base b = 0 := by simp [base, hbP]
  have hZero : cross b = 0 := by omega
  intro x hx p hp hxp
  have hn : 1 ≤ ((privateGroup (G := G) I b).filter (G.Adj x)).card :=
    card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
  have hxle : ((privateGroup (G := G) I b).filter (G.Adj x)).card ≤ cross b := by
    unfold cross crossContacts
    exact single_le_sum (f := fun y => ((privateGroup (G := G) I b).filter (G.Adj y)).card)
      (fun _ _ => Nat.zero_le _) hx
  omega

open Classical in
private theorem eleven_nine_private_continuation_bound
    {G : SimpleGraph (Fin 67)} {I A J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hA : A ⊆ I.erase a) (hJsub : J ⊆ residue (G := G) I)
    (hTsub : T ⊆ privateGroup (G := G) I a) (hJ : Safe G J)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ A, ∀ x ∈ J, ∀ y ∈ J, G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    A.card + T.card + J.card ≤ 13 := by
  have hAI : A ⊆ I := hA.trans (erase_subset _ _)
  have hAInd : G.IsIndepSet A := hI.mono (coe_subset.mpr hAI)
  have hTInd : G.IsIndepSet T := (privateGroup_independent I a).mono (coe_subset.mpr hTsub)
  have hBase : Safe G (A ∪ T) := safe_union_of_independent hAInd hTInd
    (fun b hb t ht => privateGroup_pair_compatible b (hA hb) t (hTsub ht))
  have hAnchor (b x : Fin 67) (hb : b ∈ A ∪ T) (hx : x ∈ J) (hbx : G.Adj b x) : b ∈ A :=
    (mem_union.mp hb).resolve_right (fun ht => hMiss x hx b ht hbx.symm)
  have hSafe : Safe G ((A ∪ T) ∪ J) := by
    refine safe_union_of_no_cross_triangle hBase hJ ?_ ?_ ?_
    · intro b hb x hx hbare
      exact residue_misses_anchors (hJsub hx) b (hAI (hAnchor b x hb hx hbare.1))
        ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
    · rintro u hu v hv x hx ⟨huv, hux, hvx⟩
      exact hAInd (hAnchor u x hu hx hux) (hAnchor v x hv hx hvx) huv.ne huv
    · rintro x hx y hy b hb ⟨hxy, hxb, hyb⟩
      exact hBlocked b (hAnchor b x hb hx hxb.symm) x hx y hy hxy ⟨hxb.symm, hyb.symm⟩
  have hAT : Disjoint A T := (privateGroup_disjoint_anchors I a).mono hAI hTsub
  have hAJ : Disjoint (A ∪ T) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hxJ
    rcases mem_union.mp hx with ha | ht
    · exact (mem_residue.mp (hJsub hxJ)).1 (hAI ha)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) (hJsub hxJ) (hTsub ht)
  have hBound := hNo14 _ hSafe
  rwa [card_union_of_disjoint hAJ, card_union_of_disjoint hAT] at hBound

open Classical in
theorem eleven_nine_prism_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph 20).Adj x y) : False := by
  have hProf := eleven_nine_two_triangle_profile hNo14 hG hI hLocal hSize hCut hR hE 0 e hAdj
  obtain ⟨original, hOriginal, hOriginalAll⟩ := eleven_anchor_three_one_private_labels hG hNo14 hI hSize hProf
  obtain ⟨raw, hRaw, hRain⟩ := eleven_nine_two_triangle_colors hG hNo14 hI hSize 0 e hAdj original hOriginalAll
  let f : Fin 3 ≃ Fin 3 := Equiv.ofBijective (raw ∘ elevenNineTriangle 0 0)
    ⟨hRain 0, Finite.surjective_of_injective (hRain 0)⟩
  let a := f.toEmbedding.trans original
  let color : Fin 6 → Fin 3 := f.symm ∘ raw
  have hA (j : Fin 3) : a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1 := hOriginal (f j)
  have hAll (b : Fin 67) (hb : b ∈ I) (x : Fin 67) (hx : x ∈ residue (G := G) I)
      (hbx : G.Adj b x) : ∃ j, b = a j := by
    obtain ⟨j, rfl⟩ := hOriginalAll b hb x hx hbx
    exact ⟨f.symm j, by simp [a]⟩
  have hColor (v : Fin 6) (j : Fin 3) : G.Adj (a j) (e v).val ↔ color v ≠ j := by
    change G.Adj (original (f j)) (e v).val ↔ f.symm (raw v) ≠ j
    rw [hRaw]
    exact not_congr f.symm_apply_eq.symm
  have hFirst (j : Fin 3) : color (elevenNineTriangle 0 0 j) = j := f.symm_apply_apply j
  have hRight : Function.Injective (color ∘ elevenNineTriangle 0 1) := f.symm.injective.comp (hRain 1)
  have h12 : color 1 ≠ color 2 := fun h => (by decide : (0 : Fin 3) ≠ 1) (@hRight 0 1 h)
  have h15 : color 1 ≠ color 5 := fun h => (by decide : (0 : Fin 3) ≠ 2) (@hRight 0 2 h)
  have h25 : color 2 ≠ color 5 := fun h => (by decide : (1 : Fin 3) ≠ 2) (@hRight 1 2 h)
  obtain ⟨hDeleted, hParts, hTri, hBlock⟩ :=
    eleven_prism_replacement_finite color (hFirst 0) (hFirst 1) (hFirst 2) h12 h15 h25
  let d := elevenPrismDelete color
  let B := ((univ : Finset (Fin 3)) \ elevenPrismKeep color).map a
  let A := I \ B
  let P := privateGroup (G := G) I (a d)
  let embed : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let J := (elevenPrismTake color).map embed
  have hB : B ⊆ I := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact (hA j).1
  have hdB : a d ∈ B := mem_map.mpr ⟨d, mem_sdiff.mpr ⟨mem_univ _, hDeleted⟩, rfl⟩
  have hRetain : A ⊆ I.erase (a d) := by
    intro b hb
    obtain ⟨hbI, hbB⟩ := mem_sdiff.mp hb
    exact mem_erase.mpr ⟨fun h => hbB (h.symm ▸ hdB), hbI⟩
  have hJsub : J ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact (e v).property
  have hJ : Safe G J := by
    constructor
    · rintro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      exact hTri u hu v hv w hw ⟨(hAdj u v).mp hxy, (hAdj u w).mp hxz, (hAdj v w).mp hyz⟩
    · intro x hx y hy hBare
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := mem_map.mp hy
      obtain ⟨j, hu, hv⟩ := eleven_three_colors_have_common_anchor (color u) (color v)
      exact hBare.2 ⟨a j, (hColor u j).mpr hu, (hColor v j).mpr hv⟩
  have hDegree (x : Fin 67) (hx : x ∈ residue (G := G) I) :
      2 ≤ (ordinaryNeighbors (G := G) I x).card := by
    obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
    have hv' : (e v).val = x := congrArg Subtype.val hv
    rw [← hv', eleven_nine_ordinary_neighbors_of_colors e a (fun j => (hA j).1) hAll color hColor v]
    simp
  have hMiss : ∀ x ∈ J, ∀ p ∈ P, ¬ G.Adj x p := fun x hx =>
    eleven_nine_one_private_misses_residue hG hNo14 hI hLocal hSize hR hE hProf.2.2.2 hDegree
      (hA d).1 (hA d).2 x (hJsub hx)
  have hBlocked (b : Fin 67) (hb : b ∈ A) (x : Fin 67) (hx : x ∈ J) (y : Fin 67) (hy : y ∈ J)
      (hxy : G.Adj x y) : ¬ (G.Adj b x ∧ G.Adj b y) := by
    intro hBoth
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    obtain ⟨j, rfl⟩ := hAll b (mem_sdiff.mp hb).1 _ (e u).property hBoth.1
    have hj : j ∈ elevenPrismKeep color := by
      by_contra hn
      exact (mem_sdiff.mp hb).2 (mem_map.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hn⟩, rfl⟩)
    rcases hBlock j hj u hu v hv ((hAdj u v).mp hxy) with h | h
    · exact (hColor u j).mp hBoth.1 h
    · exact (hColor v j).mp hBoth.2 h
  have hBound := eleven_nine_private_continuation_bound hNo14 hI hRetain hJsub
    (show P ⊆ privateGroup (G := G) I (a d) from Subset.rfl) hJ hMiss hBlocked
  have hACard := card_sdiff_add_card_eq_card hB
  change A.card + B.card = I.card at hACard
  have hBCard : B.card + (elevenPrismKeep color).card = 3 := by
    simpa [B] using (card_sdiff_add_card_eq_card (subset_univ (elevenPrismKeep color)))
  have hPC : P.card = 1 := (hA d).2
  have hJC : J.card = (elevenPrismTake color).card := card_map _
  omega

end Erdos151.SixNinePort
end

/- The two single-triangle shapes -/

section
namespace Erdos151.SixNinePort.ElevenNineSingle
open Finset SimpleGraph TwelveAnchorFloor
def label (k : Fin 2) : Nat := if k = 0 then 18 else 33

def triangle (k : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then ![1, 3, 4] else ![0, 3, 4]

def possibleBare (k : Fin 2) (x y : Fin 6) : Prop :=
  if k = 0 then ({x, y} : Finset (Fin 6)) = {1, 2}
  else ({x, y} : Finset (Fin 6)) = {1, 5} ∨ ({x, y} : Finset (Fin 6)) = {2, 5}

instance (k : Fin 2) (x y : Fin 6) : Decidable (possibleBare k x y) := by
  unfold possibleBare
  infer_instance

theorem triangle_forced :
    ∀ k x y, x ≠ y → elevenNineForced (label k) (triangle k x) (triangle k y) := by
  decide +kernel

theorem bare_candidates :
    ∀ k x y, elevenSixTenInternallyUnwitnessed (elevenNineGraph (label k)) x y →
      possibleBare k x y := by
  decide +kernel

theorem possible_bare_unique_pair :
    ∀ k x y u v, (elevenNineGraph (label k)).Adj x y →
      possibleBare k x u → possibleBare k y v → u = y ∨ v = x := by
  decide +kernel

theorem bare_candidate_neighbors :
    (∀ x : Fin 6, ((univ : Finset (Fin 6)).filter (possibleBare 0 x)).card ≤ 1) ∧
    (∀ x : Fin 6, x ≠ 5 → ((univ : Finset (Fin 6)).filter (possibleBare 1 x)).card ≤ 1) ∧
    (∀ y : Fin 6, possibleBare 1 5 y → y ∈ ({1, 2} : Finset (Fin 6))) ∧
    (∀ y : Fin 6, ¬ possibleBare 0 0 y) ∧
    (∀ y : Fin 6, possibleBare 1 1 y → y = 5) ∧
    (∀ y : Fin 6, possibleBare 1 2 y → y = 5) := by
  decide +kernel

theorem outside_triangle_33 :
    ∀ x : Fin 6, (∀ j : Fin 3, x ≠ triangle 1 j) → x = 1 ∨ x = 2 ∨ x = 5 := by
  decide +kernel

def support18 (S₀ S₂ S₅ : Finset (Fin 3)) : Fin 6 → Finset (Fin 3) :=
  ![S₀, {1, 2}, S₂, {0, 2}, {0, 1}, S₅]

def support33 (S₁ S₂ S₅ : Finset (Fin 3)) : Fin 6 → Finset (Fin 3) :=
  ![{1, 2}, S₁, S₂, {0, 2}, {0, 1}, S₅]

def coUnique (N : Fin 6 → Finset (Fin 3)) (u : Fin 6) : Prop :=
  ∃ v, v ≠ u ∧ N v = N u

instance (N : Fin 6 → Finset (Fin 3)) (u : Fin 6) : Decidable (coUnique N u) := by
  unfold coUnique
  infer_instance

def candidateTriples : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 3

def linkedTriple (k : Fin 2) (N : Fin 6 → Finset (Fin 3)) : Prop :=
  ∃ a : Fin 3, ∃ J : (candidateTriples : Set (Finset (Fin 6))),
    (∀ x ∈ J.val, a ∈ N x) ∧ elevenNineTriangleFree (label k) J.val ∧
    ∀ x ∈ J.val, ∀ y ∈ J.val, (elevenNineGraph (label k)).Adj x y → N x ∩ N y ⊆ {a}

instance (k : Fin 2) (N : Fin 6 → Finset (Fin 3)) : Decidable (linkedTriple k N) := by
  unfold linkedTriple
  infer_instance

private def nearMasks : Fin 8 → Finset (Fin 3) :=
  ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, univ]

private theorem near_masks_cover : ∀ A : Finset (Fin 3), ∃ i, A = nearMasks i := by
  decide +kernel

private def eighteenTripleClaim (A : Finset (Fin 3)) : Prop :=
    ∀ B C : Finset (Fin 3),
      let N := support18 A B C
      (∀ u, (N u).Nonempty ∧ (N u).card ≤ 2) →
      ((N 0).card = 1 → coUnique N 0) → linkedTriple 0 N

private def thirtyThreeTripleClaim (A : Finset (Fin 3)) : Prop :=
    ∀ B C : Finset (Fin 3),
      let N := support33 A B C
      (∀ u, (N u).Nonempty) → (N 1).card ≤ 2 → (N 2).card ≤ 2 →
      ((N 1).card = 1 → Disjoint (N 1) (N 5) ∨ coUnique N 1) →
      ((N 2).card = 1 → Disjoint (N 2) (N 5) ∨ coUnique N 2) →
      linkedTriple 1 N

private instance (A : Finset (Fin 3)) : Decidable (eighteenTripleClaim A) := by
  unfold eighteenTripleClaim
  infer_instance

private instance (A : Finset (Fin 3)) : Decidable (thirtyThreeTripleClaim A) := by
  unfold thirtyThreeTripleClaim
  infer_instance

set_option maxHeartbeats 0 in
private theorem eighteen_triples_by_mask (i : Fin 8) : eighteenTripleClaim (nearMasks i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem thirty_three_triples_by_mask (i : Fin 8) : thirtyThreeTripleClaim (nearMasks i) := by
  fin_cases i <;> decide +kernel

theorem supports18_linked_triple (A B C : Finset (Fin 3)) :
    let N := support18 A B C
    (∀ u, (N u).Nonempty ∧ (N u).card ≤ 2) →
    ((N 0).card = 1 → coUnique N 0) → linkedTriple 0 N := by
  obtain ⟨i, rfl⟩ := near_masks_cover A
  exact eighteen_triples_by_mask i B C

theorem supports33_linked_triple (A B C : Finset (Fin 3)) :
    let N := support33 A B C
    (∀ u, (N u).Nonempty) → (N 1).card ≤ 2 → (N 2).card ≤ 2 →
    ((N 1).card = 1 → Disjoint (N 1) (N 5) ∨ coUnique N 1) →
    ((N 2).card = 1 → Disjoint (N 2) (N 5) ∨ coUnique N 2) →
    linkedTriple 1 N := by
  obtain ⟨i, rfl⟩ := near_masks_cover A
  exact thirty_three_triples_by_mask i B C

end Erdos151.SixNinePort.ElevenNineSingle
end

section
namespace Erdos151.SixNinePort.ElevenNineSingle
open Finset SimpleGraph TwelveAnchorFloor
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {k : Fin 2}
abbrev R (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) := residue (G := G) I

open Classical in
structure Context (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (k : Fin 2) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  indep : G.IsIndepSet I
  localI : OrdinaryLocal G I
  size : I.card = 11
  residueSize : (R G I).card = 6
  edgeCount : (G.induce (R G I : Set (Fin 67))).edgeFinset.card = 9
  e : Fin 6 ≃ (R G I : Set (Fin 67))
  adj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (label k)).Adj x y

abbrev Context.v (c : Context G I k) (x : Fin 6) : Fin 67 := (c.e x).val

theorem Context.mem (c : Context G I k) (x : Fin 6) : c.v x ∈ R G I := (c.e x).property

theorem Context.inj (c : Context G I k) : Function.Injective c.v :=
  fun _ _ h => c.e.injective (Subtype.ext h)

theorem Context.labelOf (c : Context G I k) {x : Fin 67} (hx : x ∈ R G I) :
    ∃ u, c.v u = x :=
  ⟨c.e.symm ⟨x, hx⟩, congrArg Subtype.val (c.e.apply_symm_apply ⟨x, hx⟩)⟩

abbrev privateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  (privateGroup (G := G) I a).card

abbrev uniques (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  ordinaryUnique (G := G) I (R G I) a

abbrev rowCost (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  crossContacts (G := G) I (R G I) a

abbrev ordinaryCount (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) :=
  (ordinaryNeighbors (G := G) I x).card

abbrev groupCount (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)

def group (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (p : Nat) : Finset (Fin 67) :=
  I.filter (fun a => privateSize G I a = p)

theorem mem_group {p : Nat} {a : Fin 67} :
    a ∈ group G I p ↔ a ∈ I ∧ privateSize G I a = p := mem_filter

theorem Context.group_card (c : Context G I k) (j : Fin 4) :
    (group G I j.val).card = groupCount G I j := by
  congr 1
  ext a
  rw [mem_group, mem_filter]
  refine and_congr_right fun ha => ?_
  change (privateGroup (G := G) I a).card = j.val ↔ _
  rw [← eleven_anchor_private_size_eq c.no14 c.indep c.size ha]
  exact Fin.val_inj

def BareFree (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) : Prop :=
  ∀ y ∈ R G I, ¬ Bare G x y

open Classical in
def deficiency (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) : Prop :=
  privateSize G I a = 1 ∧ (uniques G I a).card = 1 ∧ rowCost G I a = 0

instance (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :
    Decidable (deficiency G I a) := by
  unfold deficiency
  infer_instance

open Classical in
def deficient (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) : Finset (Fin 67) :=
  I.filter (deficiency G I)

open Classical in
abbrev crossTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ I, rowCost G I a

open Classical in
abbrev uniqueTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ I, (uniques G I a).card

open Classical in
abbrev uniqueZero (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ group G I 0, (uniques G I a).card

open Classical in
abbrev ordinaryTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ x ∈ R G I, ordinaryCount G I x

theorem Context.possible (c : Context G I k) {x y : Fin 6}
    (h : Bare G (c.v x) (c.v y)) : possibleBare k x y := by
  apply bare_candidates k x y
  refine ⟨(c.adj x y).mp h.1, ?_⟩
  intro z hz
  exact h.2 ⟨c.v z, (c.adj z x).mpr hz.1.symm, (c.adj z y).mpr hz.2.symm⟩

theorem Context.clean (c : Context G I k) (x : Fin 6)
    (h : ∀ y, ¬ possibleBare k x y) : BareFree G I (c.v x) := by
  intro y hy hBare
  obtain ⟨j, rfl⟩ := c.labelOf hy
  exact h j (c.possible hBare)

open Classical in
private theorem Context.bare_bound (c : Context G I k) (x : Fin 6) :
    ((R G I).filter (Bare G (c.v x))).card ≤ (univ.filter (possibleBare k x)).card := by
  classical
  have h₁ : (univ.filter (fun j : Fin 6 => Bare G (c.v x) (c.v j))).card =
      ((R G I).filter (Bare G (c.v x))).card :=
    eleven_anchor_residue_filter_card c.e (Bare G (c.v x))
  rw [← h₁]
  exact card_le_card fun _ hj => mem_filter.mpr ⟨mem_univ _, c.possible (mem_filter.mp hj).2⟩

open Classical in
theorem Context.bare_bound_off_center (c : Context G I k) (x : Fin 6)
    (h : k = 0 ∨ x ≠ 5) : ((R G I).filter (Bare G (c.v x))).card ≤ 1 := by
  apply (c.bare_bound x).trans
  fin_cases k
  · exact bare_candidate_neighbors.1 x
  · exact bare_candidate_neighbors.2.1 x (h.resolve_left (by decide))

private theorem Context.unique_pair_clean (c : Context G I k) {a x y : Fin 67} (ha : a ∈ I)
    (hx : x ∈ uniques G I a) (hy : y ∈ uniques G I a) (hne : x ≠ y) :
    BareFree G I x ∨ BareFree G I y := by
  classical
  change (∀ u ∈ R G I, ¬ Bare G x u) ∨ (∀ v ∈ R G I, ¬ Bare G y v)
  by_contra! h
  obtain ⟨u, hu, huBare⟩ := h.1
  obtain ⟨v, hv, hvBare⟩ := h.2
  obtain ⟨X, rfl⟩ := c.labelOf (mem_filter.mp hx).1
  obtain ⟨Y, rfl⟩ := c.labelOf (mem_filter.mp hy).1
  obtain ⟨U, rfl⟩ := c.labelOf hu
  obtain ⟨V, rfl⟩ := c.labelOf hv
  have hXY := (c.adj X Y).mp (two_uniques_adjacent c.localI ha hx hy hne)
  rcases possible_bare_unique_pair k X Y U V hXY (c.possible huBare) (c.possible hvBare) with h | h
  · subst U
    exact huBare.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  · subst V
    exact hvBare.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩

theorem Context.one_cross_of_clean (c : Context G I k) {a x : Fin 67}
    (ha : a ∈ I) (hp : privateSize G I a = 1) (hx : x ∈ uniques G I a)
    (hClean : BareFree G I x) : 2 ≤ rowCost G I a := by
  classical
  have hZero : ((R G I).filter (Bare G x)).card ≤ 0 := by
    rw [show (R G I).filter (Bare G x) = ∅ from
      eq_empty_iff_forall_notMem.mpr fun y hy => hClean y (mem_filter.mp hy).1 (mem_filter.mp hy).2]
    simp
  simpa using eleven_six_one_unique_cross_of_bare_neighbors c.fourFree c.no14 c.indep
    c.size ha hp c.residueSize hx hZero

open Classical in
theorem Context.deficiency_shape (c : Context G I k) {a : Fin 67} (ha : a ∈ deficient G I) :
    k = 1 ∧ uniques G I a = {c.v 5} ∧ Bare G (c.v 5) (c.v 1) ∧ Bare G (c.v 5) (c.v 2) := by
  obtain ⟨haI, hp, hq, hc⟩ := mem_filter.mp ha
  obtain ⟨x, hx⟩ := card_eq_one.mp hq
  have hxU : x ∈ uniques G I a := by simp [hx]
  obtain ⟨j, rfl⟩ := c.labelOf (mem_filter.mp hxU).1
  have hB := eleven_six_one_unique_cross_of_bare_neighbors c.fourFree c.no14 c.indep
    c.size haI hp c.residueSize hxU (k := ((R G I).filter (Bare G (c.v j))).card) le_rfl
  change 2 ≤ rowCost G I a + ((R G I).filter (Bare G (c.v j))).card at hB
  have hK : k = 1 := by
    fin_cases k
    · have hDeg := c.bare_bound_off_center j (Or.inl rfl)
      omega
    · rfl
  have hj : j = 5 := by
    by_contra hNe
    have hDeg := c.bare_bound_off_center j (Or.inr hNe)
    omega
  subst j
  have hSub : (R G I).filter (Bare G (c.v 5)) ⊆ {c.v 1, c.v 2} := by
    intro y hy
    obtain ⟨hyR, hBare⟩ := mem_filter.mp hy
    obtain ⟨l, rfl⟩ := c.labelOf hyR
    have h := c.possible hBare
    rw [hK] at h
    rcases mem_insert.mp (bare_candidate_neighbors.2.2.1 l h) with h | h
    · subst l; simp
    · obtain rfl := mem_singleton.mp h
      simp
  have hPair : ({c.v 1, c.v 2} : Finset (Fin 67)).card = 2 :=
    card_pair (fun he => (by decide : (1 : Fin 6) ≠ 2) (c.inj he))
  have hEq := eq_of_subset_of_card_le hSub (by omega)
  have hb (j : Fin 6) (hj : c.v j ∈ ({c.v 1, c.v 2} : Finset (Fin 67))) : Bare G (c.v 5) (c.v j) :=
    (mem_filter.mp (hEq.symm ▸ hj)).2
  exact ⟨hK, hx, hb 1 (by simp), hb 2 (by simp)⟩

open Classical in
theorem Context.deficient_card (c : Context G I k) : (deficient G I).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have hA := (c.deficiency_shape ha).2.1
  have hB := (c.deficiency_shape hb).2.1
  have hAN := (mem_filter.mp (show c.v 5 ∈ uniques G I a by simp [hA])).2
  have hBN := (mem_filter.mp (show c.v 5 ∈ uniques G I b by simp [hB])).2
  exact singleton_inj.mp (hAN.symm.trans hBN)

open Classical in
theorem Context.pointwise (c : Context G I k) {a : Fin 67} (ha : a ∈ I) :
    elevenAnchorCrossBase 6 (privateSize G I a) + (uniques G I a).card ≤ rowCost G I a +
      (if privateSize G I a = 0 then (uniques G I a).card else 0) +
      (if deficiency G I a then 1 else 0) := by
  let p := privateSize G I a
  let q := (uniques G I a).card
  let C := rowCost G I a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three c.no14 c.indep c.size ha
  have hCaps := eleven_anchor_unique_caps c.fourFree c.no14 c.indep c.localI c.size ha
  change p + q ≤ 3 ∧ q ≤ 2 ∧ (p = 2 → q ≤ 1) ∧ (p = 3 → q = 0) at hCaps
  change elevenAnchorCrossBase 6 p + q ≤ C + (if p = 0 then q else 0) +
    (if p = 1 ∧ q = 1 ∧ C = 0 then 1 else 0)
  interval_cases hp' : p
  · simp [elevenAnchorCrossBase]
  · by_cases hq : q ≤ 1
    · by_cases hC : C = 0
      · by_cases hOne : q = 1 <;> simp [elevenAnchorCrossBase, hC, hOne] <;> omega
      · simp [elevenAnchorCrossBase, hC]; omega
    · obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (uniques G I a).card by
        change 1 < q
        omega)
      have hCost : 2 ≤ C := (c.unique_pair_clean ha hx hy hne).elim
        (c.one_cross_of_clean ha hp' hx) (c.one_cross_of_clean ha hp' hy)
      have hq' := hCaps.2.1
      simp [elevenAnchorCrossBase]
      omega
  · have hq := hCaps.2.2.1 rfl
    by_cases hZ : q = 0
    · have hCost := eleven_anchor_size_two_cross_cost c.fourFree c.no14 c.indep c.size ha hp'
      change (R G I).card - 3 ≤ C at hCost
      rw [c.residueSize] at hCost
      simpa [elevenAnchorCrossBase, hZ] using hCost
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hZ)
      have hCost := eleven_anchor_size_two_unique_cross_cost c.no14 c.indep c.size ha hp' hx
      change (R G I).card - 2 ≤ C at hCost
      rw [c.residueSize] at hCost
      simp [elevenAnchorCrossBase]; omega
  · have hCost := eleven_anchor_size_three_cross_cost c.fourFree c.no14 c.indep c.size ha hp'
    change max (R G I).card (2 * (R G I).card - 6) ≤ C at hCost
    rw [c.residueSize] at hCost
    have hq := hCaps.2.2.2 rfl
    simpa [elevenAnchorCrossBase, hq] using hCost

theorem Context.physical_budget (c : Context G I k) :
    12 ≤ ordinaryTotal G I + uniqueTotal G I ∧ ordinaryTotal G I + crossTotal G I ≤ 60 := by
  classical
  have h := eleven_anchor_physical_degree_and_ordinary_budget c.fourFree c.no14 c.localI
  dsimp only at h
  rw [c.residueSize, c.edgeCount] at h
  have hRaw := h.2.2
  change 18 + ordinaryTotal G I + crossTotal G I ≤ 78 at hRaw
  exact ⟨h.2.1, by omega⟩

open Classical in
theorem Context.ledger (c : Context G I k) :
    3 * groupCount G I 2 + 6 * groupCount G I 3 + uniqueTotal G I ≤
      crossTotal G I + uniqueZero G I + (deficient G I).card := by
  have h := sum_le_sum (s := I) (fun a ha => c.pointwise ha)
  simp only [sum_add_distrib, ← sum_filter] at h
  have hBase := eleven_anchor_sum_private_weights c.no14 c.indep c.size (elevenAnchorCrossBase 6)
  norm_num [elevenAnchorCrossBase] at hBase
  change (∑ a ∈ I, elevenAnchorCrossBase 6 (privateSize G I a)) =
    3 * groupCount G I 2 + 6 * groupCount G I 3 at hBase
  change (∑ a ∈ I, elevenAnchorCrossBase 6 (privateSize G I a)) + uniqueTotal G I ≤
    crossTotal G I + uniqueZero G I + ∑ _a ∈ deficient G I, (1 : Nat) at h
  rw [hBase] at h
  simpa using h

open Classical in
theorem Context.unique_zero_bound (c : Context G I k) :
    uniqueZero G I ≤ 2 * groupCount G I 0 := by
  have h := sum_le_sum (s := group G I 0) (g := fun _ => 2)
    fun _ ha => eleven_anchor_unique_le_two c.fourFree c.localI (mem_group.mp ha).1
  change uniqueZero G I ≤ ∑ _a ∈ group G I 0, (2 : Nat) at h
  have hGroup := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hGroup
  simpa [sum_const, Nat.mul_comm, hGroup] using h

open Classical in
theorem Context.clean_unique_has_peer (c : Context G I k) {a x : Fin 67}
    (ha : a ∈ I) (hp : privateSize G I a = 1) (hx : x ∈ uniques G I a)
    (hClean : BareFree G I x)
    (hNoZero : ∀ b ∈ I, privateSize G I b ≠ 0)
    (hBase : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) :
    ∃ y ∈ uniques G I a, y ≠ x := by
  by_contra! hNoPeer
  have hU : uniques G I a = {x} := by
    ext y
    exact ⟨fun hy => mem_singleton.mpr (hNoPeer y hy), fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
  have hCost := c.one_cross_of_clean ha hp hx hClean
  have hRows (b : Fin 67) (hb : b ∈ I) :
      elevenAnchorCrossBase 6 (privateSize G I b) + (uniques G I b).card +
        (if b = a then 1 else 0) ≤ rowCost G I b := by
    by_cases he : b = a
    · subst b
      simpa [elevenAnchorCrossBase, hp, hU] using hCost
    · have hD : ¬ deficiency G I b := fun h => by
        have hmem : b ∈ deficient G I := mem_filter.mpr ⟨hb, h⟩
        simp [hDef] at hmem
      simpa [he, hNoZero b hb, hD] using c.pointwise hb
  have h := sum_le_sum (s := I) hRows
  simp only [sum_add_distrib, ← sum_filter] at h
  have hSum := eleven_anchor_sum_private_weights c.no14 c.indep c.size (elevenAnchorCrossBase 6)
  rw [show (∑ b ∈ I, elevenAnchorCrossBase 6 (privateSize G I b)) = 48 by
    simpa [elevenAnchorCrossBase, hBase] using hSum] at h
  have hFilter : I.filter (· = a) = {a} := by ext b; simp +contextual [ha]
  rw [hFilter] at h
  simp only [sum_singleton] at h
  change 48 + uniqueTotal G I + 1 ≤ crossTotal G I at h
  obtain ⟨hOrd, hBudget⟩ := c.physical_budget
  omega

end
end Erdos151.SixNinePort.ElevenNineSingle
end

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
namespace ElevenNineSingle
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {k : Fin 2}
private theorem Context.forced (c : Context G I k) {x y : Fin 3} (hne : x ≠ y) :
    ElevenAnchorForcedEdge G (R G I) (c.v (triangle k x)) (c.v (triangle k y)) :=
  eleven_nine_physical_forced c.e c.adj (triangle_forced k x y hne)

private theorem Context.triangle_degrees (c : Context G I k) (j : Fin 3) :
    2 ≤ ordinaryCount G I (c.v (triangle k j)) := by
  have h01 := c.forced (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := c.forced (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := c.forced (show (1 : Fin 3) ≠ 2 by decide)
  have step {x y z : Fin 6}
      (hXY : ElevenAnchorForcedEdge G (R G I) (c.v x) (c.v y))
      (hXZ : ElevenAnchorForcedEdge G (R G I) (c.v x) (c.v z))
      (hYZ : G.Adj (c.v y) (c.v z)) :
      2 ≤ ordinaryCount G I (c.v x) :=
    eleven_forced_triangle_two_anchors c.fourFree c.no14 c.indep c.size
      (c.mem x) (c.mem y) (c.mem z) hXY hXZ hYZ
  fin_cases j
  · exact step h01 h02 h12.1
  · exact step (eleven_forced_edge_symm h01) h12 h02.1
  · exact step (eleven_forced_edge_symm h02) (eleven_forced_edge_symm h12) h01.1

open Classical in
private theorem Context.no_zero_of_profile (c : Context G I k) (h0 : groupCount G I 0 = 0) :
    ∀ a ∈ I, privateSize G I a ≠ 0 := by
  have hCount := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hCount
  rw [h0, card_eq_zero] at hCount
  intro a ha hp
  have hMem := (mem_group (G := G) (I := I)).mpr ⟨ha, hp⟩
  simp [hCount] at hMem

open Classical in
private theorem ordinary_sum :
    ordinaryTotal G I + uniqueTotal G I =
      ∑ x ∈ R G I, (ordinaryCount G I x + if ordinaryCount G I x = 1 then 1 else 0) := by
  classical
  change (∑ x ∈ R G I, ordinaryCount G I x) +
    (∑ a ∈ I, (ordinaryUnique (G := G) I (R G I) a).card) = _
  rw [ordinaryUnique_card_sum, sum_add_distrib, ← sum_filter]
  simp [ordinaryCount]

open Classical in
private theorem Context.one_ordinary_excess (c : Context G I k)
    (hOrd : ordinaryTotal G I + uniqueTotal G I ≤ 13) {x y : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hne : x ≠ y)
    (hX : 3 ≤ ordinaryCount G I x) (hY : 3 ≤ ordinaryCount G I y) : False := by
  let D := fun z => ordinaryCount G I z + if ordinaryCount G I z = 1 then 1 else 0
  have hLow (z : Fin 67) (hz : z ∈ R G I) : 2 ≤ D z := by
    obtain ⟨a, ha, hadj⟩ := c.localI.1 z (mem_residue.mp hz).1
    have hPos : 0 < ordinaryCount G I z := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hadj⟩⟩
    dsimp only [D]
    split <;> omega
  have hSum : ∑ z ∈ R G I, D z ≤ 13 := ordinary_sum ▸ hOrd
  exact eleven_six_ordinary_one_excess c.residueSize hLow hSum hx hy hne
    (hX.trans (Nat.le_add_right _ _)) (hY.trans (Nat.le_add_right _ _))

open Classical in
private theorem Context.three_one_private (c : Context G I k)
    (hNoZero : ∀ a ∈ I, privateSize G I a ≠ 0)
    (hOrd : ordinaryTotal G I + uniqueTotal G I ≤ 13) : 3 ≤ groupCount G I 1 := by
  let x := c.v (triangle k 0)
  let y := c.v (triangle k 1)
  let z := c.v (triangle k 2)
  have hx : x ∈ R G I := c.mem _
  have hy : y ∈ R G I := c.mem _
  have hz : z ∈ R G I := c.mem _
  have hxy : ElevenAnchorForcedEdge G (R G I) x y := c.forced (x := 0) (y := 1) (by decide)
  have hxz : ElevenAnchorForcedEdge G (R G I) x z := c.forced (x := 0) (y := 2) (by decide)
  have hyz : ElevenAnchorForcedEdge G (R G I) y z := c.forced (x := 1) (y := 2) (by decide)
  have hOne {u v w : Fin 67} (hu : u ∈ R G I) (hv : v ∈ R G I) (hw : w ∈ R G I)
      (hUV : ElevenAnchorForcedEdge G (R G I) u v)
      (hUW : ElevenAnchorForcedEdge G (R G I) u w)
      (hVW : ElevenAnchorForcedEdge G (R G I) v w) :
      ∃ a ∈ group G I 1, G.Adj a u ∧ G.Adj a v :=
    by
      obtain ⟨a, ha, hau, hav⟩ := eleven_anchor_forced_edge_common c.no14 c.indep c.size hu hv hUV
      have hp := eleven_anchor_private_size_le_three c.no14 c.indep c.size ha
      have hNotTwo (hp2 : privateSize G I a = 2) : False := by
        obtain ⟨hU, hV⟩ := eleven_two_private_forced_triangle_degree c.fourFree c.no14
          c.indep c.size ha hp2 hu hv hw hUV.1 hUW hVW hau hav
        exact c.one_ordinary_excess hOrd hu hv hUV.1.ne hU hV
      have hNotThree (hp3 : privateSize G I a = 3) : False := by
        have hZero := (eleven_anchor_link_caps c.fourFree c.no14 c.indep c.size ha).2.2.2 hp3
        have hPos : 0 < (tenAnchorLink (G := G) I a).card :=
          card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hau⟩⟩
        exact (Nat.ne_of_gt hPos) hZero
      have hp0 := hNoZero a ha
      change privateSize G I a ≤ 3 at hp
      have hp1 : privateSize G I a = 1 := by
        by_cases h2 : privateSize G I a = 2
        · exact (hNotTwo h2).elim
        by_cases h3 : privateSize G I a = 3
        · exact (hNotThree h3).elim
        omega
      exact ⟨a, mem_group.mpr ⟨ha, hp1⟩, hau, hav⟩
  obtain ⟨a, ha, hax, hay⟩ := hOne hx hy hz hxy hxz hyz
  obtain ⟨b, hb, hbx, hbz⟩ := hOne hx hz hy hxz hxy (eleven_forced_edge_symm hyz)
  obtain ⟨d, hd, hdy, hdz⟩ := hOne hy hz hx hyz (eleven_forced_edge_symm hxy)
    (eleven_forced_edge_symm hxz)
  have forbids {a : Fin 67} (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z) : False := by
    have ht : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz.1, rfl⟩
    apply c.fourFree _ (ht.insert (a := a) ?_)
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hab : a ≠ b := fun e => forbids hax hay (e.symm ▸ hbz)
  have had : a ≠ d := fun e => forbids hax hay (e.symm ▸ hdz)
  have hbd : b ≠ d := fun e => forbids hbx (e.symm ▸ hdy) hbz
  have hSub : ({a, b, d} : Finset (Fin 67)) ⊆ group G I 1 :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have hl := card_le_card hSub
  have hc := c.group_card 1
  change (group G I 1).card = groupCount G I 1 at hc
  simpa [hab, had, hbd, hc] using hl

open Classical in
private theorem Context.profile51_impossible (c : Context G I k)
    (h0 : groupCount G I 0 = 1)
    (hBase : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 51) : False := by
  have hB := c.ledger
  have hQ₀ := c.unique_zero_bound
  have hBadC := c.deficient_card
  obtain ⟨hOrd, hBudget⟩ := c.physical_budget
  have hQ₂ : uniqueZero G I = 2 := by omega
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (deficient G I).card by omega)
  obtain ⟨hk, hUB, _, _⟩ := c.deficiency_shape hb
  subst k
  have hC := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hC
  obtain ⟨a, ha⟩ := card_eq_one.mp (hC.trans h0)
  have haG : a ∈ group G I 0 := by rw [ha]; simp
  have haI := (mem_group.mp haG).1
  have hap := (mem_group.mp haG).2
  have hbp := (mem_filter.mp hb).2.1
  have hab : a ≠ b := by
    rintro rfl
    omega
  have hQa : (uniques G I a).card = 2 := by
    change (∑ j ∈ group G I 0, (uniques G I j).card) = 2 at hQ₂
    simpa [ha] using hQ₂
  have hN₅ := (mem_filter.mp (show c.v 5 ∈ uniques G I b by simp [hUB])).2
  have hOnly (x : Fin 6) (hx : c.v x ∈ uniques G I a) : x = 1 ∨ x = 2 := by
    have hN := (mem_filter.mp hx).2
    have hNT (j : Fin 3) : x ≠ triangle 1 j := by
      intro he
      subst x
      have hDeg := c.triangle_degrees j
      change 2 ≤ (ordinaryNeighbors (G := G) I (c.v (triangle 1 j))).card at hDeg
      rw [hN, card_singleton] at hDeg
      omega
    rcases outside_triangle_33 x hNT with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst x
      exact (hab (singleton_inj.mp (hN.symm.trans hN₅))).elim
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp (show 1 < (uniques G I a).card by omega)
  obtain ⟨x, rfl⟩ := c.labelOf (mem_filter.mp hu).1
  obtain ⟨y, rfl⟩ := c.labelOf (mem_filter.mp hv).1
  have hxy := (c.adj x y).mp (two_uniques_adjacent c.localI haI hu hv hne)
  rcases hOnly x hu with rfl | rfl <;> rcases hOnly y hv with rfl | rfl
  · exact hne rfl
  · exact (by decide +kernel : ¬ (elevenNineGraph 33).Adj 1 2) hxy
  · exact (by decide +kernel : ¬ (elevenNineGraph 33).Adj 2 1) hxy
  · exact hne rfl

open Classical in
theorem Context.profile (c : Context G I k)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    groupCount G I 0 = 0 ∧ groupCount G I 1 = 3 ∧ groupCount G I 2 = 0 ∧ groupCount G I 3 = 8 := by
  have hCat := eleven_anchor_actual_profile_mem_catalogue c.fourFree c.no14 c.indep c.localI c.size hCut
  dsimp only at hCat
  rw [c.residueSize, c.edgeCount] at hCat
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 9,
    groupCount G I 0, groupCount G I 1, groupCount G I 2, groupCount G I 3] ∈
    elevenAnchorProfiles73 at hCat
  simp [elevenAnchorProfiles73] at hCat
  have hn51 : ¬ (groupCount G I 0 = 1 ∧ 3 * groupCount G I 2 + 6 * groupCount G I 3 = 51) :=
    fun h => c.profile51_impossible h.1 h.2
  have h0 : groupCount G I 0 = 0 := by
    rcases hCat with h | h | h | h | h <;> omega
  have h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48 := by
    rcases hCat with h | h | h | h | h <;> omega
  have hQ₀ := c.unique_zero_bound
  have hB := c.ledger
  have hBad := c.deficient_card
  have hBudget := c.physical_budget.2
  have hc1 := c.three_one_private (c.no_zero_of_profile h0) (by omega)
  rcases hCat with h | h | h | h | h <;> omega

open Classical in
private def support (c : Context G I k) (a : Fin 3 ↪ Fin 67) (x : Fin 6) : Finset (Fin 3) :=
  univ.filter (fun j => G.Adj (a j) (c.v x))

private theorem mem_support {c : Context G I k} {a : Fin 3 ↪ Fin 67} {x : Fin 6} {j : Fin 3} :
    j ∈ support c a x ↔ G.Adj (a j) (c.v x) := by
  classical
  simp [support]

private def AnchorRange (a : Fin 3 ↪ Fin 67) (I : Finset (Fin 67)) (G : SimpleGraph (Fin 67)) : Prop :=
  ∀ b ∈ I, ∀ v ∈ R G I, G.Adj b v → ∃ j, b = a j

open Classical in
private theorem support_map (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    (ha : ∀ j, a j ∈ I) (hAll : AnchorRange a I G) (x : Fin 6) :
    (support c a x).map a = ordinaryNeighbors (G := G) I (c.v x) := by
  ext b
  constructor
  · intro hb
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact mem_ordinaryNeighbors.mpr ⟨ha j, (mem_support.mp hj).symm⟩
  · intro hb
    obtain ⟨hbI, hxb⟩ := mem_ordinaryNeighbors.mp hb
    obtain ⟨j, rfl⟩ := hAll b hbI _ (c.mem x) hxb.symm
    exact mem_map.mpr ⟨j, mem_support.mpr hxb.symm, rfl⟩

open Classical in
private theorem support_card (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    (ha : ∀ j, a j ∈ I) (hAll : AnchorRange a I G) (x : Fin 6) :
    (support c a x).card = ordinaryCount G I (c.v x) := by
  change (support c a x).card = (ordinaryNeighbors (G := G) I (c.v x)).card
  rw [← support_map c a ha hAll x, card_map]

open Classical in
private theorem Context.no_deficiency_cap (c : Context G I k)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) {x : Fin 67} (hx : x ∈ R G I) : ordinaryCount G I x ≤ 2 := by
  have hQ₀ := c.unique_zero_bound
  have hOrd := c.physical_budget.1
  have hBudget := c.physical_budget.2
  have hB := c.ledger
  rw [hDef, card_empty] at hB
  have hExact : ordinaryTotal G I + uniqueTotal G I = 2 * (R G I).card := by
    rw [c.residueSize]
    omega
  exact ten_anchor_exact_ordinary_contacts_le_two c.localI hExact x hx

open Classical in
private theorem Context.bare_free_singleton_peer (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) {x : Fin 6} (hx : (support c a x).card = 1)
    (hClean : BareFree G I (c.v x)) : coUnique (support c a) x := by
  obtain ⟨j, hj⟩ := card_eq_one.mp hx
  have hX : c.v x ∈ uniques G I (a j) := by
    refine mem_filter.mpr ⟨c.mem x, ?_⟩
    rw [← support_map c a (fun j => (ha j).1) hAll x, hj, map_singleton]
  obtain ⟨y, hy, hyNe⟩ := c.clean_unique_has_peer (ha j).1 (ha j).2 hX hClean
    (c.no_zero_of_profile h0) h48 hDef
  obtain ⟨v, rfl⟩ := c.labelOf (mem_filter.mp hy).1
  have hY : (support c a v).map a = {a j} :=
    (support_map c a (fun j => (ha j).1) hAll v).trans (mem_filter.mp hy).2
  exact ⟨v, fun he => hyNe (congrArg c.v he),
    map_injective a (by simpa [hj] using hY)⟩

private theorem Context.supports_bare_disjoint (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    {x y : Fin 6} (hb : Bare G (c.v x) (c.v y)) :
    Disjoint (support c a x) (support c a y) :=
  Finset.disjoint_left.mpr fun j hjx hjy => hb.2 ⟨a j, mem_support.mp hjx, mem_support.mp hjy⟩

open Classical in
private theorem Context.supports33 (c : Context G I 1)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    {x : Fin 6} (hLeaf : x = 1 ∨ x = 2) :
    (support c a x).card ≤ 2 ∧ ((support c a x).card = 1 →
      Disjoint (support c a x) (support c a 5) ∨ coUnique (support c a) x) := by
  have hEdge {b : Fin 67} (hb : b ∈ deficient G I) : Bare G (c.v 5) (c.v x) := by
    rcases hLeaf with rfl | rfl
    · exact (c.deficiency_shape hb).2.2.1
    · exact (c.deficiency_shape hb).2.2.2
  have hPossible (y : Fin 6) (hy : possibleBare 1 x y) : y = 5 := by
    rcases hLeaf with rfl | rfl
    · exact bare_candidate_neighbors.2.2.2.2.1 y hy
    · exact bare_candidate_neighbors.2.2.2.2.2 y hy
  constructor
  · by_cases hDef : deficient G I = ∅
    · rw [support_card c a (fun j => (ha j).1) hAll]
      exact c.no_deficiency_cap h0 h48 hDef (c.mem x)
    · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hDef
      have hUB := (c.deficiency_shape hb).2.1
      have hU : c.v 5 ∈ uniques G I b := by simp [hUB]
      obtain ⟨j, hj⟩ := hAll b (mem_filter.mp hb).1 _ (c.mem 5) (unique_anchor_contact hU).symm
      have hMiss : j ∉ support c a x := fun hx =>
        (hEdge hb).2 ⟨b, (unique_anchor_contact hU).symm, hj.symm ▸ mem_support.mp hx⟩
      have hSub : support c a x ⊆ (univ : Finset (Fin 3)).erase j :=
        fun l hl => mem_erase.mpr ⟨fun he => hMiss (he ▸ hl), mem_univ _⟩
      simpa using card_le_card hSub
  · intro hx
    by_cases hBare : Bare G (c.v 5) (c.v x)
    · exact Or.inl (c.supports_bare_disjoint a hBare).symm
    · have hDef : deficient G I = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hb => hBare (hEdge hb)
      have hClean : BareFree G I (c.v x) := by
        intro y hy hb
        obtain ⟨j, rfl⟩ := c.labelOf hy
        have hJ := hPossible j (c.possible hb)
        subst j
        exact hBare ⟨hb.1.symm, fun ⟨w, hw5, hwx⟩ => hb.2 ⟨w, hwx, hw5⟩⟩
      exact Or.inr (c.bare_free_singleton_peer a ha hAll h0 h48 hDef hx hClean)

open Classical in
private theorem Context.triple_absurd (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G) (hTriple : linkedTriple k (support c a)) : False := by
  obtain ⟨i, ⟨T, hT⟩, hLink, hTri, hSafe⟩ := hTriple
  have hTCard : T.card = 3 := (mem_powersetCard.mp hT).2
  let emb := c.e.toEmbedding.trans (Function.Embedding.subtype _)
  let J := T.map emb
  let P := privateGroup (G := G) I (a i)
  have hMap (v : Fin 67) (hv : v ∈ J) : ∃ j ∈ T, c.v j = v := mem_map.mp hv
  have hJ : J ⊆ R G I := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hMap v hv
    exact c.mem j
  have hAdj (x : Fin 67) (hx : x ∈ J) : G.Adj (a i) x := by
    obtain ⟨j, hj, rfl⟩ := hMap x hx
    exact mem_support.mp (hLink j hj)
  have hJSafe : Safe G J := by
    constructor
    · intro x hx y hy z hz hh
      obtain ⟨u, hu, rfl⟩ := hMap x hx
      obtain ⟨v, hv, rfl⟩ := hMap y hy
      obtain ⟨w, hw, rfl⟩ := hMap z hz
      exact hTri u hu v hv w hw ⟨(c.adj u v).mp hh.1, (c.adj u w).mp hh.2.1,
        (c.adj v w).mp hh.2.2⟩
    · intro x hx y hy hb
      exact hb.2 ⟨a i, hAdj x hx, hAdj y hy⟩
  have hMiss (x : Fin 67) (hx : x ∈ J) (p : Fin 67) (hp : p ∈ P) : ¬ G.Adj x p :=
    fun hxp => (privateGroup_bare hp).2 ⟨x, (hAdj x hx).symm, hxp⟩
  have hBlocked (b : Fin 67) (hb : b ∈ I.erase (a i)) (x : Fin 67) (hx : x ∈ J)
      (y : Fin 67) (hy : y ∈ J) (hxy : G.Adj x y) : ¬ (G.Adj b x ∧ G.Adj b y) := by
    rintro ⟨hbx, hby⟩
    obtain ⟨u, hu, rfl⟩ := hMap x hx
    obtain ⟨v, hv, rfl⟩ := hMap y hy
    obtain ⟨j, rfl⟩ := hAll b (mem_of_mem_erase hb) _ (c.mem u) hbx
    have hm := hSafe u hu v hv ((c.adj u v).mp hxy)
      (mem_inter.mpr ⟨mem_support.mpr hbx, mem_support.mpr hby⟩)
    exact (ne_of_mem_erase hb) (congrArg a (mem_singleton.mp hm))
  have hBudget := eleven_anchor_safe_replacement_budget c.no14 c.indep c.size (ha i).1
    hJ (show P ⊆ privateGroup (G := G) I (a i) from Subset.rfl) hJSafe hMiss hBlocked
  have hJCard : J.card = 3 := by rw [show J = T.map emb by rfl, card_map, hTCard]
  have hPCard : P.card = 1 := (ha i).2
  omega

open Classical in
private theorem Context.normalized_supports_absurd (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hNorm : ∀ x j, G.Adj (a j) (c.v (triangle k x)) ↔ x ≠ j) : False := by
  let N := support c a
  have hNonempty (x : Fin 6) : (N x).Nonempty := by
    obtain ⟨b, hb, hxb⟩ := c.localI.1 (c.v x) (mem_residue.mp (c.mem x)).1
    obtain ⟨j, rfl⟩ := hAll b hb _ (c.mem x) hxb.symm
    exact ⟨j, mem_support.mpr hxb.symm⟩
  have hS0 : N (triangle k 0) = {1, 2} := by
    ext j
    change j ∈ support c a (triangle k 0) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  have hS1 : N (triangle k 1) = {0, 2} := by
    ext j
    change j ∈ support c a (triangle k 1) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  have hS2 : N (triangle k 2) = {0, 1} := by
    ext j
    change j ∈ support c a (triangle k 2) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  apply c.triple_absurd a ha hAll
  change linkedTriple k N
  fin_cases k
  · have hDef : deficient G I = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hb => (by decide : (0 : Fin 2) ≠ 1) (c.deficiency_shape hb).1
    have hCap (x : Fin 6) : (N x).card ≤ 2 := by
      change (support c a x).card ≤ 2
      rw [support_card c a (fun j => (ha j).1) hAll]
      exact c.no_deficiency_cap h0 h48 hDef (c.mem x)
    have hPeer : (N 0).card = 1 → coUnique N 0 :=
      fun h => c.bare_free_singleton_peer a ha hAll h0 h48 hDef h
        (c.clean 0 bare_candidate_neighbors.2.2.2.1)
    have he : N = support18 (N 0) (N 2) (N 5) := by
      funext x
      fin_cases x
      · rfl
      · exact hS0
      · rfl
      · exact hS1
      · exact hS2
      · rfl
    have hs := supports18_linked_triple (N 0) (N 2) (N 5)
    rw [← he] at hs
    exact hs (fun x => ⟨hNonempty x, hCap x⟩) hPeer
  · have h1 := c.supports33 a ha hAll h0 h48 (Or.inl (rfl : (1 : Fin 6) = 1))
    have h2 := c.supports33 a ha hAll h0 h48 (Or.inr (rfl : (2 : Fin 6) = 2))
    have he : N = support33 (N 1) (N 2) (N 5) := by
      funext x
      fin_cases x
      · exact hS0
      · rfl
      · rfl
      · exact hS1
      · exact hS2
      · rfl
    have hs := supports33_linked_triple (N 1) (N 2) (N 5)
    rw [← he] at hs
    exact hs hNonempty h1.1 h2.1 h1.2 h2.2

open Classical in
theorem Context.excluded (c : Context G I k)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) : False := by
  have hProf := c.profile hCut
  obtain ⟨a, ha, hAll⟩ := eleven_anchor_three_one_private_labels
    c.fourFree c.no14 c.indep c.size hProf
  obtain ⟨colors, hInj, hRel⟩ := eleven_nine_forced_triangle_colors c.fourFree c.no14 c.indep c.size
    c.e c.adj a hAll (triangle k) (triangle_forced k)
  let p := Equiv.ofBijective colors ⟨hInj, Finite.surjective_of_injective hInj⟩
  let b : Fin 3 ↪ Fin 67 := p.toEmbedding.trans a
  have hb (j : Fin 3) : b j ∈ I ∧ privateSize G I (b j) = 1 := ha (colors j)
  have hRange : AnchorRange b I G := by
    intro j hj v hv hadj
    obtain ⟨i, he⟩ := hAll j hj v hv hadj
    refine ⟨p.symm i, ?_⟩
    change j = a (p (p.symm i))
    rwa [p.apply_symm_apply]
  have hColors (x j : Fin 3) : G.Adj (b j) (c.v (triangle k x)) ↔ x ≠ j :=
    (hRel x (colors j)).trans (not_congr ⟨fun he => hInj he, congrArg colors⟩)
  obtain ⟨h0, _, h2, h3⟩ := hProf
  exact c.normalized_supports_absurd b hb hRange h0 (by omega) hColors

end
end ElevenNineSingle
open Classical in
theorem eleven_nine_single_triangle_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (ElevenNineSingle.label k)).Adj x y) :
    False :=
  ElevenNineSingle.Context.excluded ⟨hG, hNo14, hI, hLocal, hSize, hR, hE, e, hAdj⟩ hCut

end Erdos151.SixNinePort
end

/- Exclusion of all four shapes -/

section
namespace Erdos151.SixNinePort
open Finset SimpleGraph TwelveAnchorFloor
open Classical in
theorem eleven_anchor_six_nine_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) : False := by
  obtain ⟨i, hi, e, hAdj⟩ := eleven_nine_residue_labels hG hNo14 hI hSize hR hE
  rcases hi with rfl | rfl | rfl | rfl
  · exact eleven_nine_single_triangle_excluded hG hNo14 hI hLocal hSize hCut hR hE 0 e hAdj
  · exact eleven_nine_prism_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  · exact eleven_nine_no_bare_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  · exact eleven_nine_single_triangle_excluded hG hNo14 hI hLocal hSize hCut hR hE 1 e hAdj

end Erdos151.SixNinePort
end


open Finset SimpleGraph Erdos151.SixNinePort Erdos151.SixNinePort.TwelveAnchorFloor in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  intro G hG hNo14
  dsimp only
  intro I hI hLocal hSize hLow hOrder hEdges
  have bound (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNo14 ⟨S, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hG S).mp hSafe⟩
  let support (x : Fin 67) := I.filter fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
  have hSupport (x : Fin 67) : support x = bareSupport G I x := by
    unfold support bareSupport
    exact Finset.filter_congr fun _ _ => Iff.rfl
  have hR : ((univ \ I).filter fun x => support x = ∅) = residue (G := G) I := by
    unfold Erdos151.SixNinePort.TwelveAnchorFloor.residue
    exact Finset.filter_congr fun x _ => by rw [hSupport]
  have hEff : (∑ x ∈ univ \ I, min (support x).card 2) =
      ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hSupport, card_bareSupport]
  change (∑ x ∈ univ \ I, min (support x).card 2) ≤ 73 at hLow
  change ((univ \ I).filter fun x => support x = ∅).card = 6 at hOrder
  change (G.induce (((univ \ I).filter fun x => support x = ∅) : Set (Fin 67))).edgeFinset.card = 9 at hEdges
  rw [hEff] at hLow
  rw [hR] at hOrder hEdges
  exact eleven_anchor_six_nine_excluded hG bound hI hLocal hSize hLow hOrder hEdges

