import GroupBase
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-!
Interpret the rank and edit tests directly on graphs with old and new
vertices. Edges are unordered two-element finsets. The extension on the sum
type can be an arbitrary graph, including arbitrary new–new adjacency.
-/

namespace Price58.Graph
open Finset Sum
open scoped symmDiff

variable {U I : Type} {C h : ℕ}

/-- Glue together the final old graph, the site graph and the new rows. -/
def extend (K : Graph U) (L : Graph I) (R : I → Finset U) : Graph (U ⊕ I) where
  adj
    | inl x, inl y => K.adj x y
    | inl x, inr j => x ∈ R j
    | inr i, inl y => y ∈ R i
    | inr i, inr j => L.adj i j
  symm := by
    rintro (x | i) (y | j) e
    · exact K.symm e
    · exact e
    · exact e
    · exact L.symm e
  loop := by
    rintro (x | i)
    · exact K.loop x
    · exact L.loop i

variable {K : Graph U} {L : Graph I} {R : I → Finset U}

theorem free_disjSum_iff {t : Finset U} {s : Finset I} :
    (K.extend L R).Free (t.disjSum s) ↔
      L.Free s ∧ K.Free t ∧ ∀ i ∈ s, Disjoint (R i) t := by
  constructor
  · intro free
    refine ⟨fun i hi j hj => free (inr i) (by simp [hi]) (inr j) (by simp [hj]),
      fun x hx y hy => free (inl x) (by simp [hx]) (inl y) (by simp [hy]), ?_⟩
    intro i hi
    exact disjoint_left.mpr fun x hx ht =>
      free (inr i) (by simp [hi]) (inl x) (by simp [ht]) hx
  · rintro ⟨a,b,d⟩ (x | i) hx (y | j) hy e <;>
      simp only [inl_mem_disjSum, inr_mem_disjSum] at hx hy
    · exact b x hx y hy e
    · exact disjoint_left.mp (d j hy) e hx
    · exact disjoint_left.mp (d i hx) e hy
    · exact a i hx j hy e

/-- The rank test quantifies over all independent sets of the final graph. -/
theorem extension_iff :
    K.Extension C L R ↔ (K.extend L R).TriangleFree ∧ (K.extend L R).Cap C := by
  constructor
  · intro e
    constructor
    · rintro (x | i) (y | j) (z | k) a b c
      · exact e.old a b c
      · exact e.rows k x b y c a
      · exact e.rows j x a z c b
      · exact disjoint_left.mp (e.apart j k c) a b
      · exact e.rows i y a z b c
      · exact disjoint_left.mp (e.apart i k b) a c
      · exact disjoint_left.mp (e.apart i j a) b c
      · exact e.sites a b c
    · intro u free
      have decomp := @toLeft_disjSum_toRight U I u
      rw [← decomp] at free
      obtain ⟨a,b,d⟩ := free_disjSum_iff.mp free
      rw [← decomp, card_disjSum, Nat.add_comm]
      exact e.rank _ _ a b d
  · rintro ⟨tri,cap⟩
    refine ⟨fun {x y z} => @tri (inl x) (inl y) (inl z),
      fun {i j k} => @tri (inr i) (inr j) (inr k), ?_, ?_, ?_⟩
    · intro i x hx y hy
      exact @tri (inr i) (inl x) (inl y) hx hy
    · intro i j a
      exact disjoint_left.mpr fun x hx hy => @tri (inl x) (inr i) (inr j) hx hy a
    · intro s t a b d
      rw [Nat.add_comm, ← card_disjSum]
      exact cap _ (free_disjSum_iff.mpr ⟨a,b,d⟩)

def oldPart (G : Graph (U ⊕ I)) : Graph U where
  adj x y := G.adj (inl x) (inl y)
  symm := G.symm
  loop x := G.loop (inl x)

def sitePart (G : Graph (U ⊕ I)) : Graph I where
  adj i j := G.adj (inr i) (inr j)
  symm := G.symm
  loop i := G.loop (inr i)

variable [Fintype U]

noncomputable def crossRow (G : Graph (U ⊕ I)) (i : I) : Finset U := by
  classical
  exact univ.filter fun x => G.adj (inr i) (inl x)

/-- The presentation by rows omits no graphs. -/
theorem extend_parts (G : Graph (U ⊕ I)) :
    G.oldPart.extend G.sitePart G.crossRow = G := by
  have ext {A B : Graph (U ⊕ I)} (e : A.adj = B.adj) : A = B := by
    cases A
    cases B
    congr
  apply ext
  funext x y
  apply propext
  cases x <;> cases y
  · rfl
  · simp only [extend, crossRow, mem_filter, mem_univ, true_and]
    exact ⟨G.symm, G.symm⟩
  · simp [extend, crossRow]
  · rfl

section Edits
variable [DecidableEq U] {H : Graph U}

private def unordered (p : U × U) : Finset U := {p.1,p.2}

omit [Fintype U] in
private theorem unordered_eq {x y u v : U} :
    unordered (x,y) = unordered (u,v) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold unordered
  rw [← Finset.coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]

/-- One copy of each edge, irrespective of orientation. -/
noncomputable def edgeSet (H : Graph U) : Finset (Finset U) := by
  classical
  exact (univ.filter fun p : U × U => H.adj p.1 p.2).image unordered

@[simp] theorem pair_mem_edgeSet {x y : U} : ({x,y} : Finset U) ∈ H.edgeSet ↔ H.adj x y := by
  classical
  unfold edgeSet
  constructor
  · intro mem
    obtain ⟨⟨u,v⟩,huv,e⟩ := mem_image.mp mem
    have a : H.adj u v := (mem_filter.mp huv).2
    rcases unordered_eq.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact a
    · exact H.symm a
  · intro a
    exact mem_image_of_mem unordered (a := (x,y)) (mem_filter.mpr ⟨mem_univ _,a⟩)

private theorem has_pair {s : Finset U} (m : s ∈ H.edgeSet ∆ K.edgeSet) :
    ∃ p : U × U, unordered p = s := by
  have pair (G : Graph U) (e : s ∈ G.edgeSet) : ∃ p : U × U, unordered p = s := by
    obtain ⟨p,_,eq⟩ := mem_image.mp e
    exact ⟨p,eq⟩
  rcases mem_symmDiff.mp m with ⟨a,_⟩ | ⟨a,_⟩
  · exact pair H a
  · exact pair K a

private theorem covers_iff {E : Finset (U × U)} :
    H.Covers K E ↔ H.edgeSet ∆ K.edgeSet ⊆ E.image unordered := by
  constructor
  · intro cover s hs
    obtain ⟨⟨x,y⟩,rfl⟩ := has_pair hs
    by_cases a : (x,y) ∈ E
    · exact mem_image_of_mem unordered a
    by_cases b : (y,x) ∈ E
    · exact mem_image.mpr ⟨_,b,unordered_eq.mpr (.inr ⟨rfl,rfl⟩)⟩
    have same := cover x y a b
    change ({x,y} : Finset U) ∈ _ at hs
    simp only [mem_symmDiff, pair_mem_edgeSet] at hs
    tauto
  · intro sub x y a b
    by_contra ne
    have ch : ({x,y} : Finset U) ∈ H.edgeSet ∆ K.edgeSet := by
      simp only [mem_symmDiff, pair_mem_edgeSet]
      tauto
    obtain ⟨⟨u,v⟩,mem,e⟩ := mem_image.mp (sub ch)
    rcases unordered_eq.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact a mem
    · exact b mem

/-- Covering lists charge exactly the minimum number of changed unordered
pairs, including simultaneous insertions and deletions. -/
theorem affordable_iff : H.Affordable K h ↔ (H.edgeSet ∆ K.edgeSet).card ≤ h := by
  constructor
  · rintro ⟨E,bound,cover⟩
    exact (card_le_card (covers_iff.mp cover)).trans (card_image_le.trans bound)
  · intro bound
    let changes := H.edgeSet ∆ K.edgeSet
    let pick (p : ↥changes) := (has_pair p.property).choose
    refine ⟨changes.attach.image pick, card_image_le.trans (by rwa [card_attach]),
      covers_iff.mpr ?_⟩
    intro s hs
    exact mem_image.mpr ⟨_, mem_image_of_mem pick (mem_attach _ ⟨s,hs⟩),
      (has_pair hs).choose_spec⟩

/-- At any budget and any number of sites, equivalence of the row criterion
and existence of an actual final graph with that many affordable edits. -/
theorem repair_iff (H : Graph U) (I : Type) (C h : ℕ) :
    (∃ (K : Graph U) (L : Graph I) (R : I → Finset U),
      H.Affordable K h ∧ K.Extension C L R) ↔
    ∃ G : Graph (U ⊕ I), (H.edgeSet ∆ G.oldPart.edgeSet).card ≤ h ∧
      G.TriangleFree ∧ G.Cap C := by
  constructor
  · rintro ⟨K,L,R,a,e⟩
    exact ⟨K.extend L R, affordable_iff.mp a, extension_iff.mp e⟩
  · rintro ⟨G,b,tri,cap⟩
    refine ⟨G.oldPart,G.sitePart,G.crossRow,affordable_iff.mpr b,extension_iff.mpr ?_⟩
    rw [extend_parts]
    exact ⟨tri,cap⟩

end Edits
end Price58.Graph
