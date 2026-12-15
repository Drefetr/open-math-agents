import Order67G11AnchorDouble

/-! A private pair cannot protect all 23 outsiders.

Fix one of the six remaining anchors i. To insert an outsider y missed
by i, replace every other anchor j hitting y by a common bare neighbour
of i and j. The two private neighbours of i are the only possible
obstructions to also inserting y. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I L U : Finset (Fin 67)} {i y : Fin 67}

def privatePair (G : SimpleGraph (Fin 67)) (I L U : Finset (Fin 67)) (i : Fin 67) :=
  (anchorSingle G I L U).filter (Bare G i)

/-- A marked edge to a private neighbour p can only obstruct insertion
if p has another neighbour in I. -/
def protectedBy (G : SimpleGraph (Fin 67)) (I U : Finset (Fin 67)) (i p : Fin 67) :=
  U.filter fun y => G.Adj p y ∧ (Bare G p y ∨ ∃ a ∈ I.erase i, G.Adj a p)

theorem SixAnchor.only_i (s : SixAnchor G I L U) (hi : i ∈ I \ L)
    {p} (hp : p ∈ privatePair G I L U i) {a} (ha : a ∈ I) (ap : Bare G a p) : a = i := by
  obtain ⟨single,ip⟩ := mem_filter.mp hp
  obtain ⟨pu,one⟩ := mem_filter.mp single
  have al : a ∉ L := fun h => s.miss a h p pu ap
  have unique : ((I \ L).filter fun j => Bare G j p).card ≤ 1 := le_of_eq one
  exact card_le_one.mp unique a (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,al⟩,ap⟩)
    i (mem_filter.mpr ⟨hi,ip⟩)

theorem SixAnchor.protected_bound (s : SixAnchor G I L U)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    (hi : i ∈ I \ L) {p} (hp : p ∈ privatePair G I L U i) :
    (protectedBy G I U i p).card ≤ 11 := by
  let Z := protectedBy G I U i p
  have sub : Z ⊆ U := filter_subset _ _
  by_cases near : ∃ a ∈ I.erase i, G.Adj a p
  · obtain ⟨a,ha,ap⟩ := near
    have out (b) (hb : b ∈ I) : b ∉ Z := fun h => disjoint_left.mp s.dis hb (sub h)
    have top : insert i (insert a Z) ⊆ G.neighborFinset p := by
      intro b hb
      rw [mem_neighborFinset]
      rcases mem_insert.mp hb with rfl|h
      · exact (mem_filter.mp hp).2.1.symm
      rcases mem_insert.mp h with rfl|h
      · exact ap.symm
      exact (mem_filter.mp h).2.1
    have ic := (mem_sdiff.mp hi).1
    have ia : i ∉ insert a Z :=
      fun h => (mem_insert.mp h).elim (Ne.symm (mem_erase.mp ha).1) (out i ic)
    have ub := (card_le_card top).trans
      (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 p))
    rw [card_insert_of_notMem ia,card_insert_of_notMem (out _ (mem_of_mem_erase ha))] at ub
    exact (show Z.card ≤ 11 by omega)
  · have bare (z) (hz : z ∈ Z) : Bare G p z := (mem_filter.mp hz).2.2.resolve_right near
    have ind : G.IsIndepSet Z := by
      intro x hx z hz _ e
      exact (bare x hx).2 ⟨z,(bare z hz).1.symm,e.symm⟩
    have left : G.IsIndepSet L := fun _ ha _ hb => s.ind (s.sub ha) (s.sub hb)
    have ub := cap _ (safe_union_of_independent left ind fun a ha z hz => s.miss a ha z (sub hz))
    rw [card_union_of_disjoint ((s.dis.mono_left s.sub).mono_right sub),s.lc] at ub
    exact (show Z.card ≤ 11 by omega)

/-- The anchors other than i with a bare edge to y are replaced one for
one. Their replacements miss y because they share a bare neighbour. -/
theorem SixAnchor.replacements (s : SixAnchor G I L U)
    (cap : ∀ S, Safe G S → S.card ≤ 13) (hi : i ∈ I \ L) (hy : y ∈ U)
    (T : Finset (Fin 67)) (eq : T = (I.erase i).filter (fun a => Bare G a y)) :
    ∃ D : Finset (Fin 67), T.card ≤ D.card ∧ D ⊆ U.filter (Bare G i) ∧
      Disjoint (privatePair G I L U i) D ∧ (∀ z ∈ D, ¬ G.Adj y z) ∧
      ∀ a ∈ I.erase i \ T, ∀ z ∈ D, ¬ Bare G a z := by
  have inT (a) (ha : a ∈ T) : a ∈ I \ L ∧ i ≠ a ∧ Bare G a y := by
    rw [eq] at ha
    obtain ⟨am,ay⟩ := mem_filter.mp ha
    exact ⟨mem_sdiff.mpr ⟨mem_of_mem_erase am,fun al => s.miss a al y hy ay⟩,
      (mem_erase.mp am).1.symm,ay⟩
  let D := (U.filter (Bare G i)).filter fun z => ∃ a ∈ T, Bare G a z
  have covers (a : T) : ∃ z : D, Bare G (a : Fin 67) z := by
    obtain ⟨am,ne,_⟩ := inT a a.property
    obtain ⟨z,zu,iz,az⟩ := s.double cap hi am ne
    exact ⟨⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zu,iz⟩,a,a.property,az⟩⟩,az⟩
  choose f hit using covers
  refine ⟨D,card_le_card_of_injective (f:=f) ?_,filter_subset _ _,?_,?_,?_⟩
  · intro a b h
    obtain ⟨am,ne,_⟩ := inT a a.property
    obtain ⟨bm,ne',_⟩ := inT b b.property
    obtain ⟨zu,iz⟩ := mem_filter.mp (mem_filter.mp (f a).property).1
    have bz := hit b
    rw [← h] at bz
    exact Subtype.ext ((s.pair_only hi am ne zu iz (hit a)
      (mem_sdiff.mp bm).1 bz).resolve_left ne'.symm).symm
  · refine disjoint_left.mpr fun z hp hz => ?_
    obtain ⟨a,at',az⟩ := (mem_filter.mp hz).2
    obtain ⟨am,ne,_⟩ := inT a at'
    exact ne (s.only_i hi hp (mem_sdiff.mp am).1 az).symm
  · intro z hz adj
    obtain ⟨a,at',az⟩ := (mem_filter.mp hz).2
    exact az.2 ⟨y,(inT a at').2.2.1.symm,adj⟩
  · intro a ha z hz az
    obtain ⟨zx,b,bt,bz⟩ := mem_filter.mp hz
    obtain ⟨zu,iz⟩ := mem_filter.mp zx
    obtain ⟨bm,ne,_⟩ := inT b bt
    obtain ⟨ae,an⟩ := mem_sdiff.mp ha
    have same := (s.pair_only hi bm ne zu iz bz (mem_of_mem_erase ae) az).resolve_left
      (mem_erase.mp ae).1
    exact an (same.symm ▸ bt)

#print axioms SixAnchor.protected_bound
#print axioms SixAnchor.replacements
end
end Erdos151.Order67.G11
