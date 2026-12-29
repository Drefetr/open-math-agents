import GroupChoice

namespace Price58
open Finset

/-- Exactly the pair 0,1 is joined. Site 2 will use the star row. -/
def triple : Graph (Fin 3) where
  adj i j := i ≠ 2 ∧ j ≠ 2 ∧ i ≠ j
  symm h := ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  loop _ h := h.2.2 rfl

theorem triple_tri : triple.TriangleFree := by
  intro i j k
  simp only [triple]
  omega

theorem other_sites {s : Finset (Fin 3)} (h : triple.Free s) :
    (s.erase 2).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ne,mi⟩ := mem_erase.mp hi
  obtain ⟨nf,mj⟩ := mem_erase.mp hj
  exact by_contra fun e => h i mi j mj ⟨ne,nf,e⟩

theorem triple_size {s : Finset (Fin 3)} (h : triple.Free s) : s.card ≤ 2 := by
  have le := other_sites h
  by_cases hs : 2 ∈ s
  · have := card_erase_add_one hs
    omega
  · rw [erase_eq_of_notMem hs] at le
    omega

namespace StarChoice
variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ}
    {D : Design V h} {P : Grouped D U C} (w : StarChoice P)

def leaves := D.S.image w.l
def points := insert w.c w.leaves

def erased : Graph U where
  adj x y := P.H.adj x y ∧ ¬ (x = w.c ∧ y ∈ w.leaves) ∧ ¬ (y = w.c ∧ x ∈ w.leaves)
  symm h := ⟨P.H.symm h.1,h.2.2,h.2.1⟩
  loop _ h := P.H.loop _ h.1

def rows (i : Fin 3) : Finset U :=
  if i = 2 then w.points else if i = 0 then D.S.image w.p else D.S.image w.q

theorem erasures : P.H.Affordable w.erased D.S.card := by
  refine ⟨w.leaves.image (fun x => (w.c,x)),card_image_le.trans card_image_le,?_⟩
  intro x y a b
  refine ⟨fun e => ⟨e,?_,?_⟩, fun e => e.1⟩
  · rintro ⟨rfl,m⟩
    exact a (mem_image_of_mem _ m)
  · rintro ⟨rfl,m⟩
    exact b (mem_image_of_mem _ m)

theorem erased_free {s : Finset U} (hs : P.H.Free s) : w.erased.Free s :=
  fun i hi j hj e => hs i hi j hj e.1

theorem star_free : w.erased.Free w.points := by
  intro i hi j hj e
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact P.H.loop _ e.1
  · exact e.2.1 ⟨rfl,hj⟩
  · exact e.2.2 ⟨rfl,hi⟩
  · exact P.selectors_free w.l w.hl i hi j hj e.1

theorem row_free (i : Fin 3) : w.erased.Free (w.rows i) := by
  unfold rows
  split
  · exact w.star_free
  split
  · exact w.erased_free (P.selectors_free w.p w.hp)
  · exact w.erased_free (P.selectors_free w.q w.hq)

theorem apart (i j : Fin 3) (adj : triple.adj i j) : Disjoint (w.rows i) (w.rows j) := by
  obtain ⟨a,b,n⟩ := adj
  have dis := P.selectors_apart w.p w.q w.hp w.hq w.pq
  simp only [rows, if_neg a, if_neg b]
  split <;> split
  · omega
  · exact dis
  · exact dis.symm
  · omega

end StarChoice
end Price58
