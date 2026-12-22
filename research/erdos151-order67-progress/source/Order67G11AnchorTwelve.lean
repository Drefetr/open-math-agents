import Order67G11AnchorPrivate
import Order67G11AnchorRoot

/-! A pair of private neighbours protects at most 22 vertices. The six
low spokes would require the same pair to protect all 23 other outsiders. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {I L U : Finset (Fin 67)} {i y : Fin 67}

theorem SixAnchor.cover (s : SixAnchor G I L U)
    (cap : ∀ S, Safe G S → S.card ≤ 13) (hi : i ∈ I \ L)
    (hy : y ∈ U) (miss : ¬ Bare G i y) :
    ∃ p ∈ privatePair G I L U i, y ∈ protectedBy G I U i p := by
  by_contra! no
  let T := (I.erase i).filter fun a => Bare G a y
  let A := I.erase i \ T
  let P := privatePair G I L U i
  obtain ⟨D,num,inside,dis,away,free⟩ := s.replacements cap hi hy T rfl
  let B := P ∪ D
  have sub : A ⊆ I.erase i := sdiff_subset
  have ai := sub.trans (erase_subset i I)
  have bx : B ⊆ U.filter (Bare G i) := by
    refine union_subset ?_ inside
    intro p hp
    obtain ⟨h,ip⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,ip⟩
  have bu : B ⊆ U := bx.trans (filter_subset _ _)
  have yl : y ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with ha|hb
    · exact disjoint_left.mp s.dis (ai ha) hy
    exact miss (mem_filter.mp (bx hb)).2
  have left : G.IsIndepSet A := fun _ ha _ hb => s.ind (ai ha) (ai hb)
  have right : G.IsIndepSet B := by
    intro p hp z hz _ e
    exact (mem_filter.mp (bx hp)).2.2 ⟨z,(mem_filter.mp (bx hz)).2.1.symm,e.symm⟩
  have base : Safe G (A ∪ B) := by
    refine safe_union_of_independent left right ?_
    intro a ha z hz az
    rcases mem_union.mp hz with hp|hd
    · exact (mem_erase.mp (sub ha)).1 (s.only_i hi hp (ai ha) az)
    exact free a ha z hd az
  have priv (p) (hp : p ∈ B) (e : G.Adj y p) : p ∈ P :=
    (mem_union.mp hp).resolve_right fun h => away p h e
  have noBare (p) (hp : p ∈ A ∪ B) (e : Bare G y p) : False := by
    have py : Bare G p y := ⟨e.1.symm,fun ⟨w,x,z⟩ => e.2 ⟨w,z,x⟩⟩
    rcases mem_union.mp hp with ha|hb
    · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨sub ha,py⟩)
    exact no p (priv p hb e.1) (mem_filter.mpr ⟨hy,py.1,Or.inl py⟩)
  have cross (a) (ha : a ∈ A) (p) (hp : p ∈ B) (yp : G.Adj y p)
      (ap : G.Adj a p) : False :=
    no p (priv p hp yp) (mem_filter.mpr ⟨hy,yp.symm,Or.inr ⟨a,sub ha,ap⟩⟩)
  have good : Safe G (insert y (A ∪ B)) := by
    refine safe_insert base noBare ?_
    rintro a ha p hp ⟨ya,yp,ap⟩
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hp with hp|hp
    · exact left ha hp ap.ne ap
    · exact cross a ha p hp yp ap
    · exact cross p hp a ha ya ap.symm
    · exact right ha hp ap.ne ap
  have total := cap _ good
  have leftNum : A.card = 11 - T.card := by
    unfold A
    rw [card_sdiff_of_subset (show T ⊆ I.erase i from filter_subset _ _),
      card_erase_of_mem (mem_sdiff.mp hi).1,s.ic]
  have rightNum : B.card = 2 + D.card := by
    unfold B
    rw [card_union_of_disjoint dis,show P.card = 2 from s.single i hi]
  rw [card_insert_of_notMem yl,card_union_of_disjoint
    ((s.dis.mono_left ai).mono_right bu),leftNum,rightNum] at total
  omega

theorem SixAnchor.impossible (s : SixAnchor G I L U)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13) : False := by
  have count : (I \ L).card = 6 := by rw [card_sdiff_of_subset s.sub,s.ic,s.lc]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I \ L).card by omega)
  let P := privatePair G I L U i
  let R := U \ U.filter (Bare G i)
  have size : R.card = 23 := by
    unfold R
    rw [card_sdiff_of_subset (filter_subset _ _),s.uc,s.seven i hi]
  have sub : R ⊆ P.biUnion (protectedBy G I U i) := by
    intro y hy
    obtain ⟨yu,out⟩ := mem_sdiff.mp hy
    exact mem_biUnion.mpr (s.cover cap hi yu fun e => out (mem_filter.mpr ⟨yu,e⟩))
  have ub := (card_le_card sub).trans
    (card_biUnion_le_card_mul P (protectedBy G I U i) 11
      (fun p hp => s.protected_bound h4 cap hi hp))
  rw [size,show P.card = 2 from s.single i hi] at ub
  omega

/-- This applies to pure roots as well as roots with marked neighbours. -/
theorem anchor_twelve_limit {v : Fin 67} (h4 : G.CliqueFree 4)
    (cap : ∀ S, Safe G S → S.card ≤ 13) (X : Generalisation12.Luna.SharedRoot G v 13)
    (size : 12 ≤ bareDegree G v + X.I.card) :
    bareDegree G v - highBareContacts G v ≤ 5 := by
  obtain ⟨I,L,ind,sub,out,low,bare,ic,lc,_⟩ := retained_witness X
  by_contra! bad
  have limits := anchor_limits h4 cap ind sub out low bare
  obtain ⟨U,data,_⟩ := six_anchor_equality h4 cap ind sub out low bare
    (show I.card = 12 by omega) (show L.card = 6 by omega)
  exact data.impossible h4 cap

#print axioms SixAnchor.cover
#print axioms SixAnchor.impossible
#print axioms anchor_twelve_limit
end Erdos151.Order67.G11
