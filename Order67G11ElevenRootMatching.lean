import Order67G11ElevenRootCollision

/-! Six single hits on a full private triple would partition the six
outsiders into three pairs. The finite test supplies an odd set across
which no pair can occur. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 ZeroCover Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x y : Fin 67} {p : Fin 6 ↪ Fin 67}

private theorem count_image {f : Fin 6 → Fin 67}
    (h4 : G.CliqueFree 4) (touch : ∀ i, G.Adj (p i) (f i))
    (same : ∀ i j, i ≠ j → f i = f j → G.Adj (p i) (p j))
    (B : Finset (Fin 6)) : B.card ≤ 2 * (B.image f).card := by
  have small (v) (_ : v ∈ B.image f) : (B.filter fun i => f i = v).card ≤ 2 := by
    by_contra! many
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp many
    have fi := (mem_filter.mp hi).2
    have fj := (mem_filter.mp hj).2
    have fk := (mem_filter.mp hk).2
    have tri : G.IsNClique 3 {p i,p j,p k} :=
      G.is3Clique_triple_iff.mpr ⟨same i j ij (fi.trans fj.symm),
        same i k ik (fi.trans fk.symm), same j k jk (fj.trans fk.symm)⟩
    apply h4 _ (tri.insert (a := v) ?_)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact fi ▸ (touch i).symm
    · exact fj ▸ (touch j).symm
    · exact fk ▸ (touch k).symm
  have bound := sum_le_sum small
  rw [← card_eq_sum_card_fiberwise (f := f) (s := B) (t := B.image f)
    (fun i hi => mem_image_of_mem f hi),sum_const,smul_eq_mul,mul_comm] at bound
  exact bound

private theorem subset_A {i j : Fin 6} (hz : p i ∈ Z G x)
    (compat : ∀ a ∈ (physical G x p).S,
      (physical G x p).belongs a i = true → (physical G x p).belongs a j = true) :
    A G x (p i) ⊆ A G x (p j) := by
  intro a ha
  obtain ⟨sa,ai⟩ := mem_filter.mp ha
  have ji : p i ∈ J G x a := mem_filter.mpr ⟨hz,ai⟩
  have jj : p j ∈ J G x a := of_decide_eq_true (compat a sa (decide_eq_true ji))
  exact mem_filter.mpr ⟨sa,(mem_filter.mp jj).2⟩

theorem View.seven (H : View G x p) (no : Unmatched (physical G x p) (drawn G p))
    (hy : y ∈ S G x) (zero : m G x y = 0) : 7 ≤ debit G x p y := by
  by_contra! bad
  have fullY : y ∈ full G x := mem_filter.mpr ⟨hy,zero⟩
  have one (i) : hits G x y (p i) = 1 := by
    have low (j : Fin 6) : 1 ≤ hits G x y (p j) := has_contact H.pure H.cap (H.hz j) fullY
    have rest := sum_le_sum (s := univ.erase i) fun j _ => low j
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at rest
    unfold debit at bad
    rw [← add_sum_erase _ _ (mem_univ i)] at bad
    have := low i
    omega
  have choice (i : Fin 6) : ∃ q ∈ P G x y, G.Adj (p i) q := by
    obtain ⟨q,hq,e,_⟩ := protect H.pure H.cap (H.hz i) fullY
    exact ⟨q,hq,e⟩
  choose f mem touch using choice
  have same (i j) (ne : i ≠ j) (eq : f i = f j) : Collision G x (p i) (p j) :=
    (collision H.h4 H.cap H.pure H.d fullY (H.hz i) (H.hz j) (p.injective.ne ne) (one i) (one j)
      (mem i) (touch i) (eq.symm ▸ touch j)).1
  obtain ⟨W,odd,cut⟩ := no
  have dis : Disjoint (W.image f) ((univ \ W).image f) := by
    refine disjoint_left.mpr ?_
    intro q hq kq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,eq⟩ := mem_image.mp kq
    have out := (mem_sdiff.mp hj).2
    have c := same i j (fun e => out (e ▸ hi)) eq.symm
    rcases cut i hi j out ((drawn_iff _ _ _ _).mpr c.edge) with l|r
    · exact c.first (subset_A (H.hz i) l)
    · exact c.second (subset_A (H.hz j) r)
  have sub : W.image f ∪ (univ \ W).image f ⊆ P G x y :=
    union_subset (image_subset_iff.mpr fun i _ => mem i)
      (image_subset_iff.mpr fun i _ => mem i)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis, full_size H.pure H.cap fullY,r,H.d] at size
  have aux := count_image H.h4 touch (fun i j ne eq => (same i j ne eq).edge)
  have left := aux W
  have right := aux (univ \ W)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at right
  omega

#print axioms View.seven
end Erdos151.Order67.G11.PureAnchor.Eleven
