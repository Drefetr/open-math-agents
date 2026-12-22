import Order67G11PureSlack

/-! Complete the pairs of high vertices which have no common neighbour.
Each added edge is bare and leaves every previous triangle unchanged. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph
open scoped Classical

def Spare (G : SimpleGraph (Fin 67)) : Prop :=
  ∀ x z, 6 ≤ bareDegree G x → 6 ≤ bareDegree G z → x ≠ z → ¬ G.Adj x z →
    ∃ y, G.Adj x y ∧ G.Adj z y

private theorem spare_step (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    {x z : Fin 67} (hx : 6 ≤ bareDegree G x) (hz : 6 ≤ bareDegree G z)
    (ne : x ≠ z) (missing : ¬ G.Adj x z) (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ J : SimpleGraph (Fin 67), G < J ∧ J.CliqueFree 4 ∧
      (∀ a b, Bare G a b → Bare J a b) ∧
      (∀ a, 6 ≤ bareDegree J a ↔ 6 ≤ bareDegree G a) := by
  let J := G ⊔ edge x z
  have sub : G ≤ J := le_sup_left
  have casesJ {a b} (ab : J.Adj a b) :
      G.Adj a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x) := by
    simp only [J,sup_adj,edge_adj] at ab
    exact ab.imp_right And.left
  have noJ {y} (xy : J.Adj x y) (zy : J.Adj z y) : False := by
    have nx := xy.ne
    have nz := zy.ne
    rcases casesJ xy with h | h | h
    · rcases casesJ zy with g | g | g
      · exact none ⟨y,h,g⟩
      · exact ne g.1.symm
      · exact nx g.2.symm
    · exact nz h.2.symm
    · exact ne h.1
  have old {a b y} (ab : J.Adj a b) (ay : J.Adj a y) (by' : J.Adj b y) : G.Adj a b := by
    rcases casesJ ab with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact (noJ ay by').elim
    · exact (noJ by' ay).elim
  have bare (a b) (h : Bare G a b) : Bare J a b := by
    have ab := sub h.1
    refine ⟨ab,?_⟩
    rintro ⟨y,ya,yb⟩
    exact h.2 ⟨y,old ya yb ab,old yb ya ab.symm⟩
  refine ⟨J,lt_of_le_not_ge sub ?_,?_,bare,?_⟩
  · intro le
    apply missing
    apply le
    simp [J,sup_adj,edge_adj,ne]
  · intro S clique
    apply h4 S
    refine ⟨?_,clique.card_eq⟩
    intro a ha b hb diff
    have lt : ({a,b} : Finset (Fin 67)).card < S.card := by
      rw [clique.card_eq]
      simp [diff]
    obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,mem_singleton,not_or] at out
    exact old (clique.isClique ha hb diff) (clique.isClique ha hy (Ne.symm out.1))
      (clique.isClique hb hy (Ne.symm out.2))
  · intro a
    constructor
    · intro high
      by_contra low
      have le : bareDegree J a ≤ bareDegree G a := by
        apply card_le_card
        intro b hb
        obtain ⟨mem,ab,no⟩ := mem_filter.mp hb
        rcases casesJ ab with adj | eq | eq
        · refine mem_filter.mpr ⟨mem,adj,?_⟩
          rintro ⟨y,ya,yb⟩
          exact no ⟨y,sub ya,sub yb⟩
        · exact (low (eq.1.symm ▸ hx)).elim
        · exact (low (eq.1.symm ▸ hz)).elim
      exact low (high.trans le)
    · intro high
      refine high.trans (card_le_card ?_)
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _,bare a b (mem_filter.mp hb).2⟩

private theorem spare_max {α : Type} [Fintype α] (P : α → Prop) (f : α → Nat)
    (a : α) (h : P a) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  obtain ⟨x,hx,top⟩ := exists_max_image (univ.filter P) f
    ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => top y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

/-- The completion preserves the original high set and all original bare edges. -/
theorem spare_completion (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    ∃ J : SimpleGraph (Fin 67), G ≤ J ∧ J.CliqueFree 4 ∧
      (∀ a b, Bare G a b → Bare J a b) ∧
      (∀ a, 6 ≤ bareDegree J a ↔ 6 ≤ bareDegree G a) ∧ Spare J := by
  let candidate := fun J : SimpleGraph (Fin 67) => G ≤ J ∧ J.CliqueFree 4 ∧
    (∀ a b, Bare G a b → Bare J a b) ∧ (∀ a, 6 ≤ bareDegree J a ↔ 6 ≤ bareDegree G a)
  have mem : candidate G := ⟨le_rfl,h4,fun _ _ => id,fun _ => Iff.rfl⟩
  obtain ⟨J,⟨sub,four,bare,high⟩,best⟩ := spare_max candidate (fun J => J.edgeFinset.card) G mem
  refine ⟨J,sub,four,bare,high,?_⟩
  intro x z hx hz ne missing
  by_contra none
  obtain ⟨K,lt,free,keep,same⟩ := spare_step J four hx hz ne missing none
  have next : candidate K := ⟨sub.trans lt.le,free,
    fun a b e => keep a b (bare a b e),fun a => (same a).trans (high a)⟩
  exact (not_lt_of_ge (best K next)) (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt))

theorem exists_spare (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Safe G S → S.card ≤ 13) (hc : highCount G = 24) :
    ∃ J : SimpleGraph (Fin 67), J.CliqueFree 4 ∧ (∀ S, Safe J S → S.card ≤ 13) ∧
      highCount J = 24 ∧ Spare J := by
  obtain ⟨J,sub,four,bare,high,spare⟩ := spare_completion G h4
  refine ⟨J,four,?_,?_,spare⟩
  · intro S safe
    apply cap S
    refine ⟨?_,fun a ha b hb e => safe.2 a ha b hb (bare a b e)⟩
    rintro a ha b hb c hc' ⟨ab,ac,bc⟩
    exact safe.1 a ha b hb c hc' ⟨sub ab,sub ac,sub bc⟩
  · have eq : (univ.filter fun a => 6 ≤ bareDegree J a) =
        (univ.filter fun a => 6 ≤ bareDegree G a) := by
      ext a
      simp only [mem_filter,high]
    exact (congrArg Finset.card eq).trans hc

#print axioms spare_completion
#print axioms exists_spare
end Erdos151.Order67.G11
