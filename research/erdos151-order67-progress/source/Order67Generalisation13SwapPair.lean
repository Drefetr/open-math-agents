import Order67Generalisation13SwapContradiction
import Order67Generalisation13SwapRepresented

/-! Two private vertices require disjoint, nonempty sets of common neighbours with their anchor. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v a p q : Fin 67} {A : Finset (Fin 67)}

structure FibreFacts (G : Graph) (v : Fin 67) : Prop where
  two : ∀ A, Basis G v A → ∀ a∈A, (fibre G v A a).card≤2
  localCap : ∀ A, Basis G v A → ∀ a∈A, (fibre G v A a).card≤ inner G v a
  shared : ∀ A, Basis G v A → ∀ a∈A, ∀ p∈fibre G v A a, ¬Bare G a p →
    ∃ i∈G.neighborFinset v, G.Adj a i ∧ G.Adj p i
  strict : ∀ A, Basis G v A → ∀ a∈A, ∀ p∈fibre G v A a,
    ∀ i∈represented G v A, G.Adj a i → G.Adj p i →
    (∀ j∈G.neighborFinset v, G.Adj a j → G.Adj p j → j=i) → False

theorem pair_adjacent (rt : Root G v) (ba : Basis G v A)
    (ha : a∈A) (hp : p∈fibre G v A a) (hq : q∈fibre G v A a) (ne : p≠q) : G.Adj p q := by
  obtain ⟨qx,q0,aq,_⟩ := mem_filter.mp hq
  have nq : q∉exchange A a p := by
    intro h
    have qa := (mem_erase.mp ((mem_insert.mp h).resolve_left ne.symm)).2
    exact ba.ind ha qa aq.ne aq
  have pos := positive_score rt (ba.exchange_basis ha hp) q qx nq
  rw [score,q0,zero_add] at pos
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zb,zq⟩ := mem_filter.mp hz
  rcases mem_insert.mp zb with e|e
  · exact e ▸ zq
  exact (private_misses ha hq z e zq).elim

theorem no_pair (rt : Root G v) (facts : FibreFacts G v) (ba : Basis G v A)
    (ha : a∈A) (many : 8≤(represented G v A).card)
    (bound : inner G v a≤(fibre G v A a).card+1)
    (sharp : (represented G v A).card<9 → inner G v a=(fibre G v A a).card) :
    (fibre G v A a).card≤1 := by
  classical
  by_contra! bad
  have size : (fibre G v A a).card=2 := by have := facts.two A ba a ha; omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp size
  have hx : x∈fibre G v A a := by rw [eq]; simp
  have hy : y∈fibre G v A a := by rw [eq]; simp
  have xy := pair_adjacent rt ba ha hx hy ne
  have ax := (mem_filter.mp hx).2.2.1
  have ay := (mem_filter.mp hy).2.2.1
  let S := G.neighborFinset v
  let R := represented G v A
  let T := S.filter (G.Adj a)
  let f (z : Fin 67) := T.filter (G.Adj z)
  have sc : S.card=9 := (G.card_neighborFinset_eq_degree v).trans rt.deg
  have sr : R⊆S := filter_subset _ _
  have dis : Disjoint (f x) (f y) := by
    apply Finset.disjoint_left.mpr
    intro i ix iy
    exact G11Core.no_adj_on_common_pair rt.free ax ay xy
      (mem_filter.mp (mem_filter.mp ix).1).2 (mem_filter.mp ix).2 (mem_filter.mp iy).2
  have add := card_union_of_disjoint dis
  have sub : f x∪f y⊆T := union_subset (filter_subset _ _) (filter_subset _ _)
  have tot := card_le_card sub
  change _≤ inner G v a at tot
  have pos (z) (hz : z∈fibre G v A a) (nb : ¬Bare G a z) : 0<(f z).card := by
    obtain ⟨i,hi,ai,zi⟩ := facts.shared A ba a ha z hz nb
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ai⟩,zi⟩⟩
  have px := pos x hx (fun b => b.2 ⟨y,ay.symm,xy.symm⟩)
  have py := pos y hy (fun b => b.2 ⟨x,ax.symm,xy⟩)
  have avoid (z) (hz : z∈fibre G v A a) (one : (f z).card=1) : f z⊆S \ R := by
    intro i hi
    obtain ⟨hT,zi⟩ := mem_filter.mp hi
    obtain ⟨hs,ai⟩ := mem_filter.mp hT
    refine mem_sdiff.mpr ⟨hs,fun ir => facts.strict A ba a ha z hz i ir ai zi ?_⟩
    intro j hj aj zj
    exact card_le_one.mp one.le j (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,aj⟩,zj⟩) i hi
  have c := card_sdiff_add_card_eq_card sr
  change 8≤R.card at many
  change R.card<9 → _ at sharp
  by_cases full : R.card<9
  · have both := union_subset (avoid x hx (by omega)) (avoid y hy (by omega))
    have h := card_le_card both
    omega
  · have alt : (f x).card=1 ∨ (f y).card=1 := by omega
    rcases alt with h|h
    · have := card_le_card (avoid x hx h); omega
    · have := card_le_card (avoid y hy h); omega

#print axioms pair_adjacent
#print axioms no_pair
end Erdos151.Order67.G13.Swap
