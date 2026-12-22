import Order67Generalisation13RankTwelveExcluded

/-! Count a bare contact at the root's neighbours and an ordinary contact at the four anchors. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section

def hit (G : Graph) (A : Finset (Fin 67)) (x : Fin 67) := (A.filter fun a => G.Adj a x).card
def score (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) (x : Fin 67) :=
  eligibleCount G v x + hit G A x
def missed (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) :=
  (outside G v).filter fun x => eligibleCount G v x=1 ∧ hit G A x=0
def fibre (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) (a : Fin 67) :=
  (outside G v).filter fun x => eligibleCount G v x=0 ∧ G.Adj a x ∧ hit G A x=1
def load (G : Graph) (v a : Fin 67) := ((outside G v).filter (G.Adj a)).card
def inner (G : Graph) (v a : Fin 67) := ((G.neighborFinset v).filter (G.Adj a)).card

structure Basis (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) : Prop where
  sub : A⊆outside G v
  size : A.card=4
  ind : G.IsIndepSet A
  zero : ∀ a∈A, eligibleCount G v a=0

structure Root (G : Graph) (v : Fin 67) : Prop where
  free : G.CliqueFree 4
  safe : ∀ T, Safe G T → T.card≤13
  deg : G.degree v=9
  pure : ∀ y∈G.neighborFinset v, Bare G v y
  dom : Dominates G v
  upper : contacts G v≤46
  alpha : G.indepNum≤11

variable {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}

theorem Basis.at_anchor (ba : Basis G v A) {a : Fin 67} (ha : a∈A) : hit G A a=0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
    ba.ind (mem_filter.mp hx).1 ha (mem_filter.mp hx).2.ne (mem_filter.mp hx).2)

theorem Root.anchor_bounds (rt : Root G v) (ba : Basis G v A) {a : Fin 67} (ha : a∈A) :
    1≤ inner G v a ∧ load G v a+inner G v a≤13 := by
  obtain ⟨y,vy,ay⟩ := rt.dom a (ba.sub ha)
  refine ⟨card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,ay⟩⟩,?_⟩
  have dis : Disjoint ((outside G v).filter (G.Adj a)) ((G.neighborFinset v).filter (G.Adj a)) :=
    disjoint_left.mpr fun z hz h => (mem_filter.mp (mem_filter.mp hz).1).2.2
      ((G.mem_neighborFinset _ _).mp (mem_filter.mp h).1)
  unfold load inner
  rw [←card_union_of_disjoint dis]
  apply le_trans _ (rt.safe _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free a))
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2

theorem census (rt : Root G v) (ba : Basis G v A)
    (pos : ∀ x∈outside G v, x∉A → 1≤ score G v A x) :
    60+(∑ x∈outside G v,(score G v A x-2)) ≤
      (missed G v A).card+∑ a∈A,(load G v a+(fibre G v A a).card) := by
  classical
  let X := outside G v
  let M := missed G v A
  have xsize : X.card=57 := by rw [show X=outside G v from rfl,outside_card,rt.deg]
  have inc : (∑ x∈X,score G v A x)=contacts G v+∑ a∈A,load G v a := by
    simp only [score,hit,load,sum_add_distrib,card_filter]
    rw [sum_comm (s:=X) (t:=A)]
    rfl
  have priv : (∑ x∈X,if eligibleCount G v x=0 ∧ hit G A x=1 then 1 else 0)=
      ∑ a∈A,(fibre G v A a).card := by
    simp only [fibre,card_filter]
    rw [sum_comm (s:=A)]
    apply sum_congr rfl
    intro x _
    by_cases he : eligibleCount G v x=0 <;> by_cases hh : hit G A x=1
    · simp only [he,hh,true_and,and_true,if_true]
      simpa only [hit,card_filter] using hh.symm
    all_goals simp [he,hh]
  have point (x : Fin 67) (hx : x∈X) :
      2+(score G v A x-2) ≤ score G v A x+(if x∈A then 2 else 0)+
        (if x∈M then 1 else 0)+(if eligibleCount G v x=0 ∧ hit G A x=1 then 1 else 0) := by
    by_cases ha : x∈A
    · rw [if_pos ha]; omega
    have h := pos x hx ha
    have hm : x∈M ↔ eligibleCount G v x=1 ∧ hit G A x=0 := by
      exact mem_filter.trans (and_iff_right hx)
    rw [if_neg ha,if_congr hm rfl rfl]
    unfold score at *
    split_ifs <;> omega
  have z := sum_le_sum point
  have sa : X.filter (·∈A)=A := filter_mem_eq_inter.trans (inter_eq_right.mpr ba.sub)
  have sm : X.filter (·∈M)=M := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  simp only [sum_add_distrib,inc,priv] at z
  simp only [←sum_filter,sa,sm,sum_const,smul_eq_mul,xsize,ba.size] at z
  rw [sum_add_distrib]
  have := rt.upper
  dsimp only [X,M] at z ⊢
  omega

#print axioms Basis.at_anchor
#print axioms Root.anchor_bounds
#print axioms census
end
end Erdos151.Order67.G13.Swap
