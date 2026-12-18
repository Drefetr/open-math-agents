import Order67G11LowerExchange

/-!
For a degree-thirteen root, the low outsiders on the other side of a
partition can all be charged at four units. Only an outsider with one
bare contact and no marked contact needs a supplement. The number of
supplements is at most the number of neighbours touching the other
side by a bare edge.
-/
namespace Erdos151.Order67.G11.LowerLinks.Cross

open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)

noncomputable abbrev B (x : Fin n) := (G.neighborFinset v).filter (Bare G x)
noncomputable abbrev U (x : Fin n) :=
  (G.neighborFinset v).filter fun y => G.Adj x y ∧
    ∃ z, G.Adj v z ∧ G.Adj x z ∧ G.Adj y z

def single (x : Fin n) := (B G v x).card = 1 ∧ (U G v x).card = 0

noncomputable def touched (S : Finset (Fin n)) :=
  (G.neighborFinset v).filter fun y => ∃ x ∈ S, Bare G x y

private theorem marked_pair {x y z : Fin n} (vy : G.Adj v y) (vz : G.Adj v z)
    (yz : G.Adj y z) (xy : G.Adj x y) (xz : G.Adj x z) :
    2 ≤ (U G v x).card := by
  have sub : {y,z} ⊆ U G v x := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,xy,
      z,vz,xz,yz⟩,singleton_subset_iff.mpr ?_⟩
    exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,xz,y,vy,xy,yz.symm⟩
  simpa [yz.ne] using card_le_card sub

private theorem enough (h4 : G.CliqueFree 4) (cap : Cap G)
    (deg : G.degree v = 13) (x : Fin n) (outside : ¬G.Adj v x) :
    4 ≤ 2 * (B G v x).card + 2 * (U G v x).card + (if single G v x then 2 else 0) := by
  by_cases b : (B G v x).card = 0
  · have zero (y) (vy : G.Adj v y) (bare : Bare G x y) : False :=
      (eq_empty_iff_forall_notMem.mp (card_eq_zero.mp b)) y
        (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,bare⟩)
    obtain ⟨y,z,vy,vz,yz,xy,xz⟩ := zero_sees_edge G h4 cap deg outside zero
    have := marked_pair G v vy vz yz xy xz
    omega
  unfold single
  split <;> omega

/-- Two outsiders needing a supplement cannot have the same bare
contact in the neighbourhood. Otherwise replacing that contact by
both outsiders would give a safe fourteen-set. -/
theorem unique_contact (h4 : G.CliqueFree 4) (cap : Cap G)
    (deg : G.degree v = 13) {x y i : Fin n}
    (ox : ¬G.Adj v x) (oy : ¬G.Adj v y)
    (bx : B G v x = {i}) (by' : B G v y = {i})
    (ux : (U G v x).card = 0) (uy : (U G v y).card = 0) : x = y := by
  by_contra ne
  have xi := mem_filter.mp (show i ∈ B G v x by simp [bx])
  have yi := mem_filter.mp (show i ∈ B G v y by simp [by'])
  have no : ¬G.Adj x y := fun e => xi.2.2 ⟨y,e.symm,yi.2.1⟩
  let W : Finset (Fin n) := {x,y}
  let T := (G.neighborFinset v).erase i
  have stable (a) (ha : a ∈ W) (b) (hb : b ∈ W) : ¬G.Adj a b := by
    simp only [W,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact fun e => e.ne rfl
    · exact no
    · exact fun e => no e.symm
    · exact fun e => e.ne rfl
  have facts (a) (ha : a ∈ W) : B G v a = {i} ∧ (U G v a).card = 0 := by
    simp only [W,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨bx,ux⟩
    · exact ⟨by',uy⟩
  have vt {a} (h : a ∈ T) : G.Adj v a :=
    (G.mem_neighborFinset _ _).mp (mem_of_mem_erase h)
  have none (a) (ha : a ∈ W) (b) (hb : b ∈ T) (e : Bare G a b) : False := by
    have g : b ∈ B G v a := mem_filter.mpr ⟨mem_of_mem_erase hb,e⟩
    rw [(facts a ha).1] at g
    exact (mem_erase.mp hb).1 (mem_singleton.mp g)
  have tri (a) (ha : a ∈ W) (b) (hb : b ∈ T) (c) (hc : c ∈ T)
      (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
    have := marked_pair G v (vt hb) (vt hc) bc ab ac
    have := (facts a ha).2
    omega
  have size : (W ∪ T).card ≤ 13 := by
    apply cap
    simp only [mem_union]
    constructor
    · intro a ha b hb c hc t
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
      · exact stable a ha b hb t.1
      · exact stable a ha b hb t.1
      · exact stable a ha c hc t.2.1
      · exact tri a ha b hb c hc t.1 t.2.1 t.2.2
      · exact stable b hb c hc t.2.2
      · exact tri b hb a ha c hc t.1.symm t.2.2 t.2.1
      · exact tri c hc a ha b hb t.2.1.symm t.2.2.symm t.1
      · exact no_four G h4 (vt ha) (vt hb) (vt hc) t.1 t.2.1 t.2.2
    intro a ha b hb e
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact stable a ha b hb e.1
    · exact none a ha b hb e
    · exact none b hb a ha ⟨e.1.symm,fun ⟨z,g,h⟩ => e.2 ⟨z,h,g⟩⟩
    · exact e.2 ⟨v,vt ha,vt hb⟩
  have dis : Disjoint W T := by
    apply Finset.disjoint_left.mpr
    intro a ha ht
    simp only [W,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ox (vt ht)
    · exact oy (vt ht)
  rw [card_union_of_disjoint dis,show W.card = 2 by simp [W,ne],
    show T.card = 12 by rw [show T=(G.neighborFinset v).erase i from rfl,
      card_erase_of_mem xi.1,G.card_neighborFinset_eq_degree,deg]] at size
  omega

theorem supplement_bound (h4 : G.CliqueFree 4) (cap : Cap G) (deg : G.degree v = 13)
    (S : Finset (Fin n)) (out : ∀ x ∈ S, ¬G.Adj v x) :
    (S.filter (single G v)).card ≤ (touched G v S).card := by
  let D := S.filter (single G v)
  have h (x) (hx : x ∈ D) : ∃ i, B G v x = {i} :=
    card_eq_one.mp (mem_filter.mp hx).2.1
  let f (x) := if m : x ∈ D then Classical.choose (h x m) else v
  have eq (x) (hx : x ∈ D) : B G v x = {f x} := by
    unfold f
    rw [dif_pos hx]
    exact Classical.choose_spec (h x hx)
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    exact unique_contact G v h4 cap deg (out x (mem_filter.mp hx).1)
      (out y (mem_filter.mp hy).1) (eq x hx) ((eq y hy).trans (by rw [e]))
      (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
  have sub : D.image f ⊆ touched G v S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨m,b⟩ := mem_filter.mp (show f x ∈ B G v x by rw [eq x hx]; simp)
    exact mem_filter.mpr ⟨m,x,(mem_filter.mp hx).1,b⟩
  rw [← card_image_of_injOn inj]
  exact card_le_card sub

private theorem sum_mono (S : Finset (Fin n)) {a b : Fin n → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem four_per_outsider (h4 : G.CliqueFree 4) (cap : Cap G)
    (deg : G.degree v = 13) (S : Finset (Fin n)) (out : ∀ x ∈ S, ¬G.Adj v x) :
    4 * S.card ≤ (∑ x ∈ S, 2 * (B G v x).card) + (∑ x ∈ S, 2 * (U G v x).card) +
       2 * (touched G v S).card := by
  have charge := sum_mono S fun x hx => enough G v h4 cap deg x (out x hx)
  rw [sum_const,smul_eq_mul,Nat.mul_comm _ 4,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm _ 2] at charge
  have h := supplement_bound G v h4 cap deg S out
  exact charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _)

#print axioms unique_contact
#print axioms supplement_bound
#print axioms four_per_outsider
end Erdos151.Order67.G11.LowerLinks.Cross
