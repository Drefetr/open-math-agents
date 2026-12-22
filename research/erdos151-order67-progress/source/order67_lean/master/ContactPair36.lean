import order67_lean.master.ContactRank36

/-! The outside highs touching y, and possibly z, are independent.
After removing y and z they can be adjoined simultaneously. Two
double contacts thus exhaust the capacity for both singleton slots. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

namespace HighContacts

def pair (G : Host) (v x y z : V) : Prop :=
  high G x ∧ ¬ G.adj v x ∧ G.adj v y ∧ G.adj v z ∧ G.adj x y ∧ G.adj x z ∧
    ∀ w, G.adj v w → G.adj x w → w = y ∨ w = z

def group (G : Host) (v y z : V) : Set67 :=
  fun x => high G x ∧ ¬ G.adj v x ∧ G.adj x y ∧
    ∀ w, G.adj v w → G.adj x w → w = y ∨ w = z

variable {v x x' u y z : V}

theorem group_cap (f : Facts G) (p : Spend36.Exterior G) (d : degree G v = 13)
    (y z : V) : count (group G v y z) ≤ 2 := by
  let A := fun i => G.adj v i ∧ i ≠ y ∧ i ≠ z
  let U := group G v y z
  have rem : degree G v ≤ count A + count (fun i => i = y ∨ i = z) := by
    apply count_cover_le
    intro i e
    by_cases ey : i = y
    · exact .inr (.inl ey)
    by_cases ez : i = z
    · exact .inr (.inr ez)
    exact .inl ⟨e,ey,ez⟩
  have two : count (fun i => i = y ∨ i = z) ≤
      count (fun i => i = y) + count (fun i => i = z) := count_cover_le fun _ h => h
  rw [count_singleton,count_singleton] at two
  have ind {i j} (a : U i) (b : U j) : ¬ G.adj i j :=
    fun e => (bareHigh f p b.1 e).2 ⟨y,G.symm a.2.2.1,G.symm b.2.2.1⟩
  have sep {i j} (a : U i) (b : A j) : ¬ G.adj i j :=
    fun e => (a.2.2.2 _ b.1 e).elim b.2.1 b.2.2
  have safe : Reduction.Safe G (fun i => A i ∨ U i) := by
    constructor
    · rintro i (ai|ui) j (aj|uj) k (ak|uk) t
      · exact f.free v i j k ai.1 aj.1 ak.1 t
      · exact sep uk ai t.2.2
      · exact sep uj ak t.2.1
      · exact ind uj uk t.2.1
      · exact sep ui aj t.1
      · exact ind uk ui t.2.2
      · exact ind ui uj t.1
      exact ind ui uj t.1
    rintro i (ai|ui) j (aj|uj) e
    · exact e.2 ⟨v,ai.1,aj.1⟩
    · exact sep uj ai (G.symm e.1)
    · exact sep ui aj e.1
    exact ind ui uj e.1
  have used : count A + count U ≤ 13 := Nat.le_trans
    (count_disjoint_le (fun _ a => Or.inl a) (fun _ b => Or.inr b) (fun _ a b => b.2.1 a.1))
    (f.cap _ safe)
  change count U ≤ 2
  omega

theorem pair_mem (a : pair G v x y z) : group G v y z x :=
  ⟨a.1,a.2.1,a.2.2.2.2.1,a.2.2.2.2.2.2⟩

theorem swap (a : pair G v x y z) : pair G v x z y :=
  ⟨a.1,a.2.1,a.2.2.2.1,a.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.1,
    fun i e h => (a.2.2.2.2.2.2 i e h).symm⟩

theorem atMostTwo (f : Facts G) (p : Spend36.Exterior G) (d : degree G v = 13)
    (_yz : y ≠ z) : count (fun x => pair G v x y z) ≤ 2 :=
  Nat.le_trans (count_mono fun _ h => pair_mem h) (group_cap f p d y z)

private theorem exhausted (f : Facts G) (p : Spend36.Exterior G) (d : degree G v = 13)
    (a : pair G v x y z) (b : pair G v x' y z) (ne : x ≠ x')
    (c : group G v y z u) : u = x ∨ u = x' := by
  apply Classical.byContradiction
  intro no
  have le : 2 ≤ count (fun i => group G v y z i ∧ i ≠ u) :=
    two_vertices ⟨pair_mem a,fun h => no (.inl h.symm)⟩
      ⟨pair_mem b,fun h => no (.inr h.symm)⟩ ne
  have lt : count (fun i => group G v y z i ∧ i ≠ u) < count (group G v y z) :=
    count_lt (fun _ h => h.1) c (fun h => h.2 rfl)
  have := group_cap f p d y z
  omega

theorem pair_cap (f : Facts G) (p : Spend36.Exterior G) (d : degree G v = 13)
    (_yz : y ≠ z) (a : pair G v x y z) (b : pair G v x' y z) (ne : x ≠ x')
    (c : pair G v u y z) : u = x ∨ u = x' :=
  exhausted f p d a b ne (pair_mem c)

theorem missed_of_pair (f : Facts G) (p : Spend36.Exterior G) (d : degree G v = 13)
    (yz : y ≠ z) (a : pair G v x y z) (b : pair G v x' y z) (ne : x ≠ x') :
    missed G v y := by
  refine ⟨a.2.2.1,?_⟩
  rintro ⟨u,c⟩
  have cu : group G v y z u :=
    ⟨c.1,c.2.1,c.2.2.2.1,fun i e h => .inl (c.2.2.2.2 i e h)⟩
  have uz : ¬ G.adj u z := fun e => yz (c.2.2.2.2 z a.2.2.2.1 e).symm
  rcases exhausted f p d a b ne cu with h|h
  · exact uz (h.symm ▸ a.2.2.2.2.2.1)
  exact uz (h.symm ▸ b.2.2.2.2.2.1)

end HighContacts

theorem repeated_contacts36 (f : Facts G) (p : Spend36.Exterior G)
    (h : Reduction.highCount G = 36) {v x x' y z : V} (lo : ¬ high G v) (d : degree G v = 13)
    (ne : x ≠ x') (yz : y ≠ z) (a : HighContacts.pair G v x y z)
    (b : HighContacts.pair G v x' y z) :
    61 ≤ 2*(highBare G v : Int) + neighbours G (fun y => (highBare G y : Int)) v := by
  have one := HighContacts.missed_of_pair f p d yz a b ne
  have two := HighContacts.missed_of_pair f p d yz.symm (HighContacts.swap a) (HighContacts.swap b) ne
  have := two_vertices (S := HighContacts.missed G v) one two yz
  have := high_contacts36 f p h lo d
  omega

end Erdos151.Order67.Master
