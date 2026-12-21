import order67_lean.master.OccupiedPair37

/-! The replacement step of ContactPair36 also gives a bound at
degree twelve. We need this stronger version for a nonzero shortfall. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

namespace HighContacts


variable {x y : V}

theorem bareHigh (f : Facts G) (p : PureSide.Partition G) (h : high G x) (e : G.adj y x) :
    Reduction.Bare G y x := by
  refine ⟨e,fun m => ?_⟩
  have j : (Lower33.J G).adj y x := by rw [p.exactMarks]; exact ⟨e,m⟩
  have := WitnessCore.active_low f.free f.cap j.2.2
  change 6 ≤ Reduction.bareDegree G x at h
  omega

def pair (G : Host) (v x y z : V) : Prop :=
  high G x ∧ ¬ G.adj v x ∧ G.adj v y ∧ G.adj v z ∧ G.adj x y ∧ G.adj x z ∧
    ∀ w, G.adj v w → G.adj x w → w = y ∨ w = z

def group (G : Host) (v y z : V) : Set67 :=
  fun x => high G x ∧ ¬ G.adj v x ∧ G.adj x y ∧
    ∀ w, G.adj v w → G.adj x w → w = y ∨ w = z

variable {v x x' u y z : V}

theorem group_cap (f : Facts G) (p : PureSide.Partition G)
    (y z : V) : count (group G v y z) + degree G v ≤ 15 := by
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
  change count U + degree G v ≤ 15
  omega

theorem pair_mem (a : pair G v x y z) : group G v y z x :=
  ⟨a.1,a.2.1,a.2.2.2.2.1,a.2.2.2.2.2.2⟩

theorem swap (a : pair G v x y z) : pair G v x z y :=
  ⟨a.1,a.2.1,a.2.2.2.1,a.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.1,
    fun i e h => (a.2.2.2.2.2.2 i e h).symm⟩

theorem capPairs (f : Facts G) (p : PureSide.Partition G)
    (_yz : y ≠ z) : count (fun x => pair G v x y z) + degree G v ≤ 15 :=
  Nat.le_trans (Nat.add_le_add_right (count_mono fun _ h => pair_mem h) _) (group_cap f p y z)

end HighContacts

end Erdos151.Order67.Master.PureSide
/-! Every saturated occurrence at the same zero outsider uses the same
two high contacts. The pair bound therefore applies to all occurrences
together, regardless of the number of zeros at the twelve. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

theorem sat (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (part : Partition G) (v : V) :
    count (fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
      highBare G v + count (double35 G x) + noContact G x + 1 = degree G v) + degree G v ≤ 15 := by
  let S := fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
    highBare G v + count (double35 G x) + noContact G x + 1 = degree G v
  change count S + degree G v ≤ 15
  by_cases nonempty : ∃ x, S x
  · obtain ⟨x,hx,hv,sat⟩ := nonempty
    obtain ⟨d,a,b,u,_⟩ := occupied_pair f done part hx hv (Nat.le_of_eq sat.symm)
    apply Nat.le_trans _ (HighContacts.capPairs (v := v) f part u.diff)
    apply Nat.add_le_add_right
    apply count_mono
    rintro y ⟨hy,vy,ey⟩
    obtain ⟨_,c,e,w,yc,ye,cap⟩ := occupied_pair f done part hy vy (Nat.le_of_eq ey.symm)
    have hp : HighContacts.pair G v y c e :=
      ⟨by unfold high; omega,fun t => vy.2.1 (G.symm t),w.left.1,w.right.1,yc,ye,cap⟩
    rcases u.unique w f stop part with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp
    exact HighContacts.swap hp
  rw [count_empty (fun i hi => nonempty ⟨i,hi⟩)]
  have := degree_le f.free f.cap v
  omega

end Erdos151.Order67.Master.PureSide
