import order67_lean.master.SmallScreenDiamond
import order67_lean.master.SmallScreenEndpoint

/-! Restrict the two-star word argument to the masks surviving the
degree, opposite-end and four-star tests. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank

variable {Q : Host} {v : V}

def LightSites (d : SpokeData) (m : Nat) : Prop :=
  ∀ i : Slot d.entry.group.rows, m.testBit i.val = false →
    d.blocked.testBit i.val = false ∧
    bits d.entry.group.rows.length (d.entry.group.rows.get i) ≤ 4 ∧
    (d.entry.group.rows.length = 8 →
      bits d.entry.group.rows.length (d.entry.group.rows.get i) ≤ 3 ∧
      ∀ j l : Slot d.entry.group.rows,
        (d.entry.group.rows.get i).testBit j.val = true →
        (d.entry.group.rows.get i).testBit l.val = true →
        m.testBit j.val = false → m.testBit l.val = false → j = l)

/-- All local positions in the same numbered chart satisfy the
codegree, single-query endpoint and light-diamond exclusions. -/
theorem light_sites (k : K4Free Q) (minim : Minimal Q) {d : SpokeData}
    (hd : d ∈ spokeData) (a : Frame Q v d.entry.group.rows) :
    LightSites d (a.mask (fun _ => False)) := by
  let ch := a.chart (fun _ => False) [] []
  have light (i : Slot d.entry.group.rows) (h : (a.mask (fun _ => False)).testBit i.val = false) :
      degree Q (a.f i) = 8 := by
    have lo := WitnessCore.minimum_degree k minim (show support Q (a.f i) from ⟨v,Q.symm (a.adj i)⟩)
    have small : ¬ 9 ≤ degree Q (a.f i) := fun t => Bool.false_ne_true (h.symm.trans ((ch.heavy i).mpr t))
    omega
  intro i hi
  have di := light i hi
  refine ⟨endpoint_exclusion k minim hd a i di,?_,?_⟩
  · have e := Q.symm (a.adj i)
    have cd := (R13.root_strong k minim (show support Q (a.f i) from ⟨v,e⟩)).codegree k e
    have eq : bits d.entry.group.rows.length (d.entry.group.rows.get i) =
        count (fun z => Q.adj (a.f i) z ∧ Q.adj v z) := by
      simpa only [joint,and_true] using (ch.codegree i).trans (joint_swap Q v (a.f i) (fun _ => True))
    omega
  intro dv
  have dx : degree Q v = 8 := ch.size.symm.trans dv
  constructor
  · have eq : bits d.entry.group.rows.length (d.entry.group.rows.get i) =
        count (fun z => Q.adj v z ∧ Q.adj (a.f i) z) := by
      simpa only [joint,and_true] using! ch.codegree i
    rw [eq]
    exact R13.light_codegree k minim (a.adj i) dx di
  intro j l ij il hj hl
  have one := small_diamond k minim _ _ (a.adj i) dx di
  apply a.inj
  apply Classical.byContradiction
  intro ne
  have two := count_lt (S := fun z => z = a.f l)
    (T := fun z => Q.adj v z ∧ Q.adj (a.f i) z ∧ degree Q z = 8)
    (fun _ h => h.symm ▸ And.intro (a.adj l) ⟨(a.row i l).mp il,light l hl⟩)
    ⟨a.adj j,(a.row i j).mp ij,light j hj⟩ ne
  rw [count_singleton] at two
  exact Nat.not_lt_of_ge one two

/-- Remaining two-star task after all direct and light-site checks. -/
def PairWords (Q : Host) : Prop :=
  ∀ x, support Q x → degree Q x ≤ 9 → AdjacentLights Q x →
    ∀ d ∈ spokeData, ∀ a : Frame Q x d.entry.group.rows,
      LightSites d (a.mask (fun _ => False)) →
      a.mask (fun _ => False) ∉ d.entry.group.masks →
      ∃ p m, (⟨d.entry.group.rows,p,m⟩ : PathRank.Group) ∈ book ∧
        a.mask (fun _ => False) ∈ m ∧ Projection (a.chart (fun _ => False) p m)

theorem pair_words (k : K4Free Q) (minim : Minimal Q) (remaining : PairWords Q) : WordTest Q := by
  apply adjacent_words k minim
  intro x sx dx pair rows listed a miss
  obtain ⟨g,hg,rfl⟩ := listed
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp quiet_rows g hg)
  rw [← spoke_rows,List.map_map] at mem
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp mem
  change d.entry.group.rows = g.rows at eq
  revert a
  rw [← eq]
  intro a miss
  have entry : d.entry ∈ quietEntries := by rw [← spoke_rows]; exact List.mem_map_of_mem hd
  exact remaining x sx dx pair d hd a (light_sites k minim hd a) (miss d.entry entry rfl)

end Erdos151.Order67.Master
