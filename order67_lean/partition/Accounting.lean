import order67_lean.partition.Block

namespace Erdos151.Order67.Partition

def expand (i : Entry) : List (Key × Nat) :=
  (positions i.mask 128).map fun x => (i.key,x)

def points (t : Table) := (inputs t).flatMap expand

theorem mem_expand {k : Key} {x : Nat} {i : Entry} :
    (k,x) ∈ expand i ↔ i.key = k ∧ x ∈ positions i.mask 128 := by
  simp [expand]
  exact and_comm

private theorem unique_points {ins : List Entry} (nd : (ins.map Entry.key).Nodup) :
    (ins.flatMap expand).Nodup := by
  induction ins with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih nd.2,?_⟩
    · unfold expand List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq))
        (List.Pairwise.filter i.mask.testBit List.nodup_range)
    · rintro ⟨k,x⟩ hp _ hq rfl
      obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hq
      exact nd.1 (List.mem_map.mpr ⟨j,hj,(mem_expand.mp hx).1.trans (mem_expand.mp hp).1.symm⟩)

theorem points_length (t : Table) : (points t).length = weight t := by
  rw [points, List.length_flatMap, inputs, List.map_map, weight]
  simp only [Function.comp_def, expand, List.length_map, population_length]

variable {t : Table} {lo hi n b : Nat}

/-- An explicit expansion with no repeated pairs and no omission above the count width. -/
theorem Block.enumerates (a : Block t lo hi n b) :
    (points t).Nodup ∧ (points t).length = b ∧
      ∀ k x, (k,x) ∈ points t ↔ Contains (inputs t) k x := by
  refine ⟨unique_points a.unique,(points_length t).trans a.pairs,?_⟩
  intro k x
  rw [points, List.mem_flatMap]
  have width : ∀ i ∈ inputs t, i.mask < 2^128 := by
    intro i hi'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi'
    exact a.width w hw
  constructor
  · rintro ⟨i,hi',hx⟩
    exact ⟨i,hi',by rwa [hit_iff, ← positions_exact (width i hi'), ← mem_expand]⟩
  · rintro ⟨i,hi',hx⟩
    exact ⟨i,hi',by rwa [mem_expand, positions_exact (width i hi'), ← hit_iff]⟩

theorem Block.removal_exact (a : Block t lo hi n b) {c : Removal} (hc : c ∈ removals t)
    (x : Nat) : x ∈ positions c.item.mask 128 ↔ live c.item.mask x := by
  obtain ⟨_,i,hi',_,sub⟩ := a.toClosed.join.noOrphan hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi'
  have ub : c.item.mask ≤ w.input.mask := by
    have e := beq_iff_eq.mp sub
    exact e ▸ (show c.item.mask &&& w.input.mask ≤ w.input.mask from Nat.and_le_right)
  exact positions_exact (Nat.lt_of_le_of_lt ub (a.width w hw))

variable {G : Type} {R : G → Key → Nat → Prop} {u : Table}

def Sound (t : Table) (R : G → Key → Nat → Prop) :=
  ∀ l ∈ labels t, Obligation t R l

theorem Sound.append (a : Sound t R) (d : Sound u R) : Sound (t ++ u) R := by
  intro l _ c hc eq
  rw [removals, List.flatMap_append, List.mem_append] at hc
  rcases hc with hc | hc
  · exact a l (List.mem_map.mpr ⟨c,hc,eq⟩) c hc eq
  · exact d l (List.mem_map.mpr ⟨c,hc,eq⟩) c hc eq

end Erdos151.Order67.Partition
