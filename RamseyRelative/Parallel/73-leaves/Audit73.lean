import Leaves73

/-! Public statements and kernel dependencies, including the constructions. -/
namespace Price58.R6
open Leaves

/-- Exercise the empty set of internal pairs with one triangle. -/
example {M : Type} [Fintype M] [DecidableEq M] {Q : Graph (M ⊕ Fin 3)}
    (d : Listing Q 0) :
    (leavesOfListing d).c = Fintype.card (M ⊕ Fin 3) ∧
    (witness d.A 0).card + 2 = Fintype.card (M ⊕ Fin 3) ∧
    2 ≤ (leavesOfListing d).O.card := by
  exact ⟨rfl,(witness_spec d.A 0 (tri_size Q (Listing.valid Q d 0))).2.1,
    (leavesOfListing d).two⟩

end Price58.R6

#check Price58.R6.Leaves.graph
#print axioms Price58.R6.Leaves.graph
#check Price58.R6.Leaves.triangleFree
#print axioms Price58.R6.Leaves.triangleFree
#check Price58.R6.Leaves.marker_free
#print axioms Price58.R6.Leaves.marker_free
#check Price58.R6.Leaves.pack_free
#print axioms Price58.R6.Leaves.pack_free
#check Price58.R6.Leaves.full_spec
#print axioms Price58.R6.Leaves.full_spec
#check Price58.R6.Leaves.witness
#print axioms Price58.R6.Leaves.witness
#check Price58.R6.Leaves.witness_spec
#print axioms Price58.R6.Leaves.witness_spec
#check Price58.R6.Leaves.comb_count
#print axioms Price58.R6.Leaves.comb_count
#check Price58.R6.Leaves.local_cap
#print axioms Price58.R6.Leaves.local_cap
#check Price58.R6.Leaves.Coord.mem
#print axioms Price58.R6.Leaves.Coord.mem
#check Price58.R6.Leaves.Coord.valid
#print axioms Price58.R6.Leaves.Coord.valid
#check Price58.R6.Leaves.Coord.nonempty
#print axioms Price58.R6.Leaves.Coord.nonempty
#check Price58.R6.Leaves.Coord.outside
#print axioms Price58.R6.Leaves.Coord.outside
#check Price58.R6.Leaves.Coord.apart
#print axioms Price58.R6.Leaves.Coord.apart
#check Price58.R6.Leaves.Coord.covers
#print axioms Price58.R6.Leaves.Coord.covers
#check Price58.R6.Leaves.Coord.cover
#print axioms Price58.R6.Leaves.Coord.cover
#check Price58.R6.Leaves.Coord.final_part
#print axioms Price58.R6.Leaves.Coord.final_part
#check Price58.R6.Leaves.Coord.root
#print axioms Price58.R6.Leaves.Coord.root
#check Price58.R6.Leaves.Coord.last_mem
#print axioms Price58.R6.Leaves.Coord.last_mem
#check Price58.R6.Leaves.Coord.greatest
#print axioms Price58.R6.Leaves.Coord.greatest
#check Price58.R6.Leaves.Coord.two
#print axioms Price58.R6.Leaves.Coord.two
#check Price58.R6.Leaves.Coord.singleton
#print axioms Price58.R6.Leaves.Coord.singleton
#check Price58.R6.Leaves.Coord.free
#print axioms Price58.R6.Leaves.Coord.free
#check Price58.R6.Leaves.join
#print axioms Price58.R6.Leaves.join
#check Price58.R6.Leaves.core_marked
#print axioms Price58.R6.Leaves.core_marked
#check Price58.R6.Leaves.core_centre
#print axioms Price58.R6.Leaves.core_centre
#check Price58.R6.Leaves.bare_contact
#print axioms Price58.R6.Leaves.bare_contact
#check Price58.R6.Leaves.bare_inside
#print axioms Price58.R6.Leaves.bare_inside
#check Price58.R6.Leaves.tri_size
#print axioms Price58.R6.Leaves.tri_size
#check Price58.R6.Leaves.mem_triangles
#print axioms Price58.R6.Leaves.mem_triangles
#check Price58.R6.Leaves.Listing
#print axioms Price58.R6.Leaves.Listing
#check Price58.R6.Leaves.Listing.valid
#print axioms Price58.R6.Leaves.Listing.valid
#check Price58.R6.Leaves.Listing.count
#print axioms Price58.R6.Leaves.Listing.count
#check Price58.R6.Leaves.enumerate
#print axioms Price58.R6.Leaves.enumerate
#check Price58.R6.LeafKit
#print axioms Price58.R6.LeafKit
#check Price58.R6.leavesOfListing
#print axioms Price58.R6.leavesOfListing
#check Price58.R6.LeafType
#print axioms Price58.R6.LeafType
#check Price58.R6.leafKit
#print axioms Price58.R6.leafKit
#check Price58.R6.hasLeafKit
#print axioms Price58.R6.hasLeafKit
#check Price58.R6.LeafKit.enlarged
#print axioms Price58.R6.LeafKit.enlarged
#check Price58.R6.LeafKit.grouped
#print axioms Price58.R6.LeafKit.grouped
#check Price58.R6.LeafKit.parts
#print axioms Price58.R6.LeafKit.parts
#check Price58.R6.LeafKit.bare
#print axioms Price58.R6.LeafKit.bare
#check Price58.R6.LeafKit.embedded_cap
#print axioms Price58.R6.LeafKit.embedded_cap
#check Price58.R6.LeafKit.safe_cap
#print axioms Price58.R6.LeafKit.safe_cap
#check Price58.R6.LeafKit.tight
#print axioms Price58.R6.LeafKit.tight
#check Price58.R6.LeafKit.D
#print axioms Price58.R6.LeafKit.D
#check Price58.R6.LeafKit.D_spec
#print axioms Price58.R6.LeafKit.D_spec
#check Price58.R6.LeafKit.triangleLeaf
#print axioms Price58.R6.LeafKit.triangleLeaf
#check Price58.R6.LeafKit.rimWitness
#print axioms Price58.R6.LeafKit.rimWitness
#check Price58.R6.LeafKit.rimLeaf
#print axioms Price58.R6.LeafKit.rimLeaf
#check Price58.R6.LeafKit.map_rim
#print axioms Price58.R6.LeafKit.map_rim
#check Price58.R6.LeafKit.map_triangle
#print axioms Price58.R6.LeafKit.map_triangle
#check Price58.R6.Leaves.index
#print axioms Price58.R6.Leaves.index
#check Price58.R6.Leaves.index_spec
#print axioms Price58.R6.Leaves.index_spec
#check Price58.R6.Leaves.precise
#print axioms Price58.R6.Leaves.precise
