import Order67SmallResidualAtlasCheck
import Order67SmallResidualAtlasStep
import Order67ResidualDensityTwelveThree

/-! Transfer a finite extension certificate to its physical induced graph. -/
namespace Erdos151.Order67.ResidualAtlas
open Finset SimpleGraph
open scoped Classical

private theorem raw_graph {n : Nat} (A : Array Nat) (i j : Fin n) :
    (atlasGraphOfRows A).Adj i j ↔ raw A i j = true := by
  simp [atlasGraphOfRows,raw,Fin.ext_iff]

private theorem extension_graph {n : Nat} (A : Array Nat) (m : Nat) (i j : Fin (n+1)) :
    (atlasInsertGraph (atlasGraphOfRows (n:=n) A) (atlasMaskOfNat n m)).Adj i j ↔
      edge n A m i j = true := by
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases <;> simp [atlasInsertGraph,atlasLastAdj,atlasMaskOfNat,edge]
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp [atlasInsertGraph,atlasLastAdj,atlasMaskOfNat,edge]
    | cast j => simpa [atlasInsertGraph,atlasLastAdj,edge] using raw_graph A i j

theorem iso_of_check {n : Nat} {A B : Array Nat} {m code : Nat}
    (h : isoCheck n A B m code=true) :
    Nonempty (atlasInsertGraph (atlasGraphOfRows (n:=n) A) (atlasMaskOfNat n m) ≃g
        atlasGraphOfRows (n:=n+1) B) := by
  let p := permIndex code
  let q (i : Nat) := permIndex code (n+1+i)
  have spec (i : Fin (n+1)) :
      (p i<n+1 ∧ q i<n+1 ∧ q (p i)=i ∧ p (q i)=i) ∧
      ∀ j : Fin (n+1), edge n A m i j = raw B (p i) (p j) := by
    obtain ⟨hh,he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    exact ⟨of_decide_eq_true hh,fun j => beq_iff_eq.mp (List.all_eq_true.mp he j (List.mem_finRange j))⟩
  let e : Fin (n+1) ≃ Fin (n+1) := {
    toFun := fun i => ⟨p i,(spec i).1.1⟩
    invFun := fun i => ⟨q i,(spec i).1.2.1⟩
    left_inv := fun i => Fin.ext (spec i).1.2.2.1
    right_inv := fun i => Fin.ext (spec i).1.2.2.2 }
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro i j
  rw [raw_graph,extension_graph,(spec i).2 j]
  rfl

set_option maxHeartbeats 900000 in
theorem witness_check_sound {n : Nat} {A : Array Nat} {next : Array (Array Nat)} {m code : Nat}
    (h : witnessCheck n A next m code = true)
    (model : Model (atlasInsertGraph (atlasGraphOfRows (n:=n) A) (atlasMaskOfNat n m))) :
    ∃ i : Fin next.size, Nonempty (atlasInsertGraph (atlasGraphOfRows (n:=n) A) (atlasMaskOfNat n m) ≃g
      atlasGraphOfRows (n:=n+1) next[i]) := by
  let N := n+1
  let w := code/8
  let F := atlasInsertGraph (atlasGraphOfRows (n:=n) A) (atlasMaskOfNat n m)
  let E (i j : Fin N) := edge n A m i j
  let L := selected N w
  let T := L.toFinset
  have hT (i : Fin N) : i∈T ↔ i∈L := List.mem_toFinset
  have hcard : T.card=L.length := List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)
  have adj (i j : Fin N) : F.Adj i j ↔ E i j = true := extension_graph A m i j
  obtain ⟨hf,hi,hs⟩ := model
  unfold witnessCheck at h
  split at h
  · obtain ⟨h4,hC⟩ := Bool.and_eq_true_iff.mp h
    exfalso
    apply hf T
    refine ⟨?_,hcard.trans (beq_iff_eq.mp h4)⟩
    intro i hI j hJ hne
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hC i ((hT i).mp hI)) j ((hT j).mp hJ)
    exact (adj i j).mpr (by simpa [hne] using hh)
  · obtain ⟨h4,hC⟩ := Bool.and_eq_true_iff.mp h
    have hI : F.IsIndepSet T := by
      intro i hI j hJ _ he
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hC i ((hT i).mp hI)) j ((hT j).mp hJ)
      change (!(E i j)) = true at hh
      simp [(adj i j).mp he] at hh
    have hlen : T.card=4 := hcard.trans (beq_iff_eq.mp h4)
    have := hi T hI
    omega
  · obtain ⟨h5,hC⟩ := Bool.and_eq_true_iff.mp h
    have localRow (i : Fin N) (hI : i∈T) (j : Fin N) (hJ : j∈T) (he : F.Adj i j) :
        (L.all (fun t => !(E i t && E j t))) = true ∧
          ((List.finRange N).any (fun t => E t i && E t j)) = true := by
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hC i ((hT i).mp hI)) j ((hT j).mp hJ)
      change ((!E i j) || _) = true at hh
      simpa only [(adj i j).mp he,Bool.not_true,Bool.false_or,Bool.and_eq_true] using hh
    have hSafe : Safe F T := by
      constructor
      · intro i hI j hJ t ht ⟨hij,hit,hjt⟩
        have hr := List.all_eq_true.mp (localRow i hI j hJ hij).1 t ((hT t).mp ht)
        simp [(adj i t).mp hit,(adj j t).mp hjt] at hr
      · intro i hI j hJ ⟨he,hbare⟩
        obtain ⟨t,_,hcommon⟩ := List.any_eq_true.mp (localRow i hI j hJ he).2
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hcommon
        exact hbare ⟨t,(adj t i).mpr h1,(adj t j).mpr h2⟩
    have hlen : T.card=5 := hcard.trans (beq_iff_eq.mp h5)
    have := hs T hSafe
    omega
  · obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
    let z : Fin N := ⟨w,of_decide_eq_true hb⟩
    let K := (List.finRange N).filter fun i : Fin N => E z i
    have hlen : K.toFinset.card=K.length := List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)
    have hbig : 5≤K.length := of_decide_eq_true hh
    have hSafe : Safe F K.toFinset := by
      have member (i : Fin N) (hi : i∈K.toFinset) : F.Adj z i :=
        (adj z i).mpr (by simpa [K] using hi)
      constructor
      · intro i hi j hj k hk
        exact residual_neighbor_triple_triangle_free hf (member i hi) (member j hj) (member k hk)
      · intro i hi j hj hb
        exact hb.2 ⟨z,member i hi,member j hj⟩
    have hsmall := hs K.toFinset hSafe
    omega
  · obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
    let j : Fin next.size := ⟨w%256,of_decide_eq_true hb⟩
    refine ⟨j,?_⟩
    have iso := iso_of_check hh
    have hb' : code/8%256<next.size := of_decide_eq_true hb
    change Nonempty (_ ≃g atlasGraphOfRows (n:=n+1) next[code/8%256])
    simpa only [Array.getElem?_eq_getElem hb',Option.getD_some] using iso
  · contradiction

#print axioms iso_of_check
#print axioms witness_check_sound
end Erdos151.Order67.ResidualAtlas
