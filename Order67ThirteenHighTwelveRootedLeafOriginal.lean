import Order67ThirteenHighTwelveRootedLeafData
import Order67ThirteenHighTwelveProfilePermutation

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem leaf_row_ofFn (f : Fin 13 → Nat) (i : Fin 13) : row (Array.ofFn f) i = f i := by
  simp [row,i.isLt]

theorem checked_rooted_leaf_realizes_supplied_profile {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {e : Fin 13 ↪ Fin 67} {r : RootedLeaf} (hV : ValidRootedLeaf r)
    (h3 : (H.filter (fun z => spokes G H z=8)).card=3) (hImg : univ.map e=H)
    (hAdj : ∀ i j : Fin 13, (row r.word i).testBit j=true ↔ Bare G (e i) (e j))
    (hGrade : ∀ i : Fin 13, bareDegree G (e i) ≤ row r.cap i ∧
      (8≤row r.cap i → bareDegree G (e i)=row r.cap i)) : Realizes G H r.target := by
  obtain ⟨_,_,hm,hInj,hSurj,hRows,hCaps⟩ := hV
  let lo := Array.ofFn (fun i : Fin 13 => if 8≤row r.cap i then row r.cap i else 0)
  have hBoth (i : Fin 13) : row lo i ≤ bareDegree G (e i) ∧ bareDegree G (e i) ≤ row r.cap i := by
    refine ⟨?_,(hGrade i).1⟩
    rw [show lo = Array.ofFn (fun i : Fin 13 => if 8≤row r.cap i then row r.cap i else 0) from rfl,leaf_row_ofFn]
    split
    next hg => exact ((hGrade i).2 hg).ge
    next => exact Nat.zero_le _
  apply realizes_of_grade_interval_permutation (h3.trans hm.symm) hImg hAdj hBoth r.label
    ⟨fun i j => hInj i j,hSurj⟩ hRows
  intro i
  refine ⟨(hCaps i).1,?_⟩
  intro h8
  have he := (hCaps i).2 h8
  rw [show lo = Array.ofFn (fun i : Fin 13 => if 8≤row r.cap i then row r.cap i else 0) from rfl,
    leaf_row_ofFn,if_pos (h8.trans_eq he),he]

#print axioms checked_rooted_leaf_realizes_supplied_profile
end Erdos151.Order67.RankTwelveProfile
