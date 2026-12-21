import order67_lean.master.H37MixedBound
import order67_lean.master.H37MixedLinear
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host}

namespace H37Mixed
open Five35 (Prices Row tags term At)

theorem exclude {z lo up : Int} {top : Nat} (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (sz : supportSize G = 30)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    (low : z ≤ exc (J G) + crossing G) (hi : exc (J G) ≤ top ∨ 34 ≤ top) (sm : top ≤ 52)
    (lw : lo ≤ Selection.width G) (hw : Selection.width G ≤ up ∨ 1472 ≤ up) (prices : Band z top lo up) : False := by
  obtain ⟨_,one,_⟩ := (small_cut_bounds f.free f.cap stop done few).resolve_left
    (fun q => by omega)
  obtain ⟨p,_,maxW,_⟩ := geometry f stop h sz hi low five few one
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨P,k,cells,ok,pairs⟩ := prices
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨lp,endp⟩,dom⟩,a⟩,b⟩ := ok
  have rows := covers (P := {P with rows := cells}) f stop done p dom
  let s := fun x => Classical.choose (rows x)
  have mem (x) : s x ∈ cells := (Classical.choose_spec (rows x)).1
  have atx (x) : At G x (s x) := (Classical.choose_spec (rows x)).2
  let D := tilt P k (Selection.width G)
  have row (x) : checkRow top D (Selection.width G) (s x) = true :=
    line_check (P := P) (s := s x) (k := k) lw (by omega : Selection.width G ≤ up) (a _ (mem x)) (b _ (mem x))
  have total := Exterior41.total_le (fun x =>
    vertex f stop few done p.s.part p pr.pure l tables fl dh sm (Int.le_refl _) s atx x (row x))
  have lower := term_total p D s atx
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at pairs
  have bad := PurePrices.antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have good : 0 < 30*D.a + 36*D.h + D.mx + (D.m:Int)*(240+z) +
      (D.w:Int)*Selection.width G := pos_check (P := P) (k := k) lw (by omega : Selection.width G ≤ up) lp endp
  omega

end H37Mixed


end Erdos151.Order67.Master
