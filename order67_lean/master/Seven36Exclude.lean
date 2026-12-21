import order67_lean.master.Seven36Bound
import order67_lean.master.Seven36Linear
import order67_lean.master.Seven36Width
import order67_lean.master.Seven36Band32L
import order67_lean.master.Seven36Band32H
import order67_lean.master.Seven36Band40
import order67_lean.master.Seven36BandWide

/-! Prices for the exposed high at 31 actives. In the last band,
the order floor allows the same deletion table even at excess 52. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host}

namespace Seven36
open Five35 (Prices Row tags term At)

theorem exclude {z lo up : Int} {top : Nat} (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (sz : supportSize G = 31)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    (low : z ≤ exc (J G) + crossing G) (hi : exc (J G) ≤ top ∨ 42 ≤ top) (sm : top ≤ 52)
    (lw : lo ≤ Selection.width G) (hw : Selection.width G ≤ up ∨ 1464 ≤ up) (prices : Band z top lo up) : False := by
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
    vertex f done p.s.part p pr.pure l tables fl dh sm (Int.le_refl _) s atx x (row x))
  have lower := term_total p D s atx
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at pairs
  have bad := PurePrices.antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have good : 0 < 31*D.a + 35*D.h + D.mx + (D.m:Int)*(248+z) +
      (D.w:Int)*Selection.width G := pos_check (P := P) (k := k) lw (by omega : Selection.width G ≤ up) lp endp
  omega

end Seven36


theorem exclude_mixed36_large (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (sz : supportSize G = 31)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    (lo : 28 ≤ exc (J G)) (hi : exc (J G) ≤ 52) : False := by
  have ev := f.even
  have wd := (Selection.width_even G).2
  have lower := @Seven36.lower G f stop l (by omega) five few dh
  have finish := @Seven36.exclude G
  by_cases a : exc (J G) ≤ 32
  · have := @lower 32 940 a (by decide) (by decide) (by decide +kernel)
    by_cases b : Selection.width G ≤ 1350
    · exact @finish 33 1320 1350 32 f l tables fl stop done h sz five few dh
        (by omega) (by omega) (by decide) (by omega) (.inl b) Seven36.Band32L.check
    exact @finish 33 1350 1464 32 f l tables fl stop done h sz five few dh
      (by omega) (by omega) (by decide) (by omega) (.inr (by decide)) Seven36.Band32H.check
  by_cases b : exc (J G) ≤ 40
  · have := @lower 40 1379 b (by decide) (by decide) (by decide +kernel)
    exact @finish 39 1308 1464 40 f l tables fl stop done h sz five few dh
      (by omega) (by omega) (by decide) (by omega) (.inr (by decide)) Seven36.Band40.check
  have width : 1292 ≤ Selection.width G := by
    by_cases c : exc (J G) ≤ 50
    · have := @lower 50 1671 c (by decide) (by decide) (by decide +kernel)
      omega
    have := @lower 52 1875 hi (by decide) (by decide) (by decide +kernel)
    omega
  exact @finish 47 1292 1464 48 f l tables fl stop done h sz five few dh
    (by omega) (by omega) (by decide) width (.inr (by decide)) Seven36.BandWide.check

end Erdos151.Order67.Master
