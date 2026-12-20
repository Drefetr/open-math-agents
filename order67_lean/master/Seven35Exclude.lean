import order67_lean.master.Seven35Bound
import order67_lean.master.Seven35Linear
import order67_lean.master.Seven35Width
import order67_lean.master.Seven35Band30
import order67_lean.master.Seven35Band48
import order67_lean.master.Seven35Band50
import order67_lean.master.Seven35Band52

/-! The remaining mixed-high intervals at support 32, using two
ordinary deletion bounds and the weighted lower bound on width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host}

namespace Seven35
open Five35 (Prices Row tags term At)

theorem exclude {z lo : Int} {top : Nat} (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 32)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    (low : z ≤ exc (J G) + crossing G) (hi : exc (J G) ≤ top) (sm : top ≤ 52)
    (lw : lo ≤ Selection.width G) (prices : Band z top lo 1456) : False := by
  obtain ⟨_,one,_⟩ := (small_cut_bounds f.free f.cap stop done few).resolve_left
    (fun q => by omega)
  obtain ⟨p,_,hw,_⟩ := geometry f stop h sz hi low five few one
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨P,k,cells,ok,pairs⟩ := prices
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,a⟩,b⟩ := ok
  have rows := covers (P := {P with rows := cells}) f stop done p dom
  let s := fun x => Classical.choose (rows x)
  have mem (x) : s x ∈ cells := (Classical.choose_spec (rows x)).1
  have atx (x) : At G x (s x) := (Classical.choose_spec (rows x)).2
  let D := tilt P k (Selection.width G)
  have row (x) : checkRow top D (Selection.width G) (s x) = true :=
    line_check (P := P) (s := s x) (k := k) lw hw (a _ (mem x)) (b _ (mem x))
  have total := Exterior41.total_le (fun x =>
    vertex f done p.s.part p pr.pure l tables fl dh sm (Int.le_refl _) s atx x (row x))
  have lower := term_total p D s atx
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at pairs
  have bad := PurePrices.antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have good : 0 < 32*D.a + 34*D.h + D.mx + (D.m:Int)*(256+z) +
      (D.w:Int)*Selection.width G := pos_check (P := P) (k := k) lw hw lp up
  omega

end Seven35

theorem exclude_mixed35_large (f : Facts G) (l : Lower) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 32)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    (e : (26 ≤ exc (J G) ∧ exc (J G) ≤ 30) ∨
      (46 ≤ exc (J G) ∧ exc (J G) ≤ 52)) : False := by
  have ev := f.even
  have wd := (Selection.width_even G).2
  have lower := @Seven35.lower G f stop l sz five few dh
  have finish := @Seven35.exclude G
  rcases e with small|large
  · have := @lower 30 838 (by omega) (by decide) (by decide) (by decide +kernel)
    exact @finish 31 1328 30 f l tables fl stop done h sz five few dh (by omega) (by omega)
      (by decide) (by omega) Seven35.Band30.check
  by_cases a : exc (J G) ≤ 48
  · have := @lower 48 1627 a (by decide) (by decide) (by decide +kernel)
    exact @finish 51 1302 48 f l tables fl stop done h sz five few dh (by omega) (by omega)
      (by decide) (by omega) Seven35.Band48.check
  by_cases b : exc (J G) ≤ 50
  · have := @lower 50 1671 b (by decide) (by decide) (by decide +kernel)
    exact @finish 55 1300 50 f l tables fl stop done h sz five few dh (by omega) (by omega)
      (by decide) (by omega) Seven35.Band50.check
  have := @lower 52 1875 large.2 (by decide) (by decide) (by decide +kernel)
  exact @finish 57 1292 52 f l tables fl stop done h sz five few dh (by omega) (by omega)
    (by decide) (by omega) Seven35.Band52.check

end Erdos151.Order67.Master
