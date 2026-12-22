import Order67G11CoreDiamondCases
import order67_lean.pathrank.Numbering
import order67_lean.master.SmallCensus
import order67_lean.r13survival.Certificate

/-! Use the checked four-star tables in the original project with the
present 67-label witness graph and its actual degree-eight links. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity
open G11Core.Nine (src atBit)

private def eightMaps : List SmallMap := [
  ⟨Small.link0, 1109223297410855649822, 561264208, 1377056608⟩,
  ⟨Small.link1, 1109151239816800944670, 309605728, 1361327728⟩,
  ⟨Small.link2, 443449409088627425822, 877795168, 559313968⟩,
  ⟨Small.link3, 814613713472350085646, 1160196448, 1097282848⟩,
  ⟨Small.link4, 222012060104430739982, 1126258438, 540501313⟩,
  ⟨Small.link5, 961901401333488181774, 386164018, 1663307893⟩,
  ⟨Small.link6, 222011778625159062030, 621049363, 845416213⟩]

private theorem find_map : Small.cases89.all (fun c => c.rows.length != 8 ||
    eightMaps.any (fun b => b.row.rows == c.rows)) = true := by
  decide +kernel

private theorem eight_ok : eightMaps.all SmallMap.verify = true := by decide +kernel

private def diagram {n : Nat} (b : SmallMap) (i j : Fin n) :=
  i != j && atBit b.mask i j

variable {Q : Host} {x : V}

private theorem numberEight (b : SmallMap) (hb : b ∈ eightMaps)
    (a : Ten.Frame Q x b.row.rows) :
    ∃ f : Fin b.row.rows.length → V,
      (∀ i, Q.adj x (f i)) ∧ (∀ y, Q.adj x y → ∃ i, f i = y) ∧
      Function.Injective f ∧ (∀ i j, diagram b i j = true ↔ Q.adj (f i) (f j)) := by
  let u := src (m := b.row.rows.length) b.forward
  let v := src (m := b.row.rows.length) b.backward
  have rules i := List.all_eq_true.mp (List.all_eq_true.mp eight_ok b hb) i (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq] at rules
  have vu (i) : v (u i) = i := (rules i).1.1
  have uv (i) : u (v i) = i := (rules i).1.2
  refine ⟨a.f ∘ v,fun i => a.adj _,?_,fun _ _ h =>
    Function.LeftInverse.injective uv (a.inj h),?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := a.onto y hy
    exact ⟨u i,by simp [vu]⟩
  intro i j
  have e := beq_iff_eq.mp (List.all_eq_true.mp (rules (v i)).2 (v j) (List.mem_finRange _))
  change _ = diagram b (u (v i)) (u (v j)) at e
  rw [uv,uv] at e
  rw [← e]
  exact a.row _ _

private theorem eight_coverage (k : K4Free Q) (m : Minimal Q)
    (d : R13.Diamond.Instance)
    (ok : ∀ b ∈ eightMaps, R13.Diamond.localOK d.bank d.X d.Z (diagram b) = true) :
    R13.Diamond.Coverage Q d := by
  intro x dx
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 k (R13.root_strong k m sx)
    (fun _ e => m.two_triangles e) (small_census _ (by omega) (by omega))
  let chart : PathRank.Frame Q x c.rows := by
    exact ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
  have sz : c.rows.length = 8 := (chart.chart (fun _ => False) [] []).size.trans dx
  have z := List.all_eq_true.mp find_map c hc
  simp only [sz,bne_self_eq_false,Bool.false_or] at z
  obtain ⟨b,hb,t⟩ := List.any_eq_true.mp z
  have e := eq_of_beq t
  have frame : Ten.Frame Q x b.row.rows := e.symm ▸ a
  have recoded := numberEight b hb frame
  rw [← e] at sz
  rw [sz] at recoded
  obtain ⟨f,adj,onto,inj,row⟩ := recoded
  exact ⟨⟨f,adj,onto,fun h => inj h,diagram b,fun {i j} => row i j⟩,ok b hb⟩

open G11Core.Diamond (stripes centres leaves blockers bank_valid center_valid leaf_valid)

private theorem bank_test (a : List Nat) :
    R13.Diamond.bankOK a = G11Core.Diamond.bankOK a := by rfl

private theorem center_test (a : List (List Nat)) (b : List Nat) :
    R13.Diamond.centerOK a b = G11Core.Diamond.centerOK a b := by rfl

private theorem leaf_test (a : List (List Nat)) (b : List Nat) :
    R13.Diamond.leafOK a b = G11Core.Diamond.leafOK a b := by rfl

private theorem local_test (a : List Nat) (b c : List (List Nat)) (A : R13.Diamond.Rel) :
    R13.Diamond.localOK a b c A = G11Core.Diamond.localOK a b c A := by rfl

private def stars : R13.Diamond.Instance :=
  ⟨stripes,centres,leaves,blockers,(bank_test _).trans bank_valid,
    (center_test _ _).trans center_valid,(leaf_test _ _).trans leaf_valid⟩

private theorem checked_stars (b : SmallMap) (hb : b ∈ eightMaps) :
    R13.Diamond.localOK stars.bank stars.X stars.Z (diagram b) = true := by
  rw [local_test]
  simp only [eightMaps,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact G11Core.Diamond.link0
  · exact G11Core.Diamond.link1
  · exact G11Core.Diamond.link2
  · exact G11Core.Diamond.link3
  · exact G11Core.Diamond.link4
  · exact G11Core.Diamond.link6
  · exact G11Core.Diamond.link5

/-- Two adjacent eights cannot have two common neighbours of degree eight.
The finite star tables and all seven link checks are discharged here. -/
theorem small_diamond (k : K4Free Q) (m : Minimal Q) : R13.DiamondFree Q := by
  have cov := eight_coverage k m stars checked_stars
  exact fun _ _ => R13.Diamond.light_common stars cov k m

end Erdos151.Order67.Master
