import Order67ThirteenHighTwelveProfileScannedProbe
import Order67ThirteenHighTwelveMarkDropCover
import Order67ThirteenHighTwelveProfileDropLabels

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankElevenLowIncidence (highMask)
open scoped Classical

private theorem bit_of_absorption {s m j : Nat} (h : s &&& m=m) (hb : m.testBit j=true) :
    s.testBit j=true := by
  have ht := congrArg (fun v : Nat => v.testBit j) h
  simp only [Nat.testBit_and,hb,Bool.and_true] at ht
  exact ht

private theorem label_of_marked_intersection {S : Finset (Fin 13)} (h : setWord S &&& 7 ≠ 0) :
    ∃ j ∈ S, j.val < 3 := by
  obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and,Bool.and_eq_true] at hk
  have hk3 : k<3 := by
    by_contra! hh
    have hf := Nat.testBit_lt_two_pow ((by decide : 7 < 2^3).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) hh))
    rw [hf] at hk
    exact Bool.noConfusion hk.2
  let j : Fin 13 := ⟨k,by omega⟩
  exact ⟨j,(setWord_test S j).mp hk.1,hk3⟩

theorem labelled_drop_profile_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (h : AfterIsolation.Conclusion G H) (hImg : univ.map e=H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {cols : List (Nat × Nat)} (hScan : DropInterval p cols 0 8192) (hCols : coverBits cols=true)
    (hRows : RowsFor (fun j => row p.rows j) F) (hGrade : ∀ i, bareDegree G (e i)=p.b i)
    (h7 : ∀ i, 7 ≤ p.b i) (hMark : ∀ i : Fin 13, spokes G H (e i)=8 ↔ i.val < 3) : False := by
  let M := H.filter fun v => spokes G H v=8
  have hMem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hLabel (z : Fin 67) (hz : z ∈ H) : ∃ i, e i=z := by
    obtain ⟨i,_,hi⟩ := mem_map.mp (hImg.symm ▸ hz)
    exact ⟨i,hi⟩
  have hCap (i : Fin 13) := (hGrade i).le
  have hProbe (i : Fin 13) := selected_highs_of_drop_scan ctx ha hHigh hImg hAdj hScan hRows hCap i (hGrade i) (h7 i)
  have hPure (z : Fin 67) (hz : z ∈ H) : ∀ l ∉ H, G.Adj z l → Bare G z l := by
    obtain ⟨i,rfl⟩ := hLabel z hz
    exact low_pure_of_complete_drop_scan ctx ha hHigh hImg hAdj hScan hRows hCap i (hGrade i) (h7 i)
  have hDrop : ∃ l ∈ lows H, 2 ≤ (highMask G H l ∩ M).card ∧ 3 ≤ (highMask G H l).card := by
    obtain ⟨z,hOut,hr,_⟩ := hProbe 0
    obtain ⟨h6,hRet,hM,hZero⟩ := hr rfl
    obtain ⟨j,hj,hj3⟩ := label_of_marked_intersection hM
    have hjP : e j ∈ z.J ∩ H := mem_inter.mpr ⟨(mem_filter.mp hj).2,hMem j⟩
    obtain ⟨l,hl,_,hTwo,hThree⟩ := RankTwelveMask.physical_markdrop h z (hMem 0)
      ((hMark 0).mpr (by decide)) hOut (P := z.J ∩ H) Subset.rfl hjP ((hMark j).mpr hj3)
      (fun q hq => hPure q (mem_inter.mp hq).2) hZero (r := 5) hRet h6
    exact ⟨l,hl,hTwo,hThree⟩
  apply RankTwelveMask.physical_markdrop_contradicts_endpoint_cover hDrop
  intro z hz
  obtain ⟨j,rfl⟩ := hLabel z hz
  obtain ⟨c,hc,hTest⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCols j (List.mem_finRange j))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hTest
  let i : Fin 13 := ⟨c.1,hTest.1.1⟩
  obtain ⟨t,_,_,hSpan⟩ := hProbe i
  obtain ⟨hInc,hZero⟩ := hSpan c hc rfl
  have hPick (v : Fin 13) (hv : c.2.testBit v.val=true) : e v ∈ t.J ∩ H :=
    mem_inter.mpr ⟨(mem_filter.mp ((setWord_test (selectedLabels e t.J) v).mp (bit_of_absorption hInc hv))).2,hMem v⟩
  refine ⟨bareRow G (e i),t,t.J ∩ H,?_,hPick j hTest.2,Subset.rfl,hZero⟩
  intro y hy
  obtain ⟨v,rfl⟩ := hLabel y (mem_filter.mp hy).1
  have hv3 := (hMark v).mp (mem_filter.mp hy).2
  have hBits : ∀ k : Fin 13, k.val<3 → (7 : Nat).testBit k.val=true := by decide
  exact hPick v (bit_of_absorption hTest.1.2 (hBits v hv3))

#print axioms labelled_drop_profile_impossible
end Erdos151.Order67.RankTwelveProfile
