import order67_lean.master.PathLabelling
import order67_lean.master.PathPairLogic

namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41
open scoped Classical
variable {H : Host} {W : Set67} {x y z : V}

theorem pairLabels (small : count W ≤ 7) (wx : W x) (wz : W z) (wy : W y)
    (ne : x ≠ z) (xz : ¬ H.adj x z) (arc : y ≠ x → H.adj x y) :
    ∃ (a : Numbered H W x z) (d : Nat), d ≤ 5 ∧ PairProfile a.graph d ∧
      (y ≠ x → a.s 2 ∧ a.f 2 = y) := by
  have ny : y ≠ z := fun e => xz (e ▸ arc (fun h => ne (h.symm.trans e)))
  let U := fun i => W i ∧ i ≠ z
  obtain ⟨A,B,old,mem',near,far,dst⟩ := arrange (W := U) ⟨wx,ne⟩ ⟨wy,ny⟩ arc
  let L := x :: z :: (A ++ B)
  have nd : L.Nodup := by
    have nn := List.nodup_cons.mp old
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim ne nn.1,
      List.nodup_cons.mpr ⟨fun h => ((mem' z).mp (List.mem_cons.mpr (.inr h))).2 rfl,nn.2⟩⟩
  have mem (i) : i ∈ L ↔ W i := by
    have iff := mem' i
    simp only [List.mem_cons,U,L] at iff ⊢
    grind
  have len : L.length ≤ 7 := Nat.le_trans (nd.length_le_of_subset
    (l₂ := (List.finRange 67).filter fun i => decide (W i))
    (fun i h => by simp [(mem i).mp h])) small
  let f := fun i : I => L[i.val]?.getD x
  let s := fun i : I => i.val < L.length
  have rd (i) (h : s i) : f i = L[i.val] := by simp [f,List.getElem?_eq_getElem h]
  let a : Numbered H W x z := ⟨f,s,by
    intro i j hi hj eq
    rw [rd i hi,rd j hj] at eq
    exact Fin.ext ((List.getElem_inj nd).mp eq),by
    intro u hu
    obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp ((mem u).mpr hu)
    exact ⟨⟨i,Nat.lt_of_lt_of_le lt len⟩,lt,(rd _ lt).trans e⟩,
    ⟨Nat.zero_lt_succ _,rfl⟩,fun _ => ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),rfl⟩,
    fun e => (xz (e ne.symm)).elim⟩
  refine ⟨a,A.length,?_,?_,?_⟩

  · simp only [L,List.length_cons,List.length_append] at len
    omega
  · intro i pos
    have p : 0 < i.val := pos
    by_cases e : i.val = 1
    · have eq : i = 1 := Fin.ext e
      subst i
      rw [show (1 : I).val = 1 from rfl]
      exact iff_of_false (fun t => xz t.2.2) (fun t => by omega)
    change (s 0 ∧ s i ∧ H.adj x (f i)) ↔ _
    let j := i.val - 2
    have val : i.val = j+2 := by unfold j;omega
    have atPos (si : s i) (le : j < (A++B).length) : f i = (A++B)[j] := by
      rw [rd i si]
      simp [L,val]
    constructor
    · rintro ⟨_,si,h⟩
      refine ⟨by omega,Nat.le_of_not_gt (fun large => ?_)⟩
      have le : j < (A++B).length := by
        change i.val < (A++B).length+2 at si
        omega
      rw [atPos si le,List.getElem_append_right (show A.length ≤ j by omega)] at h
      exact far _ (List.getElem_mem _) h
    rintro ⟨_,le⟩
    have lt : j < A.length := by omega
    have long : j < (A++B).length := by rw [List.length_append];omega
    have si : s i := by change i.val < (A++B).length+2; omega
    refine ⟨a.start.1,si,?_⟩
    rw [atPos si long,List.getElem_append_left lt]
    exact near _ (List.getElem_mem _)
  intro ne'
  obtain ⟨l,eq⟩ := dst ne'
  change s 2 ∧ f 2 = y
  simp [s,L,f,eq]

end Erdos151.Order67.Master.Heads
