import order67_lean.master.PathCensus

/-! Number the residual vertices with the designated source first.
When the certificate calls for a particular arc, its destination is
second. All other neighbours of the source precede the non-neighbours.
Unused labels are isolated in the auxiliary graph. -/
namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41
open scoped Classical
variable {H : Host} {W : Set67} {t z : V}

structure Numbered (H : Host) (W : Set67) (t z : V) where
  f : I → V
  s : I → Prop
  inj : ∀ i j, s i → s j → f i = f j → i = j
  onto : ∀ u, W u → ∃ i, s i ∧ f i = u
  start : s 0 ∧ f 0 = t
  dest : z ≠ t → s 1 ∧ f 1 = z
  ordered : (z ≠ t → H.adj t z) → ∃ d, d ≤ 6 ∧ ∀ i : I, 0 < i → (s i ∧ H.adj t (f i) ↔ i.val ≤ d)

theorem arrange (wt : W t) (wz : W z) (arc : z ≠ t → H.adj t z) :
    ∃ A B : List V, (t :: (A ++ B)).Nodup ∧ (∀ i, i ∈ t :: (A ++ B) ↔ W i) ∧
      (∀ i, i ∈ A → H.adj t i) ∧ (∀ i, i ∈ B → ¬ H.adj t i) ∧
      (z ≠ t → ∃ l, A = z :: l) := by
  let L := List.finRange 67
  let A := L.filter fun i => decide (W i ∧ H.adj t i ∧ i ≠ z)
  let B := L.filter fun i => decide (W i ∧ ¬ H.adj t i ∧ i ≠ t)
  have a (i) : i ∈ A ↔ W i ∧ H.adj t i ∧ i ≠ z := by simp [A,L]
  have b (i) : i ∈ B ↔ W i ∧ ¬ H.adj t i ∧ i ≠ t := by simp [B,L]
  have ab : (A ++ B).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange _).sublist List.filter_sublist,
      (List.nodup_finRange _).sublist List.filter_sublist,
      fun i p j q e => (b j |>.mp q).2.1 (e ▸ (a i |>.mp p).2.1)⟩
  have nt : t ∉ A ++ B := by simp [a,b,H.loopless]
  have a' : ∀ i, i ∈ A → H.adj t i := fun i p => ((a i).mp p).2.1
  have b' : ∀ i, i ∈ B → ¬ H.adj t i := fun i p => ((b i).mp p).2.1
  by_cases e : z = t
  · subst z
    refine ⟨A,B,List.nodup_cons.mpr ⟨nt,ab⟩,?_,a',b',fun h => (h rfl).elim⟩
    intro i
    simp only [List.mem_cons,List.mem_append,a,b]
    grind
  have adj := arc e
  have nz : z ∉ A ++ B := by simp [a,b,adj]
  refine ⟨z::A,B,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨nz,ab⟩⟩,?_,?_,b',fun _ => ⟨A,rfl⟩⟩
  · exact fun h => (List.mem_cons.mp h).elim (Ne.symm e) nt
  · intro i
    simp only [List.mem_cons,List.mem_append,a,b]
    grind
  intro i h
  exact (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ adj) (a' i)


theorem labels (small : count W ≤ 7) (wt : W t) (wz : W z) (arc : z ≠ t → H.adj t z) :
    Nonempty (Numbered H W t z) := by
  obtain ⟨A,B,nd,mem,near,far,dst⟩ := arrange wt wz arc
  let L := t :: (A ++ B)
  have len : L.length ≤ 7 := Nat.le_trans (nd.length_le_of_subset
    (l₂ := (List.finRange 67).filter fun i => decide (W i))
    (fun i h => by simp [(mem i).mp h])) small
  let f := fun i : I => L[i.val]?.getD t
  let s := fun i : I => i.val < L.length
  have rd (i) (h : s i) : f i = L[i.val] := by simp [f,List.getElem?_eq_getElem h]
  refine ⟨f,s,?_,?_,⟨Nat.zero_lt_succ _,rfl⟩,?_,fun _ => ⟨A.length,?_,?_⟩⟩
  · intro i j hi hj eq
    rw [rd i hi,rd j hj] at eq
    exact Fin.ext ((List.getElem_inj nd).mp eq)
  · intro u hu
    obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp ((mem u).mpr hu)
    exact ⟨⟨i,Nat.lt_of_lt_of_le lt len⟩,lt,(rd _ lt).trans e⟩
  · intro ne
    obtain ⟨l,eq⟩ := dst ne
    simp [s,L,f,eq]
  · simp only [L,List.length_cons,List.length_append] at len
    omega
  intro i pos
  let j := i.val - 1
  have p : 0 < i.val := pos
  have val : i.val = j+1 := by unfold j;omega
  have atPos (si : s i) (le : j < (A++B).length) : f i = (A++B)[j] := by
    rw [rd i si]
    simp [L,val]
  constructor
  · rintro ⟨si,e⟩
    apply Nat.le_of_not_gt
    intro large
    have le : j < (A++B).length := by
      change i.val < (A++B).length+1 at si
      omega
    rw [atPos si le,List.getElem_append_right (show A.length ≤ j by omega)] at e
    exact far _ (List.getElem_mem _) e
  intro le
  have lt : j < A.length := by omega
  have long : j < (A++B).length := by rw [List.length_append];omega
  have si : s i := by change i.val < (A++B).length+1; omega
  refine ⟨si,?_⟩
  rw [atPos si long,List.getElem_append_left lt]
  exact near _ (List.getElem_mem _)

def Numbered.graph (a : Numbered H W t z) : Graph I where
  adj i j := a.s i ∧ a.s j ∧ H.adj (a.f i) (a.f j)
  symm h := ⟨h.2.1,h.1,H.symm h.2.2⟩
  loopless _ h := H.loopless _ h.2.2

theorem recipe (k : K4Free H) (a : Numbered H W t z) (arc : z ≠ t → H.adj t z) :
    ∃ p, head p 0 = (if z ≠ t then 1 else 0) ∧ Valid a.graph p := by
  obtain ⟨d,b,order⟩ := a.ordered arc
  have four : K4Free a.graph := fun _ _ _ _ x y u s => k _ _ _ _ x.2.2 y.2.2 u.2.2
    ⟨s.1.2.2,s.2.1.2.2,s.2.2.2.2⟩
  have row : Profile a.graph d := by
    intro j pj
    simpa only [Numbered.graph,a.start.1,a.start.2,true_and] using order j pj
  have need : decide (z ≠ t) = true → 0 < d := by
    intro h
    have ne := of_decide_eq_true h
    obtain ⟨s,e⟩ := a.dest ne
    exact (order 1 (by decide)).mp ⟨s,e.symm ▸ arc ne⟩
  simpa only [decide_eq_true_eq] using certify four b row _ need

end Erdos151.Order67.Master.Heads
