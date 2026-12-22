import order67_lean.master.Spend36

/-! In a covered marked link, put q and the neighbours of p on the
same side. Every internal edge then joins q to a common neighbour.
A witness through the centre precludes a one-exception split. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Lower33

theorem two_twins {G : Host} {x p q : V} (f : Facts G) (_stop : NoSigning G)
    (part : Exterior G) (xp : (marked G).adj x p) (xq : (marked G).adj x q)
    (_ne : p ≠ q) (_ind : ¬ G.adj p q)
    (cover : ∀ i, (marked G).adj x i → i ≠ p → i ≠ q → G.adj i p ∨ G.adj i q) :
    2 ≤ count (fun i => (marked G).adj x i ∧ G.adj i p ∧ G.adj i q) := by
  classical
  let C := fun i => (marked G).adj x i ∧ G.adj i p ∧ G.adj i q
  change 2 ≤ count C
  apply Nat.le_of_not_gt
  intro few
  have unique {i j} (hi : C i) (hj : C j) : i = j := by
    apply Classical.byContradiction
    intro diff
    have h : count (fun k => k = j) < count C :=
      count_lt (fun _ e => e.symm ▸ hj) hi diff
    rw [count_singleton] at h
    omega
  have xj : (J G).adj x p := by rw [part.exactMarks]; exact xp
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp xj.2.1
  let side := fun i => i = q ∨ G.adj i p
  have edge {i j} (hi : Q.adj x i) (hj : Q.adj x j) (e : Q.adj i j)
      (eq : decide (side i) = decide (side j)) :
      (i = q ∧ C j) ∨ (j = q ∧ C i) := by
    have agree : side i ↔ side j := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
    have xi := w.1 hi
    have xj := w.1 hj
    have ij := (w.1 e).1
    by_cases ai : side i
    · have aj := agree.mp ai
      rcases ai with rfl|ip <;> rcases aj with rfl|jp
      · exact (G.loopless _ ij).elim
      · exact .inl ⟨rfl,xj,jp,G.symm ij⟩
      · exact .inr ⟨rfl,xi,ip,ij⟩
      exact (f.free x i j p xi.1 xj.1 xp.1 ⟨ij,jp,G.symm ip⟩).elim
    have aj := fun h => ai (agree.mpr h)
    have ni : i ≠ p := fun h => aj (.inr (h ▸ G.symm ij))
    have nj : j ≠ p := fun h => ai (.inr (h ▸ ij))
    have iq := (cover i xi ni (fun h => ai (.inl h))).resolve_left (fun h => ai (.inr h))
    have jq := (cover j xj nj (fun h => aj (.inl h))).resolve_left (fun h => aj (.inr h))
    exact (f.free x i j q xi.1 xj.1 xq.1 ⟨ij,jq,G.symm iq⟩).elim
  apply WitnessCore.no_split w.2 s
  refine ⟨fun i => decide (side i),?_⟩
  intro i j k l hi hj ij a hk hl kl b
  rcases edge hi hj ij a with ⟨ii,jj⟩|⟨jj,ii⟩ <;>
    rcases edge hk hl kl b with ⟨kk,ll⟩|⟨ll,kk⟩
  · exact .inl ⟨ii.trans kk.symm,unique jj ll⟩
  · exact .inr ⟨ii.trans ll.symm,unique jj kk⟩
  · exact .inr ⟨unique ii ll,jj.trans kk.symm⟩
  exact .inl ⟨unique ii kk,jj.trans ll.symm⟩

end Erdos151.Order67.Master.Spend36
