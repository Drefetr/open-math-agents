import order67_lean.master.FlexTransfer

/-! The geometry of TwoTwins36 and LinkCover36 works for every
pure partition. No order or high-count hypothesis is needed. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 Lower33

structure Partition (G : Host) : Prop where
  pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v
  exactMarks : J G = marked G

end Erdos151.Order67.Master.PureSide

/-! In a covered marked link, put q and the neighbours of p on the
same side. Every internal edge then joins q to a common neighbour.
A witness through the centre precludes a one-exception split. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 LowerPrices Lower33

theorem two_twins {G : Host} {x p q : V} (f : Facts G) (_stop : NoSigning G)
    (part : Partition G) (xp : (marked G).adj x p) (xq : (marked G).adj x q)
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

end Erdos151.Order67.Master.PureSide

/-! A dominating independent pair in a marked link is unique.
If two such pairs have a point in common, its neighbourhood
and complement give a split with at most one exception.
If the pairs are disjoint, both common neighbours of the first pair
must belong to the second, which forces a bipartite link. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host} {a p q r s : V}

structure LinkCover (G : Host) (a p q : V) : Prop where
  left : (marked G).adj a p
  right : (marked G).adj a q
  diff : p ≠ q
  ind : ¬ G.adj p q
  cover : ∀ i, (marked G).adj a i → i ≠ p → i ≠ q → G.adj i p ∨ G.adj i q

namespace LinkCover

theorem swap (h : LinkCover G a p q) : LinkCover G a q p :=
  ⟨h.right,h.left,h.diff.symm,fun e => h.ind (G.symm e),
    fun i e n m => (h.cover i e m n).symm⟩

theorem noOneEdge (f : Facts G) (part : Partition G) (ap : (marked G).adj a p)
    (edge : ∀ i j, (marked G).adj a i → (marked G).adj a j → G.adj i j →
      ¬ G.adj i p → ¬ G.adj j p → (i = q ∧ j = r) ∨ (i = r ∧ j = q)) : False := by
  obtain ⟨Q,w,t⟩ := WitnessCore.active_iff.mp (positiveA part ap)
  apply WitnessCore.no_split w.2 t
  refine ⟨fun i => decide (G.adj i p),?_⟩
  have only (i j : V) (ai : Q.adj a i) (aj : Q.adj a j) (ij : Q.adj i j)
      (eq : decide (G.adj i p) = decide (G.adj j p)) :
      (i = q ∧ j = r) ∨ (i = r ∧ j = q) := by
    have iff : G.adj i p ↔ G.adj j p := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
    have neg : ¬ G.adj i p := fun e => f.free a i j p (w.1 ai).1 (w.1 aj).1 ap.1
      ⟨(w.1 ij).1,iff.mp e,G.symm e⟩
    exact edge i j (w.1 ai) (w.1 aj) (w.1 ij).1 neg (fun e => neg (iff.mpr e))
  intro i j k l ai aj ij x ak al kl y
  rcases only i j ai aj ij x with ⟨u,v⟩|⟨u,v⟩ <;> rcases only k l ak al kl y with ⟨m,n⟩|⟨m,n⟩
  · exact .inl ⟨u.trans m.symm,v.trans n.symm⟩
  · exact .inr ⟨u.trans n.symm,v.trans m.symm⟩
  · exact .inr ⟨u.trans n.symm,v.trans m.symm⟩
  exact .inl ⟨u.trans m.symm,v.trans n.symm⟩
where
  positiveA (part : Partition G) (m : (marked G).adj a p) : active G a := by
    have e : (J G).adj a p := by rw [part.exactMarks]; exact m
    exact e.2.1

theorem edgeAt (h : LinkCover G a p q) (f : Facts G)
    {i j : V} (ai : (marked G).adj a i) (aj : (marked G).adj a j) (ij : G.adj i j)
    (ip : ¬ G.adj i p) (jp : ¬ G.adj j p) : i = q ∨ j = q := by
  by_cases iq : i = q
  · exact .inl iq
  by_cases jq : j = q
  · exact .inr jq
  have ni : i ≠ p := fun e => jp (e ▸ G.symm ij)
  have nj : j ≠ p := fun e => ip (e ▸ ij)
  exact False.elim (f.free a i j q ai.1 aj.1 h.right.1
    ⟨ij,(h.cover _ aj nj jq).resolve_left jp,G.symm ((h.cover _ ai ni iq).resolve_left ip)⟩)

theorem sameLeft (h : LinkCover G a p q) (k : LinkCover G a p r)
    (f : Facts G) (part : Partition G) : q = r := by
  apply Classical.byContradiction
  intro ne
  apply noOneEdge (q := q) (r := r) f part h.left
  intro i j ai aj ij ip jp
  rcases h.edgeAt f ai aj ij ip jp with u|u <;> rcases k.edgeAt f ai aj ij ip jp with v|v
  · exact False.elim (ne (u.symm.trans v))
  · exact .inl ⟨u,v⟩
  · exact .inr ⟨v,u⟩
  exact False.elim (ne (u.symm.trans v))

theorem unique (h : LinkCover G a p q) (k : LinkCover G a r s)
    (f : Facts G) (stop : NoSigning G) (part : Partition G) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  by_cases pr : p = r
  · subst r; exact .inl ⟨rfl,h.sameLeft k f part⟩
  by_cases ps : p = s
  · subst s; exact .inr ⟨rfl,h.sameLeft k.swap f part⟩
  by_cases qr : q = r
  · subst r; exact .inr ⟨h.swap.sameLeft k f part,rfl⟩
  by_cases qs : q = s
  · subst s; exact .inl ⟨h.swap.sameLeft k.swap f part,rfl⟩
  let T := fun i => (marked G).adj a i ∧ G.adj i p ∧ G.adj i q
  have n : 2 ≤ count T := two_twins f stop part h.left h.right h.diff h.ind h.cover
  have restrictT (i j : V) (t : T i) (aj : (marked G).adj a j) (ij : G.adj i j) :
      j = p ∨ j = q := by
    by_cases jp : j = p
    · exact .inl jp
    by_cases jq : j = q
    · exact .inr jq
    rcases h.cover j aj jp jq with e|e
    · exact False.elim (f.free a i j p t.1.1 aj.1 h.left.1 ⟨ij,e,G.symm t.2.1⟩)
    exact False.elim (f.free a i j q t.1.1 aj.1 h.right.1 ⟨ij,e,G.symm t.2.2⟩)
  have intoRS (i : V) (t : T i) : i = r ∨ i = s := by
    by_cases ir : i = r
    · exact .inl ir
    by_cases is : i = s
    · exact .inr is
    rcases k.cover i t.1 ir is with e|e
    · exact False.elim ((restrictT _ _ t k.left e).elim (fun e => pr e.symm) (fun e => qr e.symm))
    exact False.elim ((restrictT _ _ t k.right e).elim (fun e => ps e.symm) (fun e => qs e.symm))
  have tr : T r := by
    apply Classical.byContradiction
    intro bad
    have le : count T ≤ count (fun i => i = s) :=
      count_mono fun i t => (intoRS i t).resolve_left (fun e => bad (e ▸ t))
    rw [count_singleton] at le
    omega
  have ts : T s := by
    apply Classical.byContradiction
    intro bad
    have le : count T ≤ count (fun i => i = r) :=
      count_mono fun i t => (intoRS i t).resolve_right (fun e => bad (e ▸ t))
    rw [count_singleton] at le
    omega
  have complete (i : V) (ai : (marked G).adj a i) : (i = p ∨ i = q) ∨ (i = r ∨ i = s) := by
    by_cases ir : i = r
    · exact .inr (.inl ir)
    by_cases is : i = s
    · exact .inr (.inr is)
    rcases k.cover i ai ir is with e|e
    · exact .inl (restrictT _ _ tr ai (G.symm e))
    exact .inl (restrictT _ _ ts ai (G.symm e))
  apply False.elim
  apply noOneEdge (q := p) (r := q) f part h.left
  intro i j ai aj ij ip jp
  have outside (i : V) (ai : (marked G).adj a i) (ip : ¬ G.adj i p) : i = p ∨ i = q := by
    rcases complete i ai with e|(rfl|rfl)
    · exact e
    · exact False.elim (ip tr.2.1)
    exact False.elim (ip ts.2.1)
  rcases outside i ai ip with e|e <;> rcases outside j aj jp with d|d
  · exact False.elim (G.loopless _ (e ▸ d ▸ ij))
  · exact .inl ⟨e,d⟩
  · exact .inr ⟨e,d⟩
  exact False.elim (G.loopless _ (e ▸ d ▸ ij))

end LinkCover
end Erdos151.Order67.Master.PureSide
