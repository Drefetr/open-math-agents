import order67_lean.r13survival.LocalRow
import order67_lean.r13survival.Diamond

/-! Separate the unlabelled census from the small heavy-mask tests.
A census certificate knows only a finite triangle-free matrix and the
order-independent minimum degree and cut conditions. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

abbrev Matrices := (n : Nat) → List (Fin n → Nat)
abbrev InputsList := (n : Nat) → List (Seed n)

variable {Q : Host} {x : V} {n : Nat} {L : Link n}

def matrixEdge (b : Fin n → Nat) (i j : Fin n) : Prop := (b i).testBit j.val = true

structure Shape (L : Link n) : Prop where
  symm : ∀ i j, L.adj i j → L.adj j i
  loopless : ∀ i, ¬ L.adj i i
  triangleFree : ∀ i j k, L.adj i j → L.adj j k → ¬ L.adj k i
  minimum : ∀ i, 2 ≤ count (L.adj i)
  maximum : ∀ i, count (L.adj i) + 4 ≤ n
  strong : L.Strong (fun _ => True)

structure Relabelling (L : Link n) (b : Fin n → Nat) where
  map : Fin n → Fin n
  inj : ∀ {i j}, map i = map j → i = j
  onto : ∀ j, ∃ i, map i = j
  edge : ∀ i j, L.adj (map i) (map j) ↔ matrixEdge b i j

def Census (matrices : Matrices) : Prop :=
  ∀ n, 8 ≤ n → n ≤ 12 → ∀ L : Link n, Shape L →
    ∃ b ∈ matrices n, Nonempty (Relabelling L b)

theorem number_neighbours (caps : AllCaps Q) (x : V) :
    ∃ L : Link (degree Q x), Nonempty (Numbering Q x L) := by
  let l := members (Q.adj x)
  let f : Fin (degree Q x) → V := l.get
  have e (i) : Q.adj x (f i) := (mem_members _ _).mp (l.get_mem i)
  refine ⟨⟨fun i j => Q.adj (f i) (f j),fun i => degree Q (f i) - 8⟩,
    ⟨⟨f,?_,e,?_,fun _ _ => Iff.rfl,?_⟩⟩⟩
  · intro i j eq
    exact Fin.ext ((List.getElem_inj (members_nodup (Q.adj x))).mp eq)
  · intro y xy
    exact List.mem_iff_get.mp ((mem_members _ y).mpr xy)
  · intro i
    have := (caps (f i) ⟨x,Q.symm (e i)⟩).range
    change degree Q (f i) = 8 + (degree Q (f i) - 8)
    omega

theorem Numbering.shape (a : Numbering Q x L) (k : K4Free Q) (m : Minimal Q)
    (hx : support Q x) : Shape L := by
  have st := root_strong k m hx
  refine ⟨fun i j h => (a.edge j i).mp (Q.symm ((a.edge i j).mpr h)),
    fun i h => Q.loopless _ ((a.edge i i).mpr h),?_,?_,?_,a.all.strong_eq.mp st⟩
  · intro i j l ij jl li
    exact k x _ _ _ (a.adj i) (a.adj j) (a.adj l)
      ⟨(a.edge i j).mpr ij,(a.edge j l).mpr jl,(a.edge l i).mpr li⟩
  · intro i
    obtain ⟨u,v,ne,xu,yu,xv,yv⟩ := m.two_triangles (a.adj i)
    have h := count_lt (S := fun z => z = u) (T := shared Q x (a.f i))
      (fun _ e => e.symm ▸ (show shared Q x (a.f i) u from ⟨xu,yu⟩))
      ⟨xv,yv⟩ (Ne.symm ne)
    rw [count_singleton,(a.neighbours i).card] at h
    exact h
  · intro i
    rw [← (a.neighbours i).card]
    exact Nat.le_trans (st.codegree k (a.adj i)) (Nat.le_of_eq a.size)

theorem Numbering.relabel (a : Numbering Q x L) {b : Fin n → Nat}
    (p : Relabelling L b) :
    Nonempty (Numbering Q x (⟨matrixEdge b,L.w ∘ p.map⟩ : Link n)) := by
  refine ⟨⟨a.f ∘ p.map,fun h => p.inj (a.inj h),fun i => a.adj _,?_,
    fun i j => (a.edge _ _).trans (p.edge i j),fun _ => a.label _⟩⟩
  intro y e
  obtain ⟨j,rfl⟩ := a.onto y e
  obtain ⟨i,rfl⟩ := p.onto j
  exact ⟨i,rfl⟩

theorem representative {matrices : Matrices} (census : Census matrices) (k : K4Free Q)
    (m : Minimal Q) (caps : AllCaps Q) (hx : support Q x) (size : degree Q x = n) :
    ∃ b ∈ matrices n, ∃ w, Nonempty (Numbering Q x (⟨matrixEdge b,w⟩ : Link n)) := by
  subst n
  obtain ⟨L,⟨a⟩⟩ := number_neighbours caps x
  have r := (caps x hx).range
  obtain ⟨b,hb,⟨p⟩⟩ := census _ r.1 r.2 L (a.shape k m hx)
  exact ⟨b,hb,_,a.relabel p⟩

theorem large_represents {b : Fin n → Nat} {w : Fin n → Nat}
    (a : Numbering Q x (⟨matrixEdge b,w⟩ : Link n)) (large : 10 ≤ n) :
    Nonempty (Represents Q x (⟨b,0,0⟩ : Seed n)) :=
  ⟨⟨a.f,a.inj,a.adj,a.onto,a.edge,fun h => by omega,fun h => by omega⟩⟩

end Erdos151.Order67.R13
