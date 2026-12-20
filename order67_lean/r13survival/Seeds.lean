import order67_lean.r13survival.Numbering

/-! Numbered input matrices. The two masks are only used at 8 and 9.
The mixed slack and path columns of Seeds.py are not read by Gen.cpp. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

structure Seed (n : Nat) where
  matrix : Fin n → Nat
  heavy : Nat
  forced : Nat

variable {n : Nat} {Q : Host} {x : V} {s : Seed n}

def Seed.edge (s : Seed n) (i j : Fin n) : Prop := (s.matrix i).testBit j.val = true
def Seed.label (s : Seed n) (w : Fin n → Nat) : Link n := ⟨s.edge,w⟩

/-- Large roots only require an isomorphism of the unlabelled link. -/
structure Represents (Q : Host) (x : V) {n : Nat} (s : Seed n) where
  f : Fin n → V
  inj : ∀ {i j}, f i = f j → i = j
  adj : ∀ i, Q.adj x (f i)
  onto : ∀ y, Q.adj x y → ∃ i, f i = y
  edge : ∀ i j, Q.adj (f i) (f j) ↔ s.edge i j
  heavy : n ≤ 9 → ∀ i, s.heavy.testBit i.val = true ↔ 9 ≤ degree Q (f i)
  forced : n ≤ 9 → ∀ i, s.forced.testBit i.val = true → 10 ≤ degree Q (f i)

noncomputable def Represents.weights (a : Represents Q x s) (i : Fin n) :=
  degree Q (a.f i) - 8

noncomputable def Represents.number (a : Represents Q x s) (caps : AllCaps Q) :
    Numbering Q x (s.label a.weights) where
  f := a.f
  adj := a.adj
  inj := a.inj
  onto := a.onto
  edge := a.edge
  label i := by
    have := (caps (a.f i) ⟨x,Q.symm (a.adj i)⟩).range
    change degree Q (a.f i) = 8 + (degree Q (a.f i) - 8)
    omega

def Link.heavy (L : Link n) (i : Fin n) : Prop := 1 ≤ L.w i
def Link.large (L : Link n) (i : Fin n) : Prop := 2 ≤ L.w i
noncomputable def Link.floor (L : Link n) (i : Fin n) : Nat :=
  (if L.heavy i then 1 else 0) + (if L.large i then 1 else 0)
noncomputable def Link.mask (L : Link n) : Int := (count L.heavy : Int) + count L.large
noncomputable def Link.deg (L : Link n) (i : Fin n) := count (L.adj i)

structure Seed.Allowed (s : Seed n) (w : Fin n → Nat) : Prop where
  small : n ≤ 9 → ∀ i, (s.heavy.testBit i.val = true ↔ 1 ≤ w i) ∧
    (s.forced.testBit i.val = true → 2 ≤ w i)
  big : 10 ≤ n → ∀ i, (4 < (s.label w).deg i → 1 ≤ w i) ∧
    (5 < (s.label w).deg i → 2 ≤ w i)
  masks : (s.label w).mask ≤ labelLimit n
  generated : (List.finRange n).map w ∈
    genLabels n (count (s.label w).heavy) (s.label w).mask
      ((List.finRange n).map (s.label w).floor) 0

variable {L : Link n}

theorem Numbering.neighbours (a : Numbering Q x L) (i : Fin n) :
    Image a (shared Q x (a.f i)) (L.adj i) :=
  ⟨fun _ h => h.1,fun j => ⟨fun h => (a.edge i j).mp h.2,
    fun h => ⟨a.adj j,(a.edge i j).mpr h⟩⟩⟩

theorem Numbering.heavy (a : Numbering Q x L) : Image a (markSet Q x 9) L.heavy :=
  ⟨fun _ h => h.1,fun i => by simp [markSet,a.adj i,a.label,Link.heavy]; omega⟩

theorem Numbering.large (a : Numbering Q x L) : Image a (markSet Q x 10) L.large :=
  ⟨fun _ h => h.1,fun i => by simp [markSet,a.adj i,a.label,Link.large]; omega⟩

theorem Numbering.mask (a : Numbering Q x L) : maskSize Q x = L.mask := by
  rw [maskSize,Link.mask,a.heavy.card,a.large.card]

theorem Numbering.recurses (a : Numbering Q x L) (g : Guards Q x) :
    (List.finRange n).map L.w ∈ genLabels n (count L.heavy) L.mask
      ((List.finRange n).map L.floor) 0 := by
  have p := a.all.perm
  have pos : positions (fun _ : Fin n => True) = List.finRange n := by simp [positions]
  rw [pos] at p
  have result := g.enumerate (p.nodup_iff.mpr (members_nodup _))
    (fun y => p.mem_iff.trans (mem_members _ y))
  have wordEq : (fun i => degree Q (a.f i) - 8) = L.w := by
    funext i; rw [a.label]; omega
  have floorEq : labelFloor Q x ∘ a.f = L.floor := by
    funext i
    simp only [Function.comp_apply,labelFloor,Link.floor,a.heavy.2 i,a.large.2 i]
  rw [a.size,a.heavy.card,a.mask,List.map_map,List.map_map,floorEq] at result
  simpa only [Function.comp_def,wordEq] using result

theorem Represents.allowed (a : Represents Q x s) (caps : AllCaps Q) (g : Guards Q x) :
    s.Allowed a.weights := by
  let b := a.number caps
  refine ⟨?_,?_,?_,b.recurses g⟩
  · intro small i
    have h := a.heavy small i
    have f := a.forced small i
    unfold Represents.weights
    rw [h]
    constructor
    · omega
    · intro a; have := f a; omega
  · intro _ i
    have eq := (b.neighbours i).card
    have h (t : Nat) (lt : t < (s.label a.weights).deg i) : forceSet Q x t (b.f i) :=
      ⟨b.adj i,eq.symm ▸ lt⟩
    exact ⟨fun lt => (b.heavy.2 i).mp (g.forcedHeavy _ (h 4 lt)),
      fun lt => (b.large.2 i).mp (g.forcedLarge _ (h 5 lt))⟩
  · rw [← b.mask,← b.size]
    exact g.maskCount

end Erdos151.Order67.R13
