import order67_lean.master.SmallScreenDirect

/-! Transport the checked cuts to actual blocking words. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical

variable {Q : Host} {x : V} {g : PathRank.Group} {m : Nat}

private theorem on_edge (a : Chart Q x g m) (c : Paint) (bl : R13.Sieve.Blocking Q x c)
    {i j u v : Slot g.rows} (e : sameEdge i j u v = true) :
    c (a.f i) (a.f j) = c (a.f u) (a.f v) := by
  simp only [sameEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact bl.1 _ _

private theorem play_cut (a : Chart Q x g m) (c : Paint) (bl : R13.Sieve.Blocking Q x c)
    (i j k u v : Slot g.rows) (s : Nat)
    (ij : c (a.f i) (a.f j) = false) (jk : c (a.f j) (a.f k) = false)
    (ok : cutOK i j k u v (c (a.f u) (a.f v)) s = true) : False := by
  let paint : V → Bool := fun y => decide (∃ l, a.f l = y ∧ s.testBit l.val = true)
  have atSlot (l) : paint (a.f l) = s.testBit l.val := by
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans
      ⟨fun ⟨_,h,t⟩ => a.inj h ▸ t,fun t => ⟨l,rfl,t⟩⟩
  obtain ⟨y,z,xy,xz,yz,first,second⟩ := bl.2 paint
  obtain ⟨y,rfl⟩ := a.onto _ xy
  obtain ⟨z,rfl⟩ := a.onto _ xz
  rw [atSlot] at first second
  have root := List.all_eq_true.mp (List.all_eq_true.mp ok y (List.mem_finRange _)) z
    (List.mem_finRange _)
  simp only [(a.row y z).mpr yz,first,← second,Bool.not_true,bne_self_eq_false,
    Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at root
  rcases root with ⟨h,e|e⟩|⟨h,e⟩
  · exact Bool.false_ne_true (((on_edge a c bl e).trans ij).symm.trans h)
  · exact Bool.false_ne_true (((on_edge a c bl e).trans jk).symm.trans h)
  exact h (on_edge a c bl e)

private theorem cut_projection (a : Chart Q x g m) (d : WordCut) (ok : d.valid g.rows = true) :
    ∃ i j k : Slot g.rows, i ≠ k ∧
      (g.rows.get i).testBit j.val = true ∧ (g.rows.get j).testBit k.val = true ∧
      (∀ t : Slot g.rows, d.path.testBit t.val = true ↔ t = i ∨ t = j ∨ t = k) ∧
      ∀ c, R13.Sieve.run Q x [] c → c (a.f i) (a.f j) = true ∨ c (a.f j) (a.f k) = true := by
  unfold WordCut.valid at ok
  split at ok
  · rename_i h
    let i : Slot g.rows := ⟨d.i,h.1⟩
    let j : Slot g.rows := ⟨d.j,h.2.1⟩
    let k : Slot g.rows := ⟨d.k,h.2.2.1⟩
    let u : Slot g.rows := ⟨d.u,h.2.2.2.1⟩
    let v : Slot g.rows := ⟨d.v,h.2.2.2.2⟩
    simp only [Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨ne,e⟩,t⟩,w⟩,l⟩,r⟩ := ok
    refine ⟨i,j,k,ne,e,t,?_,?_⟩
    · intro z
      rw [beq_iff_eq.mp (List.all_eq_true.mp w z (List.mem_finRange _))]
      simp only [Bool.or_eq_true,beq_iff_eq,or_assoc]
      rfl
    intro c bl
    by_cases ij : c (a.f i) (a.f j) = true
    · exact .inl ij
    by_cases jk : c (a.f j) (a.f k) = true
    · exact .inr jk
    exfalso
    have p := fun s => play_cut a c bl i j k u v s
      (Bool.eq_false_iff.mpr ij) (Bool.eq_false_iff.mpr jk)
    cases q : c (a.f u) (a.f v)
    · exact p d.low (by rw [q]; exact l)
    exact p d.high (by rw [q]; exact r)
  contradiction

/-- Exactly the local configurations still requiring a recolouring or
opposite-end argument. A light spoke participates in a light pair, or
has at least four common neighbours with the centre. -/
def NeedsRecolour (Q : Host) (x : V) : Prop :=
  ∃ y, Q.adj x y ∧ degree Q y = 8 ∧
    ((∃ z, Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8) ∨
      4 ≤ count (fun z => Q.adj x z ∧ Q.adj y z))

private theorem quiet_mask (k : K4Free Q) (minim : Minimal Q)
    (quiet : ¬ NeedsRecolour Q x) (a : Chart Q x g m) : quietMask g.rows m = true := by
  apply List.all_eq_true.mpr
  intro i _
  rw [Bool.or_eq_true]
  by_cases h : 9 ≤ degree Q (a.f i)
  · exact Or.inl ((a.heavy i).mpr h)
  have lo := WitnessCore.minimum_degree k minim (show support Q (a.f i) from ⟨x,Q.symm (a.adj i)⟩)
  have di : degree Q (a.f i) = 8 := by omega
  refine Or.inr ?_
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · have eq : bits g.rows.length (g.rows.get i) =
        count (fun z => Q.adj x z ∧ Q.adj (a.f i) z) := by
      simpa only [joint,and_true] using a.codegree i
    rw [eq]
    exact Nat.le_of_not_gt fun bad => quiet ⟨a.f i,a.adj i,di,.inr bad⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_mod_two_pow]
  by_cases lt : j < g.rows.length
  · rw [decide_eq_true lt,Bool.true_and]
    by_cases e : (g.rows.get i).testBit j = true
    · let u : Slot g.rows := ⟨j,lt⟩
      have bound := WitnessCore.minimum_degree k minim
        (show support Q (a.f u) from ⟨x,Q.symm (a.adj u)⟩)
      have ne : degree Q (a.f u) ≠ 8 := fun eq =>
        quiet ⟨a.f i,a.adj i,di,.inl ⟨a.f u,a.adj u,(a.row _ _).mp e,eq⟩⟩
      have high : m.testBit j = true := (a.heavy u).mpr (by omega)
      rw [high,Bool.and_true]
    rw [Bool.eq_false_iff.mpr e,Bool.false_and]
  simp [lt]

private theorem frame_bound {rows : List Nat} (a : Frame Q x rows) (X : Set67) :
    a.mask X < 2^rows.length := by
  have low (L : List (Slot rows)) :
      L.foldr (fun i b => (2^i.val : Nat) ||| b) 0 < 2^rows.length := by
    induction L with
    | nil => exact Nat.two_pow_pos _
    | cons i L ih =>
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih
  exact low ((List.finRange rows.length).filter fun i => decide (X (a.f i) ∨ 9 ≤ degree Q (a.f i)))

private theorem use_entry {e : WordEntry} (ok : e.ok = true) (k : K4Free Q) (minim : Minimal Q)
    (a : Frame Q x e.group.rows)
    (test : ¬ NeedsRecolour Q x ∨ a.mask (fun _ => False) ∈ e.group.masks) :
    ∃ p m, (⟨e.group.rows,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
      Projection (a.chart (fun _ => False) p m) := by
  simp only [WordEntry.ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hidx,hp⟩,cuts⟩,masks⟩ := ok
  have mem : e.group ∈ book := by
    unfold WordEntry.group
    rw [List.getElem?_eq_getElem hidx]
    exact List.getElem_mem hidx
  let ch : Chart Q x e.group (a.mask (fun _ => False)) :=
    a.chart (fun _ => False) e.group.paths e.group.masks
  have valid : a.mask (fun _ => False) ∈ e.group.masks := by
    rcases test with quiet|hit
    · have claim := List.all_eq_true.mp masks _ (List.mem_range.mpr (frame_bound a (fun _ => False)))
      simpa only [quiet_mask k minim quiet ch,Bool.not_true,Bool.false_or,List.contains_iff_mem]
        using claim
    exact hit
  refine ⟨e.group.paths,e.group.masks,mem,valid,[],by simp,?_⟩
  intro p hp'
  change p ∈ e.group.paths at hp'
  rw [hp] at hp'
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp'
  exact cut_projection ch d (List.all_eq_true.mp cuts d hd)

/-- Every link with independent light neighbours of codegree at most
three has a legal path word certificate, with no sieve assumption. -/
theorem independent_words (k : K4Free Q) (minim : Minimal Q)
    (quiet : ¬ NeedsRecolour Q x) {rows : List Nat} (listed : Listed rows)
    (a : Frame Q x rows) :
    ∃ p m, (⟨rows,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
      Projection (a.chart (fun _ => False) p m) := by
  obtain ⟨g,hg,rfl⟩ := listed
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp quiet_rows g hg)
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  revert a
  rw [← eq]
  intro a
  exact use_entry (List.all_eq_true.mp quiet_checked e he) k minim a (.inl quiet)

/-- All 4,379 masks in the direct groups use the same empty schedule,
including 1,240 masks admitting a pair of adjacent light neighbours. -/
theorem direct_words (k : K4Free Q) (minim : Minimal Q) {rows : List Nat}
    (a : Frame Q x rows)
    (known : ∃ e ∈ quietEntries, e.group.rows = rows ∧
      a.mask (fun _ => False) ∈ e.group.masks) :
    ∃ p m, (⟨rows,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
      Projection (a.chart (fun _ => False) p m) := by
  obtain ⟨e,he,rfl,hit⟩ := known
  exact use_entry (List.all_eq_true.mp quiet_checked e he) k minim a (.inr hit)

def RemainingWords (Q : Host) : Prop :=
  ∀ x, support Q x → degree Q x ≤ 9 → NeedsRecolour Q x →
    ∀ rows, Listed rows → ∀ a : Frame Q x rows,
      (∀ e ∈ quietEntries, e.group.rows = rows → a.mask (fun _ => False) ∉ e.group.masks) →
      ∃ p m, (⟨rows,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
        Projection (a.chart (fun _ => False) p m)

/-- The full word premise can be restricted to the other links. -/
theorem small_words (k : K4Free Q) (minim : Minimal Q)
    (remaining : RemainingWords Q) : WordTest Q := by
  intro x sx dx rows listed a
  by_cases h : NeedsRecolour Q x
  · by_cases known : ∃ e ∈ quietEntries, e.group.rows = rows ∧
        a.mask (fun _ => False) ∈ e.group.masks
    · exact direct_words k minim a known
    exact remaining x sx dx h rows listed a fun e he eq hit => known ⟨e,he,eq,hit⟩
  exact independent_words k minim h listed a

end Erdos151.Order67.Master
