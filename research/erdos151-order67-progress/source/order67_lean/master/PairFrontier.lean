import order67_lean.master.PairRounds

/-! Compile the restrictions on the root mask as positive clauses.
A clause asserts that at least one of its positions is heavy. -/
namespace Erdos151.Order67.Master.PairGame
open Reduction Exterior41 PathRank
open scoped Classical

def siteClauses (d : SpokeData) : List (List Nat) :=
  let r := d.entry.group.rows
  (List.finRange r.length).flatMap fun i =>
    let adj := r.get i
    if d.blocked.testBit i.val || decide (4 < bits r.length adj) ||
        (r.length == 8 && decide (3 < bits r.length adj)) then [[i.val]]
    else if r.length = 8 then
      let row := (List.finRange r.length).filter fun j => adj.testBit j.val
      row.flatMap fun j => (row.filter fun l => j.val < l.val).map fun l => [i.val,j.val,l.val]
    else []

def gameClauses (r : List Nat) : List (List Nat) :=
  (rounds.filter fun p => p.rows == r).map Round.clause

def meets (m : Nat) (L : List Nat) : Bool := L.any (m.testBit ·)

theorem sites_meet {d : SpokeData} {m : Nat} (h : LightSites d m) :
    (siteClauses d).all (meets m) = true := by
  apply List.all_eq_true.mpr
  intro L mem
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
  dsimp only at mem
  split at mem
  · rename_i bad
    simp only [List.mem_singleton] at mem
    subst L
    have t : m.testBit i.val = true := by
      cases e : m.testBit i.val
      · obtain ⟨ok,le,small⟩ := h i e
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bad
        rcases bad with (t|t)|⟨size,t⟩
        · exact (Bool.false_ne_true (ok.symm.trans t)).elim
        · omega
        have := (small size).1
        omega
      rfl
    simp [meets,t]
  split at mem
  · rename_i size
    obtain ⟨j,aj,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨l,al,rfl⟩ := List.mem_map.mp mem
    obtain ⟨al,jl⟩ := List.mem_filter.mp al
    have neq : j ≠ l := fun e => Nat.ne_of_lt (of_decide_eq_true jl) (congrArg Fin.val e)
    cases hi : m.testBit i.val <;> cases hj : m.testBit j.val <;> cases hl : m.testBit l.val
    · exact (neq ((h i hi).2.2 size |>.2 j l (List.mem_filter.mp aj).2
        (List.mem_filter.mp al).2 hj hl)).elim
    all_goals simp only [meets,List.any_cons,hi,hj,hl,Bool.true_or,Bool.false_or]
  exact (List.not_mem_nil mem).elim

theorem games_meet {Q : Host} {x : V} {r : List Nat} (k : K4Free Q) (mini : Minimal Q)
    (a : Frame Q x r) : (gameClauses r).all (meets (a.mask (fun _ => False))) = true := by
  apply List.all_eq_true.mpr
  intro L mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ok,eq⟩ := List.mem_filter.mp hp
  obtain rfl := beq_iff_eq.mp eq
  obtain ⟨i,mem,heavy⟩ := round_wins k mini p (List.all_eq_true.mp rounds_ok p ok) a
  exact List.any_eq_true.mpr ⟨_,mem,((a.chart (fun _ => False) [] []).heavy i).mpr heavy⟩

def remaining (d : SpokeData) : List Nat :=
  let direct := d.entry.group.masks
  let cuts := siteClauses d ++ gameClauses d.entry.group.rows
  (List.range (2 ^ d.entry.group.rows.length)).filter fun m =>
    cuts.all (meets m) && !direct.contains m

theorem remaining_mem {Q : Host} {x : V} {d : SpokeData} (k : K4Free Q) (mini : Minimal Q)
    (a : Frame Q x d.entry.group.rows) (h : LightSites d (a.mask (fun _ => False)))
    (miss : a.mask (fun _ => False) ∉ d.entry.group.masks) :
    a.mask (fun _ => False) ∈ remaining d := by
  have low (L : List (Slot d.entry.group.rows)) :
      L.foldr (fun i b => (2^i.val : Nat) ||| b) 0 < 2^d.entry.group.rows.length := by
    induction L with
    | nil => exact Nat.two_pow_pos _
    | cons i L ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih
  have bound (X : Set67) : a.mask X < 2^d.entry.group.rows.length :=
    low ((List.finRange d.entry.group.rows.length).filter fun i =>
      decide (X (a.f i) ∨ 9 ≤ degree Q (a.f i)))
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (bound _),?_⟩
  simp only [List.all_append,sites_meet h,games_meet k mini a,Bool.true_and,Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun e => miss (List.contains_iff_mem.mp e))

end Erdos151.Order67.Master.PairGame

namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank

def PairRemainder (Q : Host) : Prop :=
  ∀ x, support Q x → degree Q x ≤ 9 → AdjacentLights Q x →
    ∀ d ∈ spokeData, ∀ a : Frame Q x d.entry.group.rows,
      a.mask (fun _ => False) ∈ PairGame.remaining d →
      ∃ p m, (⟨d.entry.group.rows,p,m⟩ : PathRank.Group) ∈ book ∧
        a.mask (fun _ => False) ∈ m ∧ Projection (a.chart (fun _ => False) p m)

theorem PairRemainder.words {Q : Host} (rest : PairRemainder Q) (k : K4Free Q) (mini : Minimal Q) :
    PairWords Q := by
  intro x sx dx pair d hd a h miss
  exact rest x sx dx pair d hd a (PairGame.remaining_mem k mini a h miss)

theorem PairRemainder.test {Q : Host} (rest : PairRemainder Q) (k : K4Free Q) (mini : Minimal Q) :
    WordTest Q := pair_words k mini (rest.words k mini)

end Erdos151.Order67.Master
