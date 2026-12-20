import order67_lean.master.SmallScreenPairData
import order67_lean.master.SmallScreen
import order67_lean.master.SmallScreenWords

/-! Verify a two-end certificate against any actual fixed exterior.
The same colours are used on both charts. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank R13.Endpoint
open scoped Classical

private def flexible (Q : Host) (x y : V) (c : Paint) (twin : Bool) : Prop :=
  if twin then
    ∃ f g, Star Q (pair x y) c x f ∧ Star Q (pair x y) c x g ∧
      ∀ z, Q.adj x z → Q.adj y z → f z ≠ g z
  else
    ∃ f b, Star Q (pair x y) c x f ∧
      ∀ z w, Q.adj x z → Q.adj y z → Q.adj x w → Q.adj y w →
        f z = b → f w = b → z = w

variable {Q : Host} {x y : V} {c : Paint} {r : List Nat}

private theorem conflict (mix : flexible Q x y c false) (tw : flexible Q y x c true)
    (hits : ∀ f g, Star Q (pair x y) c x f → Star Q (pair y x) c y g →
      ∀ b : Bool, ∃ z, Q.adj x z ∧ Q.adj y z ∧ f z = b ∧ g z = b) : False := by
  obtain ⟨f,b,hf,unique⟩ := mix
  obtain ⟨g,h,hg,hh,diff⟩ := tw
  obtain ⟨z,xz,yz,fz,gz⟩ := hits f g hf hg b
  obtain ⟨w,xw,yw,fw,hw⟩ := hits f h hf hh b
  obtain rfl := unique z w xz yz xw yw fz fw
  exact diff z yz xz (gz.trans hw.symm)

private noncomputable def paintSpoke (a : Frame Q x r) (s : Nat) (y : V) : Bool :=
  decide (∃ j, a.f j = y ∧ s.testBit j.val = true)

private theorem paintAt (a : Frame Q x r) (s : Nat) (j : Slot r) :
    paintSpoke a s (a.f j) = s.testBit j.val := by
  rw [Bool.eq_iff_iff]
  exact decide_eq_true_iff.trans ⟨fun ⟨_,h,t⟩ => a.inj h ▸ t,fun t => ⟨j,rfl,t⟩⟩

private theorem star_ok (a : Frame Q x r) (symm : ∀ i j, c i j = c j i)
    (i u v : Slot r) (s : Nat)
    (ok : clearSpokes i u v (c (a.f u) (a.f v)) s = true) :
    Star Q (pair x (a.f i)) c x (paintSpoke a s) := by
  rintro y z hy hz xy xz yz ⟨one,two⟩
  obtain ⟨j,rfl⟩ := a.onto _ xy
  obtain ⟨k,rfl⟩ := a.onto _ xz
  rw [paintAt] at one two
  have ne₁ : j ≠ i := fun e => hy (.inr (congrArg a.f e))
  have ne₂ : k ≠ i := fun e => hz (.inr (congrArg a.f e))
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) k
    (List.mem_finRange _)
  simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_true,
    ne₁,ne₂,(a.row j k).mpr yz,one,← two,not_true_eq_false,ne_eq,
    Bool.false_eq_true,false_or,sameEdge] at t
  rcases t with ⟨bad,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact bad rfl
  exact bad (symm _ _)

private theorem one_spoke (a : Frame Q x r) (i : Slot r) (s : Nat) (b : Bool)
    (star : Star Q (pair x (a.f i)) c x (paintSpoke a s)) (ok : uniqueSpoke i s b = true) :
    flexible Q x (a.f i) c false := by
  refine ⟨paintSpoke a s,b,star,?_⟩
  intro y z xy iy xz iz fy fz
  obtain ⟨j,rfl⟩ := a.onto _ xy
  obtain ⟨k,rfl⟩ := a.onto _ xz
  rw [paintAt] at fy fz
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) k
    (List.mem_finRange _)
  have e : j = k := by simpa only [Bool.not_true,Bool.false_or,bne_self_eq_false,beq_iff_eq,(a.row i j).mpr iy,(a.row i k).mpr iz,fy,fz] using t
  exact congrArg a.f e

private theorem play_spokes (a : Frame Q x r) (symm : ∀ i j, c i j = c j i)
    (i u v : Slot r) (twin : Bool) (s t : Nat)
    (ok : spokeTest i u v twin (c (a.f u) (a.f v)) s t = true) :
    flexible Q x (a.f i) c twin := by
  unfold spokeTest at ok
  rw [Bool.and_eq_true] at ok
  have star := star_ok a symm i u v s ok.1
  cases twin
  · have two : uniqueSpoke i s false = true ∨ uniqueSpoke i s true = true := by
      simpa only [Bool.false_eq_true,if_false,Bool.or_eq_true] using ok.2
    exact two.elim (one_spoke a i s false star) (one_spoke a i s true star)
  simp only [if_true,Bool.and_eq_true] at ok
  refine ⟨paintSpoke a s,paintSpoke a t,star,star_ok a symm i u v t ok.2.1,?_⟩
  intro y xy iy
  obtain ⟨j,rfl⟩ := a.onto _ xy
  rw [paintAt,paintAt]
  simpa only [Bool.not_true,Bool.false_or,bne_iff_ne,(a.row i j).mpr iy] using List.all_eq_true.mp ok.2.2 j (List.mem_finRange _)

private theorem read_spokes (a : Frame Q x r) (symm : ∀ i j, c i j = c j i)
    (i : Slot r) (d : SpokeOption) (ok : d.valid r = true) (pos : d.pos = i.val) :
    flexible Q x (a.f i) c d.twin := by
  unfold SpokeOption.valid at ok
  split at ok
  · rename_i h
    rw [Bool.and_eq_true] at ok
    let u : Slot r := ⟨d.u,h.2.1⟩
    let v : Slot r := ⟨d.v,h.2.2⟩
    have eq : (⟨d.pos,h.1⟩ : Slot r) = i := Fin.ext pos
    rw [eq] at ok
    cases e : c (a.f u) (a.f v)
    · exact play_spokes a symm i u v d.twin d.first d.second (by rw [e]; exact ok.1)
    exact play_spokes a symm i u v d.twin d.otherFirst d.otherSecond (by rw [e]; exact ok.2)
  contradiction

private theorem index_data {r : List Nat} (listed : Listed r) :
    ∃ d ∈ spokeData, d.entry.group.rows = r := by
  obtain ⟨g,hg,rfl⟩ := listed
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp quiet_rows g hg)
  rw [← spoke_rows,List.map_map] at mem
  exact List.mem_map.mp mem

private theorem flag {d : SpokeData} (hd : d ∈ spokeData)
    (a : Frame Q x d.entry.group.rows) (symm : ∀ i j, c i j = c j i)
    (i : Slot d.entry.group.rows) :
    (d.entry.group.rows.length = 8 → bits d.entry.group.rows.length (d.entry.group.rows.get i) = 4 →
      flexible Q x (a.f i) c false ∧ flexible Q x (a.f i) c true) ∧
    (d.blocked.testBit i.val = true →
      bits d.entry.group.rows.length (d.entry.group.rows.get i) = 4 ∧
      (flexible Q x (a.f i) c false ∨ flexible Q x (a.f i) c true)) := by
  have ok := List.all_eq_true.mp spoke_checked d hd
  rw [Bool.and_eq_true] at ok
  have all := ok.1
  unfold SpokeData.flags at all
  rw [Bool.and_eq_true] at all
  have claim := List.all_eq_true.mp all.2 i (List.mem_finRange _)
  have read (b : Bool) (mem : ∃ p ∈ d.plans, p.pos = i.val ∧ p.twin = b) :
      flexible Q x (a.f i) c b := by
    obtain ⟨p,hp,e,rfl⟩ := mem
    exact read_spokes a symm i p (List.all_eq_true.mp all.1 p hp) e
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    List.any_eq_true] at claim
  constructor
  · intro size codeg
    obtain ⟨mix,twin⟩ := claim.1.resolve_left (fun p => p.elim (· size) (· codeg))
    exact ⟨read false (by simpa using mix),read true twin⟩
  intro bad
  obtain ⟨codeg,h⟩ := claim.2.resolve_left (by simp [bad])
  exact ⟨codeg,h.imp (fun u => read false (by simpa using u)) (read true)⟩

private theorem degree_at (a : Frame Q x r) (i : Slot r) :
    bits r.length (r.get i) = count (fun z => Q.adj (a.f i) z ∧ Q.adj x z) := by
  simpa only [joint,and_true] using
    ((a.chart (fun _ => False) [] []).codegree i).trans (joint_swap Q x (a.f i) (fun _ => True))

private theorem other_end (k : K4Free Q) (m : Minimal Q) (symm : ∀ i j, c i j = c j i)
    (xy : Q.adj x y) (dy : degree Q y = 8)
    (four : count (fun z => Q.adj y z ∧ Q.adj x z) = 4) :
    flexible Q y x c false ∧ flexible Q y x c true := by
  obtain ⟨r,listed,⟨a⟩⟩ := PathRank.number k
    (R13.root_strong k m (show support Q y from ⟨x,Q.symm xy⟩))
    (fun _ e => m.two_triangles e) (by omega) path_census
  obtain ⟨d,hd,rfl⟩ := index_data listed
  obtain ⟨i,rfl⟩ := a.onto _ (Q.symm xy)
  have sz := (a.chart (fun _ => False) [] []).size.trans dy
  exact (flag hd a symm i).1 sz (by
    simpa only [joint,and_true] using
      ((a.chart (fun _ => False) [] []).codegree i).trans
        (show joint Q y (a.f i) (fun _ => True) = 4 by simpa [joint] using four))

private theorem excluded (k : K4Free Q) (m : Minimal Q) (a : Frame Q x r)
    (i : Slot r) (di : degree Q (a.f i) = 8)
    (size : bits r.length (r.get i) = 4)
    (prop : ∀ c : Paint, (∀ u v, c u v = c v u) →
      flexible Q x (a.f i) c false ∨ flexible Q x (a.f i) c true) : False := by
  obtain ⟨c,fixed,hits⟩ := R13.endpoint m x (a.f i) (a.adj i)
  have trial := prop c fixed.1.1
  rw [degree_at] at size
  obtain ⟨mix,tw⟩ := other_end k m fixed.1.1 (a.adj i) di size
  have both : ∀ f g, Star Q (pair x (a.f i)) c x f → Star Q (pair (a.f i) x) c (a.f i) g →
      ∀ b : Bool, ∃ z, Q.adj x z ∧ Q.adj (a.f i) z ∧ f z = b ∧ g z = b := by
    intro f g hf hg
    have swap : pair (a.f i) x = pair x (a.f i) := by funext z; simp [pair,or_comm]
    rw [swap] at hg
    exact hits f g ⟨f,hf,fun _ _ _ _ _ _ _ => rfl⟩ ⟨g,hg,fun _ _ _ _ _ _ _ => rfl⟩
  rcases trial with low | high
  · exact conflict low tw both
  apply conflict mix high
  intro f g hf hg b
  obtain ⟨z,xz,iz,gz,fz⟩ := both g f hg hf b
  exact ⟨z,iz,xz,fz,gz⟩

/-- A checked single-query plan for any length link excludes a light
spoke of codegree four, including in ten-position links. -/
theorem spoke_forces (k : K4Free Q) (m : Minimal Q) (a : Frame Q x r)
    (i : Slot r) (size : bits r.length (r.get i) = 4)
    (p : SpokeOption) (ok : p.valid r = true) (pos : p.pos = i.val) :
    9 ≤ degree Q (a.f i) := by
  have lo := WitnessCore.minimum_degree k m (show support Q (a.f i) from ⟨x,Q.symm (a.adj i)⟩)
  apply Classical.byContradiction
  intro low
  apply excluded k m a i (by omega) size
  intro c symm
  have trial := read_spokes a symm i p ok pos
  cases t : p.twin
  · exact .inl (t ▸ trial)
  · exact .inr (t ▸ trial)

/-- The four common neighbours at either end use the original vertex
labels. No matching permutations of colour strings are assumed. -/
theorem endpoint_exclusion (k : K4Free Q) (m : Minimal Q) {d : SpokeData}
    (hd : d ∈ spokeData) (a : Frame Q x d.entry.group.rows)
    (i : Slot d.entry.group.rows) (di : degree Q (a.f i) = 8) :
    d.blocked.testBit i.val = false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  have size : bits d.entry.group.rows.length (d.entry.group.rows.get i) = 4 :=
    ((flag hd a (c := fun _ _ => false) (fun _ _ => rfl) i).2 blocked).1
  exact excluded k m a i di size fun _ symm => ((flag hd a symm i).2 blocked).2

def AdjacentLights (Q : Host) (x : V) : Prop :=
  ∃ y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z ∧ degree Q y = 8 ∧ degree Q z = 8

private theorem independent_mask (k : K4Free Q) (minim : Minimal Q)
    (indep : ¬ AdjacentLights Q x) {d : SpokeData} (hd : d ∈ spokeData)
    (a : Frame Q x d.entry.group.rows) :
    independentMask d.entry.group.rows d.blocked (a.mask (fun _ => False)) = true := by
  let ch := a.chart (fun _ => False) [] []
  apply List.all_eq_true.mpr
  intro i _
  rw [Bool.or_eq_true]
  by_cases h : 9 ≤ degree Q (a.f i)
  · exact Or.inl ((ch.heavy i).mpr h)
  have si : support Q (a.f i) := ⟨x,Q.symm (a.adj i)⟩
  have lo := WitnessCore.minimum_degree k minim si
  have di : degree Q (a.f i) = 8 := by omega
  refine Or.inr ?_
  rw [Bool.and_eq_true,Bool.and_eq_true,endpoint_exclusion k minim hd a i di,
    decide_eq_true_eq,beq_iff_eq,degree_at a i]
  have cd := (R13.root_strong k minim si).codegree k (Q.symm (a.adj i))
  refine ⟨⟨rfl,by omega⟩,?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_mod_two_pow]
  by_cases lt : j < d.entry.group.rows.length
  · rw [decide_eq_true lt,Bool.true_and]
    by_cases e : (d.entry.group.rows.get i).testBit j = true
    · let u : Slot d.entry.group.rows := ⟨j,lt⟩
      have bound := WitnessCore.minimum_degree k minim
        (show support Q (a.f u) from ⟨x,Q.symm (a.adj u)⟩)
      have ne : degree Q (a.f u) ≠ 8 := fun eq =>
        indep ⟨a.f i,a.f u,a.adj i,a.adj u,(a.row _ _).mp e,di,eq⟩
      have high : (a.mask (fun _ => False)).testBit j = true := (ch.heavy u).mpr (show 9 ≤ degree Q (a.f u) by omega)
      rw [high,Bool.and_true]
    rw [Bool.eq_false_iff.mpr e,Bool.false_and]
  simp [lt]

private theorem in_direct (k : K4Free Q) (minim : Minimal Q)
    (indep : ¬ AdjacentLights Q x) (listed : Listed r) (a : Frame Q x r) :
    ∃ e ∈ quietEntries, e.group.rows = r ∧ a.mask (fun _ => False) ∈ e.group.masks := by
  obtain ⟨d,hd,rfl⟩ := index_data listed
  have mem : d.entry ∈ quietEntries := by
    rw [← spoke_rows]
    exact List.mem_map_of_mem hd
  refine ⟨d.entry,mem,rfl,?_⟩
  have bound (X : Set67) : a.mask X < 2^d.entry.group.rows.length := by
    have low (L : List (Slot d.entry.group.rows)) :
        L.foldr (fun i b => (2^i.val : Nat) ||| b) 0 < 2^d.entry.group.rows.length := by
      induction L with
      | nil => exact Nat.two_pow_pos _
      | cons i L ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih
    exact low ((List.finRange d.entry.group.rows.length).filter fun i =>
      decide (X (a.f i) ∨ 9 ≤ degree Q (a.f i)))
  have all := List.all_eq_true.mp spoke_checked d hd
  rw [Bool.and_eq_true] at all
  have claim := List.all_eq_true.mp all.2 _ (List.mem_range.mpr (bound (fun _ => False)))
  simpa only [independent_mask k minim indep hd a,Bool.not_true,Bool.false_or,List.contains_iff_mem]
    using claim

/-- Opposite-end restoration supplies every remaining independent mask. -/
theorem independent_link_words (k : K4Free Q) (minim : Minimal Q)
    (indep : ¬ AdjacentLights Q x) (listed : Listed r) (a : Frame Q x r) :
    ∃ p m, (⟨r,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
      Projection (a.chart (fun _ => False) p m) :=
  direct_words k minim a (in_direct k minim indep listed a)

def AdjacentWords (Q : Host) : Prop :=
  ∀ x, support Q x → degree Q x ≤ 9 → AdjacentLights Q x →
    ∀ rows, Listed rows → ∀ a : Frame Q x rows,
      (∀ e ∈ quietEntries, e.group.rows = rows → a.mask (fun _ => False) ∉ e.group.masks) →
      ∃ p m, (⟨rows,p,m⟩ : PathRank.Group) ∈ book ∧ a.mask (fun _ => False) ∈ m ∧
        Projection (a.chart (fun _ => False) p m)

/-- Only links with a pair of adjacent light neighbours outside the
direct groups need a separate word argument. -/
theorem adjacent_words (k : K4Free Q) (minim : Minimal Q)
    (remaining : AdjacentWords Q) : WordTest Q := by
  apply small_words k minim
  intro x sx dx _ rows listed a miss
  by_cases h : AdjacentLights Q x
  · exact remaining x sx dx h rows listed a miss
  exact independent_link_words k minim h listed a

end Erdos151.Order67.Master
