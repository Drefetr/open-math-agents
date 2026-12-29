import Ordered
import Tips79
import Restore109

/-! Obtain the intrinsic remainder cap from the criteria in 78 and 79.
The comparison step is separate. All support witnesses used for intrinsic
safety here must lie in the actual remainder. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Gap (card_union card_empty)
open Erdos151.RamseyRelative.DegreeThree (Apart)
open Erdos151.RamseyRelative.Components (BothRows)

variable {V : Type} {G : Graph V} {d : Enumeration V} {C : Nat}
    {D R X : V → Prop}

/-- A return on a disjoint domain pays its full cardinality. -/
theorem return_cap (c : Cap G d C) (ret : Returns G D R) (dis : Apart D R) :
    d.card D ≤ C ∧ CapIn G d R (C - d.card D) := by
  have all (A : V → Prop) (ha : SafeIn G R A) : d.card D + d.card A ≤ C := by
    rw [← card_union d (A := D) (B := A) (fun x dx ax => dis x dx (ha.1 x ax))]
    exact c _ (ret _ ha)
  constructor
  · have h := all (fun _ => False)
      ⟨fun _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    omega
  · intro A ha
    have h := all A ha
    omega

theorem hits_cap (c : Cap G d C) (safe : Safe G D) (hits : Hits G D X) :
    d.card D ≤ C ∧ CapIn G d (remainder D X) (C - d.card D) :=
  return_cap c (hits_returns safe hits) (fun _ h r => r.1 h)

private theorem count_list (d : Enumeration V) (L : List V) (nd : L.Nodup) :
    d.card (fun x => x ∈ L) = L.length := by
  induction L with
  | nil => simpa using card_empty d
  | cons x l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons, List.length_cons]
    exact (d.counts x (fun y => y ∈ l) fresh).trans (congrArg Nat.succ (ih tail))

theorem ordered_cap {L : List V} {U : V → V → Prop} (c : Cap G d C)
    (rows : ∀ x ∈ L, Row G x (U x)) (adm : Admissible U L) :
    L.length ≤ C ∧ CapIn G d (Outside U L) (C - L.length) := by
  have h := return_cap c (ordered_returns rows adm)
    (fun x hx off => off x hx (rows x hx).centre)
  rw [count_list d L (ordered_nodup rows adm)] at h
  exact h

variable {P H : V → Prop}

/-- A hit on records of size exactly C+1 suffices. The centres need only
have paid edges. R avoids the hit, bare contacts, centres and chosen covers. -/
theorem record_cap (small : d.card D ≤ C) (paid : Tips79.Paid G.adj Tips79.allV D)
    (dis : Apart D H)
    (hit : ∀ W, Tips79.Record G.adj D W → d.card W = C + 1 → ∃ x, W x ∧ H x)
    (rem : Tips79.Sub R (Tips79.Rem G.adj D H)) (sub : Tips79.Sub R P)
    (covers : ∀ s, D s → ∃ F, Tips79.Cover G.adj s P F ∧ Apart R F) :
    CapIn G d R (C - d.card D) := by
  intro A ha
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨U, ua, size⟩ := Repair.extract_rank (d := d) (k := C + 1 - d.card D) A (by omega)
  have inside : Tips79.Sub U R := fun a u => ha.1 a (ua a u)
  have safe : Tips79.Safe G.adj R U := by
    refine ⟨inside, ?_, ?_⟩
    · intro a b u v ab
      obtain ⟨_, z, rz, az, bz⟩ := ha.2.1 _ _ (ua a u) (ua b v) ab
      exact ⟨z, rz, G.symm az, G.symm bz⟩
    · intro a b c u v w ab ca cb
      exact ha.2.2 _ _ _ (ua a u) (ua b v) (ua c w) ⟨ab, G.symm ca, G.symm cb⟩
  have recd := Tips79.return_record (P := P) (fun _ _ e => G.symm e) paid
    (fun x rx => (rem x rx).1) safe (fun a u => sub a (inside a u))
    (fun a u => (rem a (inside a u)).2.1) (by
      intro s ds
      obtain ⟨F, cover, avoid⟩ := covers s ds
      exact ⟨F, cover, fun a u => avoid a (inside a u)⟩)
  have sep : Apart D U := fun x dx ux => (rem x (inside x ux)).1 dx
  have total : d.card (BothRows D U) = C + 1 := by
    rw [card_union d sep]
    omega
  obtain ⟨x, dx|ux, hx⟩ := hit _ recd total
  · exact dis x dx hx
  · exact (rem x (inside x ux)).2.2 hx

/-- The two-cover remainder of 79 for a marked edge, with no minimality
or order assumption. -/
theorem pair_rem_cap {x y : V} {F J : V → Prop} (lo : 2 ≤ C)
    (edge : MarkedIn G Tips79.allV x y) (dis : Apart (Tips79.Ends x y) H)
    (hit : ∀ W, Tips79.Record G.adj (Tips79.Ends x y) W →
      d.card W = C+1 → ∃ z, W z ∧ H z)
    (fx : Tips79.Cover G.adj x (Tips79.Rem G.adj (Tips79.Ends x y) H) F)
    (jy : Tips79.Cover G.adj y (Tips79.Rem G.adj (Tips79.Ends x y) H) J) :
    CapIn G d (fun v => Tips79.Rem G.adj (Tips79.Ends x y) H v ∧ ¬ F v ∧ ¬ J v) (C-2) := by
  have ne : x ≠ y := fun eq => G.loopless y (eq ▸ edge.1)
  have two : d.card (Tips79.Ends x y) = 2 := by
    have one : d.card (fun a => a = y) = 1 := by
      have h := d.counts y (fun _ => False) (fun bad => bad)
      rw [card_empty] at h
      have e : (fun a => a = y) = DegreeThree.Insert y (fun _ => False) := by
        funext a
        exact propext ⟨Or.inl, fun ha => ha.elim id False.elim⟩
      rw [e]
      exact h
    exact (d.counts x (fun a => a = y) ne).trans (congrArg Nat.succ one)
  have paid : Tips79.Paid G.adj Tips79.allV (Tips79.Ends x y) := by
    obtain ⟨_, z, hz, xz, yz⟩ := edge
    rintro a b (rfl|rfl) (rfl|rfl) ab
    · exact False.elim (G.loopless _ ab)
    · exact ⟨z, hz, G.symm xz, G.symm yz⟩
    · exact ⟨z, hz, G.symm yz, G.symm xz⟩
    · exact False.elim (G.loopless _ ab)
  rw [← two]
  apply record_cap (P := Tips79.Rem G.adj (Tips79.Ends x y) H)
    (two ▸ lo) paid dis hit (fun _ r => r.1) (fun _ r => r.1)
  rintro s (rfl|rfl)
  · exact ⟨F, fx, fun _ r => r.2.1⟩
  · exact ⟨J, jy, fun _ r => r.2.2⟩

#check return_cap
#print axioms return_cap
#check hits_cap
#print axioms hits_cap
#check ordered_cap
#print axioms ordered_cap
#check record_cap
#print axioms record_cap
#check pair_rem_cap
#print axioms pair_rem_cap
end Erdos151.Restore109
