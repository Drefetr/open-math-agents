import order67_lean.master.LatePlaces

/-! A single numbered-link calculation suffices for all reverse passes.
Only upper bounds on the supply available at an opposite position are
needed. A bound is indexed by the two excesses, the common-degree code
and the maximum demand the requesting side could pay. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 Floor125 R13

abbrev Limit := Nat → Nat → Nat → Nat → Nat

def publish (b : Limit) (d : Nat) (r : Raw) :=
  ∀ t ∈ r.map unpack, ∀ w, t.need ≤ w → w ≤ 9 → t.give < b (d-8) t.b t.h w

def seen (b : Limit) (d : Nat) (t : Ticket) := t.need < b t.b (d-8) t.h t.give

def smallOK (b : Limit) (d : Nat) (r : Raw) :=
  ∀ t ∈ r.map unpack, 10 ≤ d → t.b < 2 → seen b d t

def pass (b : Limit) (d : Nat) (r : Raw) :=
  ∀ t ∈ r.map unpack, seen b d t

structure Ledger where
  small : Limit
  one : Limit
  two : Limit
  three : Limit

def covered (d : Nat) (r : Raw) :=
  (d = 12 → r ∈ twelves true) ∧
  (d ≠ 12 → ∀ i : Mode, i.joint = true → Projected i d r)

def localOK (b : Ledger) (d : Nat) (r : Raw) :=
  (d ≤ 9 → publish b.small d r) ∧
  (smallOK b.small d r →
    publish b.one d r ∧ (pass b.one d r →
      publish b.two d r ∧ (pass b.two d r →
        publish b.three d r ∧ (pass b.three d r → covered d r))))

def Audit (M : Matrices) (b : Ledger) :=
  ∀ n, 8 ≤ n → n ≤ 12 → ∀ L : Link n, labelled M n L → Guard L → Checked L →
    ∀ B, GoodBlocks L B → localOK b n (enc L B)

variable {d : Nat} {r : Raw} {b : Ledger} {M : Matrices}

theorem Audit.row (h : Audit M b) (m : candidates M d r) : localOK b d r := by
  obtain ⟨L,l,g,c,B,f,rfl⟩ := m
  exact h d c.bounds.range.1 c.bounds.range.2 L l g c B f

theorem matchOK {p : Limit} {t u : Ticket} {s : Raw} (ht : t ∈ r.map unpack)
    (hu : u ∈ s.map unpack) (ok : publish p (8+t.b) s) (match' : ExactMatch (d-8) t u) :
    seen p d t := by
  have hi : t.give ≤ 9 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    change x / 10 % 10 ≤ 9
    omega
  have lim := ok _ hu _ match'.2.2.2 hi
  rw [Nat.add_sub_cancel_left,match'.1,← match'.2.1] at lim
  exact Nat.lt_of_le_of_lt match'.2.2.1 lim

theorem Audit.small (h : Audit M b) (m : initialOffers (candidates M) d r) :
    smallOK b.small d r := by
  intro t ht large low
  obtain ⟨s,hs,u,hu,mt⟩ := m.2 _ ht large low
  exact matchOK ht hu ((h.row hs).1 (by omega)) mt

theorem pass_ok {p : Limit} {rows : Rows} (st : ∀ d r, rows d r → publish p d r)
    (m : prune rows d r) : pass p d r := by
  intro t ht
  obtain ⟨s,hs,u,hu,mt⟩ := m.2 _ ht
  exact matchOK ht hu (st _ _ hs) mt

theorem Audit.one (h : Audit M b) (d r) (m : initialOffers (candidates M) d r) :
    publish b.one d r := ((h.row m.1).2 (h.small m)).1

theorem Audit.two (h : Audit M b) (d r) (m : prune (initialOffers (candidates M)) d r) :
    publish b.two d r :=
  (((h.row m.1.1).2 (h.small m.1)).2 (pass_ok h.one m)).1

theorem Audit.three (h : Audit M b) (d r) (m : prune (prune (initialOffers (candidates M))) d r) :
    publish b.three d r :=
  ((((h.row m.1.1.1).2 (h.small m.1.1)).2 (pass_ok h.one m.1)).2 (pass_ok h.two m)).1

theorem Audit.all (h : Audit M b) (m : iterate (initialOffers (candidates M)) 3 d r) :
    covered d r :=
  ((((h.row m.1.1.1.1).2 (h.small m.1.1.1)).2 (pass_ok h.one m.1.1)).2
    (pass_ok h.two m.1)).2 (pass_ok h.three m)

theorem Audit.census (h : Audit M b) : Floor125.Census true (initialOffers (candidates M)) :=
  ⟨fun _ m => (h.all m).1 rfl,fun _ _ m n => (h.all m).2 n⟩

end Erdos151.Order67.Master.Joint
