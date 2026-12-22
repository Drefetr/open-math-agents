import order67_lean.master.LateTrial

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

inductive Tree where
  | tri (i j k : Nat)
  | large
  | hit (q : Nat) (sons : List Tree)

def zipped (h : Nat → Tree → Bool) : List Nat → List Tree → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, t :: ts => h b t && zipped h bs ts

def corner (r : Rows) (m i j : Nat) :=
  i < 14 && m.testBit i && (row r i).testBit j

def search (r : Rows) (p u : Nat) : Nat → Nat → Tree → Bool
  | 0, _, _ => false
  | _+1, m, .tri i j k => corner r m i j && corner r m j k && corner r m k i
  | _+1, m, .large => 7 < pop m
  | d+1, m, .hit q sons => pop q == 7 && free r q &&
    zipped (fun b => search r p u d (m ||| b)) (choices r p (Panel.except q u)) sons

theorem zipped_ok {h : Nat → Tree → Bool} {l : List Nat} {ts : List Tree} {n : Nat}
    (ok : zipped h l ts = true) (e : n ∈ l) : ∃ t, h n t = true := by
  induction l generalizing ts with
  | nil => cases e
  | cons x xs ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      simp only [zipped,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp e with rfl|f
      · exact ⟨_,ok.1⟩
      exact ih ok.2 f

variable {G : Host} {D I S T : Set67} {m n p q u : Nat} {r : Rows} {a : Panel G D r}

theorem search_ok (t : Trial G D I S) (up : Covers a p I) (out : a.Avoids u S)
    (d : Nat) {tr : Tree} (ok : search r p u d m tr = true) (kept : Kept a m S) :
    False := by
  induction d generalizing tr m with
  | zero => cases ok
  | succ d ih =>
    cases tr with
    | tri i j k =>
      simp only [search,corner,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨li,si⟩,ij⟩,⟨⟨lj,sj⟩,jk⟩⟩,⟨⟨lk,sk⟩,ki⟩⟩ := ok
      exact t.tf _ _ _ (kept ⟨i,li⟩ si) (kept ⟨j,lj⟩ sj) (kept ⟨k,lk⟩ sk)
        ⟨(a.adj _ _).mpr ij,(a.adj _ _).mpr jk,(a.adj _ _).mpr ki⟩
    | large =>
      have big : 7 < pop m := of_decide_eq_true ok
      have e : count (a.set m) ≤ count S := by
        apply count_mono
        rintro _ ⟨i,b,rfl⟩
        exact kept _ b
      rw [a.number] at e
      exact Nat.not_lt_of_ge (Nat.le_trans e t.size) big
    | hit q sons =>
      simp only [search,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨b,e,bk⟩ := Panel.hit t up out ok.1.2 ok.1.1
      obtain ⟨tr',verified⟩ := zipped_ok ok.2 e
      exact ih verified (kept.union bk)

def solve (r : Rows) (p i : Nat) (tr : Tree) := search r p (2^i) 8 0 tr

theorem required {i : Pos} {tr : Tree} (t : Trial G D I S) (up : Covers a p I)
    (ok : solve r p i.val tr = true) : S (a.f i) := by
  apply Classical.byContradiction
  intro e
  exact search_ok t up (fun j s b => e ((bit_single i j |>.mp b).symm ▸ s)) 8 ok Kept.none

end Erdos151.Order67.Master.Region14
