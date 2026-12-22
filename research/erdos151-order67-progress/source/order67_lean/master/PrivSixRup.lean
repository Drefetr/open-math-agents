import order67_lean.master.PrivRup

/-! A packed variant of the signed-word checker for the five-point
base. A proof step stores the index of a preceding clause in sixteen
bits and the propagated literal in eleven bits. Only a conflict closes a
trace, and the supplied fuel is an upper bound on its length. -/
namespace Erdos151.Order67.Master.Priv.Six

def opp (i : Nat) := i ^^^ 1024
def Good (p : Nat → Prop) : Prop := ∀ i, p i → ¬p (opp i)
def run (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | d+1, a, w =>
    let j := (w >>> 11) &&& 65535
    let i := w &&& 2047
    let t := w >>> 27
    decide (j < n) && (if t == 0 then contained (f j) a else
      contained (f j) (a ||| (1 <<< i)) && run f n d (a ||| (1 <<< opp i)) t)

theorem sound {p : Nat → Prop} (proper : Good p) {f : Nat → Nat} {n : Nat}
    (earlier : ∀ j, j < n → Holds p (f j))
    {d w a : Nat} (ok : run f n d a w = true) : Holds p a := by
  induction d generalizing a w with
  | zero => simp [run] at ok
  | succ d ih =>
    rw [run] at ok
    obtain ⟨j,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨k,hk,pk⟩ := earlier _ (of_decide_eq_true j)
    split at h
    · exact ⟨k,subset h hk,pk⟩
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have b := subset u hk
    rw [Nat.testBit_or,Bool.or_eq_true,bit] at b
    rcases b with s|rfl
    · exact ⟨k,s,pk⟩
    obtain ⟨r,hr,pr⟩ := ih v
    rw [Nat.testBit_or,Bool.or_eq_true,bit] at hr
    rcases hr with s|rfl
    · exact ⟨r,s,pr⟩
    exact (proper _ pk pr).elim

theorem derived {p : Nat → Prop} (proper : Good p)
    {f : Nat → Nat} {steps : Nat → Nat} {lo n d : Nat}
    (seed : ∀ i, i < lo → Holds p (f i))
    (checks : ∀ i, lo ≤ i → i ≤ n → run f i d (f i) (steps i) = true)
    (empty : f n = 0) : False := by
  have go (i : Nat) (hi : i ≤ n) : Holds p (f i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases v : i < lo
      · exact seed i v
      exact sound proper (fun j hj => ih j hj (by omega)) (checks i (by omega) hi)
  obtain ⟨j,h,_⟩ := go n (Nat.le_refl n)
  simp [empty] at h

end Erdos151.Order67.Master.Priv.Six
