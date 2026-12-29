import Init

/-!
Site counts for the two eleven-vertex constructions and the thirteen-site lemma.
Letters a through m encode membership of sites 0 through 12 in order. The tables are tested by the kernel.
Graph-theoretic hypotheses supplying the payments are in README.md.
-/
namespace Erdos151.RamseyRelative.Gap.Nine108

def size (a b c d e f g h i j k : Bool) : Nat :=
  [a,b,c,d,e,f,g,h,i,j,k].count true

def cycleFree (a b c d e f g h i j k : Bool) : Bool :=
  !((a && (d || g || j || k)) || (b && (e || h || k)) ||
    (c && (f || i || j)) || (d && (h || i)) || (e && (g || i || j)) ||
    (f && (g || h || k)) || (h && j) || (i && k))

def cyclePay (l b r s : Bool) : Nat :=
  if [l,b,r,s].count true ≥ 3 then 2 else (l || b || r).toNat

/-- The order here is w a A b B c C 1 2 3 4 from the two cycles. -/
def pentagonFree (a b c d e f g h i j k : Bool) : Bool :=
  !((a && (b || g || h || k)) || (b && (c || i)) || (c && (d || k)) ||
    (d && (e || h || j)) || (e && (f || i || k)) || (f && (g || h)) ||
    (g && j) || (h && i) || (i && j) || (j && k))

def pentagonPay (l r w u p t v : Bool) : Nat :=
  if (l && (v || (w && p))) || (r && (u || (w && t))) then 2
  else (l || r).toNat

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem cycle_profile : ∀ a b c d e f g h i j k : Bool,
    cycleFree a b c d e f g h i j k = true →
    size a b c d e f g h i j k ≤
      2 + cyclePay (b || c) (d || e || f) (g || h || i) (j || k) := by
  decide +kernel

theorem pentagon_profile : ∀ a b c d e f g h i j k : Bool,
    pentagonFree a b c d e f g h i j k = true →
    size a b c d e f g h i j k ≤
      2 + pentagonPay (b || d || f) (c || e || g) a h i j k := by
  decide +kernel

/-- The two exterior tests give the complete cap for the four-row table. -/
theorem cycle_cap {q old : Nat} (a b c d e f g h i j k : Bool)
    (free : cycleFree a b c d e f g h i j k = true)
    (cap : old ≤ q)
    (tops : (b || c || d || e || f || g || h || i) = true → old + 1 ≤ q)
    (near : [(b || c), (d || e || f), (g || h || i), (j || k)].count true ≥ 3 →
      old + 2 ≤ q) :
    old + size a b c d e f g h i j k ≤ q + 2 := by
  have bound := cycle_profile a b c d e f g h i j k free
  unfold cyclePay at bound
  split at bound
  · rename_i ht
    have := near ht
    omega
  · cases ht : ((b || c) || (d || e || f) || (g || h || i)) with
    | false => rw [ht] at bound; simp at bound; omega
    | true =>
      have := tops (by simpa only [Bool.or_assoc] using ht)
      rw [ht] at bound
      simp at bound
      omega

/-- Combining the double expansion and the two vertices opposite the triple.
Here x counts the selection on the expansion alone, t on the triple, p on
the opposite shore. -/
theorem lift_cap {q x t p : Nat} (raised : x + t ≤ q + 2)
    (ordinary : x ≤ q + 1) (hit : p = 2 → x ≤ q)
    (cross : 0 < p → t = 0) (pair : p ≤ 2) :
    x + t + p ≤ q + 2 := by omega

/-- Use the actual loss L in the host. -/
theorem two_root_loss {n m small L : Nat} (order : n = m + 1)
    (gain : small + 9 ≤ m) (remainder : n ≤ small + L) : 10 ≤ L := by omega

/-- The common 21 edges of the thirteen-site construction.
The optional edges 13 and 38 are handled by the conditional payments. -/
def free13 (a b c d e f g h i j k l m : Bool) : Bool :=
  !((a && (i || l)) || (b && (k || m)) || (c && (k || m)) ||
    (d && l) || (e && (g || i || k)) || (f && (h || j || l)) ||
    (g && (j || m)) || (h && i) || (i && (j || m)) ||
    (j && k) || (k && l) || (l && m))

def pay13 (x y left right r s both13 both38 : Bool) : Nat :=
  x.toNat + y.toNat + (left || right).toNat + both13.toNat +
    (left && right && (s || (r && !x && (!y || both38)))).toNat

theorem square_profile : ∀ a b c d e f g h i j k l m : Bool,
    free13 a b c d e f g h i j k l m = true →
    [a,b,c,d,e,f,g,h,i,j,k,l,m].count true ≤ 2 +
      pay13 (a || b) (c || d) (e || f) (g || h) i j (b && d) (d && i) := by
  decide +kernel

/-- In the far case both vertices have degree at most q-1.
In the missed-top case the common exterior has cap at most q-3. -/
theorem exterior_order {n w q : Nat}
    (order : 9 * q ≤ 2 * n + 9)
    (cases : (n ≤ w + 2 * q ∧ 2 * w + 10 ≤ 5 * q) ∨
      (n ≤ w + 2 * q + 2 ∧ 2 * w + 15 ≤ 5 * q)) : False := by
  omega

/-- The old part can be extended by t actual vertices. If both sites
1 and 3 were chosen, the resulting selection is short of a top. -/
theorem square_cap {old t q : Nat} (a b c d e f g h i j k l m : Bool)
    (free : free13 a b c d e f g h i j k l m = true)
    (restore : pay13 (a || b) (c || d) (e || f) (g || h) i j (b && d) (d && i)
      ≤ t + (b && d).toNat)
    (cap : old + t ≤ q)
    (short : (b && d) = true → old + t < q) :
    old + [a,b,c,d,e,f,g,h,i,j,k,l,m].count true ≤ q + 2 := by
  have bound := square_profile a b c d e f g h i j k l m free
  cases hs : (b && d) with
  | false => have hz : (b && d).toNat = 0 := by simp [hs]
             omega
  | true => have ho : (b && d).toNat = 1 := by simp [hs]
            have := short hs
            omega

#print axioms cycle_profile
#print axioms pentagon_profile
#print axioms cycle_cap
#print axioms lift_cap
#print axioms two_root_loss
#print axioms square_profile
#print axioms exterior_order
#print axioms square_cap

end Erdos151.RamseyRelative.Gap.Nine108
