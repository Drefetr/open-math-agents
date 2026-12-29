import Init

/-! Boolean profiles for the two and three shared-contact constructions in Endpoints.md.
    The site order is hexadecimal, with site 0 represented by a. -/

namespace Erdos151.RamseyRelative.Gap.Endpoints108

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def twoFree (a b c d e f g h i j k l m n : Bool) : Bool :=
  !((a && (j || k || n)) || (b && (f || g || j || l)) ||
    (c && (d || h || k || m)) || (d && (i || j || n)) ||
    (e && (g || j || l || m)) || (f && (h || k || m)) ||
    (g && (k || n)) || (h && (j || l)) || (i && (k || l || m)) ||
    (l && n) || (m && n))

theorem two_profile : ∀ a b c d e f g h i j k l m n : Bool,
    twoFree a b c d e f g h i j k l m n = true →
    [a,b,c,d,e,f,g,h,i,j,k,l,m,n].count true ≤ 2 +
      max ([(a || b || c), (d || e || f), (g || h || i)].count true)
          ([(j || k), (l || m)].count true) := by
  decide +kernel

def threeFree (a b c d e f g h i j k : Bool) : Bool :=
  !((a && (e || f || g)) || (b && (d || f || h || k)) ||
    (c && (d || e || i || j)) || (d && g) || (e && (h || k)) ||
    (f && (i || j)) || (g && (h || k)) || (h && j) || (i && k))

/-- The old support Z in order X,Y,U,W, allowing XU without requiring the edge. -/
def compatible (a b c d e f g h i j k x y u w : Bool) : Bool :=
  threeFree a b c d e f g h i j k &&
  !((x && (w || a || b || c)) || (y && (u || w || a || j || k)) ||
    (u && (d || e || i)) || (w && (d || h || i)))

def pay (a b c d e f g h i j k x y u w : Bool) : Nat :=
  max (if a || b || c then 1 + (j || u).toNat + (k || w).toNat else 0)
    ((d || e || f).toNat + (g || x).toNat + (h || i || y).toNat)

theorem three_profile : ∀ a b c d e f g h i j k x y u w : Bool,
    compatible a b c d e f g h i j k x y u w = true →
    3 ≤ [a,b,c,d,e,f,g,h,i,j,k].count true →
    [a,b,c,d,e,f,g,h,i,j,k].count true + [x,y,u,w].count true ≤
      2 + pay a b c d e f g h i j k x y u w := by
  decide +kernel

/-- Count a selection with s sites, z old distinguished vertices and t other
    vertices. Restoring p vertices only has to work from three sites up. -/
theorem selection_cap {q s z t p : Nat} (old : t + z ≤ q)
    (profile : 3 ≤ s → s + z ≤ 2 + p)
    (restore : 3 ≤ s → t + p ≤ q) : s + z + t ≤ q + 2 := by
  omega

#print axioms two_profile
#print axioms three_profile
#print axioms selection_cap

end Erdos151.RamseyRelative.Gap.Endpoints108
