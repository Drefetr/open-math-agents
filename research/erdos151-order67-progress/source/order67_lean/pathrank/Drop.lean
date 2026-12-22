import Init

/-! Signed path-position gains, slack and omitted-set arithmetic.
All degrees and edge counts refer to the individual witness and its
prescription-minimal subgraph. -/
namespace Erdos151.Order67.PathRank

/-- At degree 13, q positions of codegree > 4 cost zero. Each of these
has link degree at most 12. The other 13−q have link degree at most four.
The two upper bounds on 2t coincide at q = 4. -/
theorem thirteenSlack {t q P : Int} (sumDeg : 2*t ≤ 52+8*q) (mantel : t ≤ 42)
    (cost : P ≤ 276*(13-q)) : 2036 ≤ 488+1680*5-104*t-P := by omega

theorem fewThirteens {n F count : Int} (lo : 29 ≤ n) (hi : F ≤ 18)
    (budget : 2036 * count ≤ 1524*F-760*n) : count ≤ 2 := by omega

/-- For just the cases violating 64n ≤ 102F it suffices to use Mantel
and the fee cap at every position except a smallest endpoint or middle.
Those two small links have maximum degree two and fee at most 77. -/
def gain (k i : Int) : Int :=
  if k = 4 then 258
  else if k = 5 ∧ i = 1 then 204
  else 104 * (k*k/4) + 120 * (k-i)

/-- Actual link size k, induced size K, and g = 104t + J − 156(k−i). -/
structure Position (i r : Int) where
  k : Int
  K : Int
  g : Int
  minDeg : 6-i ≤ k
  sub : k ≤ K
  induced : 8-r ≤ K
  cap : K ≤ 12
  price : g ≤ gain k i

/-- W is the number of free vertices in the core. L is their total
degree excess in that core. The omitted r vertices contain h heavies and
m internal edges of Q. Δ measures loss to the *induced* remainder. -/
structure DropData (n F : Int) where
  W : Int
  L : Int
  r : Int
  h : Int
  m : Int
  Δ : Int
  a : Position 1 r
  b : Position 2 r
  c : Position 1 r
  size : n = W+r+3
  core : 16 ≤ W
  pivot : 29 ≤ n → 17 ≤ W
  pair : 2 ≤ r
  heavy : 0 ≤ h
  loss : F-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8)
  internal : 8*r+2*h-2*m ≤ Δ
  turan : 3*m ≤ r*r
  light : 9 ≤ r → h ≤ 1 → ∃ b : Int, m ≤ b + h*(r-h) ∧ 16*b ≤ (2*(r-h)+1)*(2*(r-h)+1)
  diamond : r=2 → h=0 → (a.K ≠ 6 ∨ b.K ≠ 6) ∧
    (b.K ≠ 6 ∨ c.K ≠ 6) ∧ (a.K ≠ 6 ∨ c.K ≠ 6)
  rank : 1524*L ≥ 760*W-(a.g+b.g+c.g)

private theorem gain_step {i k : Int} (path : i = 1 ∨ i = 2)
    (lo : 6-i ≤ k) (hi : k < 12) :
    gain k i ≤ gain (k+1) i ∧ gain (k+1) i ≤ gain k i + 1524 := by
  have ks : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases path with rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

/-- Both monotonicities used in passing from k to K and maximizing the
net gain over a range of induced degrees. -/
theorem gain_mono {i k K : Int} (path : i = 1 ∨ i = 2)
    (lo : 6-i ≤ k) (le : k ≤ K) (hi : K ≤ 12) :
    gain k i ≤ gain K i ∧ gain K i ≤ gain k i + 1524*(K-k) := by
  suffices aux : ∀ d : Nat, k + (d : Int) ≤ 12 →
      gain k i ≤ gain (k+d) i ∧ gain (k+d) i ≤ gain k i + 1524*d by
    have := aux (K-k).toNat (by omega)
    rw [show k + (↑(K-k).toNat : Int) = K by omega] at this
    omega
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    have old := ih (by omega)
    have step := gain_step (k := k+d) path (by omega) (by omega)
    rw [show k + (↑(d+1) : Int) = k + d + 1 by omega]
    omega

def Position.net {i r} (x : Position i r) := x.g + 1524*(8-x.K)

theorem Position.bound {i r j : Int} (x : Position i r) (path : i = 1 ∨ i = 2)
    (lo : 6-i ≤ j) (le : j ≤ x.K) : x.net ≤ gain j i + 1524*(8-j) := by
  have h₁ := (gain_mono path x.minDeg x.sub x.cap).1
  have h₂ := (gain_mono path lo le x.cap).2
  have h₃ := x.price
  unfold net
  omega

variable {n F : Int}

theorem DropData.combined (D : DropData n F) :
    1524*D.Δ ≤ 1524*F - 760*D.W + D.a.net + D.b.net + D.c.net := by
  have := D.rank
  have := D.loss
  unfold Position.net
  omega

private theorem ends {r : Int} (x : Position 1 r) : x.net ≤ 4776 :=
  x.bound (j := 5) (by decide) (by decide) (Int.le_trans x.minDeg x.sub)

theorem DropData.large (D : DropData n F) (hi : F ≤ 18) :
    D.Δ ≤ 20 ∧ (17 ≤ D.W → D.Δ ≤ 19) := by
  have ha := ends D.a
  have hb : D.b.net ≤ 6354 := D.b.bound (j := 4) (by decide) (by decide)
    (Int.le_trans D.b.minDeg D.b.sub)
  have hc := ends D.c
  have := D.combined
  have := D.core
  omega

theorem DropData.triple (D : DropData n F) (hi : F ≤ 18)
    (bad : 102*F < 64*n) (r : D.r = 3) : D.Δ ≤ 17 := by
  have ha := ends D.a
  have hb : D.b.net ≤ 5556 := D.b.bound (j := 5) (by decide) (by decide)
    (by have := D.b.induced; omega)
  have hc := ends D.c
  have := D.combined
  have := D.size
  omega

theorem DropData.two (D : DropData n F) (hi : F ≤ 18)
    (bad : 102*F < 64*n) (r : D.r = 2) : D.Δ ≤ 15 ∧ (D.h = 0 → D.Δ ≤ 13) := by
  have ka := D.a.induced
  have kb := D.b.induced
  have kc := D.c.induced
  have ha : D.a.net ≤ 4584 := D.a.bound (j := 6) (by decide) (by decide) (by omega)
  have hb : D.b.net ≤ 4464 := D.b.bound (j := 6) (by decide) (by decide) (by omega)
  have hc : D.c.net ≤ 4584 := D.c.bound (j := 6) (by decide) (by decide) (by omega)
  have := D.combined
  have := D.size
  refine ⟨by omega, fun light => ?_⟩
  have ha' : D.a.K ≠ 6 → D.a.net ≤ 3492 :=
    fun h => D.a.bound (j := 7) (by decide) (by decide) (by omega)
  have hb' : D.b.K ≠ 6 → D.b.net ≤ 3372 :=
    fun h => D.b.bound (j := 7) (by decide) (by decide) (by omega)
  have hc' : D.c.K ≠ 6 → D.c.net ≤ 3492 :=
    fun h => D.c.bound (j := 7) (by decide) (by decide) (by omega)
  have := D.diamond r light
  omega

private theorem turanCost {r m : Int} (t : 3*m ≤ r*r) (lo : 4 ≤ r) (hi : r ≤ 8) :
    22 ≤ 8*r - 2*m := by
  have cases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sparseCost {r h m : Int} (rr : r = 9 ∨ r = 10)
    (h₀ : 0 ≤ h) (t : 3*m ≤ r*r) (ten : r=10 → h=2 → m ≤ 32)
    (light : h ≤ 1 → ∃ b : Int, m ≤ b + h*(r-h) ∧ 16*b ≤ (2*(r-h)+1)*(2*(r-h)+1)) :
    20 ≤ 8*r+2*h-2*m ∧ (r = 9 → 22 ≤ 8*r+2*h-2*m) := by
  by_cases h₁ : h ≤ 1
  · obtain ⟨b, total, square⟩ := light h₁
    have hh : h = 0 ∨ h = 1 := by omega
    rcases rr with rfl | rfl <;> rcases hh with rfl | rfl <;> omega
  rcases rr with rfl | rfl <;> simp only [Int.reduceMul] at t ⊢ <;> omega

/-- For a pair of heavy vertices with z missing incidences into l lights,
the common lights have internal maximum degree two by the two-heavy cut
of Deletion.md. At z=1 allow an additional l−1 edges. -/
structure PairCaps (l b z : Int) : Prop where
  common : z=0 → b ≤ l
  one : z=1 → b ≤ 2*l-2

/-- For a heavy edge the independent common set gives the bounds shown
for 8 lights. With ≤3 exceptional lights, an internal edge between
exceptions loses all but one common neighbour by the light diamond test. -/
def EdgeCaps8 (b z : Int) : Prop :=
  (z=0 → b ≤ 0) ∧ (z=1 → b ≤ 7) ∧ (z=2 → b ≤ 12) ∧ (z=3 → b ≤ 15)

/-- Remaining graph inputs at eleven omitted vertices.
b counts light edges. x,y,z are heavy-to-light nondegrees. e counts heavy
edges. For e=1 use the edge xy, for e=2 the edges xy and xz.
With ≥4 heavies, s is the sum of k²−t from the local link bounds. -/
structure ElevenData (h m : Int) : Prop where
  one : h=1 → ∃ b : Int, b ≤ 25 ∧ m ≤ b+10
  two : h=2 → ∃ b z e : Int,
    b ≤ 20 ∧ 0 ≤ z ∧ 0 ≤ e ∧ e ≤ 1 ∧ m = b + 18 - z + e ∧
    PairCaps 9 b z ∧ (e=1 → z ≤ 2 → b ≤ 15)
  three : h=3 → ∃ b x y z e : Int,
    b ≤ 16 ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ e ∧ e ≤ 3 ∧
    m = b + 24 - x - y - z + e ∧ PairCaps 8 b (x+y) ∧
    PairCaps 8 b (x+z) ∧ PairCaps 8 b (y+z) ∧
    (1 ≤ e → EdgeCaps8 b (x+y)) ∧ (2 ≤ e → EdgeCaps8 b (x+z)) ∧
    (e=3 → 8 ≤ x+y+z)
  dense : 4 ≤ h → ∃ s : Int, 22*m - 440 + 2*(11-h) ≤ s ∧ s ≤ 11*m

theorem ElevenData.cost {h m : Int} (d : ElevenData h m) (positive : 1 ≤ h) :
    m ≤ 34+h := by
  by_cases one : h = 1
  · obtain ⟨b,lb,mb⟩ := d.one one
    omega
  by_cases two : h = 2
  · obtain ⟨b,z,e,lb,nz,ne,em,eq,pc,edge⟩ := d.two two
    obtain ⟨a,c⟩ := pc
    omega
  by_cases three : h = 3
  · obtain ⟨b,x,y,z,e,lb,nx,ny,nz,ne,em,eq,xy,xz,yz,a,c,t⟩ := d.three three
    by_cases edge : 1 ≤ e
    · obtain ⟨a₀,a₁,a₂,a₃⟩ := a edge
      by_cases more : 2 ≤ e
      · obtain ⟨c₀,c₁,c₂,c₃⟩ := c more
        obtain ⟨p,q⟩ := yz
        omega
      omega
    obtain ⟨p,q⟩ := xy
    obtain ⟨p',q'⟩ := xz
    obtain ⟨p'',q''⟩ := yz
    omega
  obtain ⟨s,sl,su⟩ := d.dense (by omega)
  omega

theorem noDrop (_lo : 26 ≤ n) (top : n ≤ 31) (hi : F ≤ 18)
    (bad : 102*F < 64*n) (D : DropData n F)
    (ten : D.r = 10 → D.h = 2 → D.m ≤ 32)
    (eleven : D.r = 11 → ElevenData D.h D.m) : False := by
  have sz := D.size
  have core := D.core
  have piv := D.pivot
  have rh : D.r ≤ 11 := by omega
  have costs := D.internal
  have heavy := D.heavy
  have tur := D.turan
  by_cases small : D.r ≤ 3
  · have := D.pair
    have rr : D.r = 2 ∨ D.r = 3 := by omega
    rcases rr with two | three
    · have := D.two hi bad two
      rw [two] at tur
      omega
    · have := D.triple hi bad three
      rw [three] at tur
      omega
  have := D.large hi
  by_cases middle : D.r ≤ 8
  · have := turanCost tur (by omega) middle
    omega
  by_cases last : D.r = 11
  · by_cases pos : 1 ≤ D.h
    · have := (eleven last).cost pos
      omega
    obtain ⟨b,bm,sq⟩ := D.light (by omega) (by omega)
    have zero : D.h = 0 := by omega
    rw [last,zero] at bm sq
    simp only [Int.zero_mul, Int.sub_zero] at bm sq
    omega
  have := sparseCost (by omega) heavy tur ten (D.light (by omega))
  omega

end Erdos151.Order67.PathRank
